module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z.S. Boxonov, "Global Dynamics of a
   Discrete Mosquito Model with Allee Effect", arXiv:2407.01969 (v1),
   https://arxiv.org/abs/2407.01969v1. Original paper copyright (c) 2024 Z.S. Boxonov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2407_01969.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Discrete Mosquito Model with Allee Effect: Global Dynamics

This module establishes the global dynamical behavior of the reduced discrete mosquito evolution
operator `Papers.arxiv_2407_01969.mosquitoAlleeMap` ($W_0$) on the closed nonnegative quadrant
$\mathbb{R}_+^2$ and its invariant rectangles (`arXiv:2407.01969v1`).

## Main declarations

- `Papers.arxiv_2407_01969.mosquitoAlleeMap_fst_sub`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_snd_sub`,
  `Papers.arxiv_2407_01969.isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant`,
  `Papers.arxiv_2407_01969.isStronglyCooperativeOn_mosquitoAlleeMap_iterate_two`: exact difference
  formulas, North-East cooperativity of $W_0$ on `Papers.arxiv_2407_01969.nonnegQuadrant`, and
  strong cooperativity of the two-step iterate $W_0^2$ on `Papers.arxiv_2407_01969.nonnegQuadrant`.
- `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_absorbingBox`,
  `Papers.arxiv_2407_01969.isMosquitoAbsorbingSet_absorbingBox`: forward invariance of
  `Papers.arxiv_2407_01969.absorbingBox` ($\Omega = [0, \omega_1] \times [0, \omega_2]$) and
  eventual absorption of every orbit starting in `Papers.arxiv_2407_01969.nonnegQuadrant`.
- `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_absorbingBox`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_nonnegQuadrant`: global
  convergence of all orbits in $\Omega$ and in $\mathbb{R}_+^2$ to $(0, 0)$ in the subthreshold
  regime $\beta < \nu$.
- `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_lowerInvariantRegion`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_upperInvariantRegion`,
  `Papers.arxiv_2407_01969.iterate_two_strictBounds_of_mem_lowerInvariantRegion`,
  `Papers.arxiv_2407_01969.iterate_strictBounds_of_mem_lowerInvariantRegion`,
  `Papers.arxiv_2407_01969.iterate_two_strictBounds_of_mem_upperInvariantRegion`,
  `Papers.arxiv_2407_01969.iterate_strictBounds_of_mem_upperInvariantRegion`: forward invariance of
  the punctured rectangles $\Omega_1(z^*)$ and $\Omega_2(z^*)$ for any fixed point
  $z^* \in \mathbb{R}_+^2$, two-step strict interior entry, and specializations to the positive
  equilibria $(x_1^*, y_1^*)$, $(x_2^*, y_2^*)$, and $(x_3^*, y_3^*)$.
- `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_tan`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_tan_of_mem_upperInvariantRegion_tan`:
  convergence on $\Omega_1(x_1^*, y_1^*)$ to $(0, 0)$ and on $\Omega_2(x_1^*, y_1^*)$ to
  $(x_1^*, y_1^*)$ when $\beta = \nu$ (with coordinatewise `.1` and `.2` corollaries).
- `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_lower`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_upper_of_mem_upperInvariantRegion_lower`:
  convergence on $\Omega_1(x_2^*, y_2^*)$ to $(0, 0)$ and on $\Omega_2(x_2^*, y_2^*)$ to
  $(x_3^*, y_3^*)$ when $\beta > \nu$ (with coordinatewise `.1` and `.2` corollaries).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.01969v1`, Section 4):

- Subsection 4.1, Lemma 5 and difference equations:
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_fst_sub`,
  `Papers.arxiv_2407_01969.mosquitoAlleeMap_snd_sub`,
  `Papers.arxiv_2407_01969.isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant`,
  `Papers.arxiv_2407_01969.isStronglyCooperativeOn_mosquitoAlleeMap_iterate_two`.
- Section 4, Lemma 3 (absorbing set $\Omega$):
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_absorbingBox`,
  `Papers.arxiv_2407_01969.isMosquitoAbsorbingSet_absorbingBox`.
- Section 4, Theorem 2 (subthreshold extinction on $\Omega$):
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_absorbingBox`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_nonnegQuadrant`.
- Subsection 4.1, Lemma 4 (invariance of $\Omega_1$ and $\Omega_2$):
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_lowerInvariantRegion`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_upperInvariantRegion`,
  `Papers.arxiv_2407_01969.iterate_two_strictBounds_of_mem_lowerInvariantRegion`,
  `Papers.arxiv_2407_01969.iterate_strictBounds_of_mem_lowerInvariantRegion`,
  `Papers.arxiv_2407_01969.iterate_two_strictBounds_of_mem_upperInvariantRegion`,
  `Papers.arxiv_2407_01969.iterate_strictBounds_of_mem_upperInvariantRegion`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_lowerInvariantRegion_tan`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_upperInvariantRegion_tan`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_lowerInvariantRegion_lower`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_upperInvariantRegion_lower`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_lowerInvariantRegion_upper`,
  `Papers.arxiv_2407_01969.mapsTo_mosquitoAlleeMap_upperInvariantRegion_upper`.
- Subsection 4.1, Theorem 3 (critical-regime convergence on $\Omega_1, \Omega_2$):
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_tan`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_fst_zero_of_mem_lowerInvariantRegion_tan`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_snd_zero_of_mem_lowerInvariantRegion_tan`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_tan_of_mem_upperInvariantRegion_tan`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_fst_tan_of_mem_upperInvariantRegion_tan`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_snd_tan_of_mem_upperInvariantRegion_tan`.
- Subsection 4.1, Theorem 4 (superthreshold convergence on $\Omega_1, \Omega_2$):
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_lower`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_fst_zero_of_mem_lowerInvariantRegion_lower`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_snd_zero_of_mem_lowerInvariantRegion_lower`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_upper_of_mem_upperInvariantRegion_lower`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_fst_upper_of_mem_upperInvariantRegion_lower`,
  `Papers.arxiv_2407_01969.tendsto_mosquitoAlleeMap_snd_upper_of_mem_upperInvariantRegion_lower`.
-/

@[expose] public section

namespace Papers.arxiv_2407_01969

open PaperLib.Dynamics

/-! ### 1. Cooperativity and Two-Step Strong Cooperativity on `nonnegQuadrant` -/

section Cooperativity

private lemma alleeBirth_sub {β γ y₁ y₂ : ℝ} (hγy₁ : γ + y₁ ≠ 0) (hγy₂ : γ + y₂ ≠ 0) :
    β * y₂ ^ 2 / (γ + y₂) - β * y₁ ^ 2 / (γ + y₁) =
      β * (y₂ - y₁) * (γ * (y₁ + y₂) + y₁ * y₂) / ((γ + y₁) * (γ + y₂)) := by
  field_simp [hγy₁, hγy₂]
  ring

private lemma alleeBirth_mono {β γ y₁ y₂ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hy₁ : 0 ≤ y₁) (hy : y₁ ≤ y₂) :
    β * y₁ ^ 2 / (γ + y₁) ≤ β * y₂ ^ 2 / (γ + y₂) := by
  have hy₂ : 0 ≤ y₂ := hy₁.trans hy
  have hγy₁ : 0 < γ + y₁ := by linarith
  have hγy₂ : 0 < γ + y₂ := by linarith
  have hdiff : 0 ≤ β * y₂ ^ 2 / (γ + y₂) - β * y₁ ^ 2 / (γ + y₁) := by
    rw [alleeBirth_sub hγy₁.ne' hγy₂.ne']
    have h1 : 0 ≤ y₂ - y₁ := sub_nonneg.mpr hy
    have h2 : 0 ≤ γ * (y₁ + y₂) + y₁ * y₂ := by positivity
    exact div_nonneg (mul_nonneg (mul_nonneg hβ h1) h2) (mul_pos hγy₁ hγy₂).le
  linarith

private lemma alleeBirth_strictMono {β γ y₁ y₂ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hy₁ : 0 ≤ y₁) (hy : y₁ < y₂) :
    β * y₁ ^ 2 / (γ + y₁) < β * y₂ ^ 2 / (γ + y₂) := by
  have hy₂ : 0 < y₂ := hy₁.trans_lt hy
  have hγy₁ : 0 < γ + y₁ := by linarith
  have hγy₂ : 0 < γ + y₂ := by linarith
  have hdiff : 0 < β * y₂ ^ 2 / (γ + y₂) - β * y₁ ^ 2 / (γ + y₁) := by
    rw [alleeBirth_sub hγy₁.ne' hγy₂.ne']
    have h1 : 0 < y₂ - y₁ := sub_pos.mpr hy
    have h2 : 0 < γ * (y₁ + y₂) + y₁ * y₂ := by positivity
    exact div_pos (mul_pos (mul_pos hβ h1) h2) (mul_pos hγy₁ hγy₂)
  linarith

private lemma alleeLarvae_sub {α d₀ x₁ x₂ : ℝ} (h1x₁ : 1 + x₁ ≠ 0) (h1x₂ : 1 + x₂ ≠ 0) :
    (1 - d₀ - α / (1 + x₂)) * x₂ - (1 - d₀ - α / (1 + x₁)) * x₁ =
      (x₂ - x₁) * (1 - d₀ - α / ((1 + x₁) * (1 + x₂))) := by
  field_simp [h1x₁, h1x₂]
  ring

private lemma alleeAdult_sub {α x₁ x₂ : ℝ} (h1x₁ : 1 + x₁ ≠ 0) (h1x₂ : 1 + x₂ ≠ 0) :
    α * x₂ / (1 + x₂) - α * x₁ / (1 + x₁) = α * (x₂ - x₁) / ((1 + x₁) * (1 + x₂)) := by
  field_simp [h1x₁, h1x₂]
  ring

/-- First-coordinate difference identity for `Dynamics.mosquitoAlleeMap` on
`Dynamics.nonnegQuadrant` when $\gamma > 0$. -/
theorem mosquitoAlleeMap_fst_sub {α β γ μ d₀ : ℝ} (hγ : 0 < γ) {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ nonnegQuadrant) (hz₂ : z₂ ∈ nonnegQuadrant) :
    (mosquitoAlleeMap α β γ μ d₀ z₂).1 - (mosquitoAlleeMap α β γ μ d₀ z₁).1 =
      β * (z₂.2 - z₁.2) * (γ * (z₁.2 + z₂.2) + z₁.2 * z₂.2) /
          ((γ + z₁.2) * (γ + z₂.2)) +
        (z₂.1 - z₁.1) * (1 - d₀ - α / ((1 + z₁.1) * (1 + z₂.1))) := by
  rcases mem_nonnegQuadrant_iff.mp hz₁ with ⟨hx₁, hy₁⟩
  rcases mem_nonnegQuadrant_iff.mp hz₂ with ⟨hx₂, hy₂⟩
  have h1x₁ : 1 + z₁.1 ≠ 0 := by linarith
  have h1x₂ : 1 + z₂.1 ≠ 0 := by linarith
  have hγy₁ : γ + z₁.2 ≠ 0 := by linarith
  have hγy₂ : γ + z₂.2 ≠ 0 := by linarith
  simp only [mosquitoAlleeMap_fst]
  calc
    β * z₂.2 ^ 2 / (γ + z₂.2) + (1 - d₀ - α / (1 + z₂.1)) * z₂.1 -
        (β * z₁.2 ^ 2 / (γ + z₁.2) + (1 - d₀ - α / (1 + z₁.1)) * z₁.1)
        = (β * z₂.2 ^ 2 / (γ + z₂.2) - β * z₁.2 ^ 2 / (γ + z₁.2)) +
            ((1 - d₀ - α / (1 + z₂.1)) * z₂.1 - (1 - d₀ - α / (1 + z₁.1)) * z₁.1) := by ring
    _ = β * (z₂.2 - z₁.2) * (γ * (z₁.2 + z₂.2) + z₁.2 * z₂.2) /
            ((γ + z₁.2) * (γ + z₂.2)) +
          (z₂.1 - z₁.1) * (1 - d₀ - α / ((1 + z₁.1) * (1 + z₂.1))) := by
        rw [alleeBirth_sub hγy₁ hγy₂, alleeLarvae_sub h1x₁ h1x₂]

/-- Second-coordinate difference identity for `Dynamics.mosquitoAlleeMap` on
`Dynamics.nonnegQuadrant`. -/
theorem mosquitoAlleeMap_snd_sub {α β γ μ d₀ : ℝ} {z₁ z₂ : ℝ × ℝ}
    (hz₁ : z₁ ∈ nonnegQuadrant) (hz₂ : z₂ ∈ nonnegQuadrant) :
    (mosquitoAlleeMap α β γ μ d₀ z₂).2 - (mosquitoAlleeMap α β γ μ d₀ z₁).2 =
      α * (z₂.1 - z₁.1) / ((1 + z₁.1) * (1 + z₂.1)) + (1 - μ) * (z₂.2 - z₁.2) := by
  rcases mem_nonnegQuadrant_iff.mp hz₁ with ⟨hx₁, _⟩
  rcases mem_nonnegQuadrant_iff.mp hz₂ with ⟨hx₂, _⟩
  have h1x₁ : 1 + z₁.1 ≠ 0 := by linarith
  have h1x₂ : 1 + z₂.1 ≠ 0 := by linarith
  simp only [mosquitoAlleeMap_snd]
  calc
    α * z₂.1 / (1 + z₂.1) + (1 - μ) * z₂.2 - (α * z₁.1 / (1 + z₁.1) + (1 - μ) * z₁.2)
        = (α * z₂.1 / (1 + z₂.1) - α * z₁.1 / (1 + z₁.1)) + (1 - μ) * (z₂.2 - z₁.2) := by ring
    _ = α * (z₂.1 - z₁.1) / ((1 + z₁.1) * (1 + z₂.1)) + (1 - μ) * (z₂.2 - z₁.2) := by
        rw [alleeAdult_sub h1x₁ h1x₂]

/-- Under $\alpha > 0$, $\beta > 0$, $\gamma > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$, the
reduced mosquito Allee map `Dynamics.mosquitoAlleeMap` is cooperative on `Dynamics.nonnegQuadrant`.
-/
theorem isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1) :
    IsCooperativeOn (mosquitoAlleeMap α β γ μ d₀) nonnegQuadrant := by
  rw [isCooperativeOn_iff]
  intro z₁ hz₁ z₂ hz₂ hle
  rcases mem_nonnegQuadrant_iff.mp hz₁ with ⟨hx₁, hy₁⟩
  rcases mem_nonnegQuadrant_iff.mp hz₂ with ⟨hx₂, hy₂⟩
  rcases northEastLE_iff.mp hle with ⟨hx, hy⟩
  have h1x_prod : 1 ≤ (1 + z₁.1) * (1 + z₂.1) := by nlinarith
  have h1x_pos : 0 < (1 + z₁.1) * (1 + z₂.1) := by positivity
  have hdiv_le : α / ((1 + z₁.1) * (1 + z₂.1)) ≤ α := div_le_self hα.le h1x_prod
  have hcoef : 0 ≤ 1 - d₀ - α / ((1 + z₁.1) * (1 + z₂.1)) := by linarith
  have hfst : (mosquitoAlleeMap α β γ μ d₀ z₁).1 ≤ (mosquitoAlleeMap α β γ μ d₀ z₂).1 := by
    have hdiff := mosquitoAlleeMap_fst_sub (α := α) (β := β) (μ := μ) (d₀ := d₀) hγ hz₁ hz₂
    have hγy : 0 < (γ + z₁.2) * (γ + z₂.2) := by positivity
    have hbirth_diff : 0 ≤ β * (z₂.2 - z₁.2) * (γ * (z₁.2 + z₂.2) + z₁.2 * z₂.2) /
        ((γ + z₁.2) * (γ + z₂.2)) := by
      have hy_sub : 0 ≤ z₂.2 - z₁.2 := sub_nonneg.mpr hy
      have hsum_nonneg : 0 ≤ γ * (z₁.2 + z₂.2) + z₁.2 * z₂.2 := by positivity
      exact div_nonneg (mul_nonneg (mul_nonneg hβ.le hy_sub) hsum_nonneg) hγy.le
    have hlarv : 0 ≤ (z₂.1 - z₁.1) * (1 - d₀ - α / ((1 + z₁.1) * (1 + z₂.1))) :=
      mul_nonneg (sub_nonneg.mpr hx) hcoef
    linarith
  have hsnd : (mosquitoAlleeMap α β γ μ d₀ z₁).2 ≤ (mosquitoAlleeMap α β γ μ d₀ z₂).2 := by
    have hdiff := mosquitoAlleeMap_snd_sub (α := α) (β := β) (γ := γ) (μ := μ) (d₀ := d₀) hz₁ hz₂
    have hterm1 : 0 ≤ α * (z₂.1 - z₁.1) / ((1 + z₁.1) * (1 + z₂.1)) :=
      div_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hx)) h1x_pos.le
    have hterm2 : 0 ≤ (1 - μ) * (z₂.2 - z₁.2) :=
      mul_nonneg (sub_nonneg.mpr hμ₁) (sub_nonneg.mpr hy)
    linarith
  exact northEastLE_iff.mpr ⟨hfst, hsnd⟩

private lemma mosquitoAlleeMap_strict_of_fst_lt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ nonnegQuadrant) (hz₂ : z₂ ∈ nonnegQuadrant)
    (hx : z₁.1 < z₂.1) (hy : z₁.2 ≤ z₂.2) :
    (mosquitoAlleeMap α β γ μ d₀ z₁).1 < (mosquitoAlleeMap α β γ μ d₀ z₂).1 ∧
      (mosquitoAlleeMap α β γ μ d₀ z₁).2 < (mosquitoAlleeMap α β γ μ d₀ z₂).2 := by
  rcases mem_nonnegQuadrant_iff.mp hz₁ with ⟨hx₁, hy₁⟩
  rcases mem_nonnegQuadrant_iff.mp hz₂ with ⟨hx₂, hy₂⟩
  have h1x_gt : 1 < (1 + z₁.1) * (1 + z₂.1) := by nlinarith
  have h1x_pos : 0 < (1 + z₁.1) * (1 + z₂.1) := by positivity
  have hdiv_lt : α / ((1 + z₁.1) * (1 + z₂.1)) < α := div_lt_self hα h1x_gt
  have hcoef : 0 < 1 - d₀ - α / ((1 + z₁.1) * (1 + z₂.1)) := by linarith
  have hfst : (mosquitoAlleeMap α β γ μ d₀ z₁).1 < (mosquitoAlleeMap α β γ μ d₀ z₂).1 := by
    have hdiff := mosquitoAlleeMap_fst_sub (α := α) (β := β) (μ := μ) (d₀ := d₀) hγ hz₁ hz₂
    have hγy : 0 < (γ + z₁.2) * (γ + z₂.2) := by positivity
    have hbirth_diff : 0 ≤ β * (z₂.2 - z₁.2) * (γ * (z₁.2 + z₂.2) + z₁.2 * z₂.2) /
        ((γ + z₁.2) * (γ + z₂.2)) := by
      have hy_sub : 0 ≤ z₂.2 - z₁.2 := sub_nonneg.mpr hy
      have hsum_nonneg : 0 ≤ γ * (z₁.2 + z₂.2) + z₁.2 * z₂.2 := by positivity
      exact div_nonneg (mul_nonneg (mul_nonneg hβ.le hy_sub) hsum_nonneg) hγy.le
    have hlarv : 0 < (z₂.1 - z₁.1) * (1 - d₀ - α / ((1 + z₁.1) * (1 + z₂.1))) :=
      mul_pos (sub_pos.mpr hx) hcoef
    linarith
  have hsnd : (mosquitoAlleeMap α β γ μ d₀ z₁).2 < (mosquitoAlleeMap α β γ μ d₀ z₂).2 := by
    have hdiff := mosquitoAlleeMap_snd_sub (α := α) (β := β) (γ := γ) (μ := μ) (d₀ := d₀) hz₁ hz₂
    have hterm1 : 0 < α * (z₂.1 - z₁.1) / ((1 + z₁.1) * (1 + z₂.1)) :=
      div_pos (mul_pos hα (sub_pos.mpr hx)) h1x_pos
    have hterm2 : 0 ≤ (1 - μ) * (z₂.2 - z₁.2) :=
      mul_nonneg (sub_nonneg.mpr hμ₁) (sub_nonneg.mpr hy)
    linarith
  exact ⟨hfst, hsnd⟩

private lemma mosquitoAlleeMap_fst_lt_of_ne {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ nonnegQuadrant) (hz₂ : z₂ ∈ nonnegQuadrant)
    (hle : NorthEastLE z₁ z₂) (hne : z₁ ≠ z₂) :
    (mosquitoAlleeMap α β γ μ d₀ z₁).1 < (mosquitoAlleeMap α β γ μ d₀ z₂).1 ∧
      (mosquitoAlleeMap α β γ μ d₀ z₁).2 ≤ (mosquitoAlleeMap α β γ μ d₀ z₂).2 := by
  have hle_img :=
    isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀ hz₁ hz₂ hle
  have hsnd_le : (mosquitoAlleeMap α β γ μ d₀ z₁).2 ≤ (mosquitoAlleeMap α β γ μ d₀ z₂).2 :=
    (northEastLE_iff.mp hle_img).2
  rcases northEastLE_iff.mp hle with ⟨hx_le, hy_le⟩
  rcases lt_or_eq_of_le hx_le with hx_lt | hx_eq
  · exact ⟨(mosquitoAlleeMap_strict_of_fst_lt hα hβ hγ hμ₁ hαd₀ hz₁ hz₂ hx_lt hy_le).1, hsnd_le⟩
  · have hy_lt : z₁.2 < z₂.2 := by
      rcases lt_or_eq_of_le hy_le with hy_lt | hy_eq
      · exact hy_lt
      · exact absurd (Prod.ext hx_eq hy_eq) hne
    rcases mem_nonnegQuadrant_iff.mp hz₁ with ⟨hx₁, hy₁⟩
    rcases mem_nonnegQuadrant_iff.mp hz₂ with ⟨hx₂, hy₂⟩
    have hbirth_lt :
        β * z₁.2 ^ 2 / (γ + z₁.2) < β * z₂.2 ^ 2 / (γ + z₂.2) :=
      alleeBirth_strictMono hβ hγ hy₁ hy_lt
    have hfst : (mosquitoAlleeMap α β γ μ d₀ z₁).1 < (mosquitoAlleeMap α β γ μ d₀ z₂).1 := by
      simp only [mosquitoAlleeMap_fst, hx_eq]
      linarith
    exact ⟨hfst, hsnd_le⟩

/-- Under $\alpha > 0$, $\beta > 0$, $\gamma > 0$, $\mu \le 1$, and $\alpha + d_0 \le 1$, the
two-step iterate `(mosquitoAlleeMap α β γ μ d₀)^[2]` is strongly cooperative on
`Dynamics.nonnegQuadrant`. -/
theorem isStronglyCooperativeOn_mosquitoAlleeMap_iterate_two {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1) :
    IsStronglyCooperativeOn ((mosquitoAlleeMap α β γ μ d₀)^[2]) nonnegQuadrant := by
  rw [isStronglyCooperativeOn_iff]
  intro z₁ hz₁ z₂ hz₂ hle hne
  have hmaps := mapsTo_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
  have hstep1 := mosquitoAlleeMap_fst_lt_of_ne hα hβ hγ hμ₁ hαd₀ hz₁ hz₂ hle hne
  simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
    mosquitoAlleeMap_strict_of_fst_lt hα hβ hγ hμ₁ hαd₀ (hmaps hz₁) (hmaps hz₂)
      hstep1.1 hstep1.2

end Cooperativity

/-! ### 2. Absorbing Rectangle `absorbingBox` -/

section AbsorbingSet

/-- Under $\alpha > 0$, $\beta > 0$, $\gamma > 0$, $0 < \mu \le 1$, $d_0 > 0$, and
$\alpha + d_0 \le 1$, the absorbing box `Dynamics.absorbingBox` is forward invariant under
`Dynamics.mosquitoAlleeMap`. -/
theorem mapsTo_mosquitoAlleeMap_absorbingBox {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (absorbingBox α β γ μ d₀) (absorbingBox α β γ μ d₀) := by
  intro z hz
  have hz_quad : z ∈ nonnegQuadrant := absorbingBox_subset_nonnegQuadrant α β γ μ d₀ hz
  have hW_quad : mosquitoAlleeMap α β γ μ d₀ z ∈ nonnegQuadrant :=
    mapsTo_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀ hz_quad
  have hω₁_pos : 0 < absorbingUpperX α β γ μ d₀ := absorbingUpperX_pos hα hβ hγ hμ₀ hd₀
  have hω₂_pos : 0 < absorbingUpperY α μ := absorbingUpperY_pos hα hμ₀
  have hω_quad : (absorbingUpperX α β γ μ d₀, absorbingUpperY α μ) ∈ nonnegQuadrant :=
    ⟨hω₁_pos.le, hω₂_pos.le⟩
  have hle_ω : NorthEastLE z (absorbingUpperX α β γ μ d₀, absorbingUpperY α μ) := by
    rcases mem_absorbingBox_iff.mp hz with ⟨⟨_, hx_up⟩, ⟨_, hy_up⟩⟩
    exact northEastLE_iff.mpr ⟨hx_up, hy_up⟩
  have hcoop := isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
    hz_quad hω_quad hle_ω
  rcases northEastLE_iff.mp hcoop with ⟨hfst_le, hsnd_le⟩
  have hω_fst : (mosquitoAlleeMap α β γ μ d₀
      (absorbingUpperX α β γ μ d₀, absorbingUpperY α μ)).1 ≤ absorbingUpperX α β γ μ d₀ := by
    rw [mosquitoAlleeMap_fst, beta_mul_absorbingUpperY_sq_div_eq hα hγ hμ₀ hd₀]
    have hnonneg : 0 ≤ α / (1 + absorbingUpperX α β γ μ d₀) * absorbingUpperX α β γ μ d₀ := by
      positivity
    linarith
  have hω_snd : (mosquitoAlleeMap α β γ μ d₀
      (absorbingUpperX α β γ μ d₀, absorbingUpperY α μ)).2 ≤ absorbingUpperY α μ := by
    rw [mosquitoAlleeMap_snd, absorbingUpperY_def]
    have h1x : 1 ≤ 1 + absorbingUpperX α β γ μ d₀ := by linarith
    have hdiv_le : α * absorbingUpperX α β γ μ d₀ / (1 + absorbingUpperX α β γ μ d₀) ≤ α := by
      have hpos : 0 < 1 + absorbingUpperX α β γ μ d₀ := by linarith
      rw [div_le_iff₀ hpos]
      nlinarith
    have hid : α + (1 - μ) * (α / μ) = α / μ := by
      have hμ_ne : μ ≠ 0 := hμ₀.ne'
      field_simp [hμ_ne]
      ring
    linarith
  rcases mem_nonnegQuadrant_iff.mp hW_quad with ⟨hx0, hy0⟩
  exact mem_absorbingBox_iff.mpr ⟨⟨hx0, hfst_le.trans hω_fst⟩, ⟨hy0, hsnd_le.trans hω_snd⟩⟩

private lemma linear_contraction_le_max {c a b : ℝ} {u : ℕ → ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (hfix : a + c * b = b)
    (hstep : ∀ n, u (n + 1) ≤ a + c * u n) (n : ℕ) :
    u n ≤ max (u 0) b := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have h1 : u (n + 1) ≤ a + c * max (u 0) b :=
      (hstep n).trans (add_le_add_right (mul_le_mul_of_nonneg_left ih hc₀) a)
    have h2 : a + c * max (u 0) b ≤ max (u 0) b := by
      have hb_le : b ≤ max (u 0) b := le_max_right _ _
      nlinarith
    exact h1.trans h2

private lemma linear_contraction_iterate_le {c a b : ℝ} {u : ℕ → ℝ}
    (hc₀ : 0 ≤ c) (hfix : a + c * b = b)
    (hstep : ∀ n, u (n + 1) ≤ a + c * u n) (n : ℕ) :
    u n ≤ b + c ^ n * (u 0 - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : u (n + 1) ≤ a + c * (b + c ^ n * (u 0 - b)) :=
      (hstep n).trans (add_le_add_right (mul_le_mul_of_nonneg_left ih hc₀) a)
    have h2 : a + c * (b + c ^ n * (u 0 - b)) = b + c ^ (n + 1) * (u 0 - b) := by
      calc
        a + c * (b + c ^ n * (u 0 - b)) = (a + c * b) + (c * c ^ n) * (u 0 - b) := by ring
        _ = b + c ^ (n + 1) * (u 0 - b) := by rw [hfix, ← pow_succ']
    exact h2 ▸ h1

private lemma tendsto_contraction_eventually_le {c b L t : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hb : b < t) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, b + c ^ n * (L - b) ≤ t := by
  have hpow : Filter.Tendsto (fun n : ℕ ↦ c ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁
  have htend : Filter.Tendsto (fun n : ℕ ↦ b + c ^ n * (L - b)) Filter.atTop (nhds b) := by
    simpa using tendsto_const_nhds.add (hpow.mul tendsto_const_nhds)
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hb))
  exact ⟨n₀, fun n hn ↦ (hn₀ n hn).le⟩

/-- Under $\alpha > 0$, $\beta > 0$, $\gamma > 0$, $0 < \mu \le 1$, $d_0 > 0$, and
$\alpha + d_0 \le 1$, `Dynamics.absorbingBox` is an absorbing set for `Dynamics.mosquitoAlleeMap`
relative to `Dynamics.nonnegQuadrant`. -/
theorem isMosquitoAbsorbingSet_absorbingBox {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) :
    IsMosquitoAbsorbingSet α β γ μ d₀ (absorbingBox α β γ μ d₀) := by
  rw [isMosquitoAbsorbingSet_iff]
  refine ⟨mapsTo_mosquitoAlleeMap_absorbingBox hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀, fun z₀ hz₀ ↦ ?_⟩
  let W := mosquitoAlleeMap α β γ μ d₀
  let x : ℕ → ℝ := fun n ↦ (W^[n] z₀).1
  let y : ℕ → ℝ := fun n ↦ (W^[n] z₀).2
  have hz_quad : ∀ n, W^[n] z₀ ∈ nonnegQuadrant := fun n ↦
    iterate_mosquitoAlleeMap_mem_nonnegQuadrant hα hβ hγ hμ₁ hαd₀ hz₀ n
  have hx_nonneg : ∀ n, 0 ≤ x n := fun n ↦ (mem_nonnegQuadrant_iff.mp (hz_quad n)).1
  have hy_nonneg : ∀ n, 0 ≤ y n := fun n ↦ (mem_nonnegQuadrant_iff.mp (hz_quad n)).2
  have hcμ₀ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ₁
  have hcμ₁ : 1 - μ < 1 := by linarith
  have hd₀_lt : d₀ < 1 := by linarith
  have hcd₀ : 0 ≤ 1 - d₀ := by linarith
  have hcd₁ : 1 - d₀ < 1 := by linarith
  have hω₂_pos : 0 < absorbingUpperY α μ := absorbingUpperY_pos hα hμ₀
  have hy_step_coarse : ∀ n, y (n + 1) ≤ α + (1 - μ) * y n := fun n ↦ by
    dsimp only [y]
    rw [Function.iterate_succ_apply', mosquitoAlleeMap_snd]
    have hxn : 0 ≤ x n := hx_nonneg n
    have hfrac : α * x n / (1 + x n) ≤ α := by
      have h1x : 0 < 1 + x n := by linarith
      rw [div_le_iff₀ h1x]
      nlinarith
    linarith
  have hfix_ω₂ : α + (1 - μ) * absorbingUpperY α μ = absorbingUpperY α μ := by
    rw [absorbingUpperY_def]
    have hμ_ne : μ ≠ 0 := hμ₀.ne'
    field_simp [hμ_ne]
    ring
  let Y₀ : ℝ := max (y 0) (absorbingUpperY α μ)
  have hy_bdd : ∀ n, y n ≤ Y₀ :=
    linear_contraction_le_max hcμ₀ hcμ₁.le hfix_ω₂ hy_step_coarse
  let M₀ : ℝ := β * Y₀ ^ 2 / (γ + Y₀)
  have hx_step_coarse : ∀ n, x (n + 1) ≤ M₀ + (1 - d₀) * x n := fun n ↦ by
    dsimp only [x]
    rw [Function.iterate_succ_apply', mosquitoAlleeMap_fst]
    have hbirth : β * (y n) ^ 2 / (γ + y n) ≤ M₀ :=
      alleeBirth_mono hβ.le hγ (hy_nonneg n) (hy_bdd n)
    have hlarv : (1 - d₀ - α / (1 + x n)) * x n ≤ (1 - d₀) * x n := by
      have hnonneg : 0 ≤ α / (1 + x n) * x n := by
        have h1x : 0 ≤ 1 + x n := by linarith [hx_nonneg n]
        exact mul_nonneg (div_nonneg hα.le h1x) (hx_nonneg n)
      linarith
    linarith
  have hfix_M₀ : M₀ + (1 - d₀) * (M₀ / d₀) = M₀ / d₀ := by
    have hd₀_ne : d₀ ≠ 0 := hd₀.ne'
    field_simp [hd₀_ne]
    ring
  let X₀ : ℝ := max (x 0) (M₀ / d₀)
  have hx_bdd : ∀ n, x n ≤ X₀ :=
    linear_contraction_le_max hcd₀ hcd₁.le hfix_M₀ hx_step_coarse
  have hX₀_nonneg : 0 ≤ X₀ := (hx_nonneg 0).trans (le_max_left _ _)
  let δ : ℝ := 1 / (1 + X₀)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hy_step_fine : ∀ n, y (n + 1) ≤ (1 - δ) * α + (1 - μ) * y n := fun n ↦ by
    dsimp only [y]
    rw [Function.iterate_succ_apply', mosquitoAlleeMap_snd]
    have hx_le : x n ≤ X₀ := hx_bdd n
    have hx_nonneg_n : 0 ≤ x n := hx_nonneg n
    have hdiff : (1 - δ) * α - α * x n / (1 + x n) =
        α * (X₀ - x n) / ((1 + X₀) * (1 + x n)) := by
      dsimp only [δ]
      have h1X₀ : 1 + X₀ ≠ 0 := by linarith
      have h1xn : 1 + x n ≠ 0 := by linarith
      field_simp [h1X₀, h1xn]
      ring
    have hfrac : α * x n / (1 + x n) ≤ (1 - δ) * α := by
      have hpos : 0 ≤ α * (X₀ - x n) / ((1 + X₀) * (1 + x n)) := by
        have h1 : 0 ≤ X₀ - x n := sub_nonneg.mpr hx_le
        have h2 : 0 < (1 + X₀) * (1 + x n) := by positivity
        exact div_nonneg (mul_nonneg hα.le h1) h2.le
      linarith
    linarith
  let ω₂' : ℝ := (1 - δ) * absorbingUpperY α μ
  let ω₂Tilde : ℝ := (1 - δ / 2) * absorbingUpperY α μ
  have hfix_ω₂' : (1 - δ) * α + (1 - μ) * ω₂' = ω₂' := by
    dsimp only [ω₂']
    rw [absorbingUpperY_def]
    have hμ_ne : μ ≠ 0 := hμ₀.ne'
    field_simp [hμ_ne]
    ring
  have hy_iter_le : ∀ n, y n ≤ ω₂' + (1 - μ) ^ n * (y 0 - ω₂') :=
    linear_contraction_iterate_le hcμ₀ hfix_ω₂' hy_step_fine
  have hω₂'_lt : ω₂' < ω₂Tilde := by
    dsimp only [ω₂', ω₂Tilde]
    nlinarith
  obtain ⟨n₁, hn₁⟩ := tendsto_contraction_eventually_le hcμ₀ hcμ₁ (L := y 0) hω₂'_lt
  have hy_eventually : ∀ n ≥ n₁, y n ≤ ω₂Tilde := fun n hn ↦ (hy_iter_le n).trans (hn₁ n hn)
  have hω₂Tilde_pos : 0 < ω₂Tilde := by
    have hhalf : 0 < 1 - δ / 2 := by linarith
    exact mul_pos hhalf hω₂_pos
  have hω₂Tilde_lt : ω₂Tilde < absorbingUpperY α μ := by
    dsimp only [ω₂Tilde]
    nlinarith
  let ω₁Tilde : ℝ := (β * ω₂Tilde ^ 2 / (γ + ω₂Tilde)) / d₀
  have hω₁Tilde_lt : ω₁Tilde < absorbingUpperX α β γ μ d₀ := by
    have hbirth_lt :
        β * ω₂Tilde ^ 2 / (γ + ω₂Tilde) <
          β * (absorbingUpperY α μ) ^ 2 / (γ + absorbingUpperY α μ) :=
      alleeBirth_strictMono hβ hγ hω₂Tilde_pos.le hω₂Tilde_lt
    rw [beta_mul_absorbingUpperY_sq_div_eq hα hγ hμ₀ hd₀] at hbirth_lt
    dsimp only [ω₁Tilde]
    rw [div_lt_iff₀ hd₀]
    linarith
  let xShift : ℕ → ℝ := fun m ↦ x (n₁ + m)
  have hxShift_step : ∀ m, xShift (m + 1) ≤ d₀ * ω₁Tilde + (1 - d₀) * xShift m := fun m ↦ by
    have hm : n₁ + m ≥ n₁ := Nat.le_add_right n₁ m
    have hym : y (n₁ + m) ≤ ω₂Tilde := hy_eventually (n₁ + m) hm
    have hbirth : β * (y (n₁ + m)) ^ 2 / (γ + y (n₁ + m)) ≤ d₀ * ω₁Tilde := by
      have hle := alleeBirth_mono hβ.le hγ (hy_nonneg (n₁ + m)) hym
      have hmul : d₀ * ω₁Tilde = β * ω₂Tilde ^ 2 / (γ + ω₂Tilde) := mul_div_cancel₀ _ hd₀.ne'
      linarith
    have hlarv : (1 - d₀ - α / (1 + x (n₁ + m))) * x (n₁ + m) ≤
        (1 - d₀) * x (n₁ + m) := by
      have h1x : 0 ≤ 1 + x (n₁ + m) := by linarith [hx_nonneg (n₁ + m)]
      have hnonneg : 0 ≤ α / (1 + x (n₁ + m)) * x (n₁ + m) :=
        mul_nonneg (div_nonneg hα.le h1x) (hx_nonneg (n₁ + m))
      linarith
    have hsucc : n₁ + (m + 1) = (n₁ + m) + 1 := by omega
    dsimp only [xShift, x]
    rw [hsucc, Function.iterate_succ_apply', mosquitoAlleeMap_fst]
    exact add_le_add hbirth hlarv
  have hfix_ω₁Tilde : d₀ * ω₁Tilde + (1 - d₀) * ω₁Tilde = ω₁Tilde := by ring
  have hxShift_le : ∀ m, xShift m ≤ ω₁Tilde + (1 - d₀) ^ m * (xShift 0 - ω₁Tilde) :=
    linear_contraction_iterate_le hcd₀ hfix_ω₁Tilde hxShift_step
  obtain ⟨m₀, hm₀⟩ := tendsto_contraction_eventually_le hcd₀ hcd₁ (L := xShift 0) hω₁Tilde_lt
  refine ⟨n₁ + m₀, fun k hk ↦ ?_⟩
  have hk_n₁ : n₁ ≤ k := (Nat.le_add_right n₁ m₀).trans hk
  have hk_m₀ : m₀ ≤ k - n₁ := Nat.le_sub_of_add_le' hk
  have hxk_le : x k ≤ absorbingUpperX α β γ μ d₀ := by
    have hkeq : k = n₁ + (k - n₁) := (Nat.add_sub_cancel' hk_n₁).symm
    rw [hkeq]
    exact (hxShift_le (k - n₁)).trans (hm₀ (k - n₁) hk_m₀)
  have hyk_le : y k ≤ absorbingUpperY α μ :=
    (hy_eventually k hk_n₁).trans hω₂Tilde_lt.le
  exact mem_absorbingBox_iff.mpr ⟨⟨hx_nonneg k, hxk_le⟩, ⟨hy_nonneg k, hyk_le⟩⟩

end AbsorbingSet

/-! ### 3. Global Convergence to `(0, 0)` for `β < ν` -/

section SubthresholdGlobalConvergence

/-- Below the critical Allee threshold ($\beta < \nu$), every orbit of `Dynamics.mosquitoAlleeMap`
starting in `Dynamics.absorbingBox` converges to `(0, 0)`. -/
theorem tendsto_mosquitoAlleeMap_zero_of_mem_absorbingBox {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β < alleeThreshold α γ μ d₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ absorbingBox α β γ μ d₀) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap α β γ μ d₀)^[n] z₀)
      Filter.atTop (nhds (0, 0)) := by
  have hω₁ : 0 ≤ absorbingUpperX α β γ μ d₀ :=
    (absorbingUpperX_pos hα hβ hγ hμ₀ hd₀).le
  have hω₂ : 0 ≤ absorbingUpperY α μ := (absorbingUpperY_pos hα hμ₀).le
  have hcont : ContinuousOn (mosquitoAlleeMap α β γ μ d₀) (absorbingBox α β γ μ d₀) :=
    (continuousOn_mosquitoAlleeMap_nonnegQuadrant hγ).mono
      (absorbingBox_subset_nonnegQuadrant α β γ μ d₀)
  have hmaps : Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (absorbingBox α β γ μ d₀) (absorbingBox α β γ μ d₀) :=
    mapsTo_mosquitoAlleeMap_absorbingBox hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀
  have hcoop : IsCooperativeOn (mosquitoAlleeMap α β γ μ d₀) (absorbingBox α β γ μ d₀) := by
    have hq := isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
    rw [isCooperativeOn_iff] at hq ⊢
    intro z₁ hz₁ z₂ hz₂ hle
    exact hq (absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hz₁)
      (absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hz₂) hle
  have huniq : ∀ p ∈ absorbingBox α β γ μ d₀, ∀ q ∈ absorbingBox α β γ μ d₀,
      Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) p →
      Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) q → p = q := by
    have hisZero : ∀ p ∈ absorbingBox α β γ μ d₀,
        Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) p → p = (0, 0) := by
      intro p hp hpfix
      have hp_quad : p ∈ nonnegQuadrant := absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hp
      rcases (isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ hp_quad).mp hpfix with
        rfl | ⟨hx_pos, -, hquad⟩
      · rfl
      · have hpos := alleeQuadEval_pos_of_lt hα hγ hμ₀ hd₀ hβν hx_pos.le
        exact absurd hquad hpos.ne'
    intro p hp q hq hpfix hqfix
    rw [hisZero p hp hpfix, hisZero q hq hqfix]
  rw [absorbingBox_def] at hcont hmaps hcoop huniq
  obtain ⟨zStar, ⟨hzStar_mem, hzStar_fix, hzStar_tend⟩, -⟩ :=
    existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box hω₁ hω₂ hcont hmaps hcoop huniq
  have hzero_mem : ((0 : ℝ), (0 : ℝ)) ∈
      Set.Icc 0 (absorbingUpperX α β γ μ d₀) ×ˢ Set.Icc 0 (absorbingUpperY α μ) := by
    rw [← absorbingBox_def]
    exact zero_mem_absorbingBox hα hβ hγ hμ₀ hd₀
  have hstar_eq : zStar = (0, 0) :=
    huniq zStar hzStar_mem (0, 0) hzero_mem hzStar_fix (isFixedPt_mosquitoAlleeMap_zero α β γ μ d₀)
  rw [absorbingBox_def] at hz₀
  simpa only [hstar_eq] using hzStar_tend z₀ hz₀

/-- Below the critical Allee threshold ($\beta < \nu$), every orbit of `Dynamics.mosquitoAlleeMap`
starting in `Dynamics.nonnegQuadrant` converges globally to `(0, 0)`. -/
theorem tendsto_mosquitoAlleeMap_zero_of_mem_nonnegQuadrant {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β < alleeThreshold α γ μ d₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ nonnegQuadrant) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap α β γ μ d₀)^[n] z₀)
      Filter.atTop (nhds (0, 0)) := by
  have habs := isMosquitoAbsorbingSet_absorbingBox hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀
  rw [isMosquitoAbsorbingSet_def] at habs
  have hsub : nonnegQuadrant ⊆ discreteBasin (mosquitoAlleeMap α β γ μ d₀) (0, 0) :=
    habs.subset_discreteBasin_of_subset fun z hz ↦
      mem_discreteBasin_iff.mpr
        (tendsto_mosquitoAlleeMap_zero_of_mem_absorbingBox hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz)
  exact mem_discreteBasin_iff.mp (hsub hz₀)

end SubthresholdGlobalConvergence

/-! ### 4. Forward Invariance and Two-Step Strict Interior Entry on `Ω₁` and `Ω₂` -/

section InvariantRegions

/-- For any fixed point $z^* \in \mathbb{R}_+^2$ of `Dynamics.mosquitoAlleeMap`, the lower punctured
subrectangle `Dynamics.lowerInvariantRegion` $\Omega_1(z^*)$ is forward invariant under $W_0$. -/
theorem mapsTo_mosquitoAlleeMap_lowerInvariantRegion {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) {zStar : ℝ × ℝ}
    (hzStar_mem : zStar ∈ nonnegQuadrant)
    (hzStar_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (lowerInvariantRegion α β γ μ d₀ zStar)
      (lowerInvariantRegion α β γ μ d₀ zStar) := by
  intro z hz
  rcases mem_lowerInvariantRegion_iff.mp hz with ⟨⟨hz_box, hx0, hxz, hy0, hyz⟩, hne⟩
  have hW_box : mosquitoAlleeMap α β γ μ d₀ z ∈ absorbingBox α β γ μ d₀ :=
    mapsTo_mosquitoAlleeMap_absorbingBox hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀ hz_box
  have hz_quad : z ∈ nonnegQuadrant := absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hz_box
  have hW_quad : mosquitoAlleeMap α β γ μ d₀ z ∈ nonnegQuadrant :=
    mapsTo_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀ hz_quad
  have hstep := mosquitoAlleeMap_fst_lt_of_ne hα hβ hγ hμ₁ hαd₀ hz_quad hzStar_mem
    (northEastLE_iff.mpr ⟨hxz, hyz⟩) hne
  rw [hzStar_fix.eq] at hstep
  rcases mem_nonnegQuadrant_iff.mp hW_quad with ⟨hWx0, hWy0⟩
  exact mem_lowerInvariantRegion_iff.mpr
    ⟨⟨hW_box, hWx0, hstep.1.le, hWy0, hstep.2⟩, fun heq ↦ hstep.1.ne (congrArg Prod.fst heq)⟩

/-- For any fixed point $z^* \in \mathbb{R}_+^2$ of `Dynamics.mosquitoAlleeMap`, the upper punctured
subrectangle `Dynamics.upperInvariantRegion` $\Omega_2(z^*)$ is forward invariant under $W_0$. -/
theorem mapsTo_mosquitoAlleeMap_upperInvariantRegion {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) {zStar : ℝ × ℝ}
    (hzStar_mem : zStar ∈ nonnegQuadrant)
    (hzStar_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (upperInvariantRegion α β γ μ d₀ zStar)
      (upperInvariantRegion α β γ μ d₀ zStar) := by
  intro z hz
  rcases mem_upperInvariantRegion_iff.mp hz with ⟨⟨hz_box, hzx, _, hzy, _⟩, hne⟩
  have hW_box : mosquitoAlleeMap α β γ μ d₀ z ∈ absorbingBox α β γ μ d₀ :=
    mapsTo_mosquitoAlleeMap_absorbingBox hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀ hz_box
  have hz_quad : z ∈ nonnegQuadrant := absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hz_box
  have hstep := mosquitoAlleeMap_fst_lt_of_ne hα hβ hγ hμ₁ hαd₀ hzStar_mem hz_quad
    (northEastLE_iff.mpr ⟨hzx, hzy⟩) hne.symm
  rw [hzStar_fix.eq] at hstep
  rcases mem_absorbingBox_iff.mp hW_box with ⟨⟨_, hWx_up⟩, ⟨_, hWy_up⟩⟩
  exact mem_upperInvariantRegion_iff.mpr
    ⟨⟨hW_box, hstep.1.le, hWx_up, hstep.2, hWy_up⟩,
      fun heq ↦ hstep.1.ne' (congrArg Prod.fst heq)⟩

/-- Two iterates of `Dynamics.mosquitoAlleeMap` send every point of `Dynamics.lowerInvariantRegion`
strictly inside $[0, z^*.1) \times [0, z^*.2)$. -/
theorem iterate_two_strictBounds_of_mem_lowerInvariantRegion {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1)
    {zStar z₀ : ℝ × ℝ} (hzStar_mem : zStar ∈ nonnegQuadrant)
    (hzStar_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar)
    (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ zStar) :
    0 ≤ ((mosquitoAlleeMap α β γ μ d₀)^[2] z₀).1 ∧
      ((mosquitoAlleeMap α β γ μ d₀)^[2] z₀).1 < zStar.1 ∧
      0 ≤ ((mosquitoAlleeMap α β γ μ d₀)^[2] z₀).2 ∧
      ((mosquitoAlleeMap α β γ μ d₀)^[2] z₀).2 < zStar.2 := by
  rcases mem_lowerInvariantRegion_iff.mp hz₀ with ⟨⟨hz_box, _, hxz, _, hyz⟩, hne⟩
  have hz_quad : z₀ ∈ nonnegQuadrant := absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hz_box
  have hstrong := isStronglyCooperativeOn_mosquitoAlleeMap_iterate_two hα hβ hγ hμ₁ hαd₀
  have hlt := isStronglyCooperativeOn_iff.mp hstrong hz_quad hzStar_mem
    (northEastLE_iff.mpr ⟨hxz, hyz⟩) hne
  rw [(hzStar_fix.iterate 2).eq] at hlt
  have hz₂_quad : (mosquitoAlleeMap α β γ μ d₀)^[2] z₀ ∈ nonnegQuadrant :=
    iterate_mosquitoAlleeMap_mem_nonnegQuadrant hα hβ hγ hμ₁ hαd₀ hz_quad 2
  rcases mem_nonnegQuadrant_iff.mp hz₂_quad with ⟨hx₂, hy₂⟩
  exact ⟨hx₂, hlt.1, hy₂, hlt.2⟩

/-- Every iterate $k \ge 2$ of `Dynamics.mosquitoAlleeMap` sends `Dynamics.lowerInvariantRegion`
strictly inside $[0, z^*.1) \times [0, z^*.2)$. -/
theorem iterate_strictBounds_of_mem_lowerInvariantRegion {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) {zStar z₀ : ℝ × ℝ}
    (hzStar_mem : zStar ∈ nonnegQuadrant)
    (hzStar_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar)
    (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ zStar) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).1 ∧
      ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).1 < zStar.1 ∧
      0 ≤ ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).2 ∧
      ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).2 < zStar.2 := by
  have hmaps := mapsTo_mosquitoAlleeMap_lowerInvariantRegion hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀
    hzStar_mem hzStar_fix
  have hmem : (mosquitoAlleeMap α β γ μ d₀)^[k - 2] z₀ ∈ lowerInvariantRegion α β γ μ d₀ zStar :=
    hmaps.iterate (k - 2) hz₀
  have hkeq : k = 2 + (k - 2) := (Nat.add_sub_of_le hk).symm
  rw [hkeq, Function.iterate_add_apply]
  exact iterate_two_strictBounds_of_mem_lowerInvariantRegion hα hβ hγ hμ₁ hαd₀
    hzStar_mem hzStar_fix hmem

/-- Two iterates of `Dynamics.mosquitoAlleeMap` send every point of `Dynamics.upperInvariantRegion`
strictly above $z^*$ in both coordinates. -/
theorem iterate_two_strictBounds_of_mem_upperInvariantRegion {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1)
    {zStar z₀ : ℝ × ℝ} (hzStar_mem : zStar ∈ nonnegQuadrant)
    (hzStar_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar)
    (hz₀ : z₀ ∈ upperInvariantRegion α β γ μ d₀ zStar) :
    zStar.1 < ((mosquitoAlleeMap α β γ μ d₀)^[2] z₀).1 ∧
      zStar.2 < ((mosquitoAlleeMap α β γ μ d₀)^[2] z₀).2 := by
  rcases mem_upperInvariantRegion_iff.mp hz₀ with ⟨⟨hz_box, hzx, _, hzy, _⟩, hne⟩
  have hz_quad : z₀ ∈ nonnegQuadrant := absorbingBox_subset_nonnegQuadrant _ _ _ _ _ hz_box
  have hstrong := isStronglyCooperativeOn_mosquitoAlleeMap_iterate_two hα hβ hγ hμ₁ hαd₀
  have hlt := isStronglyCooperativeOn_iff.mp hstrong hzStar_mem hz_quad
    (northEastLE_iff.mpr ⟨hzx, hzy⟩) hne.symm
  rw [(hzStar_fix.iterate 2).eq] at hlt
  exact hlt

/-- Every iterate $k \ge 2$ of `Dynamics.mosquitoAlleeMap` sends `Dynamics.upperInvariantRegion`
strictly into $(z^*.1, \omega_1] \times (z^*.2, \omega_2]$. -/
theorem iterate_strictBounds_of_mem_upperInvariantRegion {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) {zStar z₀ : ℝ × ℝ}
    (hzStar_mem : zStar ∈ nonnegQuadrant)
    (hzStar_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar)
    (hz₀ : z₀ ∈ upperInvariantRegion α β γ μ d₀ zStar) {k : ℕ} (hk : 2 ≤ k) :
    zStar.1 < ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).1 ∧
      ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).1 ≤ absorbingUpperX α β γ μ d₀ ∧
      zStar.2 < ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).2 ∧
      ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).2 ≤ absorbingUpperY α μ := by
  have hmaps := mapsTo_mosquitoAlleeMap_upperInvariantRegion hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀
    hzStar_mem hzStar_fix
  have hmem_k : (mosquitoAlleeMap α β γ μ d₀)^[k] z₀ ∈
      upperInvariantRegion α β γ μ d₀ zStar := hmaps.iterate k hz₀
  have hmem_sub : (mosquitoAlleeMap α β γ μ d₀)^[k - 2] z₀ ∈
      upperInvariantRegion α β γ μ d₀ zStar := hmaps.iterate (k - 2) hz₀
  have hkeq : k = 2 + (k - 2) := (Nat.add_sub_of_le hk).symm
  have hstrict : zStar.1 < ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).1 ∧
      zStar.2 < ((mosquitoAlleeMap α β γ μ d₀)^[k] z₀).2 := by
    rw [hkeq, Function.iterate_add_apply]
    exact iterate_two_strictBounds_of_mem_upperInvariantRegion hα hβ hγ hμ₁ hαd₀
      hzStar_mem hzStar_fix hmem_sub
  rcases mem_absorbingBox_iff.mp (upperInvariantRegion_subset_absorbingBox _ _ _ _ _ _ hmem_k) with
    ⟨⟨_, hx_up⟩, ⟨_, hy_up⟩⟩
  exact ⟨hstrict.1, hx_up, hstrict.2, hy_up⟩

/-- At $\beta = \nu$, $\Omega_1(x_1^*, y_1^*)$ is forward invariant under `mosquitoAlleeMap`. -/
theorem mapsTo_mosquitoAlleeMap_lowerInvariantRegion_tan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β = alleeThreshold α γ μ d₀) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (lowerInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀))
      (lowerInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀)) :=
  mapsTo_mosquitoAlleeMap_lowerInvariantRegion hα
    (hβν ▸ alleeThreshold_pos hα hγ hμ₀ hd₀) hγ hμ₀ hμ₁ hd₀ hαd₀
    (coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀)
    (isFixedPt_mosquitoAlleeMap_coexistencePtTan hα hγ hμ₀ hd₀ hβν)

/-- At $\beta = \nu$, $\Omega_2(x_1^*, y_1^*)$ is forward invariant under `mosquitoAlleeMap`. -/
theorem mapsTo_mosquitoAlleeMap_upperInvariantRegion_tan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β = alleeThreshold α γ μ d₀) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (upperInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀))
      (upperInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀)) :=
  mapsTo_mosquitoAlleeMap_upperInvariantRegion hα
    (hβν ▸ alleeThreshold_pos hα hγ hμ₀ hd₀) hγ hμ₀ hμ₁ hd₀ hαd₀
    (coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀)
    (isFixedPt_mosquitoAlleeMap_coexistencePtTan hα hγ hμ₀ hd₀ hβν)

/-- For $\beta \ge \nu$, $\Omega_1(x_2^*, y_2^*)$ is forward invariant under `mosquitoAlleeMap`. -/
theorem mapsTo_mosquitoAlleeMap_lowerInvariantRegion_lower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ ≤ β) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (lowerInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀))
      (lowerInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀)) :=
  mapsTo_mosquitoAlleeMap_lowerInvariantRegion hα
    ((alleeThreshold_pos hα hγ hμ₀ hd₀).trans_le hβν) hγ hμ₀ hμ₁ hd₀ hαd₀
    (coexistencePtLower_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβν)
    (isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβν)

/-- For $\beta \ge \nu$, $\Omega_2(x_2^*, y_2^*)$ is forward invariant under `mosquitoAlleeMap`. -/
theorem mapsTo_mosquitoAlleeMap_upperInvariantRegion_lower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ ≤ β) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (upperInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀))
      (upperInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀)) :=
  mapsTo_mosquitoAlleeMap_upperInvariantRegion hα
    ((alleeThreshold_pos hα hγ hμ₀ hd₀).trans_le hβν) hγ hμ₀ hμ₁ hd₀ hαd₀
    (coexistencePtLower_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβν)
    (isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβν)

/-- For $\beta \ge \nu$, $\Omega_1(x_3^*, y_3^*)$ is forward invariant under `mosquitoAlleeMap`. -/
theorem mapsTo_mosquitoAlleeMap_lowerInvariantRegion_upper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ ≤ β) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (lowerInvariantRegion α β γ μ d₀ (coexistencePtUpper α β γ μ d₀))
      (lowerInvariantRegion α β γ μ d₀ (coexistencePtUpper α β γ μ d₀)) :=
  mapsTo_mosquitoAlleeMap_lowerInvariantRegion hα
    ((alleeThreshold_pos hα hγ hμ₀ hd₀).trans_le hβν) hγ hμ₀ hμ₁ hd₀ hαd₀
    (coexistencePtUpper_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβν)
    (isFixedPt_mosquitoAlleeMap_coexistencePtUpper hα hγ hμ₀ hd₀ hβν)

/-- For $\beta \ge \nu$, $\Omega_2(x_3^*, y_3^*)$ is forward invariant under `mosquitoAlleeMap`. -/
theorem mapsTo_mosquitoAlleeMap_upperInvariantRegion_upper {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ ≤ β) :
    Set.MapsTo (mosquitoAlleeMap α β γ μ d₀)
      (upperInvariantRegion α β γ μ d₀ (coexistencePtUpper α β γ μ d₀))
      (upperInvariantRegion α β γ μ d₀ (coexistencePtUpper α β γ μ d₀)) :=
  mapsTo_mosquitoAlleeMap_upperInvariantRegion hα
    ((alleeThreshold_pos hα hγ hμ₀ hd₀).trans_le hβν) hγ hμ₀ hμ₁ hd₀ hαd₀
    (coexistencePtUpper_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβν)
    (isFixedPt_mosquitoAlleeMap_coexistencePtUpper hα hγ hμ₀ hd₀ hβν)

end InvariantRegions

/-! ### 5. Critical (`β = ν`) and Superthreshold (`ν < β`) Convergence on `Ω₁` and `Ω₂` -/

section CriticalAndSuperthresholdDynamics

private lemma continuousAt_adultEquilibriumOfLarvae {α μ x : ℝ} (hμ₀ : 0 < μ) (hx : 0 ≤ x) :
    ContinuousAt (adultEquilibriumOfLarvae α μ) x := by
  rw [adultEquilibriumOfLarvae_def]
  have hdenom : μ * (1 + x) ≠ 0 := mul_ne_zero hμ₀.ne' (by linarith)
  exact (continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) hdenom

private lemma tendsto_mosquitoAlleeMap_zero_of_pos_quad_lt {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hαd₀ : α + d₀ ≤ 1)
    {zStar : ℝ × ℝ} (hxStar_pos : 0 < zStar.1)
    (hyStar_eq : zStar.2 = adultEquilibriumOfLarvae α μ zStar.1)
    (hzStar_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) zStar)
    (hquad_pos : ∀ x ∈ Set.Ioo 0 zStar.1, 0 < alleeQuadEval α β γ μ d₀ x)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ zStar) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap α β γ μ d₀)^[n] z₀)
      Filter.atTop (nhds (0, 0)) := by
  have hzStar_mem : zStar ∈ nonnegQuadrant :=
    ⟨hxStar_pos.le, hyStar_eq ▸ adultEquilibriumOfLarvae_nonneg hα.le hμ₀.le hxStar_pos.le⟩
  obtain ⟨hx₂_nonneg, hx₂_lt, hy₂_nonneg, hy₂_lt⟩ :=
    iterate_two_strictBounds_of_mem_lowerInvariantRegion hα hβ hγ hμ₁ hαd₀ hzStar_mem hzStar_fix hz₀
  let z₂ : ℝ × ℝ := (mosquitoAlleeMap α β γ μ d₀)^[2] z₀
  have hcont_at : ContinuousAt (adultEquilibriumOfLarvae α μ) zStar.1 :=
    continuousAt_adultEquilibriumOfLarvae hμ₀ hxStar_pos.le
  have hev : ∀ᶠ x in nhds zStar.1, z₂.2 < adultEquilibriumOfLarvae α μ x :=
    hcont_at.tendsto.eventually (Ioi_mem_nhds (hyStar_eq ▸ hy₂_lt))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev
  let xBar : ℝ := max (max z₂.1 (zStar.1 / 2)) (zStar.1 - δ / 2)
  have hxBar_pos : 0 < xBar := lt_of_lt_of_le (half_pos hxStar_pos)
    ((le_max_right z₂.1 (zStar.1 / 2)).trans (le_max_left _ _))
  have hx₂_le_xBar : z₂.1 ≤ xBar :=
    (le_max_left z₂.1 (zStar.1 / 2)).trans (le_max_left _ _)
  have hxBar_lt : xBar < zStar.1 :=
    max_lt (max_lt hx₂_lt (half_lt_self hxStar_pos)) (by linarith)
  have hxBar_dist : dist xBar zStar.1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxBar_lt)]
    have hge : zStar.1 - δ / 2 ≤ xBar := le_max_right _ _
    linarith
  have hy₂_le_yBar : z₂.2 ≤ adultEquilibriumOfLarvae α μ xBar := (hδ_ball hxBar_dist).le
  let yBar : ℝ := adultEquilibriumOfLarvae α μ xBar
  have hyBar_nonneg : 0 ≤ yBar := adultEquilibriumOfLarvae_nonneg hα.le hμ₀.le hxBar_pos.le
  let box : Set (ℝ × ℝ) := Set.Icc 0 xBar ×ˢ Set.Icc 0 yBar
  have hbox_sub : box ⊆ nonnegQuadrant := fun z hz ↦ ⟨hz.1.1, hz.2.1⟩
  have hW_bar : (mosquitoAlleeMap α β γ μ d₀ (xBar, yBar)).1 ≤ xBar ∧
      (mosquitoAlleeMap α β γ μ d₀ (xBar, yBar)).2 ≤ yBar := by
    have hsnd : (mosquitoAlleeMap α β γ μ d₀ (xBar, yBar)).2 = yBar :=
      mosquitoAlleeMap_adultEquilibriumOfLarvae_snd hμ₀ xBar
    have hdisp := mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub
      (β := β) (d₀ := d₀) hα.le hγ hμ₀ hxBar_pos.le
    have hq_pos : 0 < alleeQuadEval α β γ μ d₀ xBar := hquad_pos xBar ⟨hxBar_pos, hxBar_lt⟩
    have hdenom_pos : 0 < μ * (1 + xBar) * (γ * μ + (α + γ * μ) * xBar) := by positivity
    have hsub_neg : (mosquitoAlleeMap α β γ μ d₀ (xBar, yBar)).1 - xBar < 0 := by
      rw [hdisp]
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hxBar_pos) hq_pos)
        hdenom_pos
    exact ⟨by linarith, hsnd.le⟩
  have hcont_box : ContinuousOn (mosquitoAlleeMap α β γ μ d₀) box :=
    (continuousOn_mosquitoAlleeMap_nonnegQuadrant hγ).mono hbox_sub
  have hcoop_box : IsCooperativeOn (mosquitoAlleeMap α β γ μ d₀) box := by
    have hq := isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
    rw [isCooperativeOn_iff] at hq ⊢
    intro z₁ hz₁ z₂ hz₂ hle
    exact hq (hbox_sub hz₁) (hbox_sub hz₂) hle
  have hmaps_box : Set.MapsTo (mosquitoAlleeMap α β γ μ d₀) box box := by
    intro z hz
    have hW_quad := mapsTo_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀ (hbox_sub hz)
    have hle_bar : NorthEastLE z (xBar, yBar) := northEastLE_iff.mpr ⟨hz.1.2, hz.2.2⟩
    have hcoop := isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
      (hbox_sub hz) ⟨hxBar_pos.le, hyBar_nonneg⟩ hle_bar
    rcases northEastLE_iff.mp hcoop with ⟨hfst_le, hsnd_le⟩
    rcases mem_nonnegQuadrant_iff.mp hW_quad with ⟨hx0, hy0⟩
    exact ⟨⟨hx0, hfst_le.trans hW_bar.1⟩, ⟨hy0, hsnd_le.trans hW_bar.2⟩⟩
  have huniq_box : ∀ p ∈ box, ∀ q ∈ box,
      Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) p →
      Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) q → p = q := by
    have hisZero : ∀ p ∈ box, Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) p → p = (0, 0) := by
      intro p hp hpfix
      rcases (isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ (hbox_sub hp)).mp hpfix with
        rfl | ⟨hx_pos, -, hquad⟩
      · rfl
      · have hpos := hquad_pos p.1 ⟨hx_pos, hp.1.2.trans_lt hxBar_lt⟩
        exact absurd hquad hpos.ne'
    intro p hp q hq hpfix hqfix
    rw [hisZero p hp hpfix, hisZero q hq hqfix]
  obtain ⟨zLim, ⟨hzLim_mem, hzLim_fix, hzLim_tend⟩, -⟩ :=
    existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box
      hxBar_pos.le hyBar_nonneg hcont_box hmaps_box hcoop_box huniq_box
  have hzero_mem : ((0 : ℝ), (0 : ℝ)) ∈ box := ⟨⟨le_rfl, hxBar_pos.le⟩, ⟨le_rfl, hyBar_nonneg⟩⟩
  have hzLim_eq : zLim = (0, 0) :=
    huniq_box zLim hzLim_mem (0, 0) hzero_mem hzLim_fix
      (isFixedPt_mosquitoAlleeMap_zero α β γ μ d₀)
  have hz₂_mem : z₂ ∈ box := ⟨⟨hx₂_nonneg, hx₂_le_xBar⟩, ⟨hy₂_nonneg, hy₂_le_yBar⟩⟩
  have hz₂_tend : Filter.Tendsto (fun m ↦ (mosquitoAlleeMap α β γ μ d₀)^[m] z₂)
      Filter.atTop (nhds (0, 0)) := by
    simpa only [hzLim_eq] using hzLim_tend z₂ hz₂_mem
  exact mem_discreteBasin_iff.mp ((iterate_mem_discreteBasin_iff 2).mp
    (mem_discreteBasin_iff.mpr hz₂_tend))

/-- At the critical birth rate $\beta = \nu$, every orbit starting in
$\Omega_1(x_1^*, y_1^*)$ converges to $(0, 0)$. -/
theorem tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_tan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β = alleeThreshold α γ μ d₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀)) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap α β γ μ d₀)^[n] z₀)
      Filter.atTop (nhds (0, 0)) := by
  have hβ : 0 < β := hβν ▸ alleeThreshold_pos hα hγ hμ₀ hd₀
  have hquad_pos : ∀ x ∈ Set.Ioo 0 (coexistencePtTan α γ μ d₀).1,
      0 < alleeQuadEval α β γ μ d₀ x := by
    intro x ⟨_, hx_lt⟩
    rw [alleeQuadEval_eq_mul_sq_of_eq hα hγ hμ₀ hd₀ hβν]
    have hA : 0 < alleeQuadA α γ μ d₀ := alleeQuadA_pos hα hγ hμ₀ hd₀
    have hsq : 0 < (x - coexistenceCoordTan α γ μ d₀) ^ 2 := by
      have hne : x - coexistenceCoordTan α γ μ d₀ ≠ 0 := by
        simpa [coexistencePtTan_fst] using sub_ne_zero.mpr hx_lt.ne
      exact sq_pos_of_ne_zero hne
    exact mul_pos hA hsq
  exact tendsto_mosquitoAlleeMap_zero_of_pos_quad_lt hα hβ hγ hμ₀ hμ₁ hαd₀
    (coexistenceCoordTan_pos hα hγ hμ₀ hd₀) rfl
    (isFixedPt_mosquitoAlleeMap_coexistencePtTan hα hγ hμ₀ hd₀ hβν) hquad_pos hz₀

/-- At $\beta = \nu$, the first coordinate along every orbit starting in $\Omega_1(x_1^*, y_1^*)$
converges to `0`. -/
theorem tendsto_mosquitoAlleeMap_fst_zero_of_mem_lowerInvariantRegion_tan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β = alleeThreshold α γ μ d₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀)) :
    Filter.Tendsto (fun n ↦ ((mosquitoAlleeMap α β γ μ d₀)^[n] z₀).1)
      Filter.atTop (nhds 0) :=
  (continuous_fst.tendsto (0, 0)).comp
    (tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_tan
      hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz₀)

/-- At $\beta = \nu$, the second coordinate along every orbit starting in $\Omega_1(x_1^*, y_1^*)$
converges to `0`. -/
theorem tendsto_mosquitoAlleeMap_snd_zero_of_mem_lowerInvariantRegion_tan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β = alleeThreshold α γ μ d₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀)) :
    Filter.Tendsto (fun n ↦ ((mosquitoAlleeMap α β γ μ d₀)^[n] z₀).2)
      Filter.atTop (nhds 0) :=
  (continuous_snd.tendsto (0, 0)).comp
    (tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_tan
      hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz₀)

/-- At the critical birth rate $\beta = \nu$, every orbit starting in
$\Omega_2(x_1^*, y_1^*)$ converges to `(x₁*, y₁*) = coexistencePtTan α γ μ d₀`. -/
theorem tendsto_mosquitoAlleeMap_tan_of_mem_upperInvariantRegion_tan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β = alleeThreshold α γ μ d₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ upperInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀)) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap α β γ μ d₀)^[n] z₀)
      Filter.atTop (nhds (coexistencePtTan α γ μ d₀)) := by
  have hβ : 0 < β := hβν ▸ alleeThreshold_pos hα hγ hμ₀ hd₀
  let z₁Star := coexistencePtTan α γ μ d₀
  have hz₁_box : z₁Star ∈ absorbingBox α β γ μ d₀ :=
    coexistencePtTan_mem_absorbingBox hα hγ hμ₀ hd₀ hβν
  have hz₁_quad : z₁Star ∈ nonnegQuadrant := coexistencePtTan_mem_nonnegQuadrant hα hγ hμ₀ hd₀
  have hz₁_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z₁Star :=
    isFixedPt_mosquitoAlleeMap_coexistencePtTan hα hγ hμ₀ hd₀ hβν
  rcases mem_absorbingBox_iff.mp hz₁_box with ⟨⟨hx₁_nonneg, hx₁_up⟩, ⟨hy₁_nonneg, hy₁_up⟩⟩
  let box : Set (ℝ × ℝ) :=
    Set.Icc z₁Star.1 (absorbingUpperX α β γ μ d₀) ×ˢ Set.Icc z₁Star.2 (absorbingUpperY α μ)
  have hbox_sub_abs : box ⊆ absorbingBox α β γ μ d₀ := fun z hz ↦
    mem_absorbingBox_iff.mpr
      ⟨⟨hx₁_nonneg.trans hz.1.1, hz.1.2⟩, ⟨hy₁_nonneg.trans hz.2.1, hz.2.2⟩⟩
  have hbox_sub_quad : box ⊆ nonnegQuadrant :=
    hbox_sub_abs.trans (absorbingBox_subset_nonnegQuadrant α β γ μ d₀)
  have hcont_box : ContinuousOn (mosquitoAlleeMap α β γ μ d₀) box :=
    (continuousOn_mosquitoAlleeMap_nonnegQuadrant hγ).mono hbox_sub_quad
  have hcoop_box : IsCooperativeOn (mosquitoAlleeMap α β γ μ d₀) box := by
    have hq := isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
    rw [isCooperativeOn_iff] at hq ⊢
    intro z₁ hz₁ z₂ hz₂ hle
    exact hq (hbox_sub_quad hz₁) (hbox_sub_quad hz₂) hle
  have hmaps_box : Set.MapsTo (mosquitoAlleeMap α β γ μ d₀) box box := by
    intro z hz
    have hW_box := mapsTo_mosquitoAlleeMap_absorbingBox hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀
      (hbox_sub_abs hz)
    have hcoop := isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
      hz₁_quad (hbox_sub_quad hz) (northEastLE_iff.mpr ⟨hz.1.1, hz.2.1⟩)
    rw [hz₁_fix.eq] at hcoop
    rcases northEastLE_iff.mp hcoop with ⟨hx_ge, hy_ge⟩
    rcases mem_absorbingBox_iff.mp hW_box with ⟨⟨_, hx_le⟩, ⟨_, hy_le⟩⟩
    exact ⟨⟨hx_ge, hx_le⟩, ⟨hy_ge, hy_le⟩⟩
  have huniq_box : ∀ p ∈ box, ∀ q ∈ box,
      Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) p →
      Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) q → p = q := by
    have hisTan : ∀ p ∈ box, Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) p → p = z₁Star := by
      intro p hp hpfix
      rcases (isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ (hbox_sub_quad hp)).mp hpfix with
        rfl | ⟨-, hy_eq, hquad⟩
      · have hx_pos : 0 < coexistenceCoordTan α γ μ d₀ := coexistenceCoordTan_pos hα hγ hμ₀ hd₀
        have hp_ge : coexistenceCoordTan α γ μ d₀ ≤ (0 : ℝ) := hp.1.1
        linarith
      · rw [alleeQuadEval_eq_mul_sq_of_eq hα hγ hμ₀ hd₀ hβν] at hquad
        have hA_ne : alleeQuadA α γ μ d₀ ≠ 0 := (alleeQuadA_pos hα hγ hμ₀ hd₀).ne'
        have hsq : (p.1 - coexistenceCoordTan α γ μ d₀) ^ 2 = 0 :=
          (mul_eq_zero.mp hquad).resolve_left hA_ne
        have hp1 : p.1 = coexistenceCoordTan α γ μ d₀ :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        exact Prod.ext hp1 (by rw [hy_eq, hp1]; rfl)
    intro p hp q hq hpfix hqfix
    rw [hisTan p hp hpfix, hisTan q hq hqfix]
  obtain ⟨zLim, ⟨hzLim_mem, hzLim_fix, hzLim_tend⟩, -⟩ :=
    existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box
      hx₁_up hy₁_up hcont_box hmaps_box hcoop_box huniq_box
  have hz₁_mem_box : z₁Star ∈ box := ⟨⟨le_rfl, hx₁_up⟩, ⟨le_rfl, hy₁_up⟩⟩
  have hzLim_eq : zLim = z₁Star := huniq_box zLim hzLim_mem z₁Star hz₁_mem_box hzLim_fix hz₁_fix
  have hz₀_mem_box : z₀ ∈ box := by
    rcases mem_upperInvariantRegion_iff.mp hz₀ with ⟨⟨_, hzx, hx_up, hzy, hy_up⟩, -⟩
    exact ⟨⟨hzx, hx_up⟩, ⟨hzy, hy_up⟩⟩
  simpa only [hzLim_eq] using hzLim_tend z₀ hz₀_mem_box

/-- At $\beta = \nu$, the first coordinate along every orbit starting in $\Omega_2(x_1^*, y_1^*)$
converges to `coexistenceCoordTan α γ μ d₀`. -/
theorem tendsto_mosquitoAlleeMap_fst_tan_of_mem_upperInvariantRegion_tan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β = alleeThreshold α γ μ d₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ upperInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀)) :
    Filter.Tendsto (fun n ↦ ((mosquitoAlleeMap α β γ μ d₀)^[n] z₀).1)
      Filter.atTop (nhds (coexistenceCoordTan α γ μ d₀)) :=
  (continuous_fst.tendsto (coexistencePtTan α γ μ d₀)).comp
    (tendsto_mosquitoAlleeMap_tan_of_mem_upperInvariantRegion_tan
      hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz₀)

/-- At $\beta = \nu$, the second coordinate along every orbit starting in $\Omega_2(x_1^*, y_1^*)$
converges to `(coexistencePtTan α γ μ d₀).2`. -/
theorem tendsto_mosquitoAlleeMap_snd_tan_of_mem_upperInvariantRegion_tan {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : β = alleeThreshold α γ μ d₀)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ upperInvariantRegion α β γ μ d₀ (coexistencePtTan α γ μ d₀)) :
    Filter.Tendsto (fun n ↦ ((mosquitoAlleeMap α β γ μ d₀)^[n] z₀).2)
      Filter.atTop (nhds (coexistencePtTan α γ μ d₀).2) :=
  (continuous_snd.tendsto (coexistencePtTan α γ μ d₀)).comp
    (tendsto_mosquitoAlleeMap_tan_of_mem_upperInvariantRegion_tan
      hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz₀)

/-- Above the critical birth rate ($\beta > \nu$), every orbit starting in
$\Omega_1(x_2^*, y_2^*)$ converges to $(0, 0)$. -/
theorem tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_lower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ < β)
    {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀)) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap α β γ μ d₀)^[n] z₀)
      Filter.atTop (nhds (0, 0)) := by
  have hβ : 0 < β := (alleeThreshold_pos hα hγ hμ₀ hd₀).trans hβν
  have hquad_pos : ∀ x ∈ Set.Ioo 0 (coexistencePtLower α β γ μ d₀).1,
      0 < alleeQuadEval α β γ μ d₀ x := by
    intro x ⟨_, hx_lt⟩
    rw [alleeQuadEval_eq_mul_roots_of_ge hα hγ hμ₀ hd₀ hβν.le]
    have hA : 0 < alleeQuadA α γ μ d₀ := alleeQuadA_pos hα hγ hμ₀ hd₀
    have hlt_up : coexistenceCoordLower α β γ μ d₀ < coexistenceCoordUpper α β γ μ d₀ :=
      coexistenceCoordLower_lt_coexistenceCoordUpper hα hγ hμ₀ hd₀ hβν
    have hx_sub_low : x - coexistenceCoordLower α β γ μ d₀ < 0 := by
      simpa [coexistencePtLower_fst] using sub_neg.mpr hx_lt
    have hx_sub_up : x - coexistenceCoordUpper α β γ μ d₀ < 0 := by
      have hx_lt_up : x < coexistenceCoordUpper α β γ μ d₀ :=
        lt_trans (by simpa [coexistencePtLower_fst] using hx_lt) hlt_up
      exact sub_neg.mpr hx_lt_up
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hA hx_sub_low) hx_sub_up
  exact tendsto_mosquitoAlleeMap_zero_of_pos_quad_lt hα hβ hγ hμ₀ hμ₁ hαd₀
    (coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβν.le) rfl
    (isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβν.le) hquad_pos hz₀

/-- Above the critical birth rate ($\beta > \nu$), the first coordinate along every orbit starting
in $\Omega_1(x_2^*, y_2^*)$ converges to `0`. -/
theorem tendsto_mosquitoAlleeMap_fst_zero_of_mem_lowerInvariantRegion_lower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ < β)
    {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀)) :
    Filter.Tendsto (fun n ↦ ((mosquitoAlleeMap α β γ μ d₀)^[n] z₀).1)
      Filter.atTop (nhds 0) :=
  (continuous_fst.tendsto (0, 0)).comp
    (tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_lower
      hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz₀)

/-- Above the critical birth rate ($\beta > \nu$), the second coordinate along every orbit starting
in $\Omega_1(x_2^*, y_2^*)$ converges to `0`. -/
theorem tendsto_mosquitoAlleeMap_snd_zero_of_mem_lowerInvariantRegion_lower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ < β)
    {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ lowerInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀)) :
    Filter.Tendsto (fun n ↦ ((mosquitoAlleeMap α β γ μ d₀)^[n] z₀).2)
      Filter.atTop (nhds 0) :=
  (continuous_snd.tendsto (0, 0)).comp
    (tendsto_mosquitoAlleeMap_zero_of_mem_lowerInvariantRegion_lower
      hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz₀)

/-- Above the critical birth rate ($\beta > \nu$), every orbit starting in
$\Omega_2(x_2^*, y_2^*)$ converges to `(x₃*, y₃*) = coexistencePtUpper α β γ μ d₀`. -/
theorem tendsto_mosquitoAlleeMap_upper_of_mem_upperInvariantRegion_lower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ < β)
    {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ upperInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀)) :
    Filter.Tendsto (fun n ↦ (mosquitoAlleeMap α β γ μ d₀)^[n] z₀)
      Filter.atTop (nhds (coexistencePtUpper α β γ μ d₀)) := by
  have hβ : 0 < β := (alleeThreshold_pos hα hγ hμ₀ hd₀).trans hβν
  let z₂Star := coexistencePtLower α β γ μ d₀
  let z₃Star := coexistencePtUpper α β γ μ d₀
  have hz₂_mem : z₂Star ∈ nonnegQuadrant :=
    coexistencePtLower_mem_nonnegQuadrant hα hγ hμ₀ hd₀ hβν.le
  have hz₂_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z₂Star :=
    isFixedPt_mosquitoAlleeMap_coexistencePtLower hα hγ hμ₀ hd₀ hβν.le
  have hz₃_box : z₃Star ∈ absorbingBox α β γ μ d₀ :=
    coexistencePtUpper_mem_absorbingBox hα hγ hμ₀ hd₀ hβν.le
  have hz₃_fix : Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) z₃Star :=
    isFixedPt_mosquitoAlleeMap_coexistencePtUpper hα hγ hμ₀ hd₀ hβν.le
  obtain ⟨hx₂_lt, hx₂_up, hy₂_lt, hy₂_up⟩ :=
    iterate_strictBounds_of_mem_upperInvariantRegion hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀
      hz₂_mem hz₂_fix hz₀ (k := 2) le_rfl
  let z₂ : ℝ × ℝ := (mosquitoAlleeMap α β γ μ d₀)^[2] z₀
  have hx₂Star_pos : 0 < z₂Star.1 := coexistenceCoordLower_pos hα hγ hμ₀ hd₀ hβν.le
  have hx₂_lt_x₃ : z₂Star.1 < z₃Star.1 :=
    coexistenceCoordLower_lt_coexistenceCoordUpper hα hγ hμ₀ hd₀ hβν
  have hcont_at : ContinuousAt (adultEquilibriumOfLarvae α μ) z₂Star.1 :=
    continuousAt_adultEquilibriumOfLarvae hμ₀ hx₂Star_pos.le
  have hev : ∀ᶠ x in nhds z₂Star.1, adultEquilibriumOfLarvae α μ x < z₂.2 :=
    hcont_at.tendsto.eventually (Iio_mem_nhds hy₂_lt)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev
  let xUnder : ℝ := min (min z₂.1 ((z₂Star.1 + z₃Star.1) / 2)) (z₂Star.1 + δ / 2)
  have hx₂_lt_xUnder : z₂Star.1 < xUnder :=
    lt_min (lt_min hx₂_lt (by linarith)) (by linarith)
  have hxUnder_pos : 0 < xUnder := hx₂Star_pos.trans hx₂_lt_xUnder
  have hxUnder_le_z₂ : xUnder ≤ z₂.1 := (min_le_left _ _).trans (min_le_left _ _)
  have hxUnder_lt_x₃ : xUnder < z₃Star.1 := by
    have hle_mid : xUnder ≤ (z₂Star.1 + z₃Star.1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hxUnder_dist : dist xUnder z₂Star.1 < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx₂_lt_xUnder)]
    have hle : xUnder ≤ z₂Star.1 + δ / 2 := min_le_right _ _
    linarith
  have hyUnder_le_z₂ : adultEquilibriumOfLarvae α μ xUnder ≤ z₂.2 := (hδ_ball hxUnder_dist).le
  let yUnder : ℝ := adultEquilibriumOfLarvae α μ xUnder
  have hyUnder_nonneg : 0 ≤ yUnder := adultEquilibriumOfLarvae_nonneg hα.le hμ₀.le hxUnder_pos.le
  have hyUnder_lt_y₃ : yUnder < z₃Star.2 :=
    strictMonoOn_adultEquilibriumOfLarvae hα hμ₀ hxUnder_pos.le
      (coexistenceCoordUpper_pos hα hγ hμ₀ hd₀ hβν.le).le hxUnder_lt_x₃
  rcases mem_absorbingBox_iff.mp hz₃_box with ⟨⟨_, hx₃_up⟩, ⟨_, hy₃_up⟩⟩
  have hxUnder_le_ω₁ : xUnder ≤ absorbingUpperX α β γ μ d₀ := hxUnder_lt_x₃.le.trans hx₃_up
  have hyUnder_le_ω₂ : yUnder ≤ absorbingUpperY α μ := hyUnder_lt_y₃.le.trans hy₃_up
  let box : Set (ℝ × ℝ) :=
    Set.Icc xUnder (absorbingUpperX α β γ μ d₀) ×ˢ Set.Icc yUnder (absorbingUpperY α μ)
  have hbox_sub_abs : box ⊆ absorbingBox α β γ μ d₀ := fun z hz ↦
    mem_absorbingBox_iff.mpr
      ⟨⟨hxUnder_pos.le.trans hz.1.1, hz.1.2⟩, ⟨hyUnder_nonneg.trans hz.2.1, hz.2.2⟩⟩
  have hbox_sub_quad : box ⊆ nonnegQuadrant :=
    hbox_sub_abs.trans (absorbingBox_subset_nonnegQuadrant α β γ μ d₀)
  have hW_under : xUnder ≤ (mosquitoAlleeMap α β γ μ d₀ (xUnder, yUnder)).1 ∧
      yUnder ≤ (mosquitoAlleeMap α β γ μ d₀ (xUnder, yUnder)).2 := by
    have hsnd : (mosquitoAlleeMap α β γ μ d₀ (xUnder, yUnder)).2 = yUnder :=
      mosquitoAlleeMap_adultEquilibriumOfLarvae_snd hμ₀ xUnder
    have hdisp := mosquitoAlleeMap_adultEquilibriumOfLarvae_fst_sub
      (β := β) (d₀ := d₀) hα.le hγ hμ₀ hxUnder_pos.le
    have hq_neg : alleeQuadEval α β γ μ d₀ xUnder < 0 := by
      rw [alleeQuadEval_eq_mul_roots_of_ge hα hγ hμ₀ hd₀ hβν.le]
      have hA : 0 < alleeQuadA α γ μ d₀ := alleeQuadA_pos hα hγ hμ₀ hd₀
      have h1 : 0 < xUnder - coexistenceCoordLower α β γ μ d₀ := sub_pos.mpr hx₂_lt_xUnder
      have h2 : xUnder - coexistenceCoordUpper α β γ μ d₀ < 0 := sub_neg.mpr hxUnder_lt_x₃
      exact mul_neg_of_pos_of_neg (mul_pos hA h1) h2
    have hdenom_pos : 0 < μ * (1 + xUnder) * (γ * μ + (α + γ * μ) * xUnder) := by positivity
    have hsub_pos : 0 < (mosquitoAlleeMap α β γ μ d₀ (xUnder, yUnder)).1 - xUnder := by
      rw [hdisp]
      have hnum : 0 < -xUnder * alleeQuadEval α β γ μ d₀ xUnder :=
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr hxUnder_pos) hq_neg
      exact div_pos hnum hdenom_pos
    exact ⟨by linarith, hsnd.ge⟩
  have hcont_box : ContinuousOn (mosquitoAlleeMap α β γ μ d₀) box :=
    (continuousOn_mosquitoAlleeMap_nonnegQuadrant hγ).mono hbox_sub_quad
  have hcoop_box : IsCooperativeOn (mosquitoAlleeMap α β γ μ d₀) box := by
    have hq := isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
    rw [isCooperativeOn_iff] at hq ⊢
    intro z₁ hz₁ z₂ hz₂ hle
    exact hq (hbox_sub_quad hz₁) (hbox_sub_quad hz₂) hle
  have hmaps_box : Set.MapsTo (mosquitoAlleeMap α β γ μ d₀) box box := by
    intro z hz
    have hW_box := mapsTo_mosquitoAlleeMap_absorbingBox hα hβ hγ hμ₀ hμ₁ hd₀ hαd₀
      (hbox_sub_abs hz)
    have hcoop := isCooperativeOn_mosquitoAlleeMap_nonnegQuadrant hα hβ hγ hμ₁ hαd₀
      ⟨hxUnder_pos.le, hyUnder_nonneg⟩ (hbox_sub_quad hz)
      ((northEastLE_iff (z₁ := (xUnder, yUnder))).mpr ⟨hz.1.1, hz.2.1⟩)
    rcases northEastLE_iff.mp hcoop with ⟨hx_ge, hy_ge⟩
    rcases mem_absorbingBox_iff.mp hW_box with ⟨⟨_, hx_le⟩, ⟨_, hy_le⟩⟩
    exact ⟨⟨hW_under.1.trans hx_ge, hx_le⟩, ⟨hW_under.2.trans hy_ge, hy_le⟩⟩
  have huniq_box : ∀ p ∈ box, ∀ q ∈ box,
      Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) p →
      Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) q → p = q := by
    have hisUpper : ∀ p ∈ box, Function.IsFixedPt (mosquitoAlleeMap α β γ μ d₀) p → p = z₃Star := by
      intro p hp hpfix
      rcases (isFixedPt_mosquitoAlleeMap_nonnegQuadrant_iff hγ hμ₀ (hbox_sub_quad hp)).mp hpfix with
        rfl | ⟨-, hy_eq, hquad⟩
      · have hp_ge : xUnder ≤ (0 : ℝ) := hp.1.1
        linarith
      · rw [alleeQuadEval_eq_mul_roots_of_ge hα hγ hμ₀ hd₀ hβν.le] at hquad
        have hA_ne : alleeQuadA α γ μ d₀ ≠ 0 := (alleeQuadA_pos hα hγ hμ₀ hd₀).ne'
        have hmul : (p.1 - coexistenceCoordLower α β γ μ d₀) *
            (p.1 - coexistenceCoordUpper α β γ μ d₀) = 0 := by
          have hmul' := (mul_eq_zero.mp (by rwa [mul_assoc] at hquad)).resolve_left hA_ne
          exact hmul'
        have hp_gt : coexistenceCoordLower α β γ μ d₀ < p.1 := hx₂_lt_xUnder.trans_le hp.1.1
        have hp1 : p.1 = coexistenceCoordUpper α β γ μ d₀ :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hp_gt.ne'))
        exact Prod.ext hp1 (by rw [hy_eq, hp1]; rfl)
    intro p hp q hq hpfix hqfix
    rw [hisUpper p hp hpfix, hisUpper q hq hqfix]
  obtain ⟨zLim, ⟨hzLim_mem, hzLim_fix, hzLim_tend⟩, -⟩ :=
    existsUnique_fixedPt_and_tendsto_of_isCooperativeOn_box
      hxUnder_le_ω₁ hyUnder_le_ω₂ hcont_box hmaps_box hcoop_box huniq_box
  have hz₃_mem_box : z₃Star ∈ box :=
    ⟨⟨hxUnder_lt_x₃.le, hx₃_up⟩, ⟨hyUnder_lt_y₃.le, hy₃_up⟩⟩
  have hzLim_eq : zLim = z₃Star := huniq_box zLim hzLim_mem z₃Star hz₃_mem_box hzLim_fix hz₃_fix
  have hz₂_mem_box : z₂ ∈ box := ⟨⟨hxUnder_le_z₂, hx₂_up⟩, ⟨hyUnder_le_z₂, hy₂_up⟩⟩
  have hz₂_tend : Filter.Tendsto (fun m ↦ (mosquitoAlleeMap α β γ μ d₀)^[m] z₂)
      Filter.atTop (nhds z₃Star) := by
    simpa only [hzLim_eq] using hzLim_tend z₂ hz₂_mem_box
  exact mem_discreteBasin_iff.mp ((iterate_mem_discreteBasin_iff 2).mp
    (mem_discreteBasin_iff.mpr hz₂_tend))

/-- Above the critical birth rate ($\beta > \nu$), the first coordinate along every orbit starting
in $\Omega_2(x_2^*, y_2^*)$ converges to `coexistenceCoordUpper α β γ μ d₀`. -/
theorem tendsto_mosquitoAlleeMap_fst_upper_of_mem_upperInvariantRegion_lower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ < β)
    {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ upperInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀)) :
    Filter.Tendsto (fun n ↦ ((mosquitoAlleeMap α β γ μ d₀)^[n] z₀).1)
      Filter.atTop (nhds (coexistenceCoordUpper α β γ μ d₀)) :=
  (continuous_fst.tendsto (coexistencePtUpper α β γ μ d₀)).comp
    (tendsto_mosquitoAlleeMap_upper_of_mem_upperInvariantRegion_lower
      hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz₀)

/-- Above the critical birth rate ($\beta > \nu$), the second coordinate along every orbit starting
in $\Omega_2(x_2^*, y_2^*)$ converges to `(coexistencePtUpper α β γ μ d₀).2`. -/
theorem tendsto_mosquitoAlleeMap_snd_upper_of_mem_upperInvariantRegion_lower {α β γ μ d₀ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hd₀ : 0 < d₀) (hαd₀ : α + d₀ ≤ 1) (hβν : alleeThreshold α γ μ d₀ < β)
    {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ upperInvariantRegion α β γ μ d₀ (coexistencePtLower α β γ μ d₀)) :
    Filter.Tendsto (fun n ↦ ((mosquitoAlleeMap α β γ μ d₀)^[n] z₀).2)
      Filter.atTop (nhds (coexistencePtUpper α β γ μ d₀).2) :=
  (continuous_snd.tendsto (coexistencePtUpper α β γ μ d₀)).comp
    (tendsto_mosquitoAlleeMap_upper_of_mem_upperInvariantRegion_lower
      hα hγ hμ₀ hμ₁ hd₀ hαd₀ hβν hz₀)

end CriticalAndSuperthresholdDynamics

end Papers.arxiv_2407_01969
