/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Hasan Barzegar, "New
   boundes for Sombor index of Graphs", arXiv:2409.07099, https://arxiv.org/abs/2409.07099.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07099.Defs

import PaperLib.Statistics.Nonparametric.Samuelson
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variance and Standard Deviation Bounds for the Sombor Index

Formalization of Sections 4 and 5 of *New Boundes for Sombor Index of Graphs* by Maryam Mohammadi
and Hasan Barzegar (`arXiv:2409.07099`), proved under standard Lean axioms.

## Main declarations

- **Section 4 (Geometric mean, variance, and Sombor index)**:
  - `aldaz_2009_theorem_1`: Aldaz's variance refinement of the weighted AM–GM inequality.
  - `theorem_4_1`: Lower bound `m * (R_g + σ²(z^{1/2})) ≤ SO(G)`.
  - `cartwright_field_1978`: Cartwright–Field two-sided variance bounds on the weighted AM–GM gap.
  - `theorem_4_2`: Two-sided variance bounds
    `m * (R_g + σ² / (2 M₂)) ≤ SO(G) ≤ m * (R_g + σ² / (2 M₁))`.
- **Section 5 (Geometric mean, standard deviation, and Sombor index)**:
  - `rodin_lemma_1_1`: Rodin's strict upper bound `σ / μ < √(m - 1)` for positive samples (`m ≥ 2`).
  - `rodin_corollary_1`: Rodin's upper bound `μ - R_g ≤ √(m - 1) * σ` via Samuelson's inequality.
  - `theorem_5_2`: Two-sided standard deviation bounds
    `(m / √(m - 1)) * σ < SO(G) ≤ m * (R_g + √(m - 1) * σ)`.
-/

public section

open scoped BigOperators Finset
open ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2409_07099

/-! ### Section 4: Geometric mean, variance, and Sombor index -/

section VarianceBounds

/-- Aldaz's variance refinement of the weighted AM–GM inequality: for nonnegative weights
summing to one and nonnegative inputs, the weighted geometric mean is bounded above by the
weighted arithmetic mean minus the weighted variance of the square roots. -/
theorem aldaz_2009_theorem_1 {ι : Type*} [Fintype ι] {x α : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) :
    ∏ i, x i ^ α i ≤
      (∑ i, α i * x i) - ∑ i, α i * (Real.sqrt (x i) - ∑ k, α k * Real.sqrt (x k)) ^ 2 := by
  set μ : ℝ := ∑ k, α k * Real.sqrt (x k)
  have hvar :
      ∑ i, α i * (Real.sqrt (x i) - μ) ^ 2 = (∑ i, α i * x i) - μ ^ 2 := by
    have hterm :
        ∀ i : ι,
          α i * (Real.sqrt (x i) - μ) ^ 2 =
            α i * x i - 2 * μ * (α i * Real.sqrt (x i)) + μ ^ 2 * α i := fun i ↦ by
      have hsq : Real.sqrt (x i) ^ 2 = x i := Real.sq_sqrt (hx i)
      calc
        α i * (Real.sqrt (x i) - μ) ^ 2
            = α i * (Real.sqrt (x i) ^ 2 - 2 * μ * Real.sqrt (x i) + μ ^ 2) := by ring
        _ = α i * x i - 2 * μ * (α i * Real.sqrt (x i)) + μ ^ 2 * α i := by
              rw [hsq]; ring
    calc
      ∑ i, α i * (Real.sqrt (x i) - μ) ^ 2
          = ∑ i, (α i * x i - 2 * μ * (α i * Real.sqrt (x i)) + μ ^ 2 * α i) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i, α i * x i) - 2 * μ * (∑ i, α i * Real.sqrt (x i)) + μ ^ 2 * (∑ i, α i) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i, α i * x i) - μ ^ 2 := by
            rw [hsum]
            change (∑ i, α i * x i) - 2 * μ * μ + μ ^ 2 * 1 = (∑ i, α i * x i) - μ ^ 2
            ring
  have hgm : ∏ i, Real.sqrt (x i) ^ α i ≤ μ :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ α (fun i ↦ Real.sqrt (x i))
      (fun i _ ↦ hα i) hsum (fun i _ ↦ Real.sqrt_nonneg (x i))
  have hgm_nonneg : 0 ≤ ∏ i, Real.sqrt (x i) ^ α i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg (x i)) _
  have hsq_le : (∏ i, Real.sqrt (x i) ^ α i) ^ 2 ≤ μ ^ 2 := by
    nlinarith
  have hprod_sq : (∏ i, Real.sqrt (x i) ^ α i) ^ 2 = ∏ i, x i ^ α i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc
      (Real.sqrt (x i) ^ α i) ^ 2 = (Real.sqrt (x i) ^ α i) ^ (2 : ℝ) := by
        rw [Real.rpow_two]
      _ = Real.sqrt (x i) ^ (α i * 2) := by
        rw [← Real.rpow_mul (Real.sqrt_nonneg (x i))]
      _ = Real.sqrt (x i) ^ ((2 : ℝ) * α i) := by
        rw [mul_comm]
      _ = (Real.sqrt (x i) ^ (2 : ℝ)) ^ α i := by
        rw [Real.rpow_mul (Real.sqrt_nonneg (x i))]
      _ = (Real.sqrt (x i) ^ 2) ^ α i := by
        rw [Real.rpow_two]
      _ = x i ^ α i := by
        rw [Real.sq_sqrt (hx i)]
  rw [hvar, sub_sub_cancel, ← hprod_sq]
  exact hsq_le

/-- Lower bound for the Sombor index in terms of the geometric mean of edge degree-radii and
the variance of their square roots. -/
theorem theorem_4_1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℝ) * (somborGeomMean G + somborSqrtVariance G) ≤ G.somborIndex := by
  by_cases hne : G.edgeFinset.Nonempty
  · set m : ℝ := (#G.edgeFinset : ℝ)
    have hm_pos : 0 < m := Nat.cast_pos.mpr hne.card_pos
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hcard : (Fintype.card G.edgeFinset : ℝ) = m := by
      rw [Fintype.card_coe]
    have hsum_α : ∑ _e : G.edgeFinset, m⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ hm_ne]
    have haldaz := aldaz_2009_theorem_1 (x := dRadius G) (α := fun _ ↦ m⁻¹)
      (dRadius_nonneg G) (fun _ ↦ inv_nonneg.mpr hm_pos.le) hsum_α
    have hgm : ∏ e : G.edgeFinset, dRadius G e ^ m⁻¹ = somborGeomMean G := by
      rw [somborGeomMean_def, geomMean_def, hcard]
    have hmean_sum : ∑ e : G.edgeFinset, m⁻¹ * dRadius G e = G.somborIndex / m := by
      rw [← Finset.mul_sum, sum_dRadius_eq_somborIndex, inv_mul_eq_div]
    have hsqrt_mean :
        ∑ k : G.edgeFinset, m⁻¹ * Real.sqrt (dRadius G k) =
          sampleMean (fun e : G.edgeFinset ↦ Real.sqrt (dRadius G e)) := by
      rw [sampleMean_apply, ← Finset.mul_sum, hcard, inv_mul_eq_div]
    have hsqrt_var :
        ∑ e : G.edgeFinset,
            m⁻¹ * (Real.sqrt (dRadius G e) - ∑ k : G.edgeFinset, m⁻¹ * Real.sqrt (dRadius G k)) ^ 2
          = somborSqrtVariance G := by
      rw [hsqrt_mean, somborSqrtVariance_def, sampleVariance_def, sampleCentralMoment_def,
        ← Finset.mul_sum, hcard, inv_mul_eq_div]
    rw [hgm, hmean_sum, hsqrt_var] at haldaz
    have hmul := mul_le_mul_of_nonneg_left haldaz hm_pos.le
    have hcancel : m * (G.somborIndex / m - somborSqrtVariance G) =
        G.somborIndex - m * somborSqrtVariance G := by
      field_simp [hm_ne]
    linarith
  · have hemp : G.edgeFinset = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hm0 : (#G.edgeFinset : ℝ) = 0 := by simp [hemp]
    have hso0 : G.somborIndex = 0 := by
      rw [← sum_dRadius_eq_somborIndex]
      have : IsEmpty G.edgeFinset := by
        rw [hemp]
        exact Finset.isEmpty_coe_sort.mpr rfl
      simp
    rw [hm0, hso0, zero_mul]

/-- Auxiliary scalar lower bound used in the Cartwright–Field inequality: for `0 < g ≤ M₂` and
`0 < t ≤ M₂`, `(t - g)² / (2 M₂) ≤ t - g - g log(t / g)`. -/
private theorem scalar_log_lower_bound {g M₂ t : ℝ}
    (hg : 0 < g) (hgM₂ : g ≤ M₂) (ht : 0 < t) (htM₂ : t ≤ M₂) :
    (t - g) ^ 2 / (2 * M₂) ≤ t - g - g * Real.log (t / g) := by
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hg hgM₂
  let f : ℝ → ℝ := fun s ↦ s - g - g * Real.log (s / g) - (s - g) ^ 2 / (2 * M₂)
  have hf_g : f g = 0 := by
    simp [f, div_self hg.ne']
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt f ((s - g) * (1 / s - 1 / M₂)) s := by
    intro s hs
    have hlog_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
        f u = u - g - g * (Real.log u - Real.log g) - (u - g) ^ 2 / (2 * M₂) := by
      intro u hu
      dsimp only [f]
      rw [Real.log_div (ne_of_gt hu) hg.ne']
    have h1 : HasDerivAt (fun u : ℝ ↦ u - g) 1 s := (hasDerivAt_id s).sub_const g
    have h2 : HasDerivAt (fun u : ℝ ↦ g * (Real.log u - Real.log g)) (g * s⁻¹) s :=
      ((Real.hasDerivAt_log hs.ne').sub_const (Real.log g)).const_mul g
    have h3 : HasDerivAt (fun u : ℝ ↦ (u - g) ^ 2 / (2 * M₂)) ((s - g) / M₂) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (u - g) ^ 2) (2 * (s - g)) s := by
        convert (hasDerivAt_pow 2 (s - g)).comp s ((hasDerivAt_id s).sub_const g) using 1
        · rfl
        · norm_num
      convert hsq.div_const (2 * M₂) using 1
      field_simp [hM₂.ne']
    have hcomb : HasDerivAt
        (fun u : ℝ ↦ u - g - g * (Real.log u - Real.log g) - (u - g) ^ 2 / (2 * M₂))
        (1 - g * s⁻¹ - (s - g) / M₂) s :=
      (h1.sub h2).sub h3
    have hval : 1 - g * s⁻¹ - (s - g) / M₂ = (s - g) * (1 / s - 1 / M₂) := by
      field_simp [hs.ne', hM₂.ne']
    rw [hval] at hcomb
    exact hcomb.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun u hu ↦ hlog_eq u hu)
  have hf_nonneg : 0 ≤ f t := by
    rcases le_total g t with hgt | htg
    · have hmono : MonotoneOn f (Set.Icc g t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc g t) ?_ ?_ ?_
        · intro s hs
          exact (hderiv s (lt_of_lt_of_le hg hs.1)).continuousAt.continuousWithinAt
        · intro s hs
          have hs' : s ∈ Set.Icc g t := interior_subset hs
          exact (hderiv s (lt_of_lt_of_le hg hs'.1)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : s ∈ Set.Icc g t := interior_subset hs
          have hs_pos : 0 < s := lt_of_lt_of_le hg hs'.1
          rw [(hderiv s hs_pos).deriv]
          have h1 : 0 ≤ s - g := sub_nonneg.mpr hs'.1
          have h2 : 0 ≤ 1 / s - 1 / M₂ :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hs_pos (le_trans hs'.2 htM₂))
          exact mul_nonneg h1 h2
      rw [← hf_g]
      exact hmono ⟨le_rfl, hgt⟩ ⟨hgt, le_rfl⟩ hgt
    · have hanti : AntitoneOn f (Set.Icc t g) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t g) ?_ ?_ ?_
        · intro s hs
          exact (hderiv s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt
        · intro s hs
          have hs' : s ∈ Set.Icc t g := interior_subset hs
          exact (hderiv s (lt_of_lt_of_le ht hs'.1)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : s ∈ Set.Icc t g := interior_subset hs
          have hs_pos : 0 < s := lt_of_lt_of_le ht hs'.1
          rw [(hderiv s hs_pos).deriv]
          have h1 : s - g ≤ 0 := sub_nonpos.mpr hs'.2
          have h2 : 0 ≤ 1 / s - 1 / M₂ :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hs_pos (le_trans hs'.2 hgM₂))
          exact mul_nonpos_of_nonpos_of_nonneg h1 h2
      rw [← hf_g]
      exact hanti ⟨le_rfl, htg⟩ ⟨htg, le_rfl⟩ htg
  linarith [hf_nonneg]

/-- Auxiliary scalar upper bound used in the Cartwright–Field inequality: for `0 < M₁ ≤ μ` and
`M₁ ≤ t`, `t - μ - μ log(t / μ) ≤ (t - μ)² / (2 M₁)`. -/
private theorem scalar_log_upper_bound {M₁ μ t : ℝ}
    (hM₁ : 0 < M₁) (hM₁μ : M₁ ≤ μ) (hM₁t : M₁ ≤ t) :
    t - μ - μ * Real.log (t / μ) ≤ (t - μ) ^ 2 / (2 * M₁) := by
  have hμ : 0 < μ := lt_of_lt_of_le hM₁ hM₁μ
  have ht : 0 < t := lt_of_lt_of_le hM₁ hM₁t
  let h : ℝ → ℝ := fun s ↦ (s - μ) ^ 2 / (2 * M₁) - (s - μ - μ * Real.log (s / μ))
  have hh_μ : h μ = 0 := by
    simp [h, div_self hμ.ne']
  have hderiv : ∀ s : ℝ, 0 < s → HasDerivAt h ((s - μ) * (1 / M₁ - 1 / s)) s := by
    intro s hs
    have hlog_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
        h u = (u - μ) ^ 2 / (2 * M₁) - (u - μ - μ * (Real.log u - Real.log μ)) := by
      intro u hu
      dsimp only [h]
      rw [Real.log_div (ne_of_gt hu) hμ.ne']
    have h1 : HasDerivAt (fun u : ℝ ↦ (u - μ) ^ 2 / (2 * M₁)) ((s - μ) / M₁) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (u - μ) ^ 2) (2 * (s - μ)) s := by
        convert (hasDerivAt_pow 2 (s - μ)).comp s ((hasDerivAt_id s).sub_const μ) using 1
        · rfl
        · norm_num
      convert hsq.div_const (2 * M₁) using 1
      field_simp [hM₁.ne']
    have h2 : HasDerivAt (fun u : ℝ ↦ u - μ) 1 s := (hasDerivAt_id s).sub_const μ
    have h3 : HasDerivAt (fun u : ℝ ↦ μ * (Real.log u - Real.log μ)) (μ * s⁻¹) s :=
      ((Real.hasDerivAt_log hs.ne').sub_const (Real.log μ)).const_mul μ
    have hcomb : HasDerivAt
        (fun u : ℝ ↦ (u - μ) ^ 2 / (2 * M₁) - (u - μ - μ * (Real.log u - Real.log μ)))
        ((s - μ) / M₁ - (1 - μ * s⁻¹)) s :=
      h1.sub (h2.sub h3)
    have hval : (s - μ) / M₁ - (1 - μ * s⁻¹) = (s - μ) * (1 / M₁ - 1 / s) := by
      field_simp [hs.ne', hM₁.ne']
    rw [hval] at hcomb
    exact hcomb.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun u hu ↦ hlog_eq u hu)
  have hh_nonneg : 0 ≤ h t := by
    rcases le_total μ t with hμt | htμ
    · have hmono : MonotoneOn h (Set.Icc μ t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc μ t) ?_ ?_ ?_
        · intro s hs
          exact (hderiv s (lt_of_lt_of_le hμ hs.1)).continuousAt.continuousWithinAt
        · intro s hs
          have hs' : s ∈ Set.Icc μ t := interior_subset hs
          exact (hderiv s (lt_of_lt_of_le hμ hs'.1)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : s ∈ Set.Icc μ t := interior_subset hs
          have hs_pos : 0 < s := lt_of_lt_of_le hμ hs'.1
          rw [(hderiv s hs_pos).deriv]
          have h1 : 0 ≤ s - μ := sub_nonneg.mpr hs'.1
          have h2 : 0 ≤ 1 / M₁ - 1 / s :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hM₁ (le_trans hM₁μ hs'.1))
          exact mul_nonneg h1 h2
      rw [← hh_μ]
      exact hmono ⟨le_rfl, hμt⟩ ⟨hμt, le_rfl⟩ hμt
    · have hanti : AntitoneOn h (Set.Icc t μ) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t μ) ?_ ?_ ?_
        · intro s hs
          exact (hderiv s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt
        · intro s hs
          have hs' : s ∈ Set.Icc t μ := interior_subset hs
          exact (hderiv s (lt_of_lt_of_le ht hs'.1)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : s ∈ Set.Icc t μ := interior_subset hs
          have hs_pos : 0 < s := lt_of_lt_of_le ht hs'.1
          rw [(hderiv s hs_pos).deriv]
          have h1 : s - μ ≤ 0 := sub_nonpos.mpr hs'.2
          have h2 : 0 ≤ 1 / M₁ - 1 / s :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hM₁ (le_trans hM₁t hs'.1))
          exact mul_nonpos_of_nonpos_of_nonneg h1 h2
      rw [← hh_μ]
      exact hanti ⟨le_rfl, htμ⟩ ⟨htμ, le_rfl⟩ htμ
  linarith [hh_nonneg]

/-- Cartwright–Field two-sided variance bounds on the weighted AM–GM difference for positive
inputs lying in `[M₁, M₂]`. -/
theorem cartwright_field_1978 {ι : Type*} [Fintype ι] {x α : ι → ℝ} {M₁ M₂ : ℝ}
    (hM₁ : 0 < M₁) (hx_lo : ∀ i, M₁ ≤ x i) (hx_hi : ∀ i, x i ≤ M₂)
    (hα : ∀ i, 0 ≤ α i) (hsum : ∑ i, α i = 1) :
    let μ := ∑ i, α i * x i
    (1 / (2 * M₂)) * ∑ i, α i * (x i - μ) ^ 2 ≤ μ - ∏ i, x i ^ α i ∧
      μ - ∏ i, x i ^ α i ≤ (1 / (2 * M₁)) * ∑ i, α i * (x i - μ) ^ 2 := by
  intro μ
  have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_lt_of_le hM₁ (hx_lo i)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  obtain ⟨i₀⟩ := hne
  have hM₁M₂ : M₁ ≤ M₂ := le_trans (hx_lo i₀) (hx_hi i₀)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le hM₁ hM₁M₂
  set g : ℝ := ∏ i, x i ^ α i
  have hg_pos : 0 < g := Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx_pos i) _
  have hg_le_M₂ : g ≤ M₂ := by
    calc
      g = ∏ i, x i ^ α i := rfl
      _ ≤ ∏ i, M₂ ^ α i :=
        Finset.prod_le_prod₀ (fun i _ ↦ (Real.rpow_pos_of_pos (hx_pos i) _).le)
          fun i _ ↦ Real.rpow_le_rpow (hx_pos i).le (hx_hi i) (hα i)
      _ = M₂ ^ (∑ i, α i) := (Real.rpow_sum_of_pos hM₂ α Finset.univ).symm
      _ = M₂ := by rw [hsum, Real.rpow_one]
  have hμ_ge_M₁ : M₁ ≤ μ := by
    calc
      M₁ = (∑ i, α i) * M₁ := by rw [hsum, one_mul]
      _ = ∑ i, α i * M₁ := Finset.sum_mul Finset.univ α M₁
      _ ≤ ∑ i, α i * x i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx_lo i) (hα i)
  have hμ_pos : 0 < μ := lt_of_lt_of_le hM₁ hμ_ge_M₁
  have hlog_g : Real.log g = ∑ i, α i * Real.log (x i) := by
    rw [Real.log_prod (fun i _ ↦ (Real.rpow_pos_of_pos (hx_pos i) _).ne')]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Real.log_rpow (hx_pos i) (α i)
  constructor
  · have hsum_le :
        ∑ i, α i * ((x i - g) ^ 2 / (2 * M₂)) ≤
          ∑ i, α i * (x i - g - g * Real.log (x i / g)) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          (scalar_log_lower_bound hg_pos hg_le_M₂ (hx_pos i) (hx_hi i)) (hα i)
    have hlhs :
        ∑ i, α i * ((x i - g) ^ 2 / (2 * M₂)) =
          (1 / (2 * M₂)) * ∑ i, α i * (x i - g) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hrhs :
        ∑ i, α i * (x i - g - g * Real.log (x i / g)) = μ - g := by
      have hterm :
          ∀ i : ι,
            α i * (x i - g - g * Real.log (x i / g)) =
              α i * x i - g * α i - g * (α i * Real.log (x i)) + g * Real.log g * α i := by
        intro i
        rw [Real.log_div (hx_pos i).ne' hg_pos.ne']
        ring
      calc
        ∑ i, α i * (x i - g - g * Real.log (x i / g))
            = ∑ i,
                (α i * x i - g * α i - g * (α i * Real.log (x i)) + g * Real.log g * α i) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ i, α i * x i) - g * (∑ i, α i) - g * (∑ i, α i * Real.log (x i)) +
              g * Real.log g * (∑ i, α i) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = μ - g := by
              rw [hsum, ← hlog_g]
              ring
    have hparallel :
        ∑ i, α i * (x i - μ) ^ 2 ≤ ∑ i, α i * (x i - g) ^ 2 := by
      have hid :
          ∑ i, α i * (x i - g) ^ 2 = (∑ i, α i * (x i - μ) ^ 2) + (μ - g) ^ 2 := by
        have hterm :
            ∀ i : ι,
              α i * (x i - g) ^ 2 =
                α i * (x i - μ) ^ 2 + 2 * (μ - g) * (α i * x i - μ * α i) +
                  (μ - g) ^ 2 * α i := fun i ↦ by
          ring
        calc
          ∑ i, α i * (x i - g) ^ 2
              = ∑ i,
                  (α i * (x i - μ) ^ 2 + 2 * (μ - g) * (α i * x i - μ * α i) +
                    (μ - g) ^ 2 * α i) :=
                Finset.sum_congr rfl fun i _ ↦ hterm i
          _ = (∑ i, α i * (x i - μ) ^ 2) +
                2 * (μ - g) * ((∑ i, α i * x i) - μ * ∑ i, α i) +
                (μ - g) ^ 2 * ∑ i, α i := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (∑ i, α i * (x i - μ) ^ 2) + (μ - g) ^ 2 := by
                rw [hsum]
                change (∑ i, α i * (x i - μ) ^ 2) + 2 * (μ - g) * (μ - μ * 1) +
                  (μ - g) ^ 2 * 1 = (∑ i, α i * (x i - μ) ^ 2) + (μ - g) ^ 2
                ring
      rw [hid]
      nlinarith
    rw [hlhs, hrhs] at hsum_le
    exact le_trans (mul_le_mul_of_nonneg_left hparallel (by positivity)) hsum_le
  · have hsum_le :
        ∑ i, α i * (x i - μ - μ * Real.log (x i / μ)) ≤
          ∑ i, α i * ((x i - μ) ^ 2 / (2 * M₁)) :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left
          (scalar_log_upper_bound hM₁ hμ_ge_M₁ (hx_lo i)) (hα i)
    have hrhs :
        ∑ i, α i * ((x i - μ) ^ 2 / (2 * M₁)) =
          (1 / (2 * M₁)) * ∑ i, α i * (x i - μ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hlhs :
        ∑ i, α i * (x i - μ - μ * Real.log (x i / μ)) = -μ * Real.log (g / μ) := by
      have hterm :
          ∀ i : ι,
            α i * (x i - μ - μ * Real.log (x i / μ)) =
              α i * x i - μ * α i - μ * (α i * Real.log (x i)) + μ * Real.log μ * α i := by
        intro i
        rw [Real.log_div (hx_pos i).ne' hμ_pos.ne']
        ring
      calc
        ∑ i, α i * (x i - μ - μ * Real.log (x i / μ))
            = ∑ i,
                (α i * x i - μ * α i - μ * (α i * Real.log (x i)) + μ * Real.log μ * α i) :=
              Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ i, α i * x i) - μ * (∑ i, α i) - μ * (∑ i, α i * Real.log (x i)) +
              μ * Real.log μ * (∑ i, α i) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = -μ * Real.log (g / μ) := by
              rw [hsum, ← hlog_g, Real.log_div hg_pos.ne' hμ_pos.ne']
              change μ - μ * 1 - μ * Real.log g + μ * Real.log μ * 1 =
                -μ * (Real.log g - Real.log μ)
              ring
    have hlog_bound : Real.log (g / μ) ≤ g / μ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hg_pos hμ_pos)
    have hgap_le : μ - g ≤ -μ * Real.log (g / μ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_bound hμ_pos.le
      have hcancel : μ * (g / μ - 1) = g - μ := by
        field_simp [hμ_pos.ne']
      linarith
    rw [hlhs, hrhs] at hsum_le
    exact le_trans hgap_le hsum_le

/-- Two-sided variance bounds for the Sombor index of a finite graph with at least one edge,
in terms of the geometric mean, variance, and extreme values of its edge degree-radii. -/
theorem theorem_4_2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) :
    have : Nonempty G.edgeFinset := hne.to_subtype
    let M₁ := Finset.univ.inf' Finset.univ_nonempty (dRadius G)
    let M₂ := Finset.univ.sup' Finset.univ_nonempty (dRadius G)
    (#G.edgeFinset : ℝ) * (somborGeomMean G + somborVariance G / (2 * M₂)) ≤ G.somborIndex ∧
      G.somborIndex ≤ (#G.edgeFinset : ℝ) * (somborGeomMean G + somborVariance G / (2 * M₁)) := by
  intro _ M₁ M₂
  set m : ℝ := (#G.edgeFinset : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hne.card_pos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hcard : (Fintype.card G.edgeFinset : ℝ) = m := by
    rw [Fintype.card_coe]
  have hsum_α : ∑ _e : G.edgeFinset, m⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ hm_ne]
  have hM₁_pos : 0 < M₁ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun e _ ↦ dRadius_pos G e
  have hx_lo : ∀ e : G.edgeFinset, M₁ ≤ dRadius G e := fun e ↦
    Finset.inf'_le (dRadius G) (Finset.mem_univ e)
  have hx_hi : ∀ e : G.edgeFinset, dRadius G e ≤ M₂ := fun e ↦
    Finset.le_sup' (dRadius G) (Finset.mem_univ e)
  have hcf := cartwright_field_1978 (x := dRadius G) (α := fun _ ↦ m⁻¹)
    hM₁_pos hx_lo hx_hi (fun _ ↦ inv_nonneg.mpr hm_pos.le) hsum_α
  have hμ : ∑ e : G.edgeFinset, m⁻¹ * dRadius G e = G.somborIndex / m := by
    rw [← Finset.mul_sum, sum_dRadius_eq_somborIndex, inv_mul_eq_div]
  have hμ_mean : ∑ e : G.edgeFinset, m⁻¹ * dRadius G e = sampleMean (dRadius G) := by
    rw [sampleMean_apply, ← Finset.mul_sum, hcard, inv_mul_eq_div]
  have hgm : ∏ e : G.edgeFinset, dRadius G e ^ m⁻¹ = somborGeomMean G := by
    rw [somborGeomMean_def, geomMean_def, hcard]
  have hvar :
      ∑ e : G.edgeFinset, m⁻¹ * (dRadius G e - ∑ k : G.edgeFinset, m⁻¹ * dRadius G k) ^ 2 =
        somborVariance G := by
    rw [hμ_mean, somborVariance_def, sampleVariance_def, sampleCentralMoment_def,
      ← Finset.mul_sum, hcard, inv_mul_eq_div]
  dsimp only at hcf
  rw [hvar, hgm, hμ] at hcf
  rcases hcf with ⟨hlo, hhi⟩
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo hm_pos.le
    have h1 : m * (1 / (2 * M₂) * somborVariance G) = m * (somborVariance G / (2 * M₂)) := by
      ring
    have h2 : m * (G.somborIndex / m - somborGeomMean G) =
        G.somborIndex - m * somborGeomMean G := by
      field_simp [hm_ne]
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hhi hm_pos.le
    have h1 : m * (1 / (2 * M₁) * somborVariance G) = m * (somborVariance G / (2 * M₁)) := by
      ring
    have h2 : m * (G.somborIndex / m - somborGeomMean G) =
        G.somborIndex - m * somborGeomMean G := by
      field_simp [hm_ne]
    linarith

end VarianceBounds

/-! ### Section 5: Geometric mean, standard deviation, and Sombor index -/

section StdDevBounds

/-- Rodin's strict upper bound on the coefficient of variation: for at least two strictly positive
real numbers, the ratio of the sample standard deviation to the sample mean is strictly less than
`√(m - 1)`. -/
theorem rodin_lemma_1_1 {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    sampleStdDev x / sampleMean x < Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) := by
  classical
  have hm_nat_pos : 0 < Fintype.card ι := by omega
  have hne : Nonempty ι := Fintype.card_pos_iff.mp hm_nat_pos
  set m : ℝ := (Fintype.card ι : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hm_nat_pos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hsum_pos : 0 < ∑ i : ι, x i :=
    Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  have hmean_pos : 0 < sampleMean x := by
    rw [sampleMean_apply]
    exact div_pos hsum_pos hm_pos
  have hsum_sq_lt : ∑ i : ι, x i ^ 2 < (∑ i : ι, x i) ^ 2 := by
    obtain ⟨i₀, j₀, hij⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
    have hsq_expand :
        (∑ i : ι, x i) ^ 2 =
          (∑ i : ι, x i ^ 2) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * x j := by
      calc
        (∑ i : ι, x i) ^ 2 = (∑ i : ι, x i) * (∑ j : ι, x j) := sq _
        _ = ∑ i : ι, ∑ j : ι, x i * x j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ∑ i : ι, (x i ^ 2 + ∑ j ∈ Finset.univ.erase i, x i * x j) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.add_sum_erase Finset.univ (fun j ↦ x i * x j) (Finset.mem_univ i), sq]
        _ = (∑ i : ι, x i ^ 2) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * x j :=
              Finset.sum_add_distrib
    have hcross_pos : 0 < ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * x j := by
      refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx i).le (hx j).le)
        ⟨i₀, Finset.mem_univ i₀, ?_⟩
      refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hx i₀).le (hx j).le)
        ⟨j₀, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩, mul_pos (hx i₀) (hx j₀)⟩
    linarith
  have hsum_eq : ∑ i : ι, x i = m * sampleMean x := by
    rw [sampleMean_apply]
    exact (mul_div_cancel₀ _ hm_ne).symm
  have hvar_eq : sampleVariance x = ((∑ i : ι, x i ^ 2) - m * sampleMean x ^ 2) / m := by
    rw [sampleVariance_def, sampleCentralMoment_def]
    congr 1
    have hterm :
        ∀ i : ι, (x i - sampleMean x) ^ 2 =
          x i ^ 2 - 2 * sampleMean x * x i + sampleMean x ^ 2 := fun i ↦ by
      ring
    calc
      ∑ i : ι, (x i - sampleMean x) ^ 2
          = ∑ i : ι, (x i ^ 2 - 2 * sampleMean x * x i + sampleMean x ^ 2) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i : ι, x i ^ 2) - 2 * sampleMean x * (∑ i : ι, x i) +
            (Fintype.card ι : ℝ) * sampleMean x ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ i : ι, x i ^ 2) - m * sampleMean x ^ 2 := by
            rw [hsum_eq]
            change (∑ i : ι, x i ^ 2) - 2 * sampleMean x * (m * sampleMean x) +
              m * sampleMean x ^ 2 = (∑ i : ι, x i ^ 2) - m * sampleMean x ^ 2
            ring
  have hsub_one : ((Fintype.card ι - 1 : ℕ) : ℝ) = m - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  have hvar_lt : sampleVariance x < (m - 1) * sampleMean x ^ 2 := by
    rw [hvar_eq, div_lt_iff₀ hm_pos]
    have hsq_bound : (∑ i : ι, x i) ^ 2 = m ^ 2 * sampleMean x ^ 2 := by
      rw [hsum_eq]
      ring
    linarith
  have hratio_sq_lt : (sampleStdDev x / sampleMean x) ^ 2 < ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    rw [div_pow, sampleStdDev_sq, hsub_one, div_lt_iff₀ (sq_pos_of_pos hmean_pos)]
    exact hvar_lt
  exact Real.lt_sqrt_of_sq_lt hratio_sq_lt

/-- Rodin's upper bound on the AM–GM gap in terms of the sample standard deviation, derived
from Samuelson's inequality applied at a minimum entry. -/
theorem rodin_corollary_1 {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    sampleMean x - geomMean x ≤ Real.sqrt ((Fintype.card ι - 1 : ℕ) : ℝ) * sampleStdDev x := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have hmin_le_gm : x i₀ ≤ geomMean x := by
    calc
      x i₀ = geomMean (fun _ : ι ↦ x i₀) := (geomMean_const (hx i₀).le).symm
      _ = ∏ i : ι, x i₀ ^ ((Fintype.card ι : ℝ)⁻¹) := geomMean_def _
      _ ≤ ∏ i : ι, x i ^ ((Fintype.card ι : ℝ)⁻¹) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ Real.rpow_nonneg (hx i₀).le _)
          fun i _ ↦ Real.rpow_le_rpow (hx i₀).le (hi₀ i (Finset.mem_univ i))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = geomMean x := (geomMean_def x).symm
  have hsam := abs_centerVec_le_sqrt_card_sub_one_mul_sampleStdDev x i₀
  have hneg : sampleMean x - x i₀ ≤ |centerVec x i₀| := by
    have hcv : sampleMean x - x i₀ = -centerVec x i₀ := by
      rw [centerVec_apply]
      ring
    rw [hcv]
    exact neg_le_abs _
  linarith

/-- Two-sided standard deviation bounds for the Sombor index of a finite graph with at least
two edges. -/
theorem theorem_5_2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hm : 2 ≤ #G.edgeFinset) :
    ((#G.edgeFinset : ℝ) / Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ)) * somborStdDev G <
        G.somborIndex ∧
      G.somborIndex ≤
        (#G.edgeFinset : ℝ) *
          (somborGeomMean G + Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ) * somborStdDev G) := by
  have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
  have : Nonempty G.edgeFinset := hne.to_subtype
  set m : ℝ := (#G.edgeFinset : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr hne.card_pos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hcard_eq : Fintype.card G.edgeFinset = #G.edgeFinset := Fintype.card_coe _
  have hcard : 2 ≤ Fintype.card G.edgeFinset := by
    rw [hcard_eq]
    exact hm
  have hsqrt_pos : 0 < Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (by omega : 0 < #G.edgeFinset - 1)
  have hso_pos : 0 < G.somborIndex := somborIndex_pos G hne
  constructor
  · have hrod := rodin_lemma_1_1 hcard (dRadius_pos G)
    rw [hcard_eq, ← somborStdDev_def, ← somborArithMean_def, somborArithMean_eq_div] at hrod
    have hstep : somborStdDev G < Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ) * (G.somborIndex / m) :=
      (div_lt_iff₀ (div_pos hso_pos hm_pos)).mp hrod
    have hmul :
        (m / Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ)) * somborStdDev G <
          (m / Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ)) *
            (Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ) * (G.somborIndex / m)) :=
      mul_lt_mul_of_pos_left hstep (div_pos hm_pos hsqrt_pos)
    have hcancel :
        (m / Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ)) *
            (Real.sqrt ((#G.edgeFinset - 1 : ℕ) : ℝ) * (G.somborIndex / m)) =
          G.somborIndex := by
      field_simp [hm_ne, hsqrt_pos.ne']
    linarith
  · have hcor := rodin_corollary_1 (dRadius_pos G)
    rw [hcard_eq, ← somborArithMean_def, ← somborGeomMean_def, ← somborStdDev_def,
      somborArithMean_eq_div] at hcor
    have hmul := mul_le_mul_of_nonneg_left hcor hm_pos.le
    have hcancel : m * (G.somborIndex / m - somborGeomMean G) =
        G.somborIndex - m * somborGeomMean G := by
      field_simp [hm_ne]
    linarith

end StdDevBounds

end Papers.arxiv_2409_07099

end
