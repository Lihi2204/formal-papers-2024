module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3TracesEntropy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 3 (Part V): Public Counterexamples for Section 3 Statement Discrepancies

This module proves concrete counterexample theorems refuting the four literal presentation/sign
discrepancies in Section 3 of `main.tex` (documented in `Papers/arxiv_2408_08748/README.md` under
`## Formalization Notes`):
1. Swapped boundary exit index `t_1`/`τ_1` vs. `τ_2` in `(3.13)` and `(3.19)`.
2. Equality `A = B` on an open rarefaction cone of infinite 2D Lebesgue measure.
3. Non-uniqueness of `y(x, t)` on an open region of infinite 2D Lebesgue measure when `B < A`.
4. Flipped `≤` sign in the printed BLN boundary condition on line 830.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-! ### 3.12 Public counterexamples for Section 3 statement discrepancies (`README.md`) -/

/-- **Counterexample 3A (swapped boundary index `t_1`/`τ_1` vs `τ_2` in `(3.13)` & `(3.19)`,
`main.tex`, lines 674 & 765)**: for `k = 1, j = 2, u_0 ≡ 0` (`v_0 = 1`) and `u_b ≡ 1` (`v_b = 2`),
at every `(x, t)` in the open boundary-dominated sector `{0 < t, 0 < x < 3 t / 2}` (which has
infinite 2D Lebesgue measure), the unique minimizer is `y = 0, τ_1 = 0, τ_2 = t - x / 2 > 0`, so
`variationalSlope = x / (t - τ_2) = 2 ≠ x / t = x / (t - τ_1)`. -/
theorem not_literal_swapped_exit_index_e3_13 :
    let k : ℝ := 1
    let j : ℕ := 2
    let u₀ : ℝ → ℝ := fun _ ↦ 0
    let u_b : ℝ → ℝ := fun _ ↦ 1
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < 3 * p.2 / 2}
    volume S = ⊤ ∧
    ∀ p ∈ S,
      ∃ y τ₁ τ₂ : ℝ, 0 ≤ y ∧
        combinedAction k j u_b p.1 y p.2 + initialPotential k j u₀ y =
          variationalPotential k j u₀ u_b p.1 p.2 ∧
        boundaryMinAction k j u_b p.1 y p.2 < interiorAction p.1 y p.2 ∧
        (τ₁, τ₂) ∈ admissibleBoundaryTimes y p.2 ∧
        boundaryPathAction k j u_b p.1 y p.2 τ₁ τ₂ = boundaryMinAction k j u_b p.1 y p.2 ∧
        variationalSlope k j u₀ u_b p.1 p.2 = p.1 / (p.2 - τ₂) ∧
        p.1 / (p.2 - τ₁) ≠ variationalSlope k j u₀ u_b p.1 p.2 := by
  dsimp only
  set S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < 3 * p.2 / 2}
  refine ⟨?_, ?_⟩
  · -- `S` contains the infinite rectangle `(0, 1] × [2, ∞)` of infinite measure
    have hsub : Ioc (0 : ℝ) 1 ×ˢ Ici (2 : ℝ) ⊆ S := by
      rintro ⟨x, t⟩ ⟨⟨hx0, hx1⟩, ht2⟩
      rw [mem_Ici] at ht2
      dsimp only [S, mem_ofPred_eq] at hx0 hx1 ht2 ⊢
      exact ⟨by linarith, hx0, by linarith⟩
    have hinf : volume (Ioc (0 : ℝ) 1 ×ˢ Ici (2 : ℝ)) = ⊤ := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod,
        Real.volume_Ioc, Real.volume_Ici, sub_zero, ENNReal.ofReal_one, one_mul]
    exact top_unique (hinf ▸ measure_mono hsub)
  · rintro ⟨x, t⟩ ⟨ht, hx, hxt⟩
    have hbed : ∀ s : ℝ, boundaryEnergyDensity 1 2 (fun _ ↦ 1) s = 2 := by
      intro s
      simp_rw [boundaryEnergyDensity_def, posPart_def]
      norm_num
    have hU0 : ∀ y : ℝ, initialPotential 1 2 (fun _ ↦ 0) y = y := by
      intro y
      simp_rw [initialPotential_def]
      simp
    -- Compute `B(x, y, t)` and `U(x, z, t) = 2 z - 2 t` on `{0 < z < 3 t / 2}`
    have hB0 : ∀ z > 0, z < 2 * t →
        boundaryPathAction 1 2 (fun _ ↦ 1) z 0 t 0 (t - z / 2) = 2 * z - 2 * t ∧
        boundaryMinAction 1 2 (fun _ ↦ 1) z 0 t = 2 * z - 2 * t := by
      intro z hz hzt
      have hp_adm : ((0 : ℝ), t - z / 2) ∈ admissibleBoundaryTimes 0 t :=
        ⟨le_rfl, by linarith, by linarith, fun h ↦ (lt_irrefl 0 h).elim⟩
      have hval : boundaryPathAction 1 2 (fun _ ↦ 1) z 0 t 0 (t - z / 2) = 2 * z - 2 * t := by
        simp_rw [boundaryPathAction_def]
        simp only [hbed, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
          zero_pow two_ne_zero, zero_div, add_zero]
        field_simp [hz.ne']
        ring
      refine ⟨hval, le_antisymm ?_ ?_⟩
      · rw [← hval]
        exact csInf_le (bddBelow_boundaryPathAction_admissible continuous_const z le_rfl ht)
          ⟨(0, t - z / 2), hp_adm, rfl⟩
      · refine le_csInf ((admissibleBoundaryTimes_nonempty 0 ht).image _) ?_
        rintro _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁0, hτ₁₂, hτ₂t, _⟩, rfl⟩
        dsimp only at hτ₁0 hτ₁₂ hτ₂t
        simp_rw [boundaryPathAction_def]
        simp only [hbed, intervalIntegral.integral_const, smul_eq_mul,
          zero_pow two_ne_zero, zero_div, add_zero]
        have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
        have hsq : 0 ≤ (z - 2 * (t - τ₂)) ^ 2 / (2 * (t - τ₂)) := by positivity
        have hid_z : -(2 * (τ₂ - τ₁)) + z ^ 2 / (2 * (t - τ₂)) - (2 * z - 2 * t) =
            2 * τ₁ + (z - 2 * (t - τ₂)) ^ 2 / (2 * (t - τ₂)) := by
          field_simp [htτ₂.ne']; ring
        linarith
    have hUz : ∀ z > 0, z < 3 * t / 2 →
        variationalPotential 1 2 (fun _ ↦ 0) (fun _ ↦ 1) z t = 2 * z - 2 * t := by
      intro z hz hzt
      have hzt2 : z < 2 * t := by linarith
      obtain ⟨_, hBz0⟩ := hB0 z hz hzt2
      refine le_antisymm ?_ ?_
      · have hle := variationalPotential_le_of_nonneg (k := 1) (j := 2) (u_b := fun _ ↦ 1)
          (isBoundedIntegrableInitial_const 0) continuous_const hz le_rfl ht
        rw [combinedAction_def, hBz0, hU0 0, add_zero] at hle
        refine le_trans hle (min_le_right _ _)
      · refine le_csInf ((nonempty_Ici (a := (0 : ℝ))).image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_Ici] at hy
        dsimp only
        rw [hU0, combinedAction_def]
        rcases le_total (interiorAction z y t)
            (boundaryMinAction 1 2 (fun _ ↦ 1) z y t) with hle | hge
        · rw [min_eq_left hle, interiorAction_def]
          have hsq : 0 ≤ ((z - y - t) ^ 2 + t * (3 * t - 2 * z)) / (2 * t) := by
            have hnum : 0 ≤ (z - y - t) ^ 2 + t * (3 * t - 2 * z) := by
              have : 0 < 3 * t - 2 * z := by linarith
              nlinarith [sq_nonneg (z - y - t)]
            exact div_nonneg hnum (by positivity)
          have hid_a : (z - y) ^ 2 / (2 * t) + y - (2 * z - 2 * t) =
              ((z - y - t) ^ 2 + t * (3 * t - 2 * z)) / (2 * t) := by
            field_simp [ht.ne']; ring
          linarith
        · rw [min_eq_right hge]
          have hBy_ge : boundaryMinAction 1 2 (fun _ ↦ 1) z 0 t ≤
              boundaryMinAction 1 2 (fun _ ↦ 1) z y t := by
            obtain ⟨τ₁, τ₂, hpy, _, hminy⟩ := exists_minimizer_boundaryMinAction
              (k := 1) (j := 2) (u_b := fun _ ↦ 1) continuous_const hz hy ht
            have ⟨hτ₁0_y, hτ₁₂_y, hτ₂t_y, _⟩ := hpy
            dsimp only at hτ₁0_y hτ₁₂_y hτ₂t_y
            rw [← hminy]
            have hp0 : (τ₁, τ₂) ∈ admissibleBoundaryTimes 0 t :=
              ⟨hτ₁0_y, hτ₁₂_y, hτ₂t_y, fun h ↦ (lt_irrefl 0 h).elim⟩
            have hle0 : boundaryPathAction 1 2 (fun _ ↦ 1) z 0 t τ₁ τ₂ ≤
                boundaryPathAction 1 2 (fun _ ↦ 1) z y t τ₁ τ₂ := by
              simp_rw [boundaryPathAction_def]
              simp only [zero_pow two_ne_zero, zero_div]
              have : 0 ≤ y ^ 2 / (2 * τ₁) := div_nonneg (sq_nonneg y) (by linarith)
              linarith
            exact le_trans (boundaryMinAction_le_of_mem (k := 1) (j := 2) (u_b := fun _ ↦ 1)
              continuous_const z le_rfl ht hp0) hle0
          rw [hBz0] at hBy_ge
          linarith
    obtain ⟨hact_eq, hB0_eq⟩ := hB0 x hx (by linarith)
    have hUx := hUz x hx hxt
    have hBA_strict : boundaryMinAction 1 2 (fun _ ↦ 1) x 0 t < interiorAction x 0 t := by
      rw [hB0_eq, interiorAction_def]
      have hpos_q : 0 < (x - 2 * t) ^ 2 / (2 * t) :=
        div_pos (sq_pos_of_ne_zero (by linarith)) (by positivity)
      have hid_q : (x - 0) ^ 2 / (2 * t) - (2 * x - 2 * t) = (x - 2 * t) ^ 2 / (2 * t) := by
        field_simp [ht.ne']; ring
      linarith
    have hslope_eq : variationalSlope 1 2 (fun _ ↦ 0) (fun _ ↦ 1) x t = 2 := by
      simp_rw [variationalSlope_def]
      have hev : (fun z ↦ variationalPotential 1 2 (fun _ ↦ 0) (fun _ ↦ 1) z t) =ᶠ[𝓝 x]
          fun z ↦ 2 * z - 2 * t := by
        filter_upwards [Ioo_mem_nhds hx hxt] with z ⟨hz1, hz2⟩
        exact hUz z hz1 hz2
      have hd : HasDerivAt (fun z : ℝ ↦ 2 * z - 2 * t) 2 x := by
        simpa using ((hasDerivAt_id' x).const_mul 2).sub_const (2 * t)
      exact (hd.congr_of_eventuallyEq hev).deriv
    refine ⟨0, 0, t - x / 2, le_rfl, ?_, hBA_strict,
      ⟨le_rfl, by linarith, by linarith, fun h ↦ (lt_irrefl 0 h).elim⟩,
      hact_eq.trans hB0_eq.symm, ?_, ?_⟩
    · rw [combinedAction_def, min_eq_right hBA_strict.le, hB0_eq, hU0 0, add_zero, hUx]
    · rw [hslope_eq]
      field_simp [hx.ne']
      ring
    · rw [hslope_eq, sub_zero]
      intro h2
      have := (div_eq_iff ht.ne').mp h2
      linarith

/-- **Counterexample 3B (`A = B` on an open rarefaction cone of infinite 2D Lebesgue measure,
`main.tex`, lines 668–670)**: for `k = 1, j = 2, u_0 ≡ 1` (`v_0 = 2`) and `u_b ≡ -1` (`v_b = 0`),
on the open rarefaction cone `C = {0 < t, 0 < x < 2 t}` of infinite 2D Lebesgue measure, `y = 0` is
the unique minimizer of `U(x, t)` and `interiorAction x 0 t = boundaryMinAction 1 2 u_b x 0 t =
x^2 / (2 t)`, refuting the claim that `A < B ∨ B < A` holds almost everywhere. -/
theorem rarefaction_cone_interior_eq_boundary_infinite_measure :
    let k : ℝ := 1
    let j : ℕ := 2
    let u₀ : ℝ → ℝ := fun _ ↦ 1
    let u_b : ℝ → ℝ := fun _ ↦ -1
    let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < 2 * p.2}
    volume C = ⊤ ∧
    ∀ p ∈ C,
      (∀ y ≥ 0,
        combinedAction k j u_b p.1 y p.2 + initialPotential k j u₀ y =
          variationalPotential k j u₀ u_b p.1 p.2 ↔ y = 0) ∧
      interiorAction p.1 0 p.2 = boundaryMinAction k j u_b p.1 0 p.2 := by
  dsimp only
  set C : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 < p.1 ∧ p.1 < 2 * p.2}
  refine ⟨?_, ?_⟩
  · have hsub : Ioc (0 : ℝ) 1 ×ˢ Ici (1 : ℝ) ⊆ C := by
      rintro ⟨x, t⟩ ⟨⟨hx0, hx1⟩, ht1⟩
      rw [mem_Ici] at ht1
      dsimp only [C, mem_ofPred_eq] at hx0 hx1 ht1 ⊢
      exact ⟨by linarith, hx0, by linarith⟩
    have hinf : volume (Ioc (0 : ℝ) 1 ×ˢ Ici (1 : ℝ)) = ⊤ := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod,
        Real.volume_Ioc, Real.volume_Ici, sub_zero, ENNReal.ofReal_one, one_mul]
    exact top_unique (hinf ▸ measure_mono hsub)
  · rintro ⟨x, t⟩ ⟨ht, hx, hxt⟩
    have hbed : ∀ s : ℝ, boundaryEnergyDensity 1 2 (fun _ ↦ -1) s = 0 := by
      intro s
      simp_rw [boundaryEnergyDensity_def, posPart_def]
      norm_num
    have hU0 : ∀ y : ℝ, initialPotential 1 2 (fun _ ↦ 1) y = 2 * y := by
      intro y
      simp_rw [initialPotential_def]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hBy_ge_A0 : ∀ y ≥ 0, x ^ 2 / (2 * t) ≤ boundaryMinAction 1 2 (fun _ ↦ -1) x y t := by
      intro y hy
      refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁0, hτ₁₂, hτ₂t, _⟩, rfl⟩
      dsimp only at hτ₁0 hτ₁₂ hτ₂t
      simp_rw [boundaryPathAction_def]
      simp only [hbed, intervalIntegral.integral_const, smul_eq_mul, mul_zero, neg_zero, zero_add]
      have hy_nn : 0 ≤ y ^ 2 / (2 * τ₁) := div_nonneg (sq_nonneg y) (by linarith)
      have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
      have hx_ge : x ^ 2 / (2 * t) ≤ x ^ 2 / (2 * (t - τ₂)) :=
        div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
      linarith
    have hB0_eq : boundaryMinAction 1 2 (fun _ ↦ -1) x 0 t = x ^ 2 / (2 * t) := by
      refine le_antisymm ?_ (hBy_ge_A0 0 le_rfl)
      have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ admissibleBoundaryTimes 0 t :=
        ⟨le_rfl, le_rfl, ht, fun h ↦ (lt_irrefl 0 h).elim⟩
      have hle := boundaryMinAction_le_of_mem (k := 1) (j := 2) (u_b := fun _ ↦ -1)
        continuous_const x le_rfl ht hp0
      simp_rw [boundaryPathAction_def] at hle
      simp only [intervalIntegral.integral_same, neg_zero, zero_pow two_ne_zero,
        zero_div, add_zero, zero_add, sub_zero] at hle
      exact hle
    have hobj_strict : ∀ y > 0, x ^ 2 / (2 * t) <
        combinedAction 1 2 (fun _ ↦ -1) x y t + initialPotential 1 2 (fun _ ↦ 1) y := by
      intro y hy
      rw [hU0, combinedAction_def]
      have h1 : x ^ 2 / (2 * t) < interiorAction x y t + 2 * y := by
        simp_rw [interiorAction_def]
        have hid_y : (x - y) ^ 2 / (2 * t) + 2 * y - x ^ 2 / (2 * t) =
            y * (y + 2 * (2 * t - x)) / (2 * t) := by field_simp [ht.ne']; ring
        have hpos_rhs : 0 < y * (y + 2 * (2 * t - x)) / (2 * t) :=
          div_pos (mul_pos hy (by linarith)) (by positivity)
        linarith
      have h2 : x ^ 2 / (2 * t) < boundaryMinAction 1 2 (fun _ ↦ -1) x y t + 2 * y := by
        linarith [hBy_ge_A0 y hy.le]
      rcases min_cases (interiorAction x y t) (boundaryMinAction 1 2 (fun _ ↦ -1) x y t) with
        ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
    have hobj_0 : combinedAction 1 2 (fun _ ↦ -1) x 0 t +
        initialPotential 1 2 (fun _ ↦ 1) 0 = x ^ 2 / (2 * t) := by
      rw [hU0 0, mul_zero, add_zero, combinedAction_def, hB0_eq, interiorAction_def, sub_zero,
        min_self]
    have hU_eq : variationalPotential 1 2 (fun _ ↦ 1) (fun _ ↦ -1) x t = x ^ 2 / (2 * t) := by
      refine le_antisymm ?_ ?_
      · rw [← hobj_0]
        exact csInf_le (bddBelow_variationalObjective
          (isBoundedIntegrableInitial_const 1) continuous_const hx ht) ⟨0, le_rfl, rfl⟩
      · refine le_csInf ((nonempty_Ici (a := (0 : ℝ))).image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        rcases eq_or_lt_of_le hy with rfl | hypos
        · exact hobj_0.ge
        · exact (hobj_strict y hypos).le
    refine ⟨fun y hy ↦ ?_, by rw [interiorAction_def, sub_zero, hB0_eq]⟩
    rw [hU_eq]
    constructor
    · intro hEq
      rcases eq_or_lt_of_le hy with rfl | hypos
      · rfl
      · linarith [hobj_strict y hypos]
    · rintro rfl
      exact hobj_0

/-- **Counterexample 3C (non-uniqueness of `y(x, t)` on an infinite-measure open set when `B < A`,
`main.tex`, lines 666–668)**: for `k = 1, j = 2, u_b ≡ 1` (`v_b = 2`) and
`u_0(z) = if z ≤ 1 then -3 else 0` (`v_0 = -2` on `[0, 1]`, `1` on `(1, ∞)`), on the open region
`R = {t > 4, 0 < x < 1}` of infinite 2D Lebesgue measure, EVERY `y ∈ [0, 1]` minimizes `U(x, t)`
with identical objective value `2 x - 2 t`! -/
theorem boundary_dominated_minimizer_nonunique_infinite_measure :
    let k : ℝ := 1
    let j : ℕ := 2
    let u₀ : ℝ → ℝ := fun z ↦ if z ≤ 1 then -3 else 0
    let u_b : ℝ → ℝ := fun _ ↦ 1
    let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | 4 < p.2 ∧ 0 < p.1 ∧ p.1 < 1}
    volume R = ⊤ ∧
    ∀ p ∈ R, ∀ y ∈ Icc (0 : ℝ) 1,
      combinedAction k j u_b p.1 y p.2 + initialPotential k j u₀ y =
        variationalPotential k j u₀ u_b p.1 p.2 := by
  dsimp only
  set u₀ : ℝ → ℝ := fun z ↦ if z ≤ 1 then -3 else 0
  set R : Set (ℝ × ℝ) := {p : ℝ × ℝ | 4 < p.2 ∧ 0 < p.1 ∧ p.1 < 1}
  refine ⟨?_, ?_⟩
  · have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioi (4 : ℝ) ⊆ R := by
      rintro ⟨x, t⟩ ⟨⟨hx0, hx1⟩, ht4⟩
      exact ⟨ht4, hx0, hx1⟩
    have hinf : volume (Ioo (0 : ℝ) 1 ×ˢ Ioi (4 : ℝ)) = ⊤ := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod,
        Real.volume_Ioo, Real.volume_Ioi, sub_zero, ENNReal.ofReal_one, one_mul]
    exact top_unique (hinf ▸ measure_mono hsub)
  · rintro ⟨x, t⟩ ⟨ht4, hx0, hx1⟩ y ⟨hy0, hy1⟩
    have ht : 0 < t := by linarith
    have hbed : ∀ s : ℝ, boundaryEnergyDensity 1 2 (fun _ ↦ 1) s = 2 := by
      intro s
      simp_rw [boundaryEnergyDensity_def, posPart_def]
      norm_num
    -- Integrability of piecewise-constant `u₀`
    have hu0_int : IsBoundedIntegrableInitial 3 u₀ := by
      refine ⟨by norm_num, fun a b _ _ ↦ ?_, fun z _ ↦ ?_⟩
      · -- `u₀ = -3 • indicator (Iic 1) 1`, measurable and bounded on `[a, b]`
        have hm : Measurable u₀ :=
          measurable_const.piecewise measurableSet_Iic measurable_const
        refine Measure.integrableOn_of_bounded (M := 3) (by simp : volume (uIoc a b) ≠ ⊤)
          hm.aestronglyMeasurable ?_ |> intervalIntegrable_iff.mpr
        refine ae_of_all _ (fun z ↦ ?_)
        dsimp only [u₀]
        split_ifs <;> norm_num
      · dsimp only [u₀]
        split_ifs <;> norm_num
    -- Formula for `U₀(z)`: `-2 z` on `[0, 1]`, and `z - 3` on `[1, ∞)`
    have hU0_le1 : ∀ z ∈ Icc (0 : ℝ) 1, initialPotential 1 2 u₀ z = -2 * z := by
      intro z ⟨hz0, hz1⟩
      simp_rw [initialPotential_def]
      have hint_eq : (∫ w in (0 : ℝ)..z, u₀ w) = ∫ _ in (0 : ℝ)..z, (-3 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hz0]
        refine ae_of_all _ (fun w hw ↦ ?_)
        dsimp only [u₀]
        simp only [le_trans hw.2 hz1, ↓reduceIte]
      rw [hint_eq, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hU0_ge : ∀ z ≥ 0, -2 * min z 1 ≤ initialPotential 1 2 u₀ z := by
      intro z hz0
      rcases le_or_gt z 1 with hz1 | hz1
      · rw [min_eq_left hz1, hU0_le1 z ⟨hz0, hz1⟩]
      · rw [min_eq_right hz1.le]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hu0_int.2.1 0 1 le_rfl zero_le_one) (hu0_int.2.1 1 z zero_le_one hz1.le)
        have hint2 : (∫ w in (1 : ℝ)..z, u₀ w) = 0 := by
          have heq0 : (∫ w in (1 : ℝ)..z, u₀ w) = ∫ _ in (1 : ℝ)..z, (0 : ℝ) := by
            refine intervalIntegral.integral_congr_ae ?_
            rw [uIoc_of_le hz1.le]
            refine ae_of_all _ (fun w hw ↦ ?_)
            dsimp only [u₀]
            simp only [not_le.mpr hw.1, ↓reduceIte]
          rw [heq0, intervalIntegral.integral_zero]
        have h1 := hU0_le1 1 ⟨zero_le_one, le_rfl⟩
        simp_rw [initialPotential_def] at h1 ⊢
        rw [← hsplit, hint2, add_zero]
        linarith
    -- Lower bound on `boundaryPathAction + U₀(z) ≥ 2 x - 2 t` for ALL `z ≥ 0`
    have hB_lb : ∀ z ≥ 0, 2 * x - 2 * t ≤
        boundaryMinAction 1 2 (fun _ ↦ 1) x z t + initialPotential 1 2 u₀ z := by
      intro z hz0
      have hU0z := hU0_ge z hz0
      suffices 2 * x - 2 * t + 2 * min z 1 ≤ boundaryMinAction 1 2 (fun _ ↦ 1) x z t by linarith
      refine le_csInf ((admissibleBoundaryTimes_nonempty z ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁0, hτ₁₂, hτ₂t, hz_imp⟩, rfl⟩
      dsimp only at hτ₁0 hτ₁₂ hτ₂t hz_imp
      simp_rw [boundaryPathAction_def]
      simp only [hbed, intervalIntegral.integral_const, smul_eq_mul]
      have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
      have hout_ge : 2 * x - 2 * (t - τ₂) ≤ x ^ 2 / (2 * (t - τ₂)) := by
        have hsq : 0 ≤ (x - 2 * (t - τ₂)) ^ 2 / (2 * (t - τ₂)) := by positivity
        have hid_x : x ^ 2 / (2 * (t - τ₂)) - (2 * x - 2 * (t - τ₂)) =
            (x - 2 * (t - τ₂)) ^ 2 / (2 * (t - τ₂)) := by field_simp [htτ₂.ne']; ring
        linarith
      have hin_ge : 2 * min z 1 - 2 * τ₁ ≤ z ^ 2 / (2 * τ₁) := by
        rcases eq_or_lt_of_le hz0 with rfl | hz_pos
        · simp only [min_eq_left zero_le_one, mul_zero, zero_sub, zero_pow two_ne_zero, zero_div]
          linarith
        · have hτ₁_pos : 0 < τ₁ := hz_imp hz_pos
          have hm_le : min z 1 ≤ z := min_le_left _ _
          have hm_nn : 0 ≤ min z 1 := le_min hz0 zero_le_one
          have hmz_sq : (min z 1) ^ 2 ≤ z ^ 2 := sq_le_sq₀ hm_nn hz0 |>.mpr hm_le
          have h1 : (min z 1) ^ 2 / (2 * τ₁) ≤ z ^ 2 / (2 * τ₁) :=
            div_le_div_of_nonneg_right hmz_sq (by positivity)
          have hsq : 0 ≤ (min z 1 - 2 * τ₁) ^ 2 / (2 * τ₁) := by positivity
          have hid_m : (min z 1) ^ 2 / (2 * τ₁) - (2 * min z 1 - 2 * τ₁) =
              (min z 1 - 2 * τ₁) ^ 2 / (2 * τ₁) := by field_simp [hτ₁_pos.ne']; ring
          linarith
      linarith
    -- Lower bound on `interiorAction + U₀(z) > 2 x - 2 t` for ALL `z ≥ 0` (since `t > 4, x < 1`)
    have hA_lb : ∀ z ≥ 0, 2 * x - 2 * t ≤
        interiorAction x z t + initialPotential 1 2 u₀ z := by
      intro z hz0
      have hU0z := hU0_ge z hz0
      simp_rw [interiorAction_def]
      have hm_le1 : min z 1 ≤ 1 := min_le_right _ _
      have hnn : 0 ≤ (x - z) ^ 2 / (2 * t) := by positivity
      linarith
    -- Exact attainment `B(x, y, t) + U₀(y) = 2 x - 2 t` for `y ∈ [0, 1]` at `(y / 2, t - x / 2)`
    have hBy_att : boundaryMinAction 1 2 (fun _ ↦ 1) x y t +
        initialPotential 1 2 u₀ y = 2 * x - 2 * t := by
      refine le_antisymm ?_ (hB_lb y hy0)
      have hp_y : (y / 2, t - x / 2) ∈ admissibleBoundaryTimes y t :=
        ⟨by positivity, by linarith, by linarith, fun hypos ↦ by positivity⟩
      have hle := boundaryMinAction_le_of_mem (k := 1) (j := 2) (u_b := fun _ ↦ 1)
        continuous_const x hy0 ht hp_y
      rw [hU0_le1 y ⟨hy0, hy1⟩]
      have hact_y : boundaryPathAction 1 2 (fun _ ↦ 1) x y t (y / 2) (t - x / 2) =
          2 * x - 2 * t + 2 * y := by
        simp_rw [boundaryPathAction_def]
        simp only [hbed, intervalIntegral.integral_const, smul_eq_mul]
        rcases eq_or_lt_of_le hy0 with rfl | hypos
        · simp only [zero_div, sub_zero, zero_pow two_ne_zero, add_zero]
          field_simp [hx0.ne']; ring
        · field_simp [hx0.ne', hypos.ne']; ring
      linarith
    have hobj_y : combinedAction 1 2 (fun _ ↦ 1) x y t + initialPotential 1 2 u₀ y =
        2 * x - 2 * t := by
      rw [combinedAction_def]
      have hAB_y : boundaryMinAction 1 2 (fun _ ↦ 1) x y t ≤ interiorAction x y t := by
        linarith [hA_lb y hy0]
      rw [min_eq_right hAB_y, hBy_att]
    rw [hobj_y]
    symm
    refine le_antisymm ?_ ?_
    · rw [← hobj_y]
      exact csInf_le (bddBelow_variationalObjective hu0_int continuous_const hx0 ht) ⟨y, hy0, rfl⟩
    · refine le_csInf ((nonempty_Ici (a := (0 : ℝ))).image _) ?_
      rintro _ ⟨z, hz0, rfl⟩
      rw [mem_Ici] at hz0
      dsimp only
      rw [combinedAction_def]
      rcases min_cases (interiorAction x z t) (boundaryMinAction 1 2 (fun _ ↦ 1) x z t) with
        ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hA_lb z hz0
      · rw [heq]; exact hB_lb z hz0

/-- **Counterexample 3D (flipped `≤` sign in the printed BLN condition on `main.tex` line 830)**:
for supersonic outflow `k = 1, j = 2, u_0 ≡ -3, u_b ≡ -3` (`v_0 = v_b = -2 < 0`), the exact
solution is the constant state `u(x, t) ≡ -3` (`v(0+, t) = -2`), which satisfies the repaired BLN
condition (`(-2)^2 = 4 ≥ 0 = (v_b^+)^2`) and the BLN set `(-∞, 0]` on line 720, but VIOLATES the
literal printed inequality `(-2)^2 ≤ 0` on line 830! -/
theorem not_literal_printed_bln_boundary :
    let k : ℝ := 1
    let j : ℕ := 2
    let u₀ : ℝ → ℝ := fun _ ↦ -3
    let u_b : ℝ → ℝ := fun _ ↦ -3
    (∀ x > 0, ∀ t > 0, variationalVelocity k j u₀ u_b x t = -3) ∧
    IsRepairedBLNBoundaryCondition k j (-3) (-3) ∧
    ¬ IsLiteralPrintedBLNBoundaryCondition k j (-3) (-3) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t ht
    have hbed : ∀ s : ℝ, boundaryEnergyDensity 1 2 (fun _ ↦ -3) s = 0 := by
      intro s; simp_rw [boundaryEnergyDensity_def, posPart_def]; norm_num
    have hU0 : ∀ y : ℝ, initialPotential 1 2 (fun _ ↦ -3) y = -2 * y := by
      intro y; simp_rw [initialPotential_def]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hUz : ∀ z > 0, variationalPotential 1 2 (fun _ ↦ -3) (fun _ ↦ -3) z t =
        -2 * z - 2 * t := by
      intro z hz
      refine le_antisymm ?_ ?_
      · have hle := variationalPotential_le_of_nonneg (k := 1) (j := 2) (u_b := fun _ ↦ -3)
          (isBoundedIntegrableInitial_const (-3)) continuous_const hz
          (by positivity : 0 ≤ z + 2 * t) ht
        rw [hU0 (z + 2 * t), combinedAction_def] at hle
        have hA : interiorAction z (z + 2 * t) t = 2 * t := by
          simp_rw [interiorAction_def]; field_simp [ht.ne']; ring
        have hmin_le : min (interiorAction z (z + 2 * t) t)
            (boundaryMinAction 1 2 (fun _ ↦ -3) z (z + 2 * t) t) ≤ 2 * t :=
          le_trans (min_le_left _ _) hA.le
        linarith
      · refine le_csInf ((nonempty_Ici (a := (0 : ℝ))).image _) ?_
        rintro _ ⟨y, hy, rfl⟩
        rw [mem_Ici] at hy
        dsimp only
        rw [hU0 y, combinedAction_def]
        have hA_ge : -2 * z - 2 * t ≤ interiorAction z y t + (-2 * y) := by
          simp_rw [interiorAction_def]
          have hsq : 0 ≤ (z + 2 * t - y) ^ 2 / (2 * t) := by positivity
          have hid_z : (z - y) ^ 2 / (2 * t) + -2 * y - (-2 * z - 2 * t) =
              (z + 2 * t - y) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
          linarith
        have hB_ge : -2 * z - 2 * t ≤ boundaryMinAction 1 2 (fun _ ↦ -3) z y t + (-2 * y) := by
          suffices -2 * z - 2 * t + 2 * y ≤ boundaryMinAction 1 2 (fun _ ↦ -3) z y t by linarith
          refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
          rintro _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁0, hτ₁₂, hτ₂t, hy_imp⟩, rfl⟩
          dsimp only at hτ₁0 hτ₁₂ hτ₂t hy_imp
          simp_rw [boundaryPathAction_def]
          simp only [hbed, intervalIntegral.integral_const, smul_eq_mul, mul_zero, neg_zero,
            zero_add]
          have hx_nn : 0 ≤ z ^ 2 / (2 * (t - τ₂)) :=
            div_nonneg (sq_nonneg _) (by linarith)
          rcases eq_or_lt_of_le hy with rfl | hypos
          · simp only [mul_zero, add_zero, zero_pow two_ne_zero, zero_div]
            linarith
          · have hτ₁_pos : 0 < τ₁ := hy_imp hypos
            have hτ₁_le : τ₁ ≤ t := le_trans hτ₁₂ hτ₂t.le
            have hy_ge : 2 * y - 2 * t ≤ y ^ 2 / (2 * τ₁) := by
              have h1 : y ^ 2 / (2 * t) ≤ y ^ 2 / (2 * τ₁) :=
                div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
              have hsq : 0 ≤ (y - 2 * t) ^ 2 / (2 * t) := by positivity
              have hid_y : y ^ 2 / (2 * t) - (2 * y - 2 * t) = (y - 2 * t) ^ 2 / (2 * t) := by
                field_simp [ht.ne']; ring
              linarith
            linarith
        rcases min_cases (interiorAction z y t) (boundaryMinAction 1 2 (fun _ ↦ -3) z y t) with
          ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
    simp_rw [variationalVelocity_def, variationalSlope_def]
    have hev : (fun z ↦ variationalPotential 1 2 (fun _ ↦ -3) (fun _ ↦ -3) z t) =ᶠ[𝓝 x]
        fun z ↦ -2 * z - 2 * t := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      exact hUz z hz
    have hd : HasDerivAt (fun z : ℝ ↦ -2 * z - 2 * t) (-2) x := by
      simpa using ((hasDerivAt_id' x).const_mul (-2)).sub_const (2 * t)
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    norm_num
  · simp_rw [isRepairedBLNBoundaryCondition_def, posPart_def]
    norm_num
  · simp_rw [isLiteralPrintedBLNBoundaryCondition_def, posPart_def]
    norm_num

end Papers.arxiv_2408_08748
