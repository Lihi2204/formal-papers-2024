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

public import Papers.arxiv_2408_08748.Section3HeatDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 (Part III-B1): Discrete Action Bounds and Regularity of `discreteActionStep`

This module establishes the closed-form equivalence, coercivity, lower bounds, compact minimizer
existence, Lipschitz continuity, and `#4821` boundedness-below guards for `discreteActionStep`
and `variationalPotential`:

1. `constBoundaryMinAction_eq_boundaryMinAction`, `constCombinedAction_coercive`,
   `discreteActionStep_lower_bound`, and `discreteActionStep_bddBelow_and_lip`.
2. `bddBelow_variationalObjective_nonneg`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-! ### 1. Constant-boundary action equivalence, coercivity, and `discreteActionStep` regularity -/

theorem sq_add_div_le {a b r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 < r₂)
    (hb : b ≠ 0 → 0 < r₁) :
    (a + b) ^ 2 / (2 * (r₁ + r₂)) ≤ b ^ 2 / (2 * r₁) + a ^ 2 / (2 * r₂) := by
  by_cases hb0 : b = 0
  · subst hb0; simp only [add_zero, zero_pow two_ne_zero, zero_div, zero_add]
    exact div_le_div_of_nonneg_left (sq_nonneg a) (by positivity) (by linarith)
  · have hr₁_pos : 0 < r₁ := hb hb0
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (b * r₂ - a * r₁)]

theorem constBoundaryMinAction_eq_posPart {β x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    constBoundaryMinAction β x y t =
      posPart β * (x + y) - (posPart β) ^ 2 * t / 2 +
        (posPart (x + y - posPart β * t)) ^ 2 / (2 * t) := by
  rw [constBoundaryMinAction_def]
  by_cases hβ : 0 < β
  · rw [posPart_of_nonneg hβ.le]
    by_cases hlt : x + y < β * t
    · simp only [hβ, hlt, and_self, ↓reduceIte, posPart_of_nonpos (by linarith : x + y - β * t ≤ 0)]
      ring
    · have hge : β * t ≤ x + y := not_lt.mp hlt
      simp only [hβ, hlt, and_false, ↓reduceIte, posPart_of_nonneg (by linarith : 0 ≤
        x + y - β * t)]
      field_simp [ht.ne']; ring
  · simp only [hβ, false_and, ↓reduceIte, posPart_of_nonpos (not_lt.mp hβ),
      posPart_of_nonneg (by linarith : 0 ≤ x + y - 0 * t)]
    ring

private lemma continuousOn_constCombinedAction_y (β x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    ContinuousOn (fun y ↦ constCombinedAction β x y t) (Ici 0) := by
  have hA : ContinuousOn (fun y ↦ interiorAction x y t) (Ici 0) := by
    simp_rw [interiorAction_def]
    exact ((continuousOn_const.fun_sub continuousOn_id).pow 2).div_const (2 * t)
  have hB : ContinuousOn (fun y ↦ constBoundaryMinAction β x y t) (Ici 0) := by
    have hcont : Continuous (fun y : ℝ ↦
        posPart β * (x + y) - (posPart β) ^ 2 * t / 2 +
          (posPart (x + y - posPart β * t)) ^ 2 / (2 * t)) :=
      ((continuous_const.mul (continuous_const.add continuous_id)).sub continuous_const).add
        (((posPart_lipschitz.continuous.comp
          ((continuous_const.add continuous_id).sub continuous_const)).pow 2).div_const (2 * t))
    exact hcont.continuousOn.congr (fun y hy ↦ constBoundaryMinAction_eq_posPart hx hy ht)
  simp_rw [constCombinedAction_def]
  exact hA.inf hB

private lemma div_add_eps_le {z ε β : ℝ} (hz : 0 ≤ z) (hε : 0 < ε) (hβ : 0 < β) :
    z ^ 2 / (2 * ((z + ε) / β)) ≤ β * z / 2 := by
  have hpos : 0 < z + ε := by linarith
  rw [show z ^ 2 / (2 * ((z + ε) / β)) = β * (z ^ 2 / (z + ε)) / 2 by
    field_simp [hβ.ne', hpos.ne']]
  nlinarith [hβ, (div_le_iff₀ hpos).mpr (by nlinarith : z ^ 2 ≤ z * (z + ε))]

private lemma div_scaled_le {z ε t S : ℝ} (hz : 0 ≤ z) (hε : 0 < ε) (ht : 0 < t) (hS : 0 < S) :
    z ^ 2 / (2 * (t * (z + ε) / S)) ≤ S * z / (2 * t) := by
  have hpos : 0 < z + ε := by linarith
  rw [show z ^ 2 / (2 * (t * (z + ε) / S)) = S * (z ^ 2 / (z + ε)) / (2 * t) by
    field_simp [ht.ne', hpos.ne', hS.ne']]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ hpos).mpr (by nlinarith)) hS.le) (by positivity)

/-- Equivalence between `boundaryMinAction` for constant boundary data `u_b ≡ u_b_val` and the
closed-form `constBoundaryMinAction (shiftedBurgersVel k j u_b_val) x y t`. -/
theorem constBoundaryMinAction_eq_boundaryMinAction {k : ℝ} {j : ℕ} (u_b_val : ℝ)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    boundaryMinAction k j (fun _ ↦ u_b_val) x y t =
      constBoundaryMinAction (shiftedBurgersVel k j u_b_val) x y t := by
  set β := shiftedBurgersVel k j u_b_val
  set b := posPart β
  have hub_const : Continuous (fun _ : ℝ ↦ u_b_val) := continuous_const
  have hdens : ∀ s : ℝ, boundaryEnergyDensity k j (fun _ ↦ u_b_val) s = b ^ 2 / 2 := fun _ ↦ by
    rw [boundaryEnergyDensity_def, ← shiftedBurgersVel_eq_add_sign]
  have hact_eq : ∀ τ₁ τ₂ : ℝ, boundaryPathAction k j (fun _ ↦ u_b_val) x y t τ₁ τ₂ =
      -(b ^ 2 / 2) * (τ₂ - τ₁) + y ^ 2 / (2 * τ₁) + x ^ 2 / (2 * (t - τ₂)) := fun τ₁ τ₂ ↦ by
    simp_rw [boundaryPathAction_def, hdens, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hlower_r : ∀ τ₁ τ₂ : ℝ, (τ₁, τ₂) ∈ admissibleBoundaryTimes y t →
      -(b ^ 2 / 2) * (t - (τ₁ + (t - τ₂))) + (x + y) ^ 2 / (2 * (τ₁ + (t - τ₂))) ≤
        boundaryPathAction k j (fun _ ↦ u_b_val) x y t τ₁ τ₂ := fun τ₁ τ₂ hp ↦ by
    have hdiv := sq_add_div_le (a := x) (b := y) hp.1 (sub_pos.mpr hp.2.2.1)
      (fun hne ↦ hp.2.2.2 (lt_of_le_of_ne hy (Ne.symm hne)))
    rw [hact_eq]; linarith [show τ₂ - τ₁ = t - (τ₁ + (t - τ₂)) by ring]
  rw [constBoundaryMinAction_def]
  by_cases hcase : 0 < β ∧ x + y < β * t
  · obtain ⟨hβ_pos, hxy_lt⟩ := hcase
    simp only [hβ_pos, hxy_lt, and_self, ↓reduceIte]
    have hb_eq : b = β := posPart_of_nonneg hβ_pos.le
    apply le_antisymm
    · by_contra hlt
      set d := boundaryMinAction k j (fun _ ↦ u_b_val) x y t - (β * (x + y) - β ^ 2 * t / 2)
      have hd_pos : 0 < d := sub_pos.mpr (lt_of_not_ge hlt)
      set ε := min ((β * t - (x + y)) / 4) (d / (2 * β))
      have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
      set τ₁ := (y + ε) / β; set τ₂ := t - (x + ε) / β
      have hτ₁₂ : τ₁ ≤ τ₂ := by
        dsimp [τ₁, τ₂]; rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hβ_pos]
        linarith [min_le_left ((β * t - (x + y)) / 4) (d / (2 * β))]
      have hτ₂_lt : τ₂ < t := by dsimp [τ₂]; linarith [show 0 < (x + ε) / β by positivity]
      have hle_min := boundaryMinAction_le_of_mem (k := k) (j := j) hub_const x hy ht
        ⟨by dsimp [τ₁]; positivity, hτ₁₂, hτ₂_lt, fun _ ↦ by dsimp [τ₁]; positivity⟩
      have hy_term := div_add_eps_le hy hε_pos hβ_pos
      have hx_term : x ^ 2 / (2 * (t - τ₂)) ≤ β * x / 2 := by
        rw [show t - τ₂ = (x + ε) / β by dsimp [τ₂]; ring]
        exact div_add_eps_le hx hε_pos hβ_pos
      have hmid : -(b ^ 2 / 2) * (τ₂ - τ₁) = -(β ^ 2 * t / 2) + β * (x + y) / 2 + β * ε := by
        dsimp [τ₁, τ₂]; rw [hb_eq]; field_simp [hβ_pos.ne']; ring
      have hβε : β * ε ≤ d / 2 := by
        have hmin_r : ε ≤ d / (2 * β) := min_le_right _ _
        linarith [(le_div_iff₀ (by positivity : 0 < 2 * β)).mp hmin_r]
      dsimp only [τ₂] at hx_term; dsimp only [d] at hβε
      rw [hact_eq, hmid] at hle_min; linarith
    · refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
      have hlow := hlower_r τ₁ τ₂ hp
      set r := τ₁ + (t - τ₂)
      have hr : 0 < r := add_pos_of_nonneg_of_pos hp.1 (sub_pos.mpr hp.2.2.1)
      have hid : -(b ^ 2 / 2) * (t - r) + (x + y) ^ 2 / (2 * r) -
          (β * (x + y) - β ^ 2 * t / 2) = (β * r - (x + y)) ^ 2 / (2 * r) := by
        rw [hb_eq]; field_simp [hr.ne']; ring
      linarith [show 0 ≤ (β * r - (x + y)) ^ 2 / (2 * r) by positivity]
  · simp only [hcase, ↓reduceIte]
    have hbt : b * t ≤ x + y := by
      dsimp [b]
      by_cases hβ_pos : 0 < β
      · rw [posPart_of_nonneg hβ_pos.le]; exact not_lt.mp fun hlt ↦ hcase ⟨hβ_pos, hlt⟩
      · rw [posPart_of_nonpos (not_lt.mp hβ_pos), zero_mul]; linarith
    apply le_antisymm
    · by_contra hlt
      set d := boundaryMinAction k j (fun _ ↦ u_b_val) x y t - (x + y) ^ 2 / (2 * t)
      have hd_pos : 0 < d := sub_pos.mpr (lt_of_not_ge hlt)
      set ε := t * d / (2 * (x + y + 1))
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      set S := x + y + 2 * ε
      have hS_pos : 0 < S := by dsimp [S]; linarith
      set τ := t * (y + ε) / S
      have hτ_lt : τ < t := by dsimp [τ, S]; rw [div_lt_iff₀ hS_pos]; nlinarith [ht, hx, hε_pos]
      have hle_min := boundaryMinAction_le_of_mem (k := k) (j := j) hub_const x hy ht
        ⟨by dsimp [τ]; positivity, le_rfl, hτ_lt, fun _ ↦ by dsimp [τ]; positivity⟩
      have hy_term := div_scaled_le hy hε_pos ht hS_pos
      have hx_term : x ^ 2 / (2 * (t - τ)) ≤ S * x / (2 * t) := by
        rw [show t - τ = t * (x + ε) / S by dsimp [τ, S]; field_simp [hS_pos.ne']; ring]
        exact div_scaled_le hx hε_pos ht hS_pos
      have hsum : S * y / (2 * t) + S * x / (2 * t) =
          (x + y) ^ 2 / (2 * t) + ε * (x + y) / t := by
        dsimp [S]; field_simp [ht.ne']; ring
      have hε_bnd : ε * (x + y) / t ≤ d / 2 := by
        dsimp [ε]
        rw [show t * d / (2 * (x + y + 1)) * (x + y) / t = d / 2 * ((x + y) / (x + y + 1)) by
          field_simp [ht.ne']]
        nlinarith [hd_pos, (div_le_one (by linarith : 0 < x + y + 1)).mpr
          (by linarith : x + y ≤ x + y + 1)]
      rw [hact_eq, sub_self, mul_zero, zero_add] at hle_min; linarith
    · refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
      have hlow := hlower_r τ₁ τ₂ hp
      set r := τ₁ + (t - τ₂)
      have hr_pos : 0 < r := add_pos_of_nonneg_of_pos hp.1 (sub_pos.mpr hp.2.2.1)
      have hr_le : r ≤ t := by dsimp [r]; linarith [hp.2.1]
      have hid : -(b ^ 2 / 2) * (t - r) + (x + y) ^ 2 / (2 * r) - (x + y) ^ 2 / (2 * t) =
          (t - r) * ((x + y) ^ 2 - b ^ 2 * r * t) / (2 * r * t) := by
        field_simp [hr_pos.ne', ht.ne']; ring
      have hbt2 : b ^ 2 * r * t ≤ (x + y) ^ 2 := by
        have h1 : b ^ 2 * r * t ≤ (b * t) ^ 2 :=
          by nlinarith [mul_le_mul_of_nonneg_left hr_le (mul_nonneg (sq_nonneg b) ht.le)]
        exact le_trans h1 ((sq_le_sq₀ (mul_nonneg (posPart_nonneg β) ht.le) (by linarith)).mpr hbt)
      have hnn : 0 ≤ (t - r) * ((x + y) ^ 2 - b ^ 2 * r * t) / (2 * r * t) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hr_le) (sub_nonneg.mpr hbt2)) (by positivity)
      linarith

/-- Coercivity lower bound for `constCombinedAction`. -/
theorem constCombinedAction_coercive (β : ℝ) {x y t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) :
    min ((x - y) ^ 2 / (2 * t))
      (-((posPart β) ^ 2 / 2) * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t)) ≤
      constCombinedAction β x y t := by
  rw [constCombinedAction_def, interiorAction_def]
  refine min_le_min_left _ ?_
  rw [constBoundaryMinAction_def]
  by_cases hcase : 0 < β ∧ x + y < β * t
  · obtain ⟨hβ_pos, hxy_lt⟩ := hcase
    simp only [hβ_pos, hxy_lt, and_self, ↓reduceIte, posPart_of_nonneg hβ_pos.le]
    have hdiv : y ^ 2 / (2 * t) + x ^ 2 / (2 * t) ≤ β * (x + y) := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hx hy, mul_nonneg (by linarith : 0 ≤ x + y)
        (by linarith : 0 ≤ β * t - (x + y)),
        mul_nonneg hβ_pos.le (mul_nonneg ht.le (add_nonneg hx hy))]
    linarith
  · simp only [hcase, ↓reduceIte]
    have h1 : y ^ 2 / (2 * t) + x ^ 2 / (2 * t) ≤ (x + y) ^ 2 / (2 * t) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hx hy])
        (by positivity)
    linarith [show 0 ≤ (posPart β) ^ 2 / 2 * t by positivity]

theorem discreteActionStep_pointwise_lower {β Δt L₀ C₀ : ℝ} (hΔt : 0 < Δt) (hL₀ : 0 ≤ L₀)
    {U_prev : ℝ → ℝ} (hLow : ∀ y ≥ 0, -C₀ - L₀ * y ≤ U_prev y)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    -(C₀ + (posPart β) ^ 2 * Δt / 2 + L₀ ^ 2 * Δt / 2) -
        (max L₀ (posPart β)) * x ≤ constCombinedAction β x y Δt + U_prev y := by
  have hcoerc := constCombinedAction_coercive β hx hy hΔt
  have hyLow := hLow y hy
  set M := max L₀ (posPart β); have hL_le : L₀ ≤ M := le_max_left _ _
  have hsq1 : -L₀ ^ 2 * Δt / 2 - L₀ * x ≤ (x - y) ^ 2 / (2 * Δt) - L₀ * y := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (x - y + L₀ * Δt)]
  have hsq2 : -L₀ ^ 2 * Δt / 2 ≤ y ^ 2 / (2 * Δt) - L₀ * y := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (y - L₀ * Δt)]
  rcases le_total ((x - y) ^ 2 / (2 * Δt))
      (-((posPart β) ^ 2 / 2) * Δt + y ^ 2 / (2 * Δt) + x ^ 2 / (2 * Δt)) with h | h
  · rw [min_eq_left h] at hcoerc
    linarith [show 0 ≤ (posPart β) ^ 2 * Δt / 2 by positivity, mul_le_mul_of_nonneg_right hL_le hx]
  · rw [min_eq_right h] at hcoerc
    linarith [show 0 ≤ x ^ 2 / (2 * Δt) by positivity, mul_nonneg (le_trans hL₀ hL_le) hx]

/-- Lower linear-growth bound for `discreteActionStep`. -/
theorem discreteActionStep_lower_bound {β Δt L₀ C₀ : ℝ} (hΔt : 0 < Δt) (hL₀ : 0 ≤ L₀)
    {U_prev : ℝ → ℝ} (hLow : ∀ y ≥ 0, -C₀ - L₀ * y ≤ U_prev y) :
    ∀ x ≥ 0,
      -(C₀ + (posPart β) ^ 2 * Δt / 2 + L₀ ^ 2 * Δt / 2) -
        (max L₀ (posPart β)) * x ≤ discreteActionStep β Δt U_prev x := by
  intro x hx
  rw [discreteActionStep_def]
  refine le_csInf (nonempty_Ici.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact discreteActionStep_pointwise_lower hΔt hL₀ hLow hx hy

theorem exists_minimizer_discreteActionStep_in_Icc (β : ℝ) {Δt L₀ C₀ R : ℝ}
    (hΔt : 0 < Δt) (hL₀ : 0 ≤ L₀) {U_prev : ℝ → ℝ}
    (hLip : ∀ y₁ ≥ 0, ∀ y₂ ≥ 0, |U_prev y₁ - U_prev y₂| ≤ L₀ * |y₁ - y₂|)
    (hLow : ∀ y ≥ 0, -C₀ - L₀ * y ≤ U_prev y) (hR : 0 ≤ R) :
    ∃ R' ≥ R + 1, ∀ x ∈ Icc 0 R, ∃ y ∈ Icc 0 R',
      constCombinedAction β x y Δt + U_prev y = discreteActionStep β Δt U_prev x := by
  set K₀ := (|U_prev 0| + L₀ * R) + |C₀| + (posPart β) ^ 2 * Δt / 2 + 1
  set S := L₀ * Δt + Real.sqrt (2 * Δt * (K₀ + L₀ * R + L₀ ^ 2 * Δt / 2)) + 1
  have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
  have hS_ge1 : 1 ≤ S := by
    dsimp [S]; linarith [mul_nonneg hL₀ hΔt.le,
      Real.sqrt_nonneg (2 * Δt * (K₀ + L₀ * R + L₀ ^ 2 * Δt / 2))]
  set R' := R + S
  refine ⟨R', by linarith, fun x ⟨hx0, hxR⟩ ↦ ?_⟩
  have hcont_U : ContinuousOn U_prev (Ici 0) := by
    rw [Metric.continuousOn_iff]; intro y₁ hy₁ ε hε
    have hpos : 0 < L₀ + 1 := by linarith
    refine ⟨ε / (L₀ + 1), div_pos hε hpos, fun y₂ hy₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    nlinarith [hLip y₂ hy₂ y₁ hy₁, (lt_div_iff₀' hpos).mp hdist, abs_nonneg (y₂ - y₁)]
  have hcont_obj : ContinuousOn (fun y ↦ constCombinedAction β x y Δt + U_prev y) (Icc 0 R') :=
    ((continuousOn_constCombinedAction_y β x Δt hx0 hΔt).add hcont_U).mono Icc_subset_Ici_self
  have hx_mem : x ∈ Icc 0 R' := ⟨hx0, by linarith⟩
  obtain ⟨y_s, hy_s_mem, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx_mem⟩ hcont_obj
  refine ⟨y_s, hy_s_mem, le_antisymm ?_ ?_⟩
  · rw [discreteActionStep_def]
    refine le_csInf (nonempty_Ici.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyR' : y ≤ R'
    · exact hmin ⟨hy, hyR'⟩
    · have hgt : R' < y := not_le.mp hyR'
      have hUx_le : U_prev x ≤ |U_prev 0| + L₀ * R := by
        have h1 := hLip x hx0 0 (le_refl 0)
        rw [sub_zero, abs_of_nonneg hx0] at h1
        linarith [(abs_le.mp h1).2, mul_le_mul_of_nonneg_left hxR hL₀, le_abs_self (U_prev 0)]
      have hQ_ref : constCombinedAction β x x Δt + U_prev x ≤ U_prev x := by
        rw [constCombinedAction_def, interiorAction_def, sub_self, zero_pow two_ne_zero, zero_div]
        linarith [min_le_left (0 : ℝ) (constBoundaryMinAction β x x Δt)]
      have hrad_nn : 0 ≤ 2 * Δt * (K₀ + L₀ * R + L₀ ^ 2 * Δt / 2) := by positivity
      have h1 : Real.sqrt (2 * Δt * (K₀ + L₀ * R + L₀ ^ 2 * Δt / 2)) < (y - x) - L₀ * Δt := by
        dsimp [R', S] at hgt; linarith
      have h2 : Real.sqrt (2 * Δt * (K₀ + L₀ * R + L₀ ^ 2 * Δt / 2)) < y - L₀ * Δt := by linarith
      have hsq1 : 2 * Δt * (K₀ + L₀ * R + L₀ ^ 2 * Δt / 2) < ((y - x) - L₀ * Δt) ^ 2 := by
        have h := (sq_lt_sq₀ (Real.sqrt_nonneg _)
          (le_of_lt (lt_of_le_of_lt (Real.sqrt_nonneg _) h1))).mpr h1
        rwa [Real.sq_sqrt hrad_nn] at h
      have hsq2 : 2 * Δt * (K₀ + L₀ * R + L₀ ^ 2 * Δt / 2) < (y - L₀ * Δt) ^ 2 := by
        have h := (sq_lt_sq₀ (Real.sqrt_nonneg _)
          (le_of_lt (lt_of_le_of_lt (Real.sqrt_nonneg _) h2))).mpr h2
        rwa [Real.sq_sqrt hrad_nn] at h
      have hA_big : K₀ + L₀ * x < (x - y) ^ 2 / (2 * Δt) - L₀ * (y - x) := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
        have hLx : L₀ * x ≤ L₀ * R := mul_le_mul_of_nonneg_left hxR hL₀
        have hsymm : (x - y) ^ 2 = (y - x) ^ 2 := by ring
        nlinarith
      have hB_big : K₀ < -((posPart β) ^ 2 / 2) * Δt + y ^ 2 / (2 * Δt) + x ^ 2 / (2 * Δt) -
          L₀ * y + (posPart β) ^ 2 * Δt / 2 := by
        have hy2 : K₀ + L₀ * R < y ^ 2 / (2 * Δt) - L₀ * y := by
          rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]; nlinarith
        linarith [show 0 ≤ x ^ 2 / (2 * Δt) by positivity, mul_nonneg hL₀ hR]
      have hyLow := hLow y hy
      have hC0 : -|C₀| ≤ -C₀ := neg_le_neg (le_abs_self C₀)
      have hcoerc := constCombinedAction_coercive β hx0 hy hΔt
      have hmin_gt : U_prev x < constCombinedAction β x y Δt + U_prev y := by
        rcases le_total ((x - y) ^ 2 / (2 * Δt))
            (-((posPart β) ^ 2 / 2) * Δt + y ^ 2 / (2 * Δt) + x ^ 2 / (2 * Δt)) with h | h
        · rw [min_eq_left h] at hcoerc; dsimp [K₀] at hA_big
          linarith [show 0 ≤ (posPart β) ^ 2 * Δt / 2 by positivity]
        · rw [min_eq_right h] at hcoerc; dsimp [K₀] at hB_big; linarith
      have hmx : constCombinedAction β x y_s Δt + U_prev y_s ≤
          constCombinedAction β x x Δt + U_prev x := hmin hx_mem
      linarith
  · rw [discreteActionStep_def]
    refine csInf_le ⟨-(C₀ + (posPart β) ^ 2 * Δt / 2 + L₀ ^ 2 * Δt / 2) -
      (max L₀ (posPart β)) * x, ?_⟩ ⟨y_s, hy_s_mem.1, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact discreteActionStep_pointwise_lower hΔt hL₀ hLow hx0 hy

private lemma discreteActionStep_lip_one_side {β Δt L₀ : ℝ} (hΔt : 0 < Δt) (hL₀ : 0 ≤ L₀)
    {U_prev : ℝ → ℝ}
    (hLip : ∀ y₁ ≥ 0, ∀ y₂ ≥ 0, |U_prev y₁ - U_prev y₂| ≤ L₀ * |y₁ - y₂|)
    (hBdd : ∀ x ≥ 0, BddBelow ((fun y ↦ constCombinedAction β x y Δt + U_prev y) '' Ici 0))
    (hAtt : ∀ x ≥ 0, ∃ y ≥ 0,
      constCombinedAction β x y Δt + U_prev y = discreteActionStep β Δt U_prev x)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    discreteActionStep β Δt U_prev x₁ - discreteActionStep β Δt U_prev x₂ ≤
      (max L₀ (posPart β)) * |x₁ - x₂| := by
  obtain ⟨y₂, hy₂, hmin⟩ := hAtt x₂ hx₂
  set M := max L₀ (posPart β)
  have hL_le : L₀ ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := le_trans hL₀ hL_le
  have hstep_le : ∀ y₁ ≥ 0, discreteActionStep β Δt U_prev x₁ ≤
      constCombinedAction β x₁ y₁ Δt + U_prev y₁ := fun y₁ hy₁ ↦ by
    rw [discreteActionStep_def]; exact csInf_le (hBdd x₁ hx₁) ⟨y₁, hy₁, rfl⟩
  have hQ_le_A : ∀ y₁ : ℝ, constCombinedAction β x₁ y₁ Δt ≤ (x₁ - y₁) ^ 2 / (2 * Δt) := fun y₁ ↦ by
    rw [constCombinedAction_def, interiorAction_def]; exact min_le_left _ _
  have hQ_le_B : ∀ y₁ : ℝ, constCombinedAction β x₁ y₁ Δt ≤ constBoundaryMinAction β x₁ y₁ Δt :=
    fun y₁ ↦ by rw [constCombinedAction_def]; exact min_le_right _ _
  rcases le_or_gt (interiorAction x₂ y₂ Δt) (constBoundaryMinAction β x₂ y₂ Δt) with hAB | hBA
  · have hQ₂ : constCombinedAction β x₂ y₂ Δt = (x₂ - y₂) ^ 2 / (2 * Δt) := by
      rw [constCombinedAction_def, min_eq_left hAB, interiorAction_def]
    by_cases hy_shift : 0 ≤ y₂ + (x₁ - x₂)
    · set y₁ := y₂ + (x₁ - x₂)
      have hU_le : U_prev y₁ - U_prev y₂ ≤ M * |x₁ - x₂| := by
        have h1 := (abs_le.mp (hLip y₁ hy_shift y₂ hy₂)).2
        rw [show |y₁ - y₂| = |x₁ - x₂| by dsimp [y₁]; ring_nf] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right hL_le (abs_nonneg _))
      have hA_eq : (x₁ - y₁) ^ 2 / (2 * Δt) = (x₂ - y₂) ^ 2 / (2 * Δt) := by dsimp [y₁]; ring_nf
      linarith [hstep_le y₁ hy_shift, hQ_le_A y₁]
    · have h0_lt : x₁ < x₂ - y₂ := by linarith [not_le.mp hy_shift]
      have hA_le : (x₁ - 0) ^ 2 / (2 * Δt) ≤ (x₂ - y₂) ^ 2 / (2 * Δt) := by
        rw [sub_zero]; exact div_le_div_of_nonneg_right
          ((sq_le_sq₀ hx₁ (by linarith)).mpr h0_lt.le) (by positivity)
      have hU_le : U_prev 0 - U_prev y₂ ≤ M * |x₁ - x₂| := by
        have h1 := (abs_le.mp (hLip 0 (le_refl 0) y₂ hy₂)).2
        rw [zero_sub, abs_neg, abs_of_nonneg hy₂] at h1
        have h3 : |x₁ - x₂| = x₂ - x₁ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        have h4 : L₀ * y₂ ≤ M * |x₁ - x₂| := by
          rw [h3]; exact mul_le_mul hL_le (by linarith) hy₂ hM_nn
        linarith
      linarith [hstep_le 0 (le_refl 0), hQ_le_A 0]
  · have hcase₂ : 0 < β ∧ x₂ + y₂ < β * Δt := by
      by_contra hnot
      rw [constBoundaryMinAction_def] at hBA; simp only [hnot, ↓reduceIte] at hBA
      rw [interiorAction_def] at hBA
      have hle : (x₂ - y₂) ^ 2 / (2 * Δt) ≤ (x₂ + y₂) ^ 2 / (2 * Δt) :=
        div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hx₂ hy₂]) (by positivity)
      linarith
    obtain ⟨hβ_pos, hxy₂_lt⟩ := hcase₂
    have hβ_le : β ≤ M := by rw [← posPart_of_nonneg hβ_pos.le]; exact le_max_right _ _
    have hQ₂ : constCombinedAction β x₂ y₂ Δt = β * (x₂ + y₂) - β ^ 2 * Δt / 2 := by
      rw [constCombinedAction_def, min_eq_right hBA.le, constBoundaryMinAction_def]
      simp [hβ_pos, hxy₂_lt]
    by_cases hxy₁_lt : x₁ + y₂ < β * Δt
    · have hB₁ : constBoundaryMinAction β x₁ y₂ Δt = β * (x₁ + y₂) - β ^ 2 * Δt / 2 := by
        rw [constBoundaryMinAction_def]; simp [hβ_pos, hxy₁_lt]
      have hdiff : β * (x₁ - x₂) ≤ M * |x₁ - x₂| :=
        le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hβ_pos.le)
          (mul_le_mul_of_nonneg_right hβ_le (abs_nonneg _))
      linarith [hstep_le y₂ hy₂, hQ_le_B y₂]
    · have hxy₁_ge : β * Δt ≤ x₁ + y₂ := not_lt.mp hxy₁_lt
      have hx_lt : x₂ < x₁ := by linarith
      by_cases hx₁_le : x₁ ≤ β * Δt
      · have hsq : (x₁ - y₂) ^ 2 ≤ (β * Δt) ^ 2 := by
          nlinarith [abs_le.mpr ⟨(by linarith : -(β * Δt) ≤ x₁ - y₂),
            (by linarith : x₁ - y₂ ≤ β * Δt)⟩, sq_abs (x₁ - y₂)]
        have h2bt : 2 * (β * Δt) ^ 2 ≤ 2 * (β * Δt) * (x₁ + y₂) := by
          nlinarith [mul_le_mul_of_nonneg_left hxy₁_ge (mul_nonneg hβ_pos.le hΔt.le)]
        have hA_le : (x₁ - y₂) ^ 2 / (2 * Δt) ≤ β * (x₁ + y₂) - β ^ 2 * Δt / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [show (β * (x₁ + y₂) - β ^ 2 * Δt / 2) * (2 * Δt) =
            2 * (β * Δt) * (x₁ + y₂) - (β * Δt) ^ 2 by ring]
        have hdiff : β * (x₁ - x₂) ≤ M * |x₁ - x₂| := by
          rw [abs_of_pos (sub_pos.mpr hx_lt)]
          exact mul_le_mul_of_nonneg_right hβ_le (sub_pos.mpr hx_lt).le
        linarith [hstep_le y₂ hy₂, hQ_le_A y₂]
      · have hx₁_gt : β * Δt < x₁ := not_le.mp hx₁_le
        set y₁ := y₂ + (x₁ - β * Δt)
        have hy₁_nn : 0 ≤ y₁ := by dsimp [y₁]; linarith
        have hU_le : U_prev y₁ - U_prev y₂ ≤ M * (x₁ - β * Δt) := by
          have h1 := (abs_le.mp (hLip y₁ hy₁_nn y₂ hy₂)).2
          rw [show |y₁ - y₂| = x₁ - β * Δt by
            dsimp [y₁]; rw [add_sub_cancel_left, abs_of_pos (sub_pos.mpr hx₁_gt)]] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_right hL_le (sub_pos.mpr hx₁_gt).le)
        have hA_le : (x₁ - y₁) ^ 2 / (2 * Δt) - (β * (x₂ + y₂) - β ^ 2 * Δt / 2) ≤
            M * (β * Δt - x₂) := by
          rw [show x₁ - y₁ = β * Δt - y₂ by dsimp [y₁]; ring]
          have hid : (β * Δt - y₂) ^ 2 / (2 * Δt) - (β * (x₂ + y₂) - β ^ 2 * Δt / 2) =
              β * (β * Δt - x₂) + y₂ * (y₂ - 4 * β * Δt) / (2 * Δt) := by
            field_simp [hΔt.ne']; ring
          have hneg : y₂ * (y₂ - 4 * β * Δt) / (2 * Δt) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hy₂ (by linarith))
              (by positivity)
          linarith [mul_le_mul_of_nonneg_right hβ_le (by linarith : 0 ≤ β * Δt - x₂)]
        have hM_sum : M * (x₁ - β * Δt) + M * (β * Δt - x₂) = M * |x₁ - x₂| := by
          rw [abs_of_pos (sub_pos.mpr hx_lt)]; ring
        linarith [hstep_le y₁ hy₁_nn, hQ_le_A y₁]

/-- Boundedness below, attainment, and Lipschitz continuity of `discreteActionStep`. -/
theorem discreteActionStep_bddBelow_and_lip {β Δt L₀ C₀ : ℝ} (hΔt : 0 < Δt) (hL₀ : 0 ≤ L₀)
    {U_prev : ℝ → ℝ}
    (hLip : ∀ y₁ ≥ 0, ∀ y₂ ≥ 0, |U_prev y₁ - U_prev y₂| ≤ L₀ * |y₁ - y₂|)
    (hLow : ∀ y ≥ 0, -C₀ - L₀ * y ≤ U_prev y) :
    (∀ x ≥ 0, BddBelow ((fun y ↦ constCombinedAction β x y Δt + U_prev y) '' Ici 0)) ∧
    (∀ x ≥ 0, ∃ y ≥ 0,
      constCombinedAction β x y Δt + U_prev y = discreteActionStep β Δt U_prev x) ∧
    (∀ x₁ ≥ 0, ∀ x₂ ≥ 0,
      |discreteActionStep β Δt U_prev x₁ - discreteActionStep β Δt U_prev x₂| ≤
        (max L₀ (posPart β)) * |x₁ - x₂|) := by
  have hBdd : ∀ x ≥ 0, BddBelow ((fun y ↦ constCombinedAction β x y Δt + U_prev y) '' Ici 0) :=
    fun x hx ↦ ⟨-(C₀ + (posPart β) ^ 2 * Δt / 2 + L₀ ^ 2 * Δt / 2) - (max L₀ (posPart β)) * x,
      by rintro _ ⟨y, hy, rfl⟩; exact discreteActionStep_pointwise_lower hΔt hL₀ hLow hx hy⟩
  have hAtt : ∀ x ≥ 0, ∃ y ≥ 0,
      constCombinedAction β x y Δt + U_prev y = discreteActionStep β Δt U_prev x := fun x hx ↦ by
    obtain ⟨R', _, hR'⟩ := exists_minimizer_discreteActionStep_in_Icc β hΔt hL₀ hLip hLow hx
    obtain ⟨y, hy_mem, hy_eq⟩ := hR' x ⟨hx, le_rfl⟩
    exact ⟨y, hy_mem.1, hy_eq⟩
  refine ⟨hBdd, hAtt, fun x₁ hx₁ x₂ hx₂ ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have hrev := discreteActionStep_lip_one_side hΔt hL₀ hLip hBdd hAtt hx₂ hx₁
    rw [abs_sub_comm x₂ x₁] at hrev; linarith
  · exact discreteActionStep_lip_one_side hΔt hL₀ hLip hBdd hAtt hx₁ hx₂

/-- Explicit `#4821` `BddBelow` guard for `variationalPotential` valid for all `x ≥ 0`. -/
theorem bddBelow_variationalObjective_nonneg {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    BddBelow
      ((fun y : ℝ ↦ combinedAction k j u_b x y t + initialPotential k j u₀ y) '' Ici 0) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
      (continuous_boundaryEnergyDensity (k := k) (j := j) hub).continuousOn
    set C_b := boundaryEnergyDensity k j u_b s₀
    set L₀ := M₀ + |k|
    refine ⟨-C_b * t - L₀ ^ 2 * t / 2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hB_ge : -C_b * t + y ^ 2 / (2 * t) ≤ boundaryMinAction k j u_b 0 y t := by
      refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
      linarith [boundaryPathAction_ge_of_bound (x := 0) hub hy ht (fun s hs ↦ hs₀ hs) hp,
        show (0 : ℝ) ^ 2 / (2 * t) = 0 by ring]
    have hC_nn : 0 ≤ C_b * t :=
      mul_nonneg (le_trans (boundaryEnergyDensity_nonneg k j u_b 0) (hs₀ ⟨le_refl 0, ht.le⟩)) ht.le
    have hQ_ge : -C_b * t + y ^ 2 / (2 * t) ≤ combinedAction k j u_b 0 y t := by
      rw [combinedAction_def]
      exact le_min (by rw [interiorAction_def, zero_sub, neg_sq]; linarith) hB_ge
    have hU0_ge : -L₀ * y ≤ initialPotential k j u₀ y := by
      have habs := abs_initialPotential_sub_le (k := k) (j := j) hu₀ (le_refl 0) hy
      rw [show initialPotential k j u₀ 0 = 0 by simp [initialPotential_def], sub_zero, sub_zero,
        abs_of_nonneg hy] at habs
      linarith [(abs_le.mp habs).1]
    have hsq : -L₀ ^ 2 * t / 2 ≤ y ^ 2 / (2 * t) - L₀ * y := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (y - L₀ * t)]
    linarith
  · exact bddBelow_variationalObjective hu₀ hub hx_pos ht

end Papers.arxiv_2408_08748
