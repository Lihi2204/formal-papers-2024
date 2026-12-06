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

public import Papers.arxiv_2408_08748.Section3ErrataWitnesses

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 (Part I): Explicit Variational Potential and Repaired Formulas for Riemann Data

This module formalizes the exact variational minimization in Section 4 (`main.tex`, lines 839–911,
913–1056) when `(u_0, σ_0)` and `(u_b, σ_b)` are constant states on the `c`-level set of the `j`-th
Riemann invariant:

1. **Unified closed-form potential (`variationalPotential_const_eq_min`)**:
   With `\bar{u}_0 = u_0 - (-1)^{j+1} k` and `\bar{u}_b = u_b - (-1)^{j+1} k`, for ALL
   `(\bar{u}_0, \bar{u}_b) ∈ ℝ × ℝ` and ALL `(x, t) ∈ quarterPlane`,
   `U(x, t) = min (riemannAmin \bar{u}_0 x t) (riemannB0 \bar{u}_b x t)`.
2. **Repaired sector formulas for Cases 1–6 (plus complementary Case 7: `\bar{u}_b > 0` and
   `\bar{u}_0 + \bar{u}_b ≤ 0`)**:
   Explicit closed-form evaluations of `(variationalVelocity, variationalStress)` across every
   regime of `(\bar{u}_0, \bar{u}_b)`.
3. **Public counterexamples for Section 4 source statement discrepancies (`README.md`
   `## Formalization Notes`)**:
   - Missing `+ (-1)^{j+1} k` shift in `u` and missing `(-1)^{j+1}` sign in `σ` (lines 864–906).
   - Unbarred `u_b t, u_0 t` sector thresholds in Cases 3 & 4 (lines 879–892).
   - Copy-pasted `u_b` instead of `u_0` on `{x > s t}` in Case 6 (line 904).
   - Flipped `x > \bar{u}_0 t` vs. `x < \bar{u}_0 t` in `U(x, t)` on lines 1044–1045.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-! ### 4.1 Closed-form `A_min`, `B_0`, and `U(x, t)` for constant Riemann data -/

/-- Exact interior minimum `A_min(x, t) = min_{y ≥ 0} ((x - y)^2 / (2 t) + \bar{u}_0 y)`
(`main.tex`, lines 940–945, 985–987, 997–999, 1038–1040, 1050). -/
@[expose] def riemannAmin (u₀_bar x t : ℝ) : ℝ :=
  if u₀_bar * t ≤ x then u₀_bar * x - u₀_bar ^ 2 * t / 2 else x ^ 2 / (2 * t)

theorem riemannAmin_def (u₀_bar x t : ℝ) :
    riemannAmin u₀_bar x t =
      if u₀_bar * t ≤ x then u₀_bar * x - u₀_bar ^ 2 * t / 2 else x ^ 2 / (2 * t) :=
  rfl

/-- Exact boundary-origin minimum `B_0(x, t) = min_{0 ≤ τ_2 < t} (-\bar{u}_b^{+ 2} τ_2 / 2 +
x^2 / (2 (t - τ_2)))` (`main.tex`, lines 932–936, 952, 969, 981, 1003–1005, 1036). -/
@[expose] def riemannB0 (u_b_bar x t : ℝ) : ℝ :=
  if 0 < u_b_bar ∧ x < u_b_bar * t then u_b_bar * x - u_b_bar ^ 2 * t / 2 else x ^ 2 / (2 * t)

theorem riemannB0_def (u_b_bar x t : ℝ) :
    riemannB0 u_b_bar x t =
      if 0 < u_b_bar ∧ x < u_b_bar * t then u_b_bar * x - u_b_bar ^ 2 * t / 2
      else x ^ 2 / (2 * t) :=
  rfl

/-- Rankine–Hugoniot shock speed `s = (u_0 + u_b) / 2 - (-1)^{j+1} k = (\bar{u}_0 + \bar{u}_b) / 2`
in Case 6 (`main.tex`, line 908). -/
@[expose] def riemannShockSpeed (k : ℝ) (j : ℕ) (u₀_val u_b_val : ℝ) : ℝ :=
  (u₀_val + u_b_val) / 2 - (-1 : ℝ) ^ (j + 1) * k

theorem riemannShockSpeed_eq_avg_bar (k : ℝ) (j : ℕ) (u₀_val u_b_val : ℝ) :
    riemannShockSpeed k j u₀_val u_b_val =
      (shiftedBurgersVel k j u₀_val + shiftedBurgersVel k j u_b_val) / 2 := by
  unfold riemannShockSpeed; simp_rw [shiftedBurgersVel_def]
  ring

theorem initialPotential_const_eq (k u₀_val : ℝ) (j : ℕ) (y : ℝ) :
    initialPotential k j (fun _ ↦ u₀_val) y = shiftedBurgersVel k j u₀_val * y := by
  simp_rw [initialPotential_def]
  rw [shiftedBurgersVel_eq_add_sign, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

theorem boundaryEnergyDensity_const_eq (k u_b_val : ℝ) (j : ℕ) (s : ℝ) :
    boundaryEnergyDensity k j (fun _ ↦ u_b_val) s =
      (posPart (shiftedBurgersVel k j u_b_val)) ^ 2 / 2 := by
  simp_rw [boundaryEnergyDensity_def]
  rw [shiftedBurgersVel_eq_add_sign]

/-- For every `u₀_bar ∈ ℝ` and `x > 0, t > 0`, `riemannAmin u₀_bar x t` is attained on `[0, ∞)` at
`y = max (x - u₀_bar * t) 0` and lower-bounds `interiorAction x y t + u₀_bar * y` for `y ≥ 0`. -/
theorem riemannAmin_attained_and_le (u₀_bar : ℝ) {x t : ℝ} (_hx : 0 < x) (ht : 0 < t) :
    let y_opt := max (x - u₀_bar * t) 0
    0 ≤ y_opt ∧
    interiorAction x y_opt t + u₀_bar * y_opt = riemannAmin u₀_bar x t ∧
    ∀ y ≥ 0, riemannAmin u₀_bar x t ≤ interiorAction x y t + u₀_bar * y := by
  dsimp only
  refine ⟨le_max_right _ _, ?_, ?_⟩
  · unfold riemannAmin; simp_rw [interiorAction_def]
    by_cases hle : u₀_bar * t ≤ x
    · simp only [hle, ↓reduceIte, max_eq_left (sub_nonneg.mpr hle)]
      field_simp [ht.ne']
      ring
    · have hgt : x < u₀_bar * t := not_le.mp hle
      simp only [hle, ↓reduceIte, max_eq_right (by linarith : x - u₀_bar * t ≤ 0),
        sub_zero, mul_zero, add_zero]
  · intro y hy
    unfold riemannAmin; simp_rw [interiorAction_def]
    by_cases hle : u₀_bar * t ≤ x
    · simp only [hle, ↓reduceIte]
      have hsq : 0 ≤ (y - (x - u₀_bar * t)) ^ 2 / (2 * t) := by positivity
      have hid_q : (x - y) ^ 2 / (2 * t) + u₀_bar * y -
          (u₀_bar * x - u₀_bar ^ 2 * t / 2) =
          (y - (x - u₀_bar * t)) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
      linarith
    · have hgt : x < u₀_bar * t := not_le.mp hle
      simp only [hle, ↓reduceIte]
      have hid_y : (x - y) ^ 2 / (2 * t) + u₀_bar * y - x ^ 2 / (2 * t) =
          y * (y + 2 * (u₀_bar * t - x)) / (2 * t) := by field_simp [ht.ne']; ring
      have hnn : 0 ≤ y * (y + 2 * (u₀_bar * t - x)) / (2 * t) :=
        div_nonneg (mul_nonneg hy (by linarith)) (by positivity)
      linarith

/-- For `k, u_b_val : ℝ`, `j : ℕ`, and `x > 0, t > 0`, `B(x, 0, t) = riemannB0 u_b_bar x t`. -/
theorem boundaryMinAction_zero_const_eq (k u_b_val : ℝ) (j : ℕ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    boundaryMinAction k j (fun _ ↦ u_b_val) x 0 t =
      riemannB0 (shiftedBurgersVel k j u_b_val) x t := by
  set β := shiftedBurgersVel k j u_b_val
  have hbed : ∀ s : ℝ, boundaryEnergyDensity k j (fun _ ↦ u_b_val) s =
      (posPart β) ^ 2 / 2 := boundaryEnergyDensity_const_eq k u_b_val j
  unfold riemannB0
  by_cases hcond : 0 < β ∧ x < β * t
  · obtain ⟨hβ_pos, hxt⟩ := hcond
    simp only [hβ_pos, hxt, and_self, ↓reduceIte]
    have hp_opt : ((0 : ℝ), t - x / β) ∈ admissibleBoundaryTimes 0 t := by
      have hdiv_lt : x / β < t := (div_lt_iff₀ hβ_pos).mpr (by linarith)
      have hdiv_pos : 0 < x / β := div_pos hx hβ_pos
      dsimp only [admissibleBoundaryTimes_def, mem_ofPred_eq]
      exact ⟨le_rfl, by linarith, by linarith, fun h ↦ (lt_irrefl 0 h).elim⟩
    refine le_antisymm ?_ ?_
    · have hle := boundaryMinAction_le_of_mem (k := k) (j := j) (u_b := fun _ ↦ u_b_val)
        continuous_const x le_rfl ht hp_opt
      simp_rw [boundaryPathAction_def] at hle
      simp only [hbed, posPart_def, max_eq_left hβ_pos.le, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, zero_pow two_ne_zero, zero_div, add_zero] at hle
      have hval : (t - x / β) * (β ^ 2 / 2) = β ^ 2 * t / 2 - β * x / 2 := by
        field_simp [hβ_pos.ne']
      have hout : x ^ 2 / (2 * (t - (t - x / β))) = β * x / 2 := by
        field_simp [hx.ne', hβ_pos.ne']; ring
      linarith
    · refine le_csInf ((admissibleBoundaryTimes_nonempty 0 ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁0, hτ₁₂, hτ₂t, _⟩, rfl⟩
      dsimp only at hτ₁0 hτ₁₂ hτ₂t
      simp_rw [boundaryPathAction_def]
      simp only [hbed, posPart_def, max_eq_left hβ_pos.le, intervalIntegral.integral_const,
        smul_eq_mul, zero_pow two_ne_zero, zero_div, add_zero]
      have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
      have hsq : 0 ≤ (x - β * (t - τ₂)) ^ 2 / (2 * (t - τ₂)) := by positivity
      have hid_x : -((τ₂ - τ₁) * (β ^ 2 / 2)) + x ^ 2 / (2 * (t - τ₂)) -
          (β * x - β ^ 2 * t / 2) =
          β ^ 2 * τ₁ / 2 + (x - β * (t - τ₂)) ^ 2 / (2 * (t - τ₂)) := by
        field_simp [htτ₂.ne']; ring
      have hτ₁_term : 0 ≤ β ^ 2 * τ₁ / 2 := by positivity
      linarith
  · simp only [hcond, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ admissibleBoundaryTimes 0 t :=
        ⟨le_rfl, le_rfl, ht, fun h ↦ (lt_irrefl 0 h).elim⟩
      have hle := boundaryMinAction_le_of_mem (k := k) (j := j) (u_b := fun _ ↦ u_b_val)
        continuous_const x le_rfl ht hp0
      simp_rw [boundaryPathAction_def] at hle
      simp only [intervalIntegral.integral_same, neg_zero, zero_pow two_ne_zero,
        zero_div, add_zero, zero_add, sub_zero] at hle
      exact hle
    · refine le_csInf ((admissibleBoundaryTimes_nonempty 0 ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁0, hτ₁₂, hτ₂t, _⟩, rfl⟩
      dsimp only at hτ₁0 hτ₁₂ hτ₂t
      simp_rw [boundaryPathAction_def]
      simp only [hbed, intervalIntegral.integral_const, smul_eq_mul,
        zero_pow two_ne_zero, zero_div, add_zero]
      have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
      rcases le_or_gt β 0 with hβ_le | hβ_pos
      · simp only [posPart_def, max_eq_right hβ_le, zero_pow two_ne_zero, zero_div, mul_zero,
          neg_zero, zero_add]
        exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
      · have hge_bt : β * t ≤ x := not_lt.mp (fun hlt ↦ hcond ⟨hβ_pos, hlt⟩)
        simp only [posPart_def, max_eq_left hβ_pos.le]
        have hτ₂0 : 0 ≤ τ₂ := le_trans hτ₁0 hτ₁₂
        have hdiff_id : -((τ₂ - τ₁) * (β ^ 2 / 2)) + x ^ 2 / (2 * (t - τ₂)) - x ^ 2 / (2 * t) =
            β ^ 2 * τ₁ / 2 + τ₂ * (x ^ 2 - β ^ 2 * t * (t - τ₂)) / (2 * t * (t - τ₂)) := by
          field_simp [ht.ne', htτ₂.ne']; ring
        have hnum_nn : 0 ≤ x ^ 2 - β ^ 2 * t * (t - τ₂) := by
          have h1 : β ^ 2 * t * (t - τ₂) ≤ (β * t) ^ 2 := by nlinarith
          have h2 : (β * t) ^ 2 ≤ x ^ 2 := sq_le_sq₀ (by positivity) hx.le |>.mpr hge_bt
          linarith
        have hterm2 : 0 ≤ τ₂ * (x ^ 2 - β ^ 2 * t * (t - τ₂)) / (2 * t * (t - τ₂)) :=
          div_nonneg (mul_nonneg hτ₂0 hnum_nn) (by positivity)
        have hterm1 : 0 ≤ β ^ 2 * τ₁ / 2 := by positivity
        linarith

/-- **Unified closed-form potential for constant Riemann data (`main.tex`, lines 914–1055)**:
for ALL `(u₀_val, u_b_val) ∈ ℝ × ℝ` and ALL `(x, t) ∈ quarterPlane`,
`variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
min (riemannAmin u₀_bar x t) (riemannB0 u_b_bar x t)`. -/
theorem variationalPotential_const_eq_min (k u₀_val u_b_val : ℝ) (j : ℕ) {x t : ℝ}
    (hx : 0 < x) (ht : 0 < t) :
    let u₀_bar := shiftedBurgersVel k j u₀_val
    let u_b_bar := shiftedBurgersVel k j u_b_val
    variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
      min (riemannAmin u₀_bar x t) (riemannB0 u_b_bar x t) := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  obtain ⟨hy_opt, hA_att, hA_le⟩ := riemannAmin_attained_and_le α hx ht
  have hB0_eq := boundaryMinAction_zero_const_eq k u_b_val j hx ht
  have hbed : ∀ s : ℝ, boundaryEnergyDensity k j (fun _ ↦ u_b_val) s =
      (posPart β) ^ 2 / 2 := boundaryEnergyDensity_const_eq k u_b_val j
  refine le_antisymm ?_ ?_
  · -- Upper bound by testing `y_opt = max (x - α t) 0` and `y = 0`
    have hle_A : variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t ≤
        riemannAmin α x t := by
      have hcs := variationalPotential_le_of_nonneg (k := k) (j := j) (u_b := fun _ ↦ u_b_val)
        (isBoundedIntegrableInitial_const u₀_val) continuous_const hx hy_opt ht
      rw [initialPotential_const_eq, combinedAction_def] at hcs
      have hca : min (interiorAction x (max (x - α * t) 0) t)
          (boundaryMinAction k j (fun _ ↦ u_b_val) x (max (x - α * t) 0) t) ≤
          interiorAction x (max (x - α * t) 0) t := min_le_left _ _
      linarith
    have hle_B : variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t ≤
        riemannB0 β x t := by
      have hcs := variationalPotential_le_of_nonneg (k := k) (j := j) (u_b := fun _ ↦ u_b_val)
        (isBoundedIntegrableInitial_const u₀_val) continuous_const hx le_rfl ht
      rw [initialPotential_const_eq, mul_zero, add_zero, combinedAction_def, hB0_eq] at hcs
      exact le_trans hcs (min_le_right _ _)
    exact le_min hle_A hle_B
  · -- Lower bound over all `y ≥ 0`
    refine le_csInf ((nonempty_Ici (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_Ici] at hy
    dsimp only
    rw [initialPotential_const_eq, combinedAction_def]
    rcases min_cases (interiorAction x y t)
        (boundaryMinAction k j (fun _ ↦ u_b_val) x y t) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]
      exact le_trans (min_le_left _ _) (hA_le y hy)
    · rw [heq]
      -- Lower-bound `B(x, y, t) + α * y` across all three sign regimes of `(α, β)`
      rcases le_or_gt β 0 with hβ_le | hβ_pos
      · -- When `β ≤ 0`, `B(x, y, t) ≥ A(x, y, t)`
        have hBA_ge : interiorAction x y t ≤
            boundaryMinAction k j (fun _ ↦ u_b_val) x y t := by
          refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
          rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
          have ⟨hτ₁0, hτ₁₂, hτ₂t, hy_imp⟩ := hp
          dsimp only at hτ₁0 hτ₁₂ hτ₂t hy_imp ⊢
          have hdiag := interiorAction_le_boundaryPathAction_diag (k := k) (j := j)
            (u_b := fun _ ↦ u_b_val) hx.le hy ht
            ⟨hτ₁0, le_rfl, lt_of_le_of_lt hτ₁₂ hτ₂t, hy_imp⟩
          refine le_trans hdiag ?_
          simp_rw [boundaryPathAction_def]
          simp only [hbed, posPart_def, max_eq_right hβ_le, zero_pow two_ne_zero, zero_div,
            intervalIntegral.integral_const, smul_eq_mul, mul_zero, neg_zero, zero_add]
          have hx_div : x ^ 2 / (2 * (t - τ₁)) ≤ x ^ 2 / (2 * (t - τ₂)) :=
            div_le_div_of_nonneg_left (sq_nonneg x) (by linarith) (by linarith)
          linarith
        exact le_trans (min_le_left _ _) (le_trans (hA_le y hy) (by linarith))
      · rcases le_or_gt 0 (α + β) with hsum_nn | hsum_neg
        · -- `β > 0` and `α + β ≥ 0`: `B(x, y, t) + α y ≥ B(x, 0, t) = riemannB0 β x t`
          suffices riemannB0 β x t - α * y ≤
              boundaryMinAction k j (fun _ ↦ u_b_val) x y t by
            exact le_trans (min_le_right _ _) (by linarith)
          rw [← hB0_eq]
          refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
          rintro _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁0, hτ₁₂, hτ₂t, hy_imp⟩, rfl⟩
          dsimp only at hτ₁0 hτ₁₂ hτ₂t hy_imp ⊢
          have hp0 : ((0 : ℝ), τ₂) ∈ admissibleBoundaryTimes 0 t :=
            ⟨le_rfl, le_trans hτ₁0 hτ₁₂, hτ₂t, fun h ↦ (lt_irrefl 0 h).elim⟩
          have hB0_le := boundaryMinAction_le_of_mem (k := k) (j := j) (u_b := fun _ ↦ u_b_val)
            continuous_const x le_rfl ht hp0
          simp_rw [boundaryPathAction_def] at hB0_le ⊢
          simp only [hbed, posPart_def, max_eq_left hβ_pos.le, intervalIntegral.integral_const,
            sub_zero, smul_eq_mul, zero_pow two_ne_zero, zero_div, add_zero] at hB0_le ⊢
          rcases eq_or_lt_of_le hy with rfl | hypos
          · simp only [mul_zero, sub_zero, zero_pow two_ne_zero, zero_div, add_zero]
            have : 0 ≤ τ₁ * (β ^ 2 / 2) := by positivity
            linarith
          · have hτ₁_pos : 0 < τ₁ := hy_imp hypos
            have hsq : 0 ≤ (y - β * τ₁) ^ 2 / (2 * τ₁) := by positivity
            have h1 : β * y - β ^ 2 * τ₁ / 2 ≤ y ^ 2 / (2 * τ₁) := by
              have hid2 : y ^ 2 / (2 * τ₁) - (β * y - β ^ 2 * τ₁ / 2) =
                  (y - β * τ₁) ^ 2 / (2 * τ₁) := by field_simp [hτ₁_pos.ne']; ring
              linarith
            have h2 : 0 ≤ (α + β) * y := mul_nonneg hsum_nn hy
            linarith
        · -- `β > 0` and `α + β < 0` (`α < -β < 0`): `B(x, y, t) + α y ≥ riemannAmin α x t`
          have hα_neg : α < 0 := by linarith
          have hAmin_val : riemannAmin α x t = α * x - α ^ 2 * t / 2 := by
            unfold riemannAmin
            have hle : α * t ≤ x := by nlinarith
            simp only [hle, ↓reduceIte]
          suffices (α * x - α ^ 2 * t / 2) - α * y ≤
              boundaryMinAction k j (fun _ ↦ u_b_val) x y t by
            refine le_trans (min_le_left _ _) ?_
            rw [hAmin_val]
            linarith
          refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
          rintro _ ⟨⟨τ₁, τ₂⟩, ⟨hτ₁0, hτ₁₂, hτ₂t, hy_imp⟩, rfl⟩
          dsimp only at hτ₁0 hτ₁₂ hτ₂t hy_imp ⊢
          simp_rw [boundaryPathAction_def]
          simp only [hbed, posPart_def, max_eq_left hβ_pos.le, intervalIntegral.integral_const,
            smul_eq_mul]
          have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
          have hβ_lt_α2 : β ^ 2 ≤ α ^ 2 := by nlinarith
          have hmid : -((τ₂ - τ₁) * (α ^ 2 / 2)) ≤ -((τ₂ - τ₁) * (β ^ 2 / 2)) := by
            nlinarith
          have hout : α * x - α ^ 2 * (t - τ₂) / 2 ≤ x ^ 2 / (2 * (t - τ₂)) := by
            have hsq : 0 ≤ (x - α * (t - τ₂)) ^ 2 / (2 * (t - τ₂)) := by positivity
            have hid_x : x ^ 2 / (2 * (t - τ₂)) - (α * x - α ^ 2 * (t - τ₂) / 2) =
                (x - α * (t - τ₂)) ^ 2 / (2 * (t - τ₂)) := by field_simp [htτ₂.ne']; ring
            linarith
          rcases eq_or_lt_of_le hy with rfl | hypos
          · simp only [mul_zero, sub_zero, zero_pow two_ne_zero, zero_div, add_zero]
            have : 0 ≤ α ^ 2 * τ₁ / 2 := by positivity
            linarith
          · have hτ₁_pos : 0 < τ₁ := hy_imp hypos
            have hin : -α * y - α ^ 2 * τ₁ / 2 ≤ y ^ 2 / (2 * τ₁) := by
              have hsq : 0 ≤ (y + α * τ₁) ^ 2 / (2 * τ₁) := by positivity
              have hid_y : y ^ 2 / (2 * τ₁) - (-α * y - α ^ 2 * τ₁ / 2) =
                  (y + α * τ₁) ^ 2 / (2 * τ₁) := by field_simp [hτ₁_pos.ne']; ring
              linarith
            linarith

/-! ### 4.2 Repaired sector formulas across Cases 1–6 (and Case 7) -/

/-- Helper lemma converting a local affine formula `U(z, t) = m * z + b` on an open spatial
neighborhood of `x` into `(variationalVelocity, variationalStress)`. -/
theorem variationalVelocity_stress_of_potential_eventually_affine
    {k c u₀_val u_b_val m b₀ x t : ℝ} {j : ℕ}
    (hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
      fun z ↦ m * z + b₀) :
    variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = m ∧
    variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
      m + (-1 : ℝ) ^ (j + 1) * k ∧
    variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
      levelSetStress k c j (m + (-1 : ℝ) ^ (j + 1) * k) := by
  have hd : HasDerivAt (fun z : ℝ ↦ m * z + b₀) m x := by
    simpa using ((hasDerivAt_id' x).const_mul m).add_const b₀
  have hp : variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = m :=
    (hd.congr_of_eventuallyEq hev).deriv
  exact ⟨hp, by simp_rw [variationalVelocity_def]; rw [hp],
    by simp_rw [variationalStress_def, variationalVelocity_def]; rw [hp]⟩

/-- **Cases 1, 2, 5, and complementary Case 7 (`main.tex`, lines 862–873, 894–897)**:
Whenever `\bar{u}_0 = \bar{u}_b` (Cases 1 & 2, plus `= 0`), OR `(\bar{u}_b ≤ 0 ∧ \bar{u}_0 ≤ 0)`
(Case 5), OR `(0 < \bar{u}_b ∧ \bar{u}_0 + \bar{u}_b ≤ 0)` (Case 7), the global quarter-plane
solution is identically the constant initial state `(u_0, σ_0)`. -/
theorem riemannConstantRegimes_velocity_stress (k c u₀_val u_b_val : ℝ) (j : ℕ)
    (hreg : shiftedBurgersVel k j u₀_val = shiftedBurgersVel k j u_b_val ∨
      (shiftedBurgersVel k j u_b_val ≤ 0 ∧ shiftedBurgersVel k j u₀_val ≤ 0) ∨
      (0 < shiftedBurgersVel k j u_b_val ∧
        shiftedBurgersVel k j u₀_val + shiftedBurgersVel k j u_b_val ≤ 0)) :
    ∀ x > 0, ∀ t > 0,
      let α := shiftedBurgersVel k j u₀_val
      variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        α * x - α ^ 2 * t / 2 ∧
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = u₀_val ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        levelSetStress k c j u₀_val := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  have hpot : ∀ z > 0, ∀ t > 0,
      variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t =
        α * z - α ^ 2 * t / 2 := by
    intro z hz t ht
    rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz ht]
    change min (riemannAmin α z t) (riemannB0 β z t) = α * z - α ^ 2 * t / 2
    rcases hreg with heq | ⟨hβ0, hα0⟩ | ⟨hβ_pos, hsum⟩
    · rw [← heq]
      unfold riemannAmin riemannB0
      by_cases hle : α * t ≤ z
      · have hnot : ¬ (0 < α ∧ z < α * t) := fun h ↦ not_lt.mpr hle h.2
        simp only [hle, hnot, ↓reduceIte, min_eq_left_iff]
        have hsq : 0 ≤ (z - α * t) ^ 2 / (2 * t) := by positivity
        have hid_z : z ^ 2 / (2 * t) - (α * z - α ^ 2 * t / 2) =
            (z - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
        linarith
      · have hlt : z < α * t := not_le.mp hle
        have hα_pos : 0 < α := pos_of_mul_pos_left (lt_trans hz hlt) ht.le
        simp only [hle, hα_pos, hlt, and_self, ↓reduceIte, min_eq_right_iff]
        have hsq : 0 ≤ (z - α * t) ^ 2 / (2 * t) := by positivity
        have hid_z : z ^ 2 / (2 * t) - (α * z - α ^ 2 * t / 2) =
            (z - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
        linarith
    · unfold riemannAmin riemannB0
      have hle : α * t ≤ z := le_trans (mul_nonpos_of_nonpos_of_nonneg hα0 ht.le) hz.le
      have hnot : ¬ (0 < β ∧ z < β * t) := fun h ↦ not_lt.mpr hβ0 h.1
      simp only [hle, hnot, ↓reduceIte, min_eq_left_iff]
      have hsq : 0 ≤ (z - α * t) ^ 2 / (2 * t) := by positivity
      have hid_z : z ^ 2 / (2 * t) - (α * z - α ^ 2 * t / 2) =
          (z - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
      linarith
    · unfold riemannAmin riemannB0
      have hα_neg : α < 0 := by linarith
      have hle : α * t ≤ z := le_trans (mul_nonpos_of_nonpos_of_nonneg hα_neg.le ht.le) hz.le
      simp only [hle, ↓reduceIte, min_eq_left_iff]
      split_ifs with hc
      · have hid_diff : (β * z - β ^ 2 * t / 2) - (α * z - α ^ 2 * t / 2) =
            (β - α) * (z - (α + β) * t / 2) := by ring
        have h1 : 0 < β - α := by linarith
        have h2 : 0 < z - (α + β) * t / 2 := by
          have : (α + β) * t / 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hsum ht.le) zero_le_two
          linarith
        nlinarith
      · have hsq : 0 ≤ (z - α * t) ^ 2 / (2 * t) := by positivity
        have hid_z : z ^ 2 / (2 * t) - (α * z - α ^ 2 * t / 2) =
            (z - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
        linarith
  intro x hx t ht
  have hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
      fun z ↦ α * z + (-α ^ 2 * t / 2) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    rw [hpot z hz t ht]
    ring
  obtain ⟨_, hu, hσ⟩ := variationalVelocity_stress_of_potential_eventually_affine (c := c) hev
  have hα_add : α + (-1 : ℝ) ^ (j + 1) * k = u₀_val := by
    dsimp only [α, shiftedBurgersVel_def]
    ring
  rw [hα_add] at hu hσ
  exact ⟨hpot x hx t ht, hu, hσ⟩

/-- **Case 3 (`0 < \bar{u}_b < \bar{u}_0`, repaired `main.tex`, lines 875–885, 929–992)**:
boundary constant state `(u_b, σ_b)` for `0 < x < \bar{u}_b t`, rarefaction wave
`(x / t + (-1)^{j+1} k, (-1)^{j+1} k (x / t + (-1)^{j+1} k) + c)` for
`\bar{u}_b t < x < \bar{u}_0 t`, and initial constant state `(u_0, σ_0)` for `x > \bar{u}_0 t`. -/
theorem riemannCase3_velocity_stress (k c u₀_val u_b_val : ℝ) (j : ℕ)
    (hβ_pos : 0 < shiftedBurgersVel k j u_b_val)
    (hβ_lt_α : shiftedBurgersVel k j u_b_val < shiftedBurgersVel k j u₀_val) :
    (∀ x t : ℝ, 0 < t → 0 < x → x < shiftedBurgersVel k j u_b_val * t →
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = u_b_val ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        levelSetStress k c j u_b_val) ∧
    (∀ x t : ℝ, 0 < t → shiftedBurgersVel k j u_b_val * t < x →
      x < shiftedBurgersVel k j u₀_val * t →
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        x / t + (-1 : ℝ) ^ (j + 1) * k ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        levelSetStress k c j (x / t + (-1 : ℝ) ^ (j + 1) * k)) ∧
    (∀ x t : ℝ, 0 < t → shiftedBurgersVel k j u₀_val * t < x →
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = u₀_val ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        levelSetStress k c j u₀_val) := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  have hα_pos : 0 < α := lt_trans hβ_pos hβ_lt_α
  refine ⟨?_, ?_, ?_⟩
  · intro x t ht hx hlt
    have hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
        fun z ↦ β * z + (-β ^ 2 * t / 2) := by
      filter_upwards [Ioo_mem_nhds hx hlt] with z ⟨hz0, hz_lt⟩
      rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
      change min (riemannAmin α z t) (riemannB0 β z t) = _
      have hz_α : ¬ α * t ≤ z := not_le.mpr (lt_trans hz_lt (mul_lt_mul_of_pos_right hβ_lt_α ht))
      unfold riemannAmin riemannB0
      simp only [hz_α, hβ_pos, hz_lt, and_self, ↓reduceIte]
      have hle : β * z - β ^ 2 * t / 2 ≤ z ^ 2 / (2 * t) := by
        have hsq : 0 ≤ (z - β * t) ^ 2 / (2 * t) := by positivity
        have hid_z : z ^ 2 / (2 * t) - (β * z - β ^ 2 * t / 2) =
            (z - β * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
        linarith
      rw [min_eq_right hle]
      ring
    obtain ⟨_, hu, hσ⟩ := variationalVelocity_stress_of_potential_eventually_affine (c := c) hev
    have hβ_add : β + (-1 : ℝ) ^ (j + 1) * k = u_b_val := by
      dsimp only [β, shiftedBurgersVel_def]; ring
    rw [hβ_add] at hu hσ
    exact ⟨hu, hσ⟩
  · intro x t ht hgt hlt
    have hx : 0 < x := lt_trans (mul_pos hβ_pos ht) hgt
    have hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
        fun z ↦ z ^ 2 / (2 * t) := by
      filter_upwards [Ioo_mem_nhds hgt hlt] with z ⟨hz_gt, hz_lt⟩
      have hz0 : 0 < z := lt_trans (mul_pos hβ_pos ht) hz_gt
      rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
      change min (riemannAmin α z t) (riemannB0 β z t) = z ^ 2 / (2 * t)
      unfold riemannAmin riemannB0
      have h1 : ¬ α * t ≤ z := not_le.mpr hz_lt
      have h2 : ¬ (0 < β ∧ z < β * t) := fun h ↦ not_lt.mpr hz_gt.le h.2
      simp only [h1, h2, ↓reduceIte, min_self]
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / (2 * t)) (x / t) x := by
      have hp2 := ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).div_const (2 * t)
      have heq_f : (fun z : ℝ ↦ z * z / (2 * t)) = (fun z : ℝ ↦ z ^ 2 / (2 * t)) := by
        ext z; rw [sq]
      have heq_d : (1 * x + x * 1) / (2 * t) = x / t := by
        have h1 : (1 * x + x * 1) / (2 * t) = (2 * x) / (2 * t) := by ring
        rw [h1, mul_div_mul_left _ _ two_ne_zero]
      rwa [heq_f, heq_d] at hp2
    have hp : variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = x / t :=
      (hd.congr_of_eventuallyEq hev).deriv
    exact ⟨by simp_rw [variationalVelocity_def]; rw [hp],
      by simp_rw [variationalStress_def, variationalVelocity_def]; rw [hp]⟩
  · intro x t ht hgt
    have hx : 0 < x := lt_trans (mul_pos hα_pos ht) hgt
    have hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
        fun z ↦ α * z + (-α ^ 2 * t / 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz_gt
      have hz0 : 0 < z := lt_trans (mul_pos hα_pos ht) hz_gt
      rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
      change min (riemannAmin α z t) (riemannB0 β z t) = _
      unfold riemannAmin riemannB0
      have h1 : α * t ≤ z := hz_gt.le
      have h2 : ¬ (0 < β ∧ z < β * t) := fun h ↦
        not_lt.mpr (le_trans (mul_le_mul_of_nonneg_right hβ_lt_α.le ht.le) hz_gt.le) h.2
      simp only [h1, h2, ↓reduceIte]
      have hle : α * z - α ^ 2 * t / 2 ≤ z ^ 2 / (2 * t) := by
        have hsq : 0 ≤ (z - α * t) ^ 2 / (2 * t) := by positivity
        have hid_z : z ^ 2 / (2 * t) - (α * z - α ^ 2 * t / 2) =
            (z - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
        linarith
      rw [min_eq_left hle]
      ring
    obtain ⟨_, hu, hσ⟩ := variationalVelocity_stress_of_potential_eventually_affine (c := c) hev
    have hα_add : α + (-1 : ℝ) ^ (j + 1) * k = u₀_val := by
      dsimp only [α, shiftedBurgersVel_def]; ring
    rw [hα_add] at hu hσ
    exact ⟨hu, hσ⟩

/-- **Case 4 (`\bar{u}_b ≤ 0 < \bar{u}_0`, repaired `main.tex`, lines 886–893, 1030–1046)**:
centered rarefaction wave for `0 < x < \bar{u}_0 t` and initial constant state `(u_0, σ_0)` for
`x > \bar{u}_0 t` (including the threshold `\bar{u}_b = 0 < \bar{u}_0`). -/
theorem riemannCase4_velocity_stress (k c u₀_val u_b_val : ℝ) (j : ℕ)
    (hβ_nonpos : shiftedBurgersVel k j u_b_val ≤ 0)
    (hα_pos : 0 < shiftedBurgersVel k j u₀_val) :
    (∀ x t : ℝ, 0 < t → 0 < x → x < shiftedBurgersVel k j u₀_val * t →
      variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = x ^ 2 / (2 * t) ∧
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        x / t + (-1 : ℝ) ^ (j + 1) * k ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        levelSetStress k c j (x / t + (-1 : ℝ) ^ (j + 1) * k)) ∧
    (∀ x t : ℝ, 0 < t → shiftedBurgersVel k j u₀_val * t < x →
      variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        shiftedBurgersVel k j u₀_val * x - (shiftedBurgersVel k j u₀_val) ^ 2 * t / 2 ∧
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = u₀_val ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        levelSetStress k c j u₀_val) := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  have hpot_lo : ∀ z t : ℝ, 0 < t → 0 < z → z < α * t →
      variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t = z ^ 2 / (2 * t) := by
    intro z t ht hz0 hz_lt
    rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
    change min (riemannAmin α z t) (riemannB0 β z t) = z ^ 2 / (2 * t)
    unfold riemannAmin riemannB0
    have h1 : ¬ α * t ≤ z := not_le.mpr hz_lt
    have h2 : ¬ (0 < β ∧ z < β * t) := fun h ↦ not_lt.mpr hβ_nonpos h.1
    simp only [h1, h2, ↓reduceIte, min_self]
  have hpot_hi : ∀ z t : ℝ, 0 < t → α * t < z →
      variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t =
        α * z - α ^ 2 * t / 2 := by
    intro z t ht hz_gt
    have hz0 : 0 < z := lt_trans (mul_pos hα_pos ht) hz_gt
    rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
    change min (riemannAmin α z t) (riemannB0 β z t) = _
    unfold riemannAmin riemannB0
    have h1 : α * t ≤ z := hz_gt.le
    have h2 : ¬ (0 < β ∧ z < β * t) := fun h ↦ not_lt.mpr hβ_nonpos h.1
    simp only [h1, h2, ↓reduceIte]
    have hle : α * z - α ^ 2 * t / 2 ≤ z ^ 2 / (2 * t) := by
      have hsq : 0 ≤ (z - α * t) ^ 2 / (2 * t) := by positivity
      have hid_z : z ^ 2 / (2 * t) - (α * z - α ^ 2 * t / 2) =
          (z - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
      linarith
    exact min_eq_left hle
  refine ⟨?_, ?_⟩
  · intro x t ht hx hlt
    have hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
        fun z ↦ z ^ 2 / (2 * t) := by
      filter_upwards [Ioo_mem_nhds hx hlt] with z ⟨hz1, hz2⟩
      exact hpot_lo z t ht hz1 hz2
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / (2 * t)) (x / t) x := by
      have hp2 := ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).div_const (2 * t)
      have heq_f : (fun z : ℝ ↦ z * z / (2 * t)) = (fun z : ℝ ↦ z ^ 2 / (2 * t)) := by
        ext z; rw [sq]
      have heq_d : (1 * x + x * 1) / (2 * t) = x / t := by
        have h1 : (1 * x + x * 1) / (2 * t) = (2 * x) / (2 * t) := by ring
        rw [h1, mul_div_mul_left _ _ two_ne_zero]
      rwa [heq_f, heq_d] at hp2
    have hp : variationalSlope k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = x / t :=
      (hd.congr_of_eventuallyEq hev).deriv
    exact ⟨hpot_lo x t ht hx hlt, by simp_rw [variationalVelocity_def]; rw [hp],
      by simp_rw [variationalStress_def, variationalVelocity_def]; rw [hp]⟩
  · intro x t ht hgt
    have hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
        fun z ↦ α * z + (-α ^ 2 * t / 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz_gt
      rw [hpot_hi z t ht hz_gt]
      ring
    obtain ⟨_, hu, hσ⟩ := variationalVelocity_stress_of_potential_eventually_affine (c := c) hev
    have hα_add : α + (-1 : ℝ) ^ (j + 1) * k = u₀_val := by
      dsimp only [α, shiftedBurgersVel_def]; ring
    rw [hα_add] at hu hσ
    exact ⟨hpot_hi x t ht hgt, hu, hσ⟩

/-- **Case 6 (`\bar{u}_0 < \bar{u}_b` and `\bar{u}_0 + \bar{u}_b > 0`, repaired `main.tex`,
lines 898–908, 994–1028)**:
Rankine–Hugoniot shock propagating into `(0, ∞)` at speed
`s = (u_0 + u_b) / 2 - (-1)^{j+1} k = (\bar{u}_0 + \bar{u}_b) / 2 > 0`, with `(u_b, σ_b)` for
`0 < x < s t` and **`(u_0, σ_0)`** for `x > s t` (repairing line 904's copy-paste `u_b` typo). -/
theorem riemannCase6_velocity_stress (k c u₀_val u_b_val : ℝ) (j : ℕ)
    (hα_lt_β : shiftedBurgersVel k j u₀_val < shiftedBurgersVel k j u_b_val)
    (hsum_pos : 0 < shiftedBurgersVel k j u₀_val + shiftedBurgersVel k j u_b_val) :
    0 < riemannShockSpeed k j u₀_val u_b_val ∧
    (∀ x t : ℝ, 0 < t → 0 < x → x < riemannShockSpeed k j u₀_val u_b_val * t →
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = u_b_val ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        levelSetStress k c j u_b_val) ∧
    (∀ x t : ℝ, 0 < t → riemannShockSpeed k j u₀_val u_b_val * t < x →
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = u₀_val ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t =
        levelSetStress k c j u₀_val) := by
  set α := shiftedBurgersVel k j u₀_val
  set β := shiftedBurgersVel k j u_b_val
  set s := riemannShockSpeed k j u₀_val u_b_val
  have hs_eq : s = (α + β) / 2 := riemannShockSpeed_eq_avg_bar k j u₀_val u_b_val
  have hs_pos : 0 < s := by rw [hs_eq]; positivity
  have hβ_pos : 0 < β := by linarith
  have hs_lt_β : s < β := by rw [hs_eq]; linarith
  have hα_lt_s : α < s := by rw [hs_eq]; linarith
  refine ⟨hs_pos, ?_, ?_⟩
  · intro x t ht hx hlt
    have hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
        fun z ↦ β * z + (-β ^ 2 * t / 2) := by
      filter_upwards [Ioo_mem_nhds hx hlt] with z ⟨hz0, hz_lt⟩
      rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
      change min (riemannAmin α z t) (riemannB0 β z t) = _
      have hz_β : z < β * t := lt_trans hz_lt (mul_lt_mul_of_pos_right hs_lt_β ht)
      unfold riemannB0
      simp only [hβ_pos, hz_β, and_self, ↓reduceIte]
      have hle : β * z - β ^ 2 * t / 2 ≤ riemannAmin α z t := by
        unfold riemannAmin
        split_ifs with hαz
        · have hid_s : (α * z - α ^ 2 * t / 2) - (β * z - β ^ 2 * t / 2) =
              (β - α) * (s * t - z) := by rw [hs_eq]; ring
          have hpos_rhs : 0 < (β - α) * (s * t - z) := mul_pos (by linarith) (by linarith)
          linarith
        · have hsq : 0 ≤ (z - β * t) ^ 2 / (2 * t) := by positivity
          have hid_z : z ^ 2 / (2 * t) - (β * z - β ^ 2 * t / 2) =
              (z - β * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
          linarith
      rw [min_eq_right hle]
      ring
    obtain ⟨_, hu, hσ⟩ := variationalVelocity_stress_of_potential_eventually_affine (c := c) hev
    have hβ_add : β + (-1 : ℝ) ^ (j + 1) * k = u_b_val := by
      dsimp only [β, shiftedBurgersVel_def]; ring
    rw [hβ_add] at hu hσ
    exact ⟨hu, hσ⟩
  · intro x t ht hgt
    have hev : (fun z ↦ variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) z t) =ᶠ[𝓝 x]
        fun z ↦ α * z + (-α ^ 2 * t / 2) := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz_gt
      rw [mem_Ioi] at hz_gt
      have hz0 : 0 < z := lt_trans (mul_pos hs_pos ht) hz_gt
      rw [variationalPotential_const_eq_min k u₀_val u_b_val j hz0 ht]
      change min (riemannAmin α z t) (riemannB0 β z t) = _
      have hz_α : α * t ≤ z := le_trans (mul_le_mul_of_nonneg_right hα_lt_s.le ht.le) hz_gt.le
      unfold riemannAmin
      simp only [hz_α, ↓reduceIte]
      have hle : α * z - α ^ 2 * t / 2 ≤ riemannB0 β z t := by
        unfold riemannB0
        split_ifs with hβz
        · have hid_s : (β * z - β ^ 2 * t / 2) - (α * z - α ^ 2 * t / 2) =
              (β - α) * (z - s * t) := by rw [hs_eq]; ring
          have hpos_rhs : 0 < (β - α) * (z - s * t) := mul_pos (by linarith) (by linarith)
          linarith
        · have hsq : 0 ≤ (z - α * t) ^ 2 / (2 * t) := by positivity
          have hid_z : z ^ 2 / (2 * t) - (α * z - α ^ 2 * t / 2) =
              (z - α * t) ^ 2 / (2 * t) := by field_simp [ht.ne']; ring
          linarith
      rw [min_eq_left hle]
      ring
    obtain ⟨_, hu, hσ⟩ := variationalVelocity_stress_of_potential_eventually_affine (c := c) hev
    have hα_add : α + (-1 : ℝ) ^ (j + 1) * k = u₀_val := by
      dsimp only [α, shiftedBurgersVel_def]; ring
    rw [hα_add] at hu hσ
    exact ⟨hu, hσ⟩

/-! ### 4.3 Public counterexamples for Section 4 statement discrepancies (`README.md`) -/

/-- **Counterexample 4A (missing `+ (-1)^{j+1} k` in `u` and missing `(-1)^{j+1}` sign in `σ`,
`main.tex`, lines 864–906)**: in Case 1 with `k = 1, c = 0, j = 2, u_0 = u_b = 1` (so
`\bar{u}_0 = \bar{u}_b = 2 > 0` and `σ_0 = -1`), the exact constant solution is `(u, σ) = (1, -1)`,
whereas the literal printed formula `(u_0 - (-1)^{j+1} k, k[-(-1)^{j+1} k + u_0] + c)` evaluates to
`(2, 2)`, violating BOTH the initial velocity `u = 1` AND the `2`-Riemann invariant level set
`σ + k u = 0` (`2 + 1 · 2 = 4 ≠ 0`)! -/
theorem not_literal_case1_printed_formula :
    let k : ℝ := 1
    let c : ℝ := 0
    let j : ℕ := 2
    let u₀_val : ℝ := 1
    let u_b_val : ℝ := 1
    let u_lit : ℝ := u₀_val - (-1 : ℝ) ^ (j + 1) * k
    let σ_lit : ℝ := k * (-((-1 : ℝ) ^ (j + 1)) * k + u₀_val) + c
    0 < shiftedBurgersVel k j u₀_val ∧
    shiftedBurgersVel k j u₀_val = shiftedBurgersVel k j u_b_val ∧
    (∀ x > 0, ∀ t > 0,
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = u₀_val ∧
      variationalStress k c j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = -1) ∧
    u_lit ≠ u₀_val ∧
    riemannInvariantJ k j u_lit σ_lit ≠ c := by
  dsimp only
  refine ⟨by simp_rw [shiftedBurgersVel_def]; norm_num, rfl, ?_, by norm_num,
    by simp_rw [riemannInvariantJ_def]; norm_num⟩
  intro x hx t ht
  obtain ⟨_, hu, hσ⟩ := riemannConstantRegimes_velocity_stress 1 0 1 1 2 (Or.inl rfl) x hx t ht
  exact ⟨hu, by rw [hσ]; simp_rw [levelSetStress_def]; norm_num⟩

/-- **Counterexample 4B (unbarred `u_b t` sector condition in Case 3, `main.tex`, lines 879–881)**:
for `k = 2, j = 2, u_b = -1, u_0 = 1` (`0 < \bar{u}_b = 1 < 3 = \bar{u}_0`), the boundary-constant
sector `{0 < x < \bar{u}_b t} = {0 < x < t}` is nonempty for every `t > 0`, whereas the literal
unbarred condition `{0 < x < u_b t} = {0 < x < -t}` is EMPTY for every `t > 0`! -/
theorem not_literal_case3_unbarred_sector :
    let k : ℝ := 2
    let j : ℕ := 2
    let u_b_val : ℝ := -1
    let u₀_val : ℝ := 1
    0 < shiftedBurgersVel k j u_b_val ∧
    shiftedBurgersVel k j u_b_val < shiftedBurgersVel k j u₀_val ∧
    (∀ t > 0, {x : ℝ | 0 < x ∧ x < u_b_val * t} = ∅) ∧
    (∀ t > 0, (t / 2) ∈ {x : ℝ | 0 < x ∧ x < shiftedBurgersVel k j u_b_val * t} ∧
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) (t / 2) t = u_b_val) := by
  dsimp only
  have hβ : shiftedBurgersVel 2 2 (-1) = 1 := by simp_rw [shiftedBurgersVel_def]; norm_num
  have hα : shiftedBurgersVel 2 2 1 = 3 := by simp_rw [shiftedBurgersVel_def]; norm_num
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro t ht
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hx0, hx_lt⟩
    linarith
  · intro t ht
    have hc3 := riemannCase3_velocity_stress 2 0 1 (-1) 2 (by linarith) (by linarith)
    refine ⟨⟨by positivity, by rw [hβ]; linarith⟩, ?_⟩
    exact (hc3.1 (t / 2) t ht (by positivity) (by rw [hβ]; linarith)).1

/-- **Counterexample 4C (copy-pasted `u_b` instead of `u_0` on `{x > s t}` in Case 6, `main.tex`,
line 904)**: for `k = 1, j = 2, u_0 = 0` (`\bar{u}_0 = 1`) and `u_b = 2` (`\bar{u}_b = 3`), the
shock speed is `s = 2`, and for every `t > 0` and `x > 2 t`, `variationalVelocity = u_0 = 0 ≠ 2 =
u_b`! -/
theorem not_literal_case6_copy_paste_ub :
    let k : ℝ := 1
    let j : ℕ := 2
    let u₀_val : ℝ := 0
    let u_b_val : ℝ := 2
    let s := riemannShockSpeed k j u₀_val u_b_val
    shiftedBurgersVel k j u₀_val < shiftedBurgersVel k j u_b_val ∧
    0 < shiftedBurgersVel k j u₀_val + shiftedBurgersVel k j u_b_val ∧
    s = 2 ∧
    ∀ t > 0, ∀ x > s * t,
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t = u₀_val ∧
      variationalVelocity k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) x t ≠ u_b_val := by
  dsimp only
  have hα : shiftedBurgersVel 1 2 0 = 1 := by simp_rw [shiftedBurgersVel_def]; norm_num
  have hβ : shiftedBurgersVel 1 2 2 = 3 := by simp_rw [shiftedBurgersVel_def]; norm_num
  have hs : riemannShockSpeed 1 2 0 2 = 2 := by unfold riemannShockSpeed; norm_num
  refine ⟨by linarith, by linarith, hs, ?_⟩
  intro t ht x hxt
  have hc6 := riemannCase6_velocity_stress 1 0 0 2 2 (by linarith) (by linarith)
  have hu := (hc6.2.2 x t ht hxt).1
  exact ⟨hu, by rw [hu]; norm_num⟩

/-- **Counterexample 4D (flipped inequalities `x > \bar{u}_0 t` vs `x < \bar{u}_0 t` in `U(x, t)`
on `main.tex` lines 1044–1045)**: for `k = 1, j = 2, u_b = -1` (`\bar{u}_b = 0 ≤ 0`) and `u_0 = 1`
(`\bar{u}_0 = 2 > 0`) at `(x, t) = (4, 1)` (`x > \bar{u}_0 t`), `U(4, 1) = 6 ≠ 8 = x^2 / (2 t)`, and
at `(x, t) = (1, 1)` (`x < \bar{u}_0 t`), `U(1, 1) = 1 / 2 ≠ \bar{u}_0 x - \bar{u}_0^2 t / 2`! -/
theorem not_literal_case4_potential_flipped :
    let k : ℝ := 1
    let j : ℕ := 2
    let u₀_val : ℝ := 1
    let u_b_val : ℝ := -1
    let α := shiftedBurgersVel k j u₀_val
    shiftedBurgersVel k j u_b_val ≤ 0 ∧ 0 < α ∧
    variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) 4 1 = 6 ∧
    variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) 4 1 ≠ (4 : ℝ) ^ 2 / (2 * 1) ∧
    variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) 1 1 = 1 / 2 ∧
    variationalPotential k j (fun _ ↦ u₀_val) (fun _ ↦ u_b_val) 1 1 ≠ α * 1 - α ^ 2 * 1 / 2 := by
  dsimp only
  have hβ : shiftedBurgersVel 1 2 (-1) = 0 := by simp_rw [shiftedBurgersVel_def]; norm_num
  have hα : shiftedBurgersVel 1 2 1 = 2 := by simp_rw [shiftedBurgersVel_def]; norm_num
  have hc4 := riemannCase4_velocity_stress 1 0 1 (-1) 2 (by linarith) (by linarith)
  have h41 := (hc4.2 4 1 zero_lt_one (by rw [hα]; norm_num)).1
  have h11 := (hc4.1 1 1 zero_lt_one zero_lt_one (by rw [hα]; norm_num)).1
  rw [hα] at h41 ⊢
  refine ⟨by linarith, by norm_num, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith

end Papers.arxiv_2408_08748
