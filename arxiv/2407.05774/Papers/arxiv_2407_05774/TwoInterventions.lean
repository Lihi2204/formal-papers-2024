module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nacira Agram, Fred Espen Benth, Giulia
   Pucci, "Installation of renewable capacities to meet emission targets and demand under
   uncertainty", arXiv:2407.05774, https://arxiv.org/abs/2407.05774. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05774.OneIntervention
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Case II: Two Renewable Capacity Interventions

Formalizes Section 4 (`\eqref{2intervention}`, `\eqref{emissions}`, Section 4.1 Direct approach,
Section 4.2 Alternative sequential approach, and Section 4.3 Maximum total capacity
`\eqref{2intervention2}`) of Agram, Benth, and Pucci (`arXiv:2407.05774`):

* **Two-intervention emissions and partial derivatives (`\eqref{emissions}`)**: `twoIntEmissions`,
  its linear form `e_F (T D - V ((T - t₁) ξ₁ + (T - t₂) ξ₂))` under `D ≥ (ξ₁ + ξ₂) V`, and
  exact partial derivatives with respect to `t₁, t₂, ξ₁, ξ₂`.
* **Section 4.1 Direct approach**: first-order stationarity collapse
  `twoInt_firstOrder_stationary_collapse` (`\eqref{1.1}`, `\eqref{2.1}`, `\eqref{3.1}`), global
  convexity + Cauchy–Schwarz reduction `twoInt_reduces_to_single_global`, and strict optimality
  of a single intervention `theorem4_1_twoInterventions_optimal_is_single` across all discount
  regimes.
* **Section 4.2 Alternative sequential approach**: two-stage Bellman decomposition
  `theorem4_2_sequential_reduction` recovering `t̂₁ = t̂₂ = T - 1 / ρ` and `ξ̂₁ + ξ̂₂ = ρ z_ε`.
* **Section 4.3 Maximum total capacity (`\eqref{2intervention2}`)**: algebraic reduction
  `maxTotalCapacity_algebra`, stationarity root characterization `maxTotalCapacity_g_eq_zero_iff`,
  and global strict optimality `theorem4_3_maxTotalCapacity_optimal_is_single`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2407_05774

/-- Two-intervention accumulated emissions `E(T)` (`lines 526–528`) for `0 ≤ t₁ ≤ t₂ ≤ T` and
time-independent demand `D` and capacity factor `V`. -/
def twoIntEmissions {Ω : Type*} (e_F T t₁ t₂ ξ₁ ξ₂ : ℝ) (D V : Ω → ℝ) (ω : Ω) : ℝ :=
  (∫ _ in (0 : ℝ)..t₁, e_F * D ω) +
    (∫ _ in t₁..t₂, e_F * max (D ω - ξ₁ * V ω) 0) +
    (∫ _ in t₂..T, e_F * max (D ω - ξ₁ * V ω - ξ₂ * V ω) 0)

/-- Unfolding lemma for `twoIntEmissions`. -/
theorem twoIntEmissions_def {Ω : Type*} (e_F T t₁ t₂ ξ₁ ξ₂ : ℝ) (D V : Ω → ℝ) (ω : Ω) :
    twoIntEmissions e_F T t₁ t₂ ξ₁ ξ₂ D V ω =
      (∫ _ in (0 : ℝ)..t₁, e_F * D ω) +
        (∫ _ in t₁..t₂, e_F * max (D ω - ξ₁ * V ω) 0) +
        (∫ _ in t₂..T, e_F * max (D ω - ξ₁ * V ω - ξ₂ * V ω) 0) := rfl

/-- When renewable generation at cumulative capacity `ξ₁ + ξ₂` cannot exceed demand
(`(ξ₁ + ξ₂) V ≤ D`, with `0 ≤ ξ₂` and `0 ≤ V`), `twoIntEmissions` simplifies to
`e_F (T D - V ((T - t₁) ξ₁ + (T - t₂) ξ₂))` (`\eqref{emissions}`). -/
theorem twoIntEmissions_eq_linear {Ω : Type*} (e_F T t₁ t₂ ξ₁ ξ₂ : ℝ) (D V : Ω → ℝ) (ω : Ω)
    (hξ₂ : 0 ≤ ξ₂) (hV : 0 ≤ V ω) (hDV : (ξ₁ + ξ₂) * V ω ≤ D ω) :
    twoIntEmissions e_F T t₁ t₂ ξ₁ ξ₂ D V ω =
      e_F * (T * D ω - V ω * ((T - t₁) * ξ₁ + (T - t₂) * ξ₂)) := by
  have h1 : 0 ≤ D ω - ξ₁ * V ω := by
    have : ξ₁ * V ω ≤ (ξ₁ + ξ₂) * V ω := by nlinarith
    linarith
  have h2 : 0 ≤ D ω - ξ₁ * V ω - ξ₂ * V ω := by linarith
  rw [twoIntEmissions_def, max_eq_left h1, max_eq_left h2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- Partial derivative of linear two-intervention emissions with respect to `t₁`:
`∂_{t₁} E = e_F V ξ₁`. -/
theorem hasDerivAt_twoIntLinearEmissions_t1 (e_F T t₂ ξ₁ ξ₂ d v t₁ : ℝ) :
    HasDerivAt (fun s ↦ e_F * (T * d - v * ((T - s) * ξ₁ + (T - t₂) * ξ₂)))
      (e_F * v * ξ₁) t₁ := by
  have hsub : HasDerivAt (fun s ↦ T - s) (-1) t₁ := by
    simpa using (hasDerivAt_id t₁).const_sub T
  have h1 : HasDerivAt (fun s ↦ e_F * (T * d - v * ((T - s) * ξ₁ + (T - t₂) * ξ₂)))
      (e_F * (0 - v * (-1 * ξ₁))) t₁ :=
    ((hasDerivAt_const t₁ (T * d)).sub
      (((hsub.mul_const ξ₁).add_const ((T - t₂) * ξ₂)).const_mul v)).const_mul e_F
  convert h1 using 1
  ring

/-- Partial derivative of linear two-intervention emissions with respect to `t₂`:
`∂_{t₂} E = e_F V ξ₂`. -/
theorem hasDerivAt_twoIntLinearEmissions_t2 (e_F T t₁ ξ₁ ξ₂ d v t₂ : ℝ) :
    HasDerivAt (fun s ↦ e_F * (T * d - v * ((T - t₁) * ξ₁ + (T - s) * ξ₂)))
      (e_F * v * ξ₂) t₂ := by
  have hsub : HasDerivAt (fun s ↦ T - s) (-1) t₂ := by
    simpa using (hasDerivAt_id t₂).const_sub T
  have h1 : HasDerivAt (fun s ↦ e_F * (T * d - v * ((T - t₁) * ξ₁ + (T - s) * ξ₂)))
      (e_F * (0 - v * (-1 * ξ₂))) t₂ :=
    ((hasDerivAt_const t₂ (T * d)).sub
      (((hsub.mul_const ξ₂).const_add ((T - t₁) * ξ₁)).const_mul v)).const_mul e_F
  convert h1 using 1
  ring

/-- Partial derivative of linear two-intervention emissions with respect to `ξ₁`:
`∂_{ξ₁} E = -e_F V (T - t₁)`. -/
theorem hasDerivAt_twoIntLinearEmissions_xi1 (e_F T t₁ t₂ ξ₂ d v ξ₁ : ℝ) :
    HasDerivAt (fun x ↦ e_F * (T * d - v * ((T - t₁) * x + (T - t₂) * ξ₂)))
      (-e_F * v * (T - t₁)) ξ₁ := by
  have h1 : HasDerivAt (fun x ↦ e_F * (T * d - v * ((T - t₁) * x + (T - t₂) * ξ₂)))
      (e_F * (0 - v * ((T - t₁) * 1))) ξ₁ :=
    ((hasDerivAt_const ξ₁ (T * d)).sub
      ((((hasDerivAt_id ξ₁).const_mul (T - t₁)).add_const ((T - t₂) * ξ₂)).const_mul v)).const_mul
      e_F
  convert h1 using 1
  ring

/-- Partial derivative of linear two-intervention emissions with respect to `ξ₂`:
`∂_{ξ₂} E = -e_F V (T - t₂)`. -/
theorem hasDerivAt_twoIntLinearEmissions_xi2 (e_F T t₁ t₂ ξ₁ d v ξ₂ : ℝ) :
    HasDerivAt (fun x ↦ e_F * (T * d - v * ((T - t₁) * ξ₁ + (T - t₂) * x)))
      (-e_F * v * (T - t₂)) ξ₂ := by
  have h1 : HasDerivAt (fun x ↦ e_F * (T * d - v * ((T - t₁) * ξ₁ + (T - t₂) * x)))
      (e_F * (0 - v * ((T - t₂) * 1))) ξ₂ :=
    ((hasDerivAt_const ξ₂ (T * d)).sub
      ((((hasDerivAt_id ξ₂).const_mul (T - t₂)).const_add ((T - t₁) * ξ₁)).const_mul v)).const_mul
      e_F
  convert h1 using 1
  ring

/-- **Section 4.1 First-Order Stationarity Collapse (`\eqref{1.1}`, `\eqref{2.1}`, `\eqref{3.1}`)**:
any interior critical point `(t₁, t₂, ξ₂)` with `t₁ ≠ T`, `ξ₂ ≠ 0`, and `z_ε - ξ₂ (T - t₂) ≠ 0`
satisfies `t₁ = T - 1 / ρ` and `t₂ = T - 1 / ρ` (so `t₁ = t₂`, collapsing to a single
intervention). -/
theorem twoInt_firstOrder_stationary_collapse {ρ T z_ε t₁ t₂ ξ₂ : ℝ} (hρ : 0 < ρ)
    (ht₁T : t₁ ≠ T) (hξ₂ : ξ₂ ≠ 0) (hξ₁_num : z_ε - ξ₂ * (T - t₂) ≠ 0)
    (hfoc_t1 : (z_ε - ξ₂ * (T - t₂)) * (1 / (T - t₁) ^ 2) * Real.exp (-ρ * t₁) *
      (1 / (T - t₁) - ρ) = 0)
    (hfoc_t2 : ξ₂ * (1 / (T - t₁) * Real.exp (-ρ * t₁) - ρ * Real.exp (-ρ * t₂)) = 0)
    (hfoc_xi2 : Real.exp (-ρ * t₂) - (1 / (T - t₁)) * (T - t₂) * Real.exp (-ρ * t₁) = 0) :
    t₁ = T - 1 / ρ ∧ t₂ = T - 1 / ρ := by
  have hTt₁_ne : T - t₁ ≠ 0 := sub_ne_zero.mpr ht₁T.symm
  have hexp₁_ne : Real.exp (-ρ * t₁) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : Real.exp (-ρ * t₂) = (1 / ((T - t₁) * ρ)) * Real.exp (-ρ * t₁) := by
    have h2' : 1 / (T - t₁) * Real.exp (-ρ * t₁) - ρ * Real.exp (-ρ * t₂) = 0 :=
      (mul_eq_zero.mp hfoc_t2).resolve_left hξ₂
    have h2'' : ρ * Real.exp (-ρ * t₂) = 1 / (T - t₁) * Real.exp (-ρ * t₁) := by linarith
    calc
      Real.exp (-ρ * t₂) = (ρ * Real.exp (-ρ * t₂)) / ρ := by field_simp [hρ.ne']
      _ = (1 / (T - t₁) * Real.exp (-ρ * t₁)) / ρ := by rw [h2'']
      _ = (1 / ((T - t₁) * ρ)) * Real.exp (-ρ * t₁) := by field_simp [hTt₁_ne, hρ.ne']
  rw [h2] at hfoc_xi2
  have h3 : (1 / ((T - t₁) * ρ) - (1 / (T - t₁)) * (T - t₂)) * Real.exp (-ρ * t₁) = 0 := by
    linarith
  have h4 : 1 / ((T - t₁) * ρ) - (1 / (T - t₁)) * (T - t₂) = 0 :=
    (mul_eq_zero.mp h3).resolve_right hexp₁_ne
  have h5 : (1 / (T - t₁)) * (1 / ρ - (T - t₂)) = 0 := by
    rw [← h4]
    field_simp [hTt₁_ne, hρ.ne']
  have h6 : 1 / ρ - (T - t₂) = 0 :=
    (mul_eq_zero.mp h5).resolve_left (one_div_ne_zero hTt₁_ne)
  have ht₂_eq : t₂ = T - 1 / ρ := by linarith
  have h7 : 1 / (T - t₁) - ρ = 0 :=
    (mul_eq_zero.mp hfoc_t1).resolve_left
      (mul_ne_zero (mul_ne_zero hξ₁_num (one_div_ne_zero (pow_ne_zero 2 hTt₁_ne))) hexp₁_ne)
  have h8 : 1 / (T - t₁) = ρ := sub_eq_zero.mp h7
  have h9 : 1 / ρ = T - t₁ := (div_eq_iff hρ.ne').mpr (by linarith [(div_eq_iff hTt₁_ne).mp h8])
  exact ⟨by linarith, ht₂_eq⟩

/-- Feasibility predicate for a two-intervention schedule `(t₁, t₂, ξ₁, ξ₂)` under total
capacity limit `ξ₁ + ξ₂ ≤ ξ_M` and quantile target `(T - t₁) ξ₁ + (T - t₂) ξ₂ = z_ε`. -/
def FeasibleTwoInterventions (T ξ_M z_ε t₁ t₂ ξ₁ ξ₂ : ℝ) : Prop :=
  0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ T ∧ 0 ≤ ξ₁ ∧ 0 ≤ ξ₂ ∧ ξ₁ + ξ₂ ≤ ξ_M ∧
    (T - t₁) * ξ₁ + (T - t₂) * ξ₂ = z_ε

/-- Characterization of `FeasibleTwoInterventions`. -/
@[simp]
theorem feasibleTwoInterventions_iff (T ξ_M z_ε t₁ t₂ ξ₁ ξ₂ : ℝ) :
    FeasibleTwoInterventions T ξ_M z_ε t₁ t₂ ξ₁ ξ₂ ↔
      0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ T ∧ 0 ≤ ξ₁ ∧ 0 ≤ ξ₂ ∧ ξ₁ + ξ₂ ≤ ξ_M ∧
        (T - t₁) * ξ₁ + (T - t₂) * ξ₂ = z_ε := Iff.rfl

/-- **Global convex + Cauchy–Schwarz reduction from two interventions to one**: for any feasible
two-intervention schedule `(t₁, t₂, ξ₁, ξ₂)`, the quantile-weighted intervention time
`t̄ = ((T - t₁) ξ₁ t₁ + (T - t₂) ξ₂ t₂) / z_ε` and consolidated capacity
`ξ̄ = z_ε / (T - t̄)` form a feasible single intervention with cost at most
`oneIntCost κ ρ t₁ ξ₁ + oneIntCost κ ρ t₂ ξ₂` (and strictly less whenever `0 < ξ₁`, `0 < ξ₂`,
and `t₁ < t₂`). -/
theorem twoInt_reduces_to_single_global {κ ρ T ξ_M z_ε t₁ t₂ ξ₁ ξ₂ : ℝ} (hκ : 0 < κ)
    (hz : 0 < z_ε) (hfeas : FeasibleTwoInterventions T ξ_M z_ε t₁ t₂ ξ₁ ξ₂) :
    let u₁ := (T - t₁) * ξ₁
    let u₂ := (T - t₂) * ξ₂
    let t_bar := (u₁ * t₁ + u₂ * t₂) / z_ε
    let ξ_bar := z_ε / (T - t_bar)
    FeasibleOneIntervention T ξ_M z_ε t_bar ξ_bar ∧
      oneIntCost κ ρ t_bar ξ_bar ≤ oneIntCost κ ρ t₁ ξ₁ + oneIntCost κ ρ t₂ ξ₂ ∧
      (0 < ξ₁ → 0 < ξ₂ → t₁ < t₂ →
        oneIntCost κ ρ t_bar ξ_bar < oneIntCost κ ρ t₁ ξ₁ + oneIntCost κ ρ t₂ ξ₂) := by
  intro u₁ u₂ t_bar ξ_bar
  rcases hfeas with ⟨ht₁0, ht₁t₂, ht₂T, hξ₁0, hξ₂0, hξsum, hbind⟩
  have hu₁_nonneg : 0 ≤ u₁ := mul_nonneg (by linarith) hξ₁0
  have hu₂_nonneg : 0 ≤ u₂ := mul_nonneg (by linarith) hξ₂0
  have husum : u₁ + u₂ = z_ε := hbind
  have hTt_bar : T - t_bar = ((T - t₁) * u₁ + (T - t₂) * u₂) / z_ε := by
    dsimp only [t_bar]
    rw [sub_div' hz.ne', ← husum]
    congr 1
    ring
  have hTt_bar_pos : 0 < T - t_bar := by
    rw [hTt_bar]
    refine div_pos ?_ hz
    rcases eq_or_lt_of_le hu₁_nonneg with hu10 | hu1p
    · have hu2p : 0 < u₂ := by linarith
      have hTt₂_pos : 0 < T - t₂ := by
        by_contra hle
        push Not at hle
        have : u₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hξ₂0
        linarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ T - t₁) hu₁_nonneg]
    · have hTt₁_pos : 0 < T - t₁ := by
        by_contra hle
        push Not at hle
        have : u₁ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hξ₁0
        linarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ T - t₂) hu₂_nonneg]
  have hcs : z_ε ^ 2 ≤ (ξ₁ + ξ₂) * ((T - t₁) * u₁ + (T - t₂) * u₂) := by
    have hid : (ξ₁ + ξ₂) * ((T - t₁) * u₁ + (T - t₂) * u₂) - z_ε ^ 2 =
        ξ₁ * ξ₂ * (t₂ - t₁) ^ 2 := by
      dsimp only [u₁, u₂]
      rw [← husum]
      ring
    nlinarith [sq_nonneg (t₂ - t₁), mul_nonneg hξ₁0 hξ₂0]
  have hξ_bar_le : ξ_bar ≤ ξ_M := by
    refine le_trans ?_ hξsum
    dsimp only [ξ_bar]
    rw [div_le_iff₀ hTt_bar_pos, hTt_bar]
    have hmul : (ξ₁ + ξ₂) * (((T - t₁) * u₁ + (T - t₂) * u₂) / z_ε) =
        ((ξ₁ + ξ₂) * ((T - t₁) * u₁ + (T - t₂) * u₂)) / z_ε := (mul_div_assoc _ _ _).symm
    rw [hmul, le_div_iff₀ hz]
    nlinarith
  have ht_bar_nonneg : 0 ≤ t_bar := by
    dsimp only [t_bar]
    exact div_nonneg (add_nonneg (mul_nonneg hu₁_nonneg ht₁0)
      (mul_nonneg hu₂_nonneg (ht₁0.trans ht₁t₂))) hz.le
  have hfeas_bar : FeasibleOneIntervention T ξ_M z_ε t_bar ξ_bar := by
    refine ⟨ht_bar_nonneg, by linarith, div_pos hz hTt_bar_pos, hξ_bar_le, ?_⟩
    dsimp only [ξ_bar]
    exact mul_div_cancel₀ z_ε hTt_bar_pos.ne'
  have hcost_bar : oneIntCost κ ρ t_bar ξ_bar = reducedCost κ ρ T z_ε t_bar :=
    oneIntCost_eq_reducedCost κ ρ T z_ε t_bar ξ_bar (sub_pos.mp hTt_bar_pos) hfeas_bar.2.2.2.2
  refine ⟨hfeas_bar, ?_⟩
  rcases eq_or_lt_of_le ht₂T with ht₂_eq_T | ht₂_lt_T
  · -- Terminal boundary `t₂ = T`: second intervention yields zero emission reduction (`u₂ = 0`).
    have hu₂_zero : u₂ = 0 := by simp [u₂, ht₂_eq_T]
    have hu₁_eq : u₁ = z_ε := by linarith
    have ht_bar_eq : t_bar = t₁ := by
      dsimp only [t_bar]
      rw [hu₁_eq, hu₂_zero, zero_mul, add_zero, mul_div_cancel_left₀ t₁ hz.ne']
    have hTt₁_pos : 0 < T - t₁ := by linarith [sub_pos.mp hTt_bar_pos]
    have hcost₁_eq : oneIntCost κ ρ t₁ ξ₁ = reducedCost κ ρ T z_ε t_bar := by
      rw [ht_bar_eq]
      exact oneIntCost_eq_reducedCost κ ρ T z_ε t₁ ξ₁ (sub_pos.mp hTt₁_pos) hu₁_eq
    have hcost₂_nonneg : 0 ≤ oneIntCost κ ρ t₂ ξ₂ :=
      mul_nonneg (mul_nonneg hκ.le hξ₂0) (Real.exp_pos _).le
    rw [hcost_bar, ← hcost₁_eq]
    refine ⟨by linarith, fun _ hξ₂_pos _ ↦ ?_⟩
    have hcost₂_pos : 0 < oneIntCost κ ρ t₂ ξ₂ :=
      mul_pos (mul_pos hκ hξ₂_pos) (Real.exp_pos _)
    linarith
  · -- Interior horizon `t₁ ≤ t₂ < T`: apply strict convexity of `reducedCost` on `Set.Iio T`.
    have ht₁_mem : t₁ ∈ Iio T := lt_of_le_of_lt ht₁t₂ ht₂_lt_T
    have ht₂_mem : t₂ ∈ Iio T := ht₂_lt_T
    have hTt₁_ne : T - t₁ ≠ 0 := sub_ne_zero.mpr ht₁_mem.ne'
    have hTt₂_ne : T - t₂ ≠ 0 := sub_ne_zero.mpr ht₂_mem.ne'
    let w₁ := u₁ / z_ε
    let w₂ := u₂ / z_ε
    have hw₁ : 0 ≤ w₁ := div_nonneg hu₁_nonneg hz.le
    have hw₂ : 0 ≤ w₂ := div_nonneg hu₂_nonneg hz.le
    have hwsum : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      rw [← add_div, husum, div_self hz.ne']
    have ht_bar_comb : w₁ * t₁ + w₂ * t₂ = t_bar := by
      dsimp only [w₁, w₂, t_bar]
      ring
    have hterm1 : oneIntCost κ ρ t₁ ξ₁ = w₁ * reducedCost κ ρ T z_ε t₁ := by
      rw [oneIntCost_def, reducedCost_def]
      dsimp only [w₁, u₁]
      field_simp [hz.ne', hTt₁_ne]
    have hterm2 : oneIntCost κ ρ t₂ ξ₂ = w₂ * reducedCost κ ρ T z_ε t₂ := by
      rw [oneIntCost_def, reducedCost_def]
      dsimp only [w₂, u₂]
      field_simp [hz.ne', hTt₂_ne]
    have hconv := strictConvexOn_reducedCost (ρ := ρ) (T := T) hκ hz
    rw [hcost_bar, hterm1, hterm2, ← ht_bar_comb]
    refine ⟨hconv.convexOn.2 ht₁_mem ht₂_mem hw₁ hw₂ hwsum, fun hξ₁p hξ₂p ht_lt ↦ ?_⟩
    have hw₁p : 0 < w₁ := div_pos (mul_pos (sub_pos.mpr ht₁_mem) hξ₁p) hz
    have hw₂p : 0 < w₂ := div_pos (mul_pos (sub_pos.mpr ht₂_mem) hξ₂p) hz
    exact hconv.2 ht₁_mem ht₂_mem ht_lt.ne hw₁p hw₂p hwsum

/-- **Theorem 4.1 (`Section 4.1`, line 567)** — Optimality of a single intervention over two
interventions: for any discount rate `ρ > 0` under `0 < z_ε / T ≤ ξ_M`, the optimal single
intervention `(t̂, ξ̂_ε)` from Theorem 3.2 (`theorem3_1_optimal_solution`) achieves cost at most
`oneIntCost κ ρ t₁ ξ₁ +
oneIntCost κ ρ t₂ ξ₂` for every feasible two-intervention schedule `(t₁, t₂, ξ₁, ξ₂)`, with
strict inequality whenever two non-trivial interventions occur at distinct times (`0 < ξ₁`,
`0 < ξ₂`, `t₁ < t₂`). -/
theorem theorem4_1_twoInterventions_optimal_is_single {κ ρ T ξ_M z_ε : ℝ} (hκ : 0 < κ)
    (hρ : 0 < ρ) (hT : 0 < T) (hξM : 0 < ξ_M) (hz : 0 < z_ε) (hq : z_ε / T ≤ ξ_M) :
    ∃ t_hat ξ_hat,
      FeasibleOneIntervention T ξ_M z_ε t_hat ξ_hat ∧
        ∀ t₁ t₂ ξ₁ ξ₂, FeasibleTwoInterventions T ξ_M z_ε t₁ t₂ ξ₁ ξ₂ →
          oneIntCost κ ρ t_hat ξ_hat ≤ oneIntCost κ ρ t₁ ξ₁ + oneIntCost κ ρ t₂ ξ₂ ∧
            (0 < ξ₁ → 0 < ξ₂ → t₁ < t₂ →
              oneIntCost κ ρ t_hat ξ_hat < oneIntCost κ ρ t₁ ξ₁ + oneIntCost κ ρ t₂ ξ₂) := by
  obtain ⟨t_hat, ξ_hat, hfeas1, hopt1, _⟩ :=
    theorem3_1_optimal_solution hκ hρ hT hξM hz hq
  refine ⟨t_hat, ξ_hat, hfeas1, fun t₁ t₂ ξ₁ ξ₂ hfeas2 ↦ ?_⟩
  obtain ⟨hfeas_bar, hle_bar, hlt_bar⟩ := twoInt_reduces_to_single_global hκ hz hfeas2
  have hle_hat := hopt1 _ _ hfeas_bar
  exact ⟨hle_hat.trans hle_bar, fun h1 h2 hlt ↦ hle_hat.trans_lt (hlt_bar h1 h2 hlt)⟩

/-- **Section 4.2 Alternative Sequential Approach (`lines 685–709`)**: in the interior regime,
given first-stage quantile contribution `(T - t̂₁) ξ̂₁ = z_ε - z̃_ε`, second-stage optimization
over `(t₂, ξ₂)` with `(T - t₂) ξ₂ = z̃_ε` yields `t̂₂ = T - 1 / ρ` and `ξ̂₂ = ρ z̃_ε`, and
subsequent first-stage optimization yields `t̂₁ = T - 1 / ρ = t̂₂` and
`ξ̂₁ = ρ (z_ε - z̃_ε)`, recovering `ξ̂₁ + ξ̂₂ = ρ z_ε`. -/
theorem theorem4_2_sequential_reduction {κ ρ T ξ_M z_ε z_tilde : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hT : 0 < T) (hξM : 0 < ξ_M) (hz : 0 < z_ε)
    (hzt_pos : 0 < z_tilde) (hzt_lt : z_tilde < z_ε)
    (hlow : 1 / T ≤ ρ) (hhigh : ρ ≤ ξ_M / z_ε) :
    let t_hat := T - 1 / ρ
    let ξ2_hat := ρ * z_tilde
    let ξ1_hat := ρ * (z_ε - z_tilde)
    FeasibleOneIntervention T ξ_M z_tilde t_hat ξ2_hat ∧
      FeasibleOneIntervention T ξ_M (z_ε - z_tilde) t_hat ξ1_hat ∧
      ξ1_hat + ξ2_hat = ρ * z_ε ∧
      FeasibleTwoInterventions T ξ_M z_ε t_hat t_hat ξ1_hat ξ2_hat := by
  intro t_hat ξ2_hat ξ1_hat
  have hhigh_tilde : ρ ≤ ξ_M / z_tilde := by
    refine hhigh.trans ?_
    exact div_le_div_of_nonneg_left hξM.le hzt_pos hzt_lt.le
  have hhigh_rem : ρ ≤ ξ_M / (z_ε - z_tilde) := by
    refine hhigh.trans ?_
    exact div_le_div_of_nonneg_left hξM.le (sub_pos.mpr hzt_lt) (by linarith)
  obtain ⟨hfeas2, _⟩ := theorem3_1_case1 hκ hρ hT hξM hzt_pos hlow hhigh_tilde
  obtain ⟨hfeas1, _⟩ := theorem3_1_case1 hκ hρ hT hξM (sub_pos.mpr hzt_lt) hlow hhigh_rem
  have hsum : ξ1_hat + ξ2_hat = ρ * z_ε := by
    dsimp only [ξ1_hat, ξ2_hat]
    ring
  have hξ_bound : ρ * z_ε ≤ ξ_M := (le_div_iff₀ hz).mp hhigh
  refine ⟨hfeas2, hfeas1, hsum, ?_⟩
  refine ⟨hfeas1.1, le_rfl, hfeas1.2.1, hfeas1.2.2.1.le, hfeas2.2.2.1.le, ?_, ?_⟩
  · rw [hsum]
    exact hξ_bound
  · have h1 := hfeas1.2.2.2.2
    have h2 := hfeas2.2.2.2.2
    linarith

/-- Feasibility predicate for Section 4.3 (`\eqref{2intervention2}`): two interventions whose
capacities sum to a prescribed total capacity `ξ₁ + ξ₂ = ξ_tot` and satisfy the emission
quantile constraint `(T - t₁) ξ₁ + (T - t₂) ξ₂ = z_ε`. -/
def FeasibleMaxTotalCapacity (T ξ_tot z_ε t₁ t₂ ξ₁ ξ₂ : ℝ) : Prop :=
  0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ T ∧ 0 ≤ ξ₁ ∧ 0 ≤ ξ₂ ∧ ξ₁ + ξ₂ = ξ_tot ∧
    (T - t₁) * ξ₁ + (T - t₂) * ξ₂ = z_ε

/-- Characterization of `FeasibleMaxTotalCapacity`. -/
@[simp]
theorem feasibleMaxTotalCapacity_iff (T ξ_tot z_ε t₁ t₂ ξ₁ ξ₂ : ℝ) :
    FeasibleMaxTotalCapacity T ξ_tot z_ε t₁ t₂ ξ₁ ξ₂ ↔
      0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ T ∧ 0 ≤ ξ₁ ∧ 0 ≤ ξ₂ ∧ ξ₁ + ξ₂ = ξ_tot ∧
        (T - t₁) * ξ₁ + (T - t₂) * ξ₂ = z_ε := Iff.rfl

/-- **Section 4.3 Algebraic Reduction (`\eqref{718}`–`\eqref{726}`)**: when `ξ₁ + ξ₂ = ξ_tot`
and `(T - t₁) ξ₁ + (T - t₂) ξ₂ = z_ε`, we have `(t₂ - t₁) ξ₁ = z_ε - (T - t₂) ξ_tot` and
`ξ₁ exp(-ρ t₁) + ξ₂ exp(-ρ t₂) = ξ_tot exp(-ρ t₂) + ξ₁ (exp(-ρ t₁) - exp(-ρ t₂))`. -/
theorem maxTotalCapacity_algebra {ρ T ξ_tot z_ε t₁ t₂ ξ₁ ξ₂ : ℝ}
    (hsum : ξ₁ + ξ₂ = ξ_tot) (hbind : (T - t₁) * ξ₁ + (T - t₂) * ξ₂ = z_ε) :
    (t₂ - t₁) * ξ₁ = z_ε - (T - t₂) * ξ_tot ∧
      ξ₁ * Real.exp (-ρ * t₁) + ξ₂ * Real.exp (-ρ * t₂) =
        ξ_tot * Real.exp (-ρ * t₂) + ξ₁ * (Real.exp (-ρ * t₁) - Real.exp (-ρ * t₂)) := by
  have hξ₂ : ξ₂ = ξ_tot - ξ₁ := by linarith
  refine ⟨?_, ?_⟩
  · rw [← hbind, hξ₂]
    ring
  · rw [hξ₂]
    ring

/-- **Section 4.3 Stationarity Function (`\eqref{773}`)**: for `ρ > 0` and `t₂ ≥ t₁`, the
auxiliary function `g(t₂) = exp(-ρ t₂) - (1 - ρ (t₂ - t₁)) exp(-ρ t₁)` vanishes if and only if
`t₂ = t₁` (by strict convexity of `x ↦ exp(-x)` at `x = 0`). -/
theorem maxTotalCapacity_g_eq_zero_iff {ρ t₁ t₂ : ℝ} (hρ : 0 < ρ) :
    Real.exp (-ρ * t₂) - (1 - ρ * (t₂ - t₁)) * Real.exp (-ρ * t₁) = 0 ↔ t₂ = t₁ := by
  constructor
  · intro hg
    have hexp_pos : 0 < Real.exp (-ρ * t₁) := Real.exp_pos _
    have hdiv : Real.exp (-ρ * (t₂ - t₁)) = 1 - ρ * (t₂ - t₁) := by
      have h1 : Real.exp (-ρ * t₂) = (1 - ρ * (t₂ - t₁)) * Real.exp (-ρ * t₁) := by linarith
      have h2 : Real.exp (-ρ * t₂) = Real.exp (-ρ * (t₂ - t₁)) * Real.exp (-ρ * t₁) := by
        rw [← Real.exp_add]
        ring_nf
      rw [h2] at h1
      exact mul_right_cancel₀ hexp_pos.ne' h1
    have hle := Real.add_one_le_exp (-ρ * (t₂ - t₁))
    have hzero : -ρ * (t₂ - t₁) = 0 := by
      by_contra hne
      have hlt := Real.add_one_lt_exp hne
      linarith
    have hdiff : t₂ - t₁ = 0 := (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr hρ.ne')
    linarith
  · rintro rfl
    simp

/-- **Theorem 4.3 (`Section 4.3`, `\eqref{2intervention2}`, lines 712–781)** — Optimality of a
single intervention under prescribed total capacity `ξ₁ + ξ₂ = ξ_tot`: the single intervention
at `t* = T - z_ε / ξ_tot` with full capacity `ξ_tot` is feasible and achieves strictly lower
discounted cost than any genuine two-intervention split (`0 < ξ₁`, `0 < ξ₂`, `t₁ < t₂`). -/
theorem theorem4_3_maxTotalCapacity_optimal_is_single {ρ T ξ_tot z_ε : ℝ} (hρ : 0 < ρ)
    (hξ : 0 < ξ_tot) (hz : 0 < z_ε) (hq : z_ε ≤ ξ_tot * T) :
    let t_star := T - z_ε / ξ_tot
    FeasibleMaxTotalCapacity T ξ_tot z_ε t_star t_star ξ_tot 0 ∧
      ∀ t₁ t₂ ξ₁ ξ₂, FeasibleMaxTotalCapacity T ξ_tot z_ε t₁ t₂ ξ₁ ξ₂ →
        ξ_tot * Real.exp (-ρ * t_star) ≤ ξ₁ * Real.exp (-ρ * t₁) + ξ₂ * Real.exp (-ρ * t₂) ∧
          (0 < ξ₁ → 0 < ξ₂ → t₁ < t₂ →
            ξ_tot * Real.exp (-ρ * t_star) <
              ξ₁ * Real.exp (-ρ * t₁) + ξ₂ * Real.exp (-ρ * t₂)) := by
  intro t_star
  have hzq_le_T : z_ε / ξ_tot ≤ T := (div_le_iff₀ hξ).mpr (by linarith)
  have hzq_nonneg : 0 ≤ z_ε / ξ_tot := div_nonneg hz.le hξ.le
  have hfeas_star : FeasibleMaxTotalCapacity T ξ_tot z_ε t_star t_star ξ_tot 0 := by
    refine ⟨by linarith, le_rfl, by linarith, hξ.le, le_rfl, by ring, ?_⟩
    dsimp only [t_star]
    have hsub : T - (T - z_ε / ξ_tot) = z_ε / ξ_tot := by ring
    rw [hsub, mul_zero, add_zero]
    exact div_mul_cancel₀ z_ε hξ.ne'
  refine ⟨hfeas_star, fun t₁ t₂ ξ₁ ξ₂ hfeas ↦ ?_⟩
  rcases hfeas with ⟨_, ht₁t₂, _, hξ₁0, hξ₂0, hsum, hbind⟩
  let w₁ := ξ₁ / ξ_tot
  let w₂ := ξ₂ / ξ_tot
  have hw₁ : 0 ≤ w₁ := div_nonneg hξ₁0 hξ.le
  have hw₂ : 0 ≤ w₂ := div_nonneg hξ₂0 hξ.le
  have hwsum : w₁ + w₂ = 1 := by
    dsimp only [w₁, w₂]
    rw [← add_div, hsum, div_self hξ.ne']
  have ht_comb : w₁ * t₁ + w₂ * t₂ = t_star := by
    dsimp only [w₁, w₂, t_star]
    have h1 : ξ₁ * t₁ + ξ₂ * t₂ = ξ_tot * T - z_ε := by linear_combination T * hsum - hbind
    calc
      (ξ₁ / ξ_tot) * t₁ + (ξ₂ / ξ_tot) * t₂ = (ξ₁ * t₁ + ξ₂ * t₂) / ξ_tot := by ring
      _ = (ξ_tot * T - z_ε) / ξ_tot := by rw [h1]
      _ = T - z_ε / ξ_tot := by field_simp [hξ.ne']
  have hconv : StrictConvexOn ℝ univ (fun t : ℝ ↦ Real.exp (-ρ * t)) := by
    refine strictConvexOn_of_deriv2_pos convex_univ ?_ ?_
    · intro t _
      fun_prop
    · intro t _
      have hd1 : deriv (fun s : ℝ ↦ Real.exp (-ρ * s)) = fun s ↦ -ρ * Real.exp (-ρ * s) := by
        ext s
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-ρ * r)) (Real.exp (-ρ * s) * (-ρ)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-ρ)).exp
        rw [h1.deriv]
        ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ -ρ * Real.exp (-ρ * s))
          (-ρ * (Real.exp (-ρ * t) * (-ρ))) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-ρ * r)) (Real.exp (-ρ * t) * (-ρ)) t := by
          simpa using ((hasDerivAt_id t).const_mul (-ρ)).exp
        exact h1.const_mul (-ρ)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [hd1, hd2.deriv]
      have hpos : 0 < ρ ^ 2 * Real.exp (-ρ * t) := mul_pos (sq_pos_of_pos hρ) (Real.exp_pos _)
      linarith
  have hjen_le : Real.exp (-ρ * t_star) ≤ w₁ * Real.exp (-ρ * t₁) + w₂ * Real.exp (-ρ * t₂) := by
    rw [← ht_comb]
    exact hconv.convexOn.2 (mem_univ t₁) (mem_univ t₂) hw₁ hw₂ hwsum
  have hmul_le := mul_le_mul_of_nonneg_left hjen_le hξ.le
  have hrhs_eq : ξ_tot * (w₁ * Real.exp (-ρ * t₁) + w₂ * Real.exp (-ρ * t₂)) =
      ξ₁ * Real.exp (-ρ * t₁) + ξ₂ * Real.exp (-ρ * t₂) := by
    dsimp only [w₁, w₂]
    field_simp [hξ.ne']
  rw [hrhs_eq] at hmul_le
  refine ⟨hmul_le, fun hξ₁p hξ₂p ht_lt ↦ ?_⟩
  have hw₁p : 0 < w₁ := div_pos hξ₁p hξ
  have hw₂p : 0 < w₂ := div_pos hξ₂p hξ
  have hjen_lt : Real.exp (-ρ * t_star) < w₁ * Real.exp (-ρ * t₁) + w₂ * Real.exp (-ρ * t₂) := by
    rw [← ht_comb]
    exact hconv.2 (mem_univ t₁) (mem_univ t₂) ht_lt.ne hw₁p hw₂p hwsum
  have hmul_lt := mul_lt_mul_of_pos_left hjen_lt hξ
  rwa [hrhs_eq] at hmul_lt

end Papers.arxiv_2407_05774
