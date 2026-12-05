module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v2 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Individual-Based Model, Continuum Limit, and Heterogeneous Cell PDE System

Formalization under standard Lean axioms of the discrete branching biased random walk, its exact
algebraic balance decomposition, the rigorous continuum limit to the multi-phenotype porous-medium
PDE system, mobility scaling, and the travelling-wave reduction for heterogeneous cell populations.

## Main declarations

* Individual-based model quantities and exact discrete balance decomposition (stated on Mathlib's
  `PosPart.posPart` (`x⁺`) and `NegPart.negPart` (`x⁻`)):
  `discreteDensity`, `cellularPressure`, `divisionProb`, `deathProb`, `quiescenceProb`,
  `divisionProb_add_deathProb_add_quiescenceProb`, `one_add_divisionProb_sub_deathProb`,
  `moveProb`, `stayProb`, `stayProb_mem_Ioc`, `balanceUpdate`, `movementFluxOp`,
  `balanceUpdate_sub_self_eq`.
* Second-order finite-difference and continuum limit theorems:
  `tendsto_centralSecondDiff_div_sq`, `tendsto_movementFluxOp_div_sq`,
  `tendsto_balanceUpdate_continuumLimit`, `hasDerivAt_continuumLimit_of_balanceUpdate`,
  `strictMono_mobility_of_tendsto`, `gammaFromMobility`, `mobility_scaling_gammaFromMobility`,
  `strictMono_gammaFromMobility`.
* Continuum PDE predicates and travelling-wave reduction:
  `IsContinuumPDESolution`, `IsHeterogeneousCellPDESolution`, `IsTravellingWaveODESolution`,
  `isHeterogeneousCellPDESolution_of_isContinuumPDESolution`,
  `isHeterogeneousCellPDESolution_travellingWave`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v2`):
* Section 1.2 (`\label{sec:section1p2}`, `\label{eq:PDEmodel}`–`\label{eq:PDEmodel_3}`):
  `cellularPressure`, `IsHeterogeneousCellPDESolution`.
* Section 2.1 (`\label{sec:ibmodn}`, line 226):
  `discreteDensity`, `cellularPressure`, `divisionProb`, `deathProb`, `quiescenceProb`,
  `moveProb`, `stayProb`, `stayProb_mem_Ioc`.
* Section 2.2:
  `balanceUpdate`, `strictMono_mobility_of_tendsto`, `IsContinuumPDESolution`,
  `isHeterogeneousCellPDESolution_of_isContinuumPDESolution`.
* Section 3 (`\label{sec:section4}`, `\label{eq:PDEmodelTW}`–`\label{eq:PDEmodelTW_2}`):
  `IsTravellingWaveODESolution`, `isHeterogeneousCellPDESolution_travellingWave`.
* Section 4.1:
  `gammaFromMobility`, `mobility_scaling_gammaFromMobility`, `strictMono_gammaFromMobility`.
* Appendix A (`\label{app:appendixA}`, lines 791–922):
  `one_add_divisionProb_sub_deathProb`, `movementFluxOp`, `balanceUpdate_sub_self_eq`,
  `tendsto_centralSecondDiff_div_sq`, `tendsto_movementFluxOp_div_sq`,
  `tendsto_balanceUpdate_continuumLimit`, `hasDerivAt_continuumLimit_of_balanceUpdate`,
  `strictMono_mobility_of_tendsto`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace Papers.arxiv_2412_08535

private lemma posPart_sub_posPart_neg (x : ℝ) : x⁺ - (-x)⁺ = x := by
  rw [posPart_neg, posPart_sub_negPart]

private lemma posPart_div_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : (x / c)⁺ = x⁺ / c := by
  rw [posPart_def, posPart_def, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm x, mul_comm (max x 0), mul_max_of_nonneg _ _ (inv_nonneg.mpr hc), mul_zero]

private lemma continuous_posPart : Continuous (PosPart.posPart : ℝ → ℝ) := by
  have heq : (PosPart.posPart : ℝ → ℝ) = fun x : ℝ ↦ max x 0 :=
    funext posPart_def
  rw [heq]; exact continuous_id.max continuous_const

/-! ### 1. Individual-Based Model Definitions and Exact Balance Decomposition -/

section IndividualBasedModel

/-- Cell density `N / Δx` at a lattice site with cell count `N` and spatial mesh size `Δx`. -/
def discreteDensity (Δx N : ℝ) : ℝ := N / Δx

/-- Definitional unfolding of `discreteDensity`. -/
theorem discreteDensity_def (Δx N : ℝ) : discreteDensity Δx N = N / Δx := by rw [discreteDensity]

/-- Cellular pressure `p = ∑ i, ω i * n i` weighted by phenotype stiffness/size parameters `ω`. -/
def cellularPressure {I : ℕ} (ω n : Fin I → ℝ) : ℝ := ∑ i, ω i * n i

/-- Definitional unfolding of `cellularPressure`. -/
theorem cellularPressure_def {I : ℕ} (ω n : Fin I → ℝ) :
    cellularPressure ω n = ∑ i, ω i * n i := by rw [cellularPressure]

@[simp, grind =]
theorem cellularPressure_zero {I : ℕ} (ω : Fin I → ℝ) :
    cellularPressure ω 0 = 0 := by simp [cellularPressure_def]

/-- Cellular pressure is additive in the density vector. -/
theorem cellularPressure_add {I : ℕ} (ω n₁ n₂ : Fin I → ℝ) :
    cellularPressure ω (n₁ + n₂) = cellularPressure ω n₁ + cellularPressure ω n₂ := by
  simp [cellularPressure_def, mul_add, Finset.sum_add_distrib]

/-- Cellular pressure is homogeneous in the density vector. -/
theorem cellularPressure_smul {I : ℕ} (ω : Fin I → ℝ) (c : ℝ) (n : Fin I → ℝ) :
    cellularPressure ω (c • n) = c * cellularPressure ω n := by
  simp only [cellularPressure_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Cellular pressure is nonnegative when weights and densities are nonnegative. -/
theorem cellularPressure_nonneg {I : ℕ} {ω n : Fin I → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hn : ∀ i, 0 ≤ n i) : 0 ≤ cellularPressure ω n := by
  rw [cellularPressure_def]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hω i) (hn i)

/-- Probability `τ * Gval⁺` of cell division over time step `τ` at net growth rate `Gval`. -/
def divisionProb (τ Gval : ℝ) : ℝ := τ * Gval⁺

/-- Probability `τ * Gval⁻` of cell death over time step `τ` at net growth rate `Gval`. -/
def deathProb (τ Gval : ℝ) : ℝ := τ * Gval⁻

/-- Probability `1 - τ * |Gval|` of cell quiescence over time step `τ` at net growth rate `Gval`. -/
def quiescenceProb (τ Gval : ℝ) : ℝ := 1 - τ * |Gval|

/-- Definitional unfolding of `divisionProb`. -/
theorem divisionProb_def (τ Gval : ℝ) : divisionProb τ Gval = τ * Gval⁺ := by
  rw [divisionProb]

/-- Definitional unfolding of `deathProb`. -/
theorem deathProb_def (τ Gval : ℝ) : deathProb τ Gval = τ * Gval⁻ := by rw [deathProb]

/-- Definitional unfolding of `quiescenceProb`. -/
theorem quiescenceProb_def (τ Gval : ℝ) : quiescenceProb τ Gval = 1 - τ * |Gval| := by
  rw [quiescenceProb]

/-- The division, death, and quiescence probabilities sum to `1`. -/
@[simp, grind =]
theorem divisionProb_add_deathProb_add_quiescenceProb (τ g : ℝ) :
    divisionProb τ g + deathProb τ g + quiescenceProb τ g = 1 := by
  rw [divisionProb_def, deathProb_def, quiescenceProb_def, ← mul_add, posPart_add_negPart]; ring

/-- Expected multiplicative factor `1 + P(division) - P(death) = 1 + τ * g` from branching. -/
@[simp, grind =]
theorem one_add_divisionProb_sub_deathProb (τ g : ℝ) :
    1 + divisionProb τ g - deathProb τ g = 1 + τ * g := by
  rw [divisionProb_def, deathProb_def, add_sub_assoc, ← mul_sub, posPart_sub_negPart]

/-- Under `0 < τ` and `τ * |g| ≤ 1`, the division probability lies in `[0, 1]`. -/
theorem divisionProb_mem_Icc {τ g : ℝ} (hτ : 0 < τ) (hbound : τ * |g| ≤ 1) :
    divisionProb τ g ∈ Icc (0 : ℝ) 1 := by
  rw [divisionProb_def]
  have hle : g⁺ ≤ |g| := by rw [← posPart_add_negPart]; linarith [negPart_nonneg g]
  exact ⟨mul_nonneg hτ.le (posPart_nonneg g), (mul_le_mul_of_nonneg_left hle hτ.le).trans hbound⟩

/-- Under `0 < τ` and `τ * |g| ≤ 1`, the death probability lies in `[0, 1]`. -/
theorem deathProb_mem_Icc {τ g : ℝ} (hτ : 0 < τ) (hbound : τ * |g| ≤ 1) :
    deathProb τ g ∈ Icc (0 : ℝ) 1 := by
  rw [deathProb_def]
  have hle : g⁻ ≤ |g| := by rw [← posPart_add_negPart]; linarith [posPart_nonneg g]
  exact ⟨mul_nonneg hτ.le (negPart_nonneg g), (mul_le_mul_of_nonneg_left hle hτ.le).trans hbound⟩

/-- Under `0 < τ` and `τ * |g| ≤ 1`, the quiescence probability lies in `[0, 1]`. -/
theorem quiescenceProb_mem_Icc {τ g : ℝ} (hτ : 0 < τ) (hbound : τ * |g| ≤ 1) :
    quiescenceProb τ g ∈ Icc (0 : ℝ) 1 := by
  rw [quiescenceProb_def]
  exact ⟨sub_nonneg.mpr hbound, by linarith [mul_nonneg hτ.le (abs_nonneg g)]⟩

/-- Probability `γ * Δp⁺ / (2 * pbar)` of moving to a neighbouring site with pressure drop `Δp`. -/
def moveProb (γ pbar Δp : ℝ) : ℝ := γ * Δp⁺ / (2 * pbar)

/-- Probability `1 - (M_L + M_R)` of remaining stationary at the current lattice site. -/
def stayProb (γ pbar ΔpL ΔpR : ℝ) : ℝ := 1 - (moveProb γ pbar ΔpL + moveProb γ pbar ΔpR)

/-- Definitional unfolding of `moveProb`. -/
theorem moveProb_def (γ pbar Δp : ℝ) : moveProb γ pbar Δp = γ * Δp⁺ / (2 * pbar) := by
  rw [moveProb]

/-- Definitional unfolding of `stayProb`. -/
theorem stayProb_def (γ pbar ΔpL ΔpR : ℝ) :
    stayProb γ pbar ΔpL ΔpR = 1 - (moveProb γ pbar ΔpL + moveProb γ pbar ΔpR) := by rw [stayProb]

/-- Directional movement probability is nonnegative when `0 ≤ γ` and `0 < pbar`. -/
theorem moveProb_nonneg {γ pbar : ℝ} (hγ : 0 ≤ γ) (hpbar : 0 < pbar) (Δp : ℝ) :
    0 ≤ moveProb γ pbar Δp := by
  rw [moveProb_def]; exact div_nonneg (mul_nonneg hγ (posPart_nonneg Δp)) (by linarith)

/-- Left move, right move, and stationary probabilities sum to `1`. -/
@[simp, grind =]
theorem moveProb_add_stayProb (γ pbar ΔpL ΔpR : ℝ) :
    moveProb γ pbar ΔpL + moveProb γ pbar ΔpR + stayProb γ pbar ΔpL ΔpR = 1 := by
  rw [stayProb_def]; ring

/-- Under `0 ≤ γ`, `0 < pbar`, and `moveProb γ pbar ΔpL + moveProb γ pbar ΔpR < 1`, each
directional movement probability and their sum lie in `[0, 1)`, and the stationary probability
`stayProb γ pbar ΔpL ΔpR` lies in `(0, 1]`. -/
theorem stayProb_mem_Ioc {γ pbar ΔpL ΔpR : ℝ}
    (hγ : 0 ≤ γ) (hpbar : 0 < pbar)
    (hbound : moveProb γ pbar ΔpL + moveProb γ pbar ΔpR < 1) :
    moveProb γ pbar ΔpL ∈ Ico (0 : ℝ) 1 ∧
      moveProb γ pbar ΔpR ∈ Ico (0 : ℝ) 1 ∧
      (moveProb γ pbar ΔpL + moveProb γ pbar ΔpR) ∈ Ico (0 : ℝ) 1 ∧
      stayProb γ pbar ΔpL ΔpR ∈ Ioc (0 : ℝ) 1 := by
  have hL := moveProb_nonneg hγ hpbar ΔpL
  have hR := moveProb_nonneg hγ hpbar ΔpR
  rw [stayProb_def]
  exact ⟨⟨hL, by linarith⟩, ⟨hR, by linarith⟩, ⟨add_nonneg hL hR, hbound⟩,
    ⟨by linarith, by linarith⟩⟩

/-- One-step discrete mass-balance update for phenotype density `ni` driven by pressure field `p`
and net growth function `Gi` with time step `τ`, space step `Δx`, sensitivity `γ`, and homeostatic
pressure `pbar`. -/
def balanceUpdate (τ Δx γ pbar : ℝ) (Gi : ℝ → ℝ) (ni p : ℝ → ℝ) (x : ℝ) : ℝ :=
  ni x * (1 + τ * Gi (p x)) *
    (1 - moveProb γ pbar (p x - p (x + Δx)) - moveProb γ pbar (p x - p (x - Δx))) +
  ni (x + Δx) * (1 + τ * Gi (p (x + Δx))) * moveProb γ pbar (p (x + Δx) - p x) +
  ni (x - Δx) * (1 + τ * Gi (p (x - Δx))) * moveProb γ pbar (p (x - Δx) - p x)

/-- Definitional unfolding of `balanceUpdate`. -/
theorem balanceUpdate_def (τ Δx γ pbar : ℝ) (Gi : ℝ → ℝ) (ni p : ℝ → ℝ) (x : ℝ) :
    balanceUpdate τ Δx γ pbar Gi ni p x =
      ni x * (1 + τ * Gi (p x)) *
        (1 - moveProb γ pbar (p x - p (x + Δx)) - moveProb γ pbar (p x - p (x - Δx))) +
      ni (x + Δx) * (1 + τ * Gi (p (x + Δx))) * moveProb γ pbar (p (x + Δx) - p x) +
      ni (x - Δx) * (1 + τ * Gi (p (x - Δx))) * moveProb γ pbar (p (x - Δx) - p x) := by
  rw [balanceUpdate]

/-- Discrete upwind pressure-gradient flux operator acting on density profile `f` and pressure
profile `q` at point `x` with spatial step `Δx`. -/
def movementFluxOp (q f : ℝ → ℝ) (Δx x : ℝ) : ℝ :=
  f x * (q (x + Δx) - 2 * q x + q (x - Δx)) +
  (f (x + Δx) - f x) * (q (x + Δx) - q x)⁺ +
  (f (x - Δx) - f x) * (q (x - Δx) - q x)⁺

/-- Definitional unfolding of `movementFluxOp`. -/
theorem movementFluxOp_def (q f : ℝ → ℝ) (Δx x : ℝ) :
    movementFluxOp q f Δx x =
      f x * (q (x + Δx) - 2 * q x + q (x - Δx)) +
      (f (x + Δx) - f x) * (q (x + Δx) - q x)⁺ +
      (f (x - Δx) - f x) * (q (x - Δx) - q x)⁺ := by
  rw [movementFluxOp]

private lemma single_flux_identity (q f : ℝ → ℝ) (γ pbar Δx x : ℝ) :
    f x * (1 - moveProb γ pbar (q x - q (x + Δx)) - moveProb γ pbar (q x - q (x - Δx))) +
      f (x + Δx) * moveProb γ pbar (q (x + Δx) - q x) +
      f (x - Δx) * moveProb γ pbar (q (x - Δx) - q x) - f x =
    (γ / (2 * pbar)) * movementFluxOp q f Δx x := by
  have hR : (q (x + Δx) - q x)⁺ - (q x - q (x + Δx))⁺ = q (x + Δx) - q x := by
    have hneg : q x - q (x + Δx) = -(q (x + Δx) - q x) := by ring
    rw [hneg, posPart_sub_posPart_neg]
  have hL : (q (x - Δx) - q x)⁺ - (q x - q (x - Δx))⁺ = q (x - Δx) - q x := by
    have hneg : q x - q (x - Δx) = -(q (x - Δx) - q x) := by ring
    rw [hneg, posPart_sub_posPart_neg]
  rw [moveProb_def, moveProb_def, moveProb_def, moveProb_def, movementFluxOp_def]
  have h1 : q (x + Δx) - 2 * q x + q (x - Δx) =
      ((q (x + Δx) - q x)⁺ - (q x - q (x + Δx))⁺) +
      ((q (x - Δx) - q x)⁺ - (q x - q (x - Δx))⁺) := by rw [hR, hL]; ring
  rw [h1]
  ring

/-- Exact algebraic decomposition of the discrete balance increment `balanceUpdate - ni x` into a
pure movement flux term and an `O(τ)` growth-plus-flux term, with no truncation error. -/
theorem balanceUpdate_sub_self_eq (τ Δx γ pbar : ℝ) (Gi ni p : ℝ → ℝ) (x : ℝ) :
    balanceUpdate τ Δx γ pbar Gi ni p x - ni x =
      (γ / (2 * pbar)) * movementFluxOp p ni Δx x +
      τ * (Gi (p x) * ni x +
        (γ / (2 * pbar)) * movementFluxOp p (fun y ↦ Gi (p y) * ni y) Δx x) := by
  have h1 := single_flux_identity p ni γ pbar Δx x
  have h2 := single_flux_identity p (fun y ↦ Gi (p y) * ni y) γ pbar Δx x
  rw [balanceUpdate_def]
  linear_combination h1 + τ * h2

end IndividualBasedModel

/-! ### 2. Second-Order Finite-Difference and Continuum Limit Theorems -/

section ContinuumLimit

/-- Convergence of the central second-order finite difference `(q(x+h) - 2 q(x) + q(x-h)) / h^2`
to `q''` as `h → 0⁺`, given classical differentiability of `q` near `x` and differentiability of
`q'` at `x`. -/
theorem tendsto_centralSecondDiff_div_sq {q q'Fun : ℝ → ℝ} {q'' x : ℝ}
    (hq : ∀ᶠ y in 𝓝 x, HasDerivAt q (q'Fun y) y) (hq' : HasDerivAt q'Fun q'' x) :
    Tendsto (fun h : ℝ ↦ (q (x + h) - 2 * q x + q (x - h)) / h ^ 2) (𝓝[>] 0) (𝓝 q'') := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hq'lim : ∀ᶠ y in 𝓝 x, |q'Fun y - q'Fun x - (y - x) * q''| ≤ (ε / 4) * |y - x| := by
    have ho := hq'.hasFDerivAt.isLittleO.bound (show 0 < ε / 4 by linarith)
    filter_upwards [ho] with y hy
    simpa [Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] using hy
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hq
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hq'lim
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)] with h ⟨hh0, hhδ⟩
  have hh1 : h < δ₁ := lt_of_lt_of_le hhδ (min_le_left _ _)
  have hh2 : h < δ₂ := lt_of_lt_of_le hhδ (min_le_right _ _)
  let φ : ℝ → ℝ := fun s ↦ q (x + s) - 2 * q x + q (x - s) - s ^ 2 * q''
  let φ' : ℝ → ℝ := fun s ↦ q'Fun (x + s) - q'Fun (x - s) - 2 * s * q''
  have hφ : ∀ s ∈ Icc 0 h, HasDerivAt φ (φ' s) s := by
    intro s hs
    have hps : dist (x + s) x < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hh1
    have hms : dist (x - s) x < δ₁ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 hh1
    have hd1 : HasDerivAt (fun u : ℝ ↦ q (x + u)) (q'Fun (x + s)) s := by
      have hcomp := (hb₁ hps).comp s ((hasDerivAt_id s).const_add x)
      simpa [Function.comp_def] using hcomp
    have hd2 : HasDerivAt (fun u : ℝ ↦ q (x - u)) (-q'Fun (x - s)) s := by
      have hcomp := (hb₁ hms).comp s ((hasDerivAt_id s).const_sub x)
      simpa [Function.comp_def] using hcomp
    have hd3 : HasDerivAt (fun u : ℝ ↦ u ^ 2 * q'') (2 * s * q'') s := by
      simpa [pow_one] using (hasDerivAt_pow 2 s).mul_const q''
    have hsub := ((hd1.sub_const (2 * q x)).fun_add hd2).fun_sub hd3
    have hder : q'Fun (x + s) + -q'Fun (x - s) - 2 * s * q'' = φ' s := by simp only [φ']; ring
    rw [hder] at hsub
    exact hsub
  have hφcont : ContinuousOn φ (Icc 0 h) := fun s hs ↦ (hφ s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hcIoo, hc_eq⟩ :=
    exists_hasDerivAt_eq_slope φ φ' hh0 hφcont (fun s hs ↦ hφ s (Ioo_subset_Icc_self hs))
  have hc0 : 0 < c := hcIoo.1
  have hch : c < h := hcIoo.2
  have hφh : φ h = h * φ' c := by
    have hφ0 : φ 0 = 0 := by simp only [φ, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul]; ring
    rw [hφ0, sub_zero, sub_zero] at hc_eq
    have hhne : h ≠ 0 := hh0.ne'
    calc
      φ h = h * (φ h / h) := by field_simp [hhne]
      _ = h * φ' c := by rw [hc_eq]
  have hcp : dist (x + c) x < δ₂ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hc0]; exact lt_trans hch hh2
  have hcm : dist (x - c) x < δ₂ := by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hc0]; exact lt_trans hch hh2
  have hep := hb₂ hcp
  have hem := hb₂ hcm
  rw [add_sub_cancel_left, abs_of_pos hc0] at hep
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hc0] at hem
  have hφ'c : |φ' c| ≤ (ε / 2) * c := by
    have hsplit : φ' c =
        (q'Fun (x + c) - q'Fun x - c * q'') - (q'Fun (x - c) - q'Fun x - (-c) * q'') := by
      simp only [φ']; ring
    rw [hsplit]
    calc
      |(q'Fun (x + c) - q'Fun x - c * q'') - (q'Fun (x - c) - q'Fun x - (-c) * q'')|
          ≤ |q'Fun (x + c) - q'Fun x - c * q''| + |q'Fun (x - c) - q'Fun x - (-c) * q''| :=
        abs_sub _ _
      _ ≤ (ε / 4) * c + (ε / 4) * c := add_le_add hep hem
      _ = (ε / 2) * c := by ring
  have hdist : dist ((q (x + h) - 2 * q x + q (x - h)) / h ^ 2) q'' = |φ h| / h ^ 2 := by
    have hhne : h ≠ 0 := hh0.ne'
    have heq : (q (x + h) - 2 * q x + q (x - h)) / h ^ 2 - q'' = φ h / h ^ 2 := by
      simp only [φ]; field_simp [hhne]
    rw [Real.dist_eq, heq, abs_div, abs_of_pos (pow_pos hh0 2)]
  rw [hdist, hφh, abs_mul, abs_of_pos hh0]
  have hle : h * |φ' c| / h ^ 2 ≤ ε / 2 := by
    have h1 : h * |φ' c| ≤ h * ((ε / 2) * h) :=
      mul_le_mul_of_nonneg_left (hφ'c.trans (mul_le_mul_of_nonneg_left hch.le (by linarith))) hh0.le
    rw [div_le_iff₀ (pow_pos hh0 2)]
    linarith [show h * ((ε / 2) * h) = (ε / 2) * h ^ 2 by ring]
  linarith

private lemma tendsto_sub_div_pos_right {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    Tendsto (fun h : ℝ ↦ (g (x + h) - g x) / h) (𝓝[>] 0) (𝓝 g') := by
  simpa [div_eq_inv_mul, smul_eq_mul] using hg.tendsto_slope_zero_right

private lemma tendsto_sub_div_pos_left {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    Tendsto (fun h : ℝ ↦ (g (x - h) - g x) / h) (𝓝[>] 0) (𝓝 (-g')) := by
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); exact neg_lt_zero.mpr hh⟩
  have hmul : Tendsto (fun h : ℝ ↦ -((-h)⁻¹ * (g (x + -h) - g x))) (𝓝[>] 0) (𝓝 (-g')) := by
    simpa [Function.comp_def, smul_eq_mul] using (hg.tendsto_slope_zero_left.comp hneg).neg
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hhne : h ≠ 0 := hh.ne'
  rw [← sub_eq_add_neg]; field_simp [hhne]

/-- Convergence of the scaled discrete movement flux operator `movementFluxOp q f h x / h^2` to
`f x * q'' + f' * q'Fun x` as `h → 0⁺`, valid for every value of `q'Fun x ∈ ℝ` (including `0`). -/
theorem tendsto_movementFluxOp_div_sq {f q q'Fun : ℝ → ℝ} {f' q'' x : ℝ}
    (hf : HasDerivAt f f' x) (hq : ∀ᶠ y in 𝓝 x, HasDerivAt q (q'Fun y) y)
    (hq' : HasDerivAt q'Fun q'' x) :
    Tendsto (fun h : ℝ ↦ movementFluxOp q f h x / h ^ 2) (𝓝[>] 0)
      (𝓝 (f x * q'' + f' * q'Fun x)) := by
  have hqAt : HasDerivAt q (q'Fun x) x := hq.self_of_nhds
  have h1 : Tendsto (fun h : ℝ ↦ f x * ((q (x + h) - 2 * q x + q (x - h)) / h ^ 2))
      (𝓝[>] 0) (𝓝 (f x * q'')) :=
    (tendsto_centralSecondDiff_div_sq hq hq').const_mul (f x)
  have h2 : Tendsto (fun h : ℝ ↦ ((f (x + h) - f x) / h) * ((q (x + h) - q x) / h)⁺)
      (𝓝[>] 0) (𝓝 (f' * (q'Fun x)⁺)) :=
    (tendsto_sub_div_pos_right hf).mul
      ((continuous_posPart.tendsto (q'Fun x)).comp (tendsto_sub_div_pos_right hqAt))
  have h3 : Tendsto (fun h : ℝ ↦ ((f (x - h) - f x) / h) * ((q (x - h) - q x) / h)⁺)
      (𝓝[>] 0) (𝓝 ((-f') * (-q'Fun x)⁺)) :=
    (tendsto_sub_div_pos_left hf).mul
      ((continuous_posPart.tendsto (-q'Fun x)).comp (tendsto_sub_div_pos_left hqAt))
  have hsum := (h1.add h2).add h3
  have hlim : f x * q'' + f' * (q'Fun x)⁺ + (-f') * (-q'Fun x)⁺ =
      f x * q'' + f' * q'Fun x := by
    linear_combination f' * posPart_sub_posPart_neg (q'Fun x)
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hhne : h ≠ 0 := hh.ne'
  rw [movementFluxOp_def, posPart_div_nonneg hh.le, posPart_div_nonneg hh.le]
  field_simp [hhne]

/-- **Main Continuum Limit Theorem**: along any filter `l` where `τ → 0⁺`, `Δx → 0⁺`, and
`γ * Δx^2 / (2 * τ * pbar) → μi`, the discrete balance difference quotient
`(balanceUpdate τ Δx γ pbar Gi (ni t) (p t) x - ni t x) / τ` converges to the continuum PDE
right-hand side `μi * (ni t x * pxx + nx * pxFun x) + Gi (p t x) * ni t x`. -/
theorem tendsto_balanceUpdate_continuumLimit {ι : Type*} {l : Filter ι}
    {τ Δx γ : ι → ℝ} {pbar μi t x nx pxx G' : ℝ}
    {Gi : ℝ → ℝ} {ni p : ℝ → ℝ → ℝ} {pxFun : ℝ → ℝ}
    (hτ : Tendsto τ l (𝓝[>] 0)) (hΔx : Tendsto Δx l (𝓝[>] 0)) (hpbar : 0 < pbar)
    (hμ : Tendsto (fun k ↦ γ k * (Δx k) ^ 2 / (2 * τ k * pbar)) l (𝓝 μi))
    (hni_x : HasDerivAt (ni t) nx x) (hp_x : ∀ᶠ y in 𝓝 x, HasDerivAt (p t) (pxFun y) y)
    (hp_xx : HasDerivAt pxFun pxx x) (hGi : HasDerivAt Gi G' (p t x)) :
    Tendsto (fun k ↦ (balanceUpdate (τ k) (Δx k) (γ k) pbar Gi (ni t) (p t) x - ni t x) / τ k) l
      (𝓝 (μi * (ni t x * pxx + nx * pxFun x) + Gi (p t x) * ni t x)) := by
  have hflux1 := (tendsto_movementFluxOp_div_sq hni_x hp_x hp_xx).comp hΔx
  have hGni : HasDerivAt (fun y ↦ Gi (p t y) * ni t y)
      (G' * pxFun x * ni t x + Gi (p t x) * nx) x :=
    (hGi.comp x hp_x.self_of_nhds).mul hni_x
  have hflux2 := (tendsto_movementFluxOp_div_sq hGni hp_x hp_xx).comp hΔx
  have hτ0 : Tendsto τ l (𝓝 0) := hτ.mono_right nhdsWithin_le_nhds
  have hcomb := ((hμ.mul hflux1).add
    (tendsto_const_nhds (x := Gi (p t x) * ni t x))).add (hτ0.mul (hμ.mul hflux2))
  rw [zero_mul, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hτ.eventually self_mem_nhdsWithin, hΔx.eventually self_mem_nhdsWithin]
    with k (hkτ : 0 < τ k) (hkΔx : 0 < Δx k)
  have hτne : τ k ≠ 0 := hkτ.ne'
  have hΔxne : Δx k ≠ 0 := hkΔx.ne'
  have hpbarne : pbar ≠ 0 := hpbar.ne'
  dsimp only [Function.comp_apply]
  rw [balanceUpdate_sub_self_eq]; field_simp [hτne, hΔxne, hpbarne]; ring

/-- If a smooth solution `ni` satisfies the discrete balance equation eventually along a nontrivial
scaling limit `l` with `τ → 0⁺`, `Δx → 0⁺`, and `γ * Δx^2 / (2 * τ * pbar) → μi`, then at `(t, x)`
it satisfies the continuum PDE `nt - μi * (ni t x * pxx + nx * pxFun x) = Gi (p t x) * ni t x`. -/
theorem hasDerivAt_continuumLimit_of_balanceUpdate {ι : Type*} {l : Filter ι} [l.NeBot]
    {τ Δx γ : ι → ℝ} {pbar μi t x nt nx pxx G' : ℝ}
    {Gi : ℝ → ℝ} {ni p : ℝ → ℝ → ℝ} {pxFun : ℝ → ℝ}
    (hτ : Tendsto τ l (𝓝[>] 0)) (hΔx : Tendsto Δx l (𝓝[>] 0)) (hpbar : 0 < pbar)
    (hμ : Tendsto (fun k ↦ γ k * (Δx k) ^ 2 / (2 * τ k * pbar)) l (𝓝 μi))
    (hni_t : HasDerivAt (fun s ↦ ni s x) nt t) (hni_x : HasDerivAt (ni t) nx x)
    (hp_x : ∀ᶠ y in 𝓝 x, HasDerivAt (p t) (pxFun y) y) (hp_xx : HasDerivAt pxFun pxx x)
    (hGi : HasDerivAt Gi G' (p t x))
    (hbal : ∀ᶠ k in l,
      ni (t + τ k) x = balanceUpdate (τ k) (Δx k) (γ k) pbar Gi (ni t) (p t) x) :
    nt - μi * (ni t x * pxx + nx * pxFun x) = Gi (p t x) * ni t x := by
  have hlhs : Tendsto (fun k ↦ (ni (t + τ k) x - ni t x) / τ k) l (𝓝 nt) :=
    (tendsto_sub_div_pos_right hni_t).comp hτ
  have hrhs := tendsto_balanceUpdate_continuumLimit hτ hΔx hpbar hμ hni_x hp_x hp_xx hGi
  have hlhs' : Tendsto
      (fun k ↦ (balanceUpdate (τ k) (Δx k) (γ k) pbar Gi (ni t) (p t) x - ni t x) / τ k) l
      (𝓝 nt) := by
    refine hlhs.congr' ?_
    filter_upwards [hbal] with k hk; rw [hk]
  linarith [tendsto_nhds_unique hlhs' hrhs]

/-- Along any nontrivial filter `l`, if `0 < I`, `0 < γ ⟨0, hI⟩`, `γ` is strictly increasing,
`γ i * (Δx k)^2 / (2 * τ k * pbar)` converges to `μ i` for every `i`, and `0 < μ ⟨0, hI⟩`, then
every mobility coefficient `μ i` is strictly positive and `μ` is strictly increasing. -/
theorem strictMono_mobility_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {I : ℕ} {τ Δx : ι → ℝ} {pbar : ℝ} {γ μ : Fin I → ℝ}
    (hI : 0 < I) (hγ0 : 0 < γ ⟨0, hI⟩) (hγ_mono : StrictMono γ)
    (hμ_lim : ∀ i : Fin I,
      Tendsto (fun k ↦ γ i * (Δx k) ^ 2 / (2 * τ k * pbar)) l (𝓝 (μ i)))
    (hμ0 : 0 < μ ⟨0, hI⟩) :
    (∀ i : Fin I, 0 < μ i) ∧ StrictMono μ := by
  have hμ_eq : ∀ i : Fin I, μ i = (γ i / γ ⟨0, hI⟩) * μ ⟨0, hI⟩ := by
    intro i
    have hscale := (hμ_lim ⟨0, hI⟩).const_mul (γ i / γ ⟨0, hI⟩)
    have hfun : (fun k ↦ (γ i / γ ⟨0, hI⟩) * (γ ⟨0, hI⟩ * (Δx k) ^ 2 / (2 * τ k * pbar))) =
        (fun k ↦ γ i * (Δx k) ^ 2 / (2 * τ k * pbar)) := by
      ext k
      rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hγ0.ne']
    rw [hfun] at hscale
    exact tendsto_nhds_unique (hμ_lim i) hscale
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hγi : 0 < γ i :=
      lt_of_lt_of_le hγ0 (hγ_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val)))
    rw [hμ_eq i]
    exact mul_pos (div_pos hγi hγ0) hμ0
  · rw [hμ_eq i, hμ_eq j]
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (hγ_mono hij) hγ0) hμ0

/-- Mobility-to-sensitivity calibration formula `γ = (2 * τ * pbar / Δx^2) * μ` ensuring that the
continuum scaling ratio equals `μ` identically. -/
def gammaFromMobility (τ Δx pbar μ : ℝ) : ℝ := 2 * τ * pbar / Δx ^ 2 * μ

/-- Definitional unfolding of `gammaFromMobility`. -/
theorem gammaFromMobility_def (τ Δx pbar μ : ℝ) :
    gammaFromMobility τ Δx pbar μ = 2 * τ * pbar / Δx ^ 2 * μ := by rw [gammaFromMobility]

/-- Substituting `gammaFromMobility τ Δx pbar μ` into the continuum scaling ratio recovers `μ`
identically whenever `τ ≠ 0`, `Δx ≠ 0`, and `pbar ≠ 0`. -/
theorem mobility_scaling_gammaFromMobility {τ Δx pbar : ℝ}
    (hτ : τ ≠ 0) (hΔx : Δx ≠ 0) (hpbar : pbar ≠ 0) (μ : ℝ) :
    gammaFromMobility τ Δx pbar μ * Δx ^ 2 / (2 * τ * pbar) = μ := by
  rw [gammaFromMobility_def]; field_simp [hτ, hΔx, hpbar]

/-- For positive `τ`, `Δx`, and `pbar`, `gammaFromMobility τ Δx pbar` is strictly positive when
`0 < μ`. -/
theorem gammaFromMobility_pos {τ Δx pbar μ : ℝ}
    (hτ : 0 < τ) (hΔx : 0 < Δx) (hpbar : 0 < pbar) (hμ : 0 < μ) :
    0 < gammaFromMobility τ Δx pbar μ := by
  rw [gammaFromMobility_def]; exact mul_pos (div_pos (by positivity) (pow_pos hΔx 2)) hμ

/-- For positive `τ`, `Δx`, and `pbar`, `gammaFromMobility` preserves strict monotonicity of the
mobility coefficients `μ`. -/
theorem strictMono_gammaFromMobility {I : ℕ} {τ Δx pbar : ℝ} {μ : Fin I → ℝ}
    (hτ : 0 < τ) (hΔx : 0 < Δx) (hpbar : 0 < pbar) (hμ : StrictMono μ) :
    StrictMono (fun i ↦ gammaFromMobility τ Δx pbar (μ i)) := by
  intro i j hij; dsimp only; rw [gammaFromMobility_def, gammaFromMobility_def]
  exact mul_lt_mul_of_pos_left (hμ hij) (div_pos (by positivity) (pow_pos hΔx 2))

end ContinuumLimit

/-! ### 4. Continuum PDE Solution Predicates and Travelling-Wave Reduction -/

section ContinuumPDE

/-- Classical solution predicate on a subset `U ⊆ ℝ × ℝ` for the general multi-phenotype
continuum PDE system `∂_t n_i - μ_i ∂_x (n_i ∂_x p) = G_i(p) n_i` with spatial differentiability
of `p` and the constitutive pressure relation `p(t, x) = ∑ i, ω_i n_i(t, x)`. -/
def IsContinuumPDESolution {I : ℕ} (ω μ : Fin I → ℝ) (G : Fin I → ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (n : Fin I → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  ∀ t x, (t, x) ∈ U → p t x = cellularPressure ω (fun i ↦ n i t x) ∧
    DifferentiableAt ℝ (p t) x ∧
    ∀ i : Fin I, DifferentiableAt ℝ (fun s ↦ n i s x) t ∧
      DifferentiableAt ℝ (fun y ↦ n i t y * deriv (p t) y) x ∧
      deriv (fun s ↦ n i s x) t - μ i * deriv (fun y ↦ n i t y * deriv (p t) y) x =
        G i (p t x) * n i t x

@[simp, grind =]
theorem isContinuumPDESolution_iff {I : ℕ} (ω μ : Fin I → ℝ) (G : Fin I → ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (n : Fin I → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ) :
    IsContinuumPDESolution ω μ G U n p ↔
      ∀ t x, (t, x) ∈ U → p t x = cellularPressure ω (fun i ↦ n i t x) ∧
        DifferentiableAt ℝ (p t) x ∧
        ∀ i : Fin I, DifferentiableAt ℝ (fun s ↦ n i s x) t ∧
          DifferentiableAt ℝ (fun y ↦ n i t y * deriv (p t) y) x ∧
          deriv (fun s ↦ n i s x) t - μ i * deriv (fun y ↦ n i t y * deriv (p t) y) x =
            G i (p t x) * n i t x := by rw [IsContinuumPDESolution]

/-- Classical solution predicate on `U ⊆ ℝ × ℝ` for the heterogeneous cell population PDE system
with net growth `α_i G(p) n_i` where `α_0 > 0` (phenotype 1) and `α_i = 0` for `i ≠ 0`. -/
def IsHeterogeneousCellPDESolution {I : ℕ} (ω μ α : Fin I → ℝ) (G : ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (n : Fin I → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  IsContinuumPDESolution ω μ (fun i q ↦ α i * G q) U n p

@[simp, grind =]
theorem isHeterogeneousCellPDESolution_iff {I : ℕ} (ω μ α : Fin I → ℝ) (G : ℝ → ℝ)
    (U : Set (ℝ × ℝ)) (n : Fin I → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ) :
    IsHeterogeneousCellPDESolution ω μ α G U n p ↔
      IsContinuumPDESolution ω μ (fun i q ↦ α i * G q) U n p := by
  rw [IsHeterogeneousCellPDESolution]

/-- Reduction from the general continuum PDE system to the heterogeneous cell PDE system when
`G_i(p) = α_i G(p)` with `α_i = 0` for `i.val ≠ 0`: phenotype `0` satisfies
`∂_t n_0 - μ_0 ∂_x (n_0 ∂_x p) = α_0 G(p) n_0`, and every phenotype `i` with `i.val ≠ 0` satisfies
the zero-growth conservation equation `∂_t n_i - μ_i ∂_x (n_i ∂_x p) = 0`. -/
theorem isHeterogeneousCellPDESolution_of_isContinuumPDESolution {I : ℕ}
    {ω μ α : Fin I → ℝ} {G : ℝ → ℝ} {Gi : Fin I → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {n : Fin I → ℝ → ℝ → ℝ} {p : ℝ → ℝ → ℝ}
    (hG : ∀ i q, Gi i q = α i * G q) (hα : ∀ i : Fin I, i.val ≠ 0 → α i = 0)
    (hsol : IsContinuumPDESolution ω μ Gi U n p) :
    IsHeterogeneousCellPDESolution ω μ α G U n p ∧
      ∀ t x, (t, x) ∈ U → ∀ i : Fin I, i.val ≠ 0 →
        deriv (fun s ↦ n i s x) t - μ i * deriv (fun y ↦ n i t y * deriv (p t) y) x = 0 := by
  refine ⟨?_, fun t x htx i hi ↦ ?_⟩
  · rw [isHeterogeneousCellPDESolution_iff, isContinuumPDESolution_iff]
    intro t x htx
    obtain ⟨hp, hp_diff, heq⟩ := (isContinuumPDESolution_iff ..).mp hsol t x htx
    exact ⟨hp, hp_diff, fun i ↦ ⟨(heq i).1, (heq i).2.1, by simpa [hG] using (heq i).2.2⟩⟩
  · have heq := ((isContinuumPDESolution_iff ..).mp hsol t x htx).2.2
    rw [(heq i).2.2, hG, hα i hi, zero_mul, zero_mul]

/-- Classical travelling-wave ODE solution predicate at wave speed `c` on a subset `V ⊆ ℝ`:
`-c n_i'(z) - μ_i (n_i p')'(z) = α_i G(p(z)) n_i(z)` with `p` differentiable at `z` and
`p(z) = ∑ i, ω_i n_i(z)`. -/
def IsTravellingWaveODESolution {I : ℕ} (ω μ α : Fin I → ℝ) (G : ℝ → ℝ) (c : ℝ)
    (V : Set ℝ) (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ z ∈ V, p z = cellularPressure ω (fun i ↦ n i z) ∧
    DifferentiableAt ℝ p z ∧
    ∀ i : Fin I, DifferentiableAt ℝ (n i) z ∧
      DifferentiableAt ℝ (fun y ↦ n i y * deriv p y) z ∧
      -c * deriv (n i) z - μ i * deriv (fun y ↦ n i y * deriv p y) z = α i * G (p z) * n i z

@[simp, grind =]
theorem isTravellingWaveODESolution_iff {I : ℕ} (ω μ α : Fin I → ℝ) (G : ℝ → ℝ) (c : ℝ)
    (V : Set ℝ) (n : Fin I → ℝ → ℝ) (p : ℝ → ℝ) :
    IsTravellingWaveODESolution ω μ α G c V n p ↔
      ∀ z ∈ V, p z = cellularPressure ω (fun i ↦ n i z) ∧
        DifferentiableAt ℝ p z ∧
        ∀ i : Fin I, DifferentiableAt ℝ (n i) z ∧
          DifferentiableAt ℝ (fun y ↦ n i y * deriv p y) z ∧
          -c * deriv (n i) z - μ i * deriv (fun y ↦ n i y * deriv p y) z =
            α i * G (p z) * n i z := by rw [IsTravellingWaveODESolution]

/-- Travelling-wave reduction: if `(n, p)` solves the travelling-wave ODE system on `V ⊆ ℝ` at
wave speed `c`, then the travelling-wave profiles `N i t x = n i (x - c * t)` and
`P t x = p (x - c * t)` solve the heterogeneous cell PDE system on every `U ⊆ ℝ × ℝ` mapping into
`V` under `(t, x) ↦ x - c * t`. -/
theorem isHeterogeneousCellPDESolution_travellingWave {I : ℕ}
    {ω μ α : Fin I → ℝ} {G : ℝ → ℝ} {c : ℝ} {U : Set (ℝ × ℝ)} {V : Set ℝ}
    {n : Fin I → ℝ → ℝ} {p : ℝ → ℝ}
    (hUV : ∀ t x, (t, x) ∈ U → x - c * t ∈ V)
    (hode : IsTravellingWaveODESolution ω μ α G c V n p) :
    IsHeterogeneousCellPDESolution ω μ α G U
      (fun i t x ↦ n i (x - c * t)) (fun t x ↦ p (x - c * t)) := by
  rw [isHeterogeneousCellPDESolution_iff, isContinuumPDESolution_iff]
  intro t x htx
  obtain ⟨hpz, hp_diff, hiode⟩ :=
    (isTravellingWaveODESolution_iff ..).mp hode (x - c * t) (hUV t x htx)
  have hp_dx : DifferentiableAt ℝ (fun u ↦ p (u - c * t)) x :=
    (hp_diff.hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))).differentiableAt
  refine ⟨hpz, hp_dx, fun i ↦ ?_⟩
  obtain ⟨hni_diff, hflux_diff, hode_eq⟩ := hiode i
  have hlin_t : HasDerivAt (fun s : ℝ ↦ x - c * s) (-c) t := by
    simpa [mul_one] using ((hasDerivAt_id t).const_mul c).const_sub x
  have hdt : HasDerivAt (fun s : ℝ ↦ n i (x - c * s)) (deriv (n i) (x - c * t) * (-c)) t :=
    hni_diff.hasDerivAt.comp t hlin_t
  have hflux_eq : (fun y : ℝ ↦ n i (y - c * t) * deriv (fun u ↦ p (u - c * t)) y) =
      (fun y : ℝ ↦ (fun w ↦ n i w * deriv p w) (y - c * t)) :=
    funext fun y ↦ by rw [deriv_comp_sub_const p (c * t) y]
  have hdx : HasDerivAt (fun y : ℝ ↦ n i (y - c * t) * deriv (fun u ↦ p (u - c * t)) y)
      (deriv (fun w ↦ n i w * deriv p w) (x - c * t) * 1) x := by
    rw [hflux_eq]; exact hflux_diff.hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv, mul_one, mul_comm (deriv (n i) (x - c * t)) (-c)]
  exact hode_eq

end ContinuumPDE

end Papers.arxiv_2412_08535
