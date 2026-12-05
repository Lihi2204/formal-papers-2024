module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Bailie, Henk A. Dijkstra, Bernd
   Krauskopf, "A detailed analysis of the origin of deep-decoupling oscillations",
   arXiv:2406.00646, https://arxiv.org/abs/2406.00646. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2406_00646.CurvatureZones

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equilibria, Bifurcations, and Four-Way Oscillation Regimes

This module formalizes Section 5 ("Welander oscillations with smooth switching") of Bailie,
Dijkstra, and Krauskopf (`arXiv:2406.00646v1`):

1. **Equilibria and linearization of the adjusted Welander model**: `IsWelanderEquilibrium`, the
   exact equilibrium density parametrization `equilibriumMuOfDensity` and
   `equilibriumPointOfDensity`, existence of at least one equilibrium for every `(μ, η) ∈ ℝ²`
   (`exists_welanderEquilibrium`), the `2 × 2` Jacobian `welanderJacobian`, its exact Fréchet
   derivative `hasFDerivAt_welanderField`, trace `welanderTrace`, determinant `welanderDet`, and the
   stability/instability criteria via `ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz`
   and `ODE.not_isLyapunovStable_of_contDiffAt_det_neg`.
2. **Hopf, saddle-node, and Bogdanov–Takens bifurcation loci**: `IsHopfBifurcationPoint`,
   `IsSaddleNodeBifurcationPoint`, `IsBogdanovTakensPoint`, proof that every Hopf bifurcation
   occurs at strictly negative equilibrium density `density z < 0`, and existence of two distinct
   Hopf bifurcation points at the paper's benchmark slice `η = -0.17` (`hopf_at_canonical_eta_neg`).
3. **Four-way regime classification (`P_S`, `P₁`, `P₂`, `W`)**: `IsPeriodicWelanderOrbit`,
   `HasDeepDecouplingPhase`, `HasDeepCouplingPhase`, `IsRegimePS`, `IsRegimeClosurePS`,
   `IsRegimeP1`, `IsRegimeP2`, `IsWelanderOscillation`, the exhaustive and mutually exclusive
   classification `periodicOrbit_four_regime_classification`, and mandatory double crossings of the
   switching boundaries `Σ⁻` and `Σ⁺`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsWelanderEquilibrium`, `isWelanderEquilibrium_iff`, `equilibriumMuOfDensity`,
  `equilibriumPointOfDensity`, `exists_welanderEquilibrium`, `welanderJacobian`,
  `hasFDerivAt_welanderField`, `welanderTrace`, `welanderDet`,
  `isLocallyAsymptoticallyStable_welanderEquilibrium`, `not_isLyapunovStable_welanderEquilibrium`.
* `IsHopfBifurcationPoint`, `IsSaddleNodeBifurcationPoint`, `IsBogdanovTakensPoint`,
  `density_neg_of_hopfBifurcationPoint`, `hopf_at_canonical_eta_neg`.
* `IsPeriodicWelanderOrbit`, `HasDeepDecouplingPhase`, `HasDeepCouplingPhase`, `IsRegimePS`,
  `IsRegimeClosurePS`, `IsRegimeP1`, `IsRegimeP2`, `IsWelanderOscillation`,
  `periodicOrbit_four_regime_classification`, `exists_crossings_of_isWelanderOscillation`.

## Source correspondence

* Section 5 (`\label{sec:BifDiag}`), Section 5.2 (`\label{sec:existence}`), and Section 5.3
  (`\label{sec:phaseportraits}`) of `BDK_AMOC_ARVIX.tex`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Equilibria, Jacobian Matrix, Trace, and Determinant -/

section EquilibriaAndLinearization

/-- Equilibrium predicate for the non-dimensional adjusted Welander vector field `welanderField`. -/
def IsWelanderEquilibrium (κ₁ κ₂ eps μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  welanderField κ₁ κ₂ eps μ η z = 0

/-- Defining equation for `IsWelanderEquilibrium`. -/
theorem isWelanderEquilibrium_def (κ₁ κ₂ eps μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    IsWelanderEquilibrium κ₁ κ₂ eps μ η z = (welanderField κ₁ κ₂ eps μ η z = 0) := rfl

/-- Coordinate characterization of an equilibrium of `welanderField` when `0 < κ₁` and
`κ₁ ≤ κ₂`. -/
theorem isWelanderEquilibrium_iff {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    (eps μ η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    IsWelanderEquilibrium κ₁ κ₂ eps μ η z ↔
      z 0 = 1 / (1 + convExchange2D κ₁ κ₂ eps η z) ∧
      z 1 = μ / convExchange2D κ₁ κ₂ eps η z := by
  have hK_ge : κ₁ ≤ convExchange2D κ₁ κ₂ eps η z :=
    convExchange_ge_left hκ eps η (density z)
  have hK_pos : 0 < convExchange2D κ₁ κ₂ eps η z := hκ₁.trans_le hK_ge
  have h1K_pos : 0 < 1 + convExchange2D κ₁ κ₂ eps η z := by linarith
  rw [isWelanderEquilibrium_def]
  constructor
  · intro h0
    have h0' : 1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0 = 0 := by
      simpa [welanderField_apply_zero] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    have h1' : μ - convExchange2D κ₁ κ₂ eps η z * z 1 = 0 := by
      simpa [welanderField_apply_one] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    refine ⟨?_, ?_⟩
    · field_simp [h1K_pos.ne']
      linarith
    · field_simp [hK_pos.ne']
      linarith
  · rintro ⟨hx, hy⟩
    ext i
    fin_cases i
    · change 1 - z 0 - convExchange2D κ₁ κ₂ eps η z * z 0 = 0
      rw [hx]
      field_simp [h1K_pos.ne']
      ring
    · change μ - convExchange2D κ₁ κ₂ eps η z * z 1 = 0
      rw [hy]
      field_simp [hK_pos.ne']
      ring

/-- Equilibrium virtual salinity flux `μ_eq(ρ)` corresponding to an equilibrium with density `ρ`. -/
def equilibriumMuOfDensity (κ₁ κ₂ eps η ρ : ℝ) : ℝ :=
  convExchange κ₁ κ₂ eps η ρ * (ρ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ))

/-- Defining equation for `equilibriumMuOfDensity`. -/
theorem equilibriumMuOfDensity_def (κ₁ κ₂ eps η ρ : ℝ) :
    equilibriumMuOfDensity κ₁ κ₂ eps η ρ =
      convExchange κ₁ κ₂ eps η ρ * (ρ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ)) := rfl

/-- Equilibrium state `z_eq(ρ)` with density `ρ` at virtual salinity flux
`equilibriumMuOfDensity κ₁ κ₂ eps η ρ`. -/
def equilibriumPointOfDensity (κ₁ κ₂ eps η ρ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2
    (1 / (1 + convExchange κ₁ κ₂ eps η ρ))
    (ρ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ))

/-- Defining equation for `equilibriumPointOfDensity`. -/
theorem equilibriumPointOfDensity_def (κ₁ κ₂ eps η ρ : ℝ) :
    equilibriumPointOfDensity κ₁ κ₂ eps η ρ =
      vec2
        (1 / (1 + convExchange κ₁ κ₂ eps η ρ))
        (ρ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ)) := rfl

/-- Density of `equilibriumPointOfDensity κ₁ κ₂ eps η ρ` equals `ρ`. -/
@[simp]
theorem density_equilibriumPointOfDensity (κ₁ κ₂ eps η ρ : ℝ) :
    density (equilibriumPointOfDensity κ₁ κ₂ eps η ρ) = ρ := by
  simp [equilibriumPointOfDensity_def, density_def]

/-- `equilibriumPointOfDensity κ₁ κ₂ eps η ρ` is an equilibrium of `welanderField` at
`μ = equilibriumMuOfDensity κ₁ κ₂ eps η ρ`. -/
theorem isWelanderEquilibrium_equilibriumPointOfDensity
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (eps η ρ : ℝ) :
    IsWelanderEquilibrium κ₁ κ₂ eps (equilibriumMuOfDensity κ₁ κ₂ eps η ρ) η
      (equilibriumPointOfDensity κ₁ κ₂ eps η ρ) := by
  have hK_pos : 0 < convExchange κ₁ κ₂ eps η ρ :=
    hκ₁.trans_le (convExchange_ge_left hκ eps η ρ)
  rw [isWelanderEquilibrium_iff hκ₁ hκ]
  simp only [equilibriumPointOfDensity_def, convExchange2D_def, density_def,
    vec2_apply_zero, vec2_apply_one, add_sub_cancel_right, equilibriumMuOfDensity_def]
  refine ⟨trivial, ?_⟩
  field_simp [hK_pos.ne']

/-- Continuity of `equilibriumMuOfDensity κ₁ κ₂ eps η` in `ρ`. -/
theorem continuous_equilibriumMuOfDensity {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    (eps η : ℝ) :
    Continuous (equilibriumMuOfDensity κ₁ κ₂ eps η) := by
  have hK_cont : Continuous (convExchange κ₁ κ₂ eps η) := continuous_convExchange κ₁ κ₂ eps η
  have h1K_ne : ∀ ρ : ℝ, 1 + convExchange κ₁ κ₂ eps η ρ ≠ 0 := fun ρ ↦ by
    have := hκ₁.trans_le (convExchange_ge_left hκ eps η ρ)
    linarith
  have heq : equilibriumMuOfDensity κ₁ κ₂ eps η =
      fun ρ ↦ convExchange κ₁ κ₂ eps η ρ * (ρ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ)) :=
    funext (equilibriumMuOfDensity_def κ₁ κ₂ eps η)
  rw [heq]
  exact hK_cont.mul (continuous_id.add (continuous_const.div (continuous_const.add hK_cont) h1K_ne))

/-- **Existence of an equilibrium**: for every `0 < κ₁`, `κ₁ ≤ κ₂`, and `(eps, μ, η) ∈ ℝ³`, the
non-dimensional adjusted Welander vector field admits at least one equilibrium. -/
theorem exists_welanderEquilibrium {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    (eps μ η : ℝ) :
    ∃ z : EuclideanSpace ℝ (Fin 2), IsWelanderEquilibrium κ₁ κ₂ eps μ η z := by
  let f : ℝ → ℝ := fun ρ ↦ equilibriumMuOfDensity κ₁ κ₂ eps η ρ - μ
  have hf_cont : Continuous f :=
    (continuous_equilibriumMuOfDensity hκ₁ hκ eps η).sub continuous_const
  let ρ₁ : ℝ := min (-1) (-|μ| / κ₁ - 1)
  let ρ₂ : ℝ := max 1 (|μ| / κ₁ + 1)
  have hρ₁_le_neg1 : ρ₁ ≤ -1 := min_le_left _ _
  have hρ₁_le_μ : ρ₁ ≤ -|μ| / κ₁ - 1 := min_le_right _ _
  have h1_le_ρ₂ : 1 ≤ ρ₂ := le_max_left _ _
  have hμ_le_ρ₂ : |μ| / κ₁ + 1 ≤ ρ₂ := le_max_right _ _
  have hρ₁₂ : ρ₁ ≤ ρ₂ := hρ₁_le_neg1.trans (by linarith)
  have hK₁_ge : κ₁ ≤ convExchange κ₁ κ₂ eps η ρ₁ := convExchange_ge_left hκ eps η ρ₁
  have hK₁_pos : 0 < convExchange κ₁ κ₂ eps η ρ₁ := hκ₁.trans_le hK₁_ge
  have h1K₁_pos : 0 < 1 + convExchange κ₁ κ₂ eps η ρ₁ := by linarith
  have hK₂_ge : κ₁ ≤ convExchange κ₁ κ₂ eps η ρ₂ := convExchange_ge_left hκ eps η ρ₂
  have hK₂_pos : 0 < convExchange κ₁ κ₂ eps η ρ₂ := hκ₁.trans_le hK₂_ge
  have h1K₂_pos : 0 < 1 + convExchange κ₁ κ₂ eps η ρ₂ := by linarith
  have hf₁ : f ρ₁ ≤ 0 := by
    have hinv_le : 1 / (1 + convExchange κ₁ κ₂ eps η ρ₁) ≤ 1 := by
      rw [div_le_one h1K₁_pos]
      linarith
    have hbr_le : ρ₁ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ₁) ≤ -|μ| / κ₁ := by
      linarith
    have hmul_le : convExchange κ₁ κ₂ eps η ρ₁ * (ρ₁ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ₁)) ≤
        convExchange κ₁ κ₂ eps η ρ₁ * (-|μ| / κ₁) :=
      mul_le_mul_of_nonneg_left hbr_le hK₁_pos.le
    have hneg_le : convExchange κ₁ κ₂ eps η ρ₁ * (-|μ| / κ₁) ≤ -|μ| := by
      have h1 : convExchange κ₁ κ₂ eps η ρ₁ * (-|μ| / κ₁) =
          -(convExchange κ₁ κ₂ eps η ρ₁ * (|μ| / κ₁)) := by ring
      have h2 : |μ| ≤ convExchange κ₁ κ₂ eps η ρ₁ * (|μ| / κ₁) := by
        calc |μ| = κ₁ * (|μ| / κ₁) := (mul_div_cancel₀ |μ| hκ₁.ne').symm
          _ ≤ convExchange κ₁ κ₂ eps η ρ₁ * (|μ| / κ₁) :=
              mul_le_mul_of_nonneg_right hK₁_ge (div_nonneg (abs_nonneg μ) hκ₁.le)
      linarith
    have hμ_bound : -|μ| ≤ μ := neg_abs_le μ
    dsimp [f]
    rw [equilibriumMuOfDensity_def]
    linarith
  have hf₂ : 0 ≤ f ρ₂ := by
    have hinv_nn : 0 ≤ 1 / (1 + convExchange κ₁ κ₂ eps η ρ₂) := by positivity
    have hbr_ge : |μ| / κ₁ ≤ ρ₂ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ₂) := by linarith
    have hmul_ge : convExchange κ₁ κ₂ eps η ρ₂ * (|μ| / κ₁) ≤
        convExchange κ₁ κ₂ eps η ρ₂ * (ρ₂ + 1 / (1 + convExchange κ₁ κ₂ eps η ρ₂)) :=
      mul_le_mul_of_nonneg_left hbr_ge hK₂_pos.le
    have hpos_ge : |μ| ≤ convExchange κ₁ κ₂ eps η ρ₂ * (|μ| / κ₁) := by
      calc |μ| = κ₁ * (|μ| / κ₁) := (mul_div_cancel₀ |μ| hκ₁.ne').symm
        _ ≤ convExchange κ₁ κ₂ eps η ρ₂ * (|μ| / κ₁) :=
            mul_le_mul_of_nonneg_right hK₂_ge (div_nonneg (abs_nonneg μ) hκ₁.le)
    have hμ_bound : μ ≤ |μ| := le_abs_self μ
    dsimp [f]
    rw [equilibriumMuOfDensity_def]
    linarith
  obtain ⟨ρ, _, hρ0⟩ := intermediate_value_Icc hρ₁₂ hf_cont.continuousOn ⟨hf₁, hf₂⟩
  have hμ_eq : equilibriumMuOfDensity κ₁ κ₂ eps η ρ = μ := sub_eq_zero.mp hρ0
  refine ⟨equilibriumPointOfDensity κ₁ κ₂ eps η ρ, ?_⟩
  rw [← hμ_eq]
  exact isWelanderEquilibrium_equilibriumPointOfDensity hκ₁ hκ eps η ρ

/-- `2 × 2` Jacobian matrix `Df(x, y)` of the non-dimensional adjusted Welander vector field
`welanderField κ₁ κ₂ eps μ η` at `z = (x, y)`. -/
def welanderJacobian (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    let K := convExchange2D κ₁ κ₂ eps η z
    let K' := convExchangeDeriv1 κ₁ κ₂ eps η (density z)
    if i = 0 then
      if j = 0 then -(1 + K) + K' * z 0 else -K' * z 0
    else
      if j = 0 then K' * z 1 else -K - K' * z 1

/-- Entry `(0, 0)` of `welanderJacobian`. -/
@[simp]
theorem welanderJacobian_zero_zero (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderJacobian κ₁ κ₂ eps η z 0 0 =
      -(1 + convExchange2D κ₁ κ₂ eps η z) +
        convExchangeDeriv1 κ₁ κ₂ eps η (density z) * z 0 := rfl

/-- Entry `(0, 1)` of `welanderJacobian`. -/
@[simp]
theorem welanderJacobian_zero_one (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderJacobian κ₁ κ₂ eps η z 0 1 =
      -convExchangeDeriv1 κ₁ κ₂ eps η (density z) * z 0 := rfl

/-- Entry `(1, 0)` of `welanderJacobian`. -/
@[simp]
theorem welanderJacobian_one_zero (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderJacobian κ₁ κ₂ eps η z 1 0 =
      convExchangeDeriv1 κ₁ κ₂ eps η (density z) * z 1 := rfl

/-- Entry `(1, 1)` of `welanderJacobian`. -/
@[simp]
theorem welanderJacobian_one_one (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderJacobian κ₁ κ₂ eps η z 1 1 =
      -convExchange2D κ₁ κ₂ eps η z -
        convExchangeDeriv1 κ₁ κ₂ eps η (density z) * z 1 := rfl

/-- Trace of `welanderJacobian` (divergence of `welanderField` at `z`). -/
def welanderTrace (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 + 2 * convExchange2D κ₁ κ₂ eps η z +
    convExchangeDeriv1 κ₁ κ₂ eps η (density z) * density z)

/-- Defining equation for `welanderTrace`. -/
theorem welanderTrace_def (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderTrace κ₁ κ₂ eps η z =
      -(1 + 2 * convExchange2D κ₁ κ₂ eps η z +
        convExchangeDeriv1 κ₁ κ₂ eps η (density z) * density z) := rfl

/-- Determinant of `welanderJacobian` at `z`. -/
def welanderDet (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let K := convExchange2D κ₁ κ₂ eps η z
  let K' := convExchangeDeriv1 κ₁ κ₂ eps η (density z)
  K * (1 + K) + K' * ((1 + K) * z 1 - K * z 0)

/-- Defining equation for `welanderDet`. -/
theorem welanderDet_def (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    welanderDet κ₁ κ₂ eps η z =
      let K := convExchange2D κ₁ κ₂ eps η z
      let K' := convExchangeDeriv1 κ₁ κ₂ eps η (density z)
      K * (1 + K) + K' * ((1 + K) * z 1 - K * z 0) := rfl

/-- `Matrix.trace` of `welanderJacobian` equals `welanderTrace`. -/
@[simp]
theorem trace_welanderJacobian_eq (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (welanderJacobian κ₁ κ₂ eps η z).trace = welanderTrace κ₁ κ₂ eps η z := by
  rw [Matrix.trace_fin_two, welanderJacobian_zero_zero, welanderJacobian_one_one,
    welanderTrace_def, density_def]
  ring

/-- `Matrix.det` of `welanderJacobian` equals `welanderDet`. -/
@[simp]
theorem det_welanderJacobian_eq (κ₁ κ₂ eps η : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (welanderJacobian κ₁ κ₂ eps η z).det = welanderDet κ₁ κ₂ eps η z := by
  rw [Matrix.det_fin_two, welanderJacobian_zero_zero, welanderJacobian_zero_one,
    welanderJacobian_one_zero, welanderJacobian_one_one, welanderDet_def]
  ring

private def coordCLM0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (vec2 1 0)

private def coordCLM1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (vec2 0 1)

private lemma coordCLM0_apply (z : EuclideanSpace ℝ (Fin 2)) : coordCLM0 z = z 0 := by
  simp [coordCLM0, PiLp.inner_apply, Fin.sum_univ_two]

private lemma coordCLM1_apply (z : EuclideanSpace ℝ (Fin 2)) : coordCLM1 z = z 1 := by
  simp [coordCLM1, PiLp.inner_apply, Fin.sum_univ_two]

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 2)` represented by a `2 × 2` real matrix
`M`. -/
def vec2MatrixCLM (M : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (M 0 0 • innerSL ℝ (vec2 1 0) + M 0 1 • innerSL ℝ (vec2 0 1)).smulRight (vec2 1 0) +
    (M 1 0 • innerSL ℝ (vec2 1 0) + M 1 1 • innerSL ℝ (vec2 0 1)).smulRight (vec2 0 1)

/-- Pointwise evaluation of `vec2MatrixCLM`. -/
@[simp]
theorem vec2MatrixCLM_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    vec2MatrixCLM M v = vec2 (M 0 0 * v 0 + M 0 1 * v 1) (M 1 0 * v 0 + M 1 1 * v 1) := by
  ext i
  fin_cases i <;> simp [vec2MatrixCLM, PiLp.inner_apply, Fin.sum_univ_two]

/-- Exact Fréchet derivative of `welanderField` on `EuclideanSpace ℝ (Fin 2)` represented by
`welanderJacobian`. -/
theorem hasFDerivAt_welanderField {κ₁ κ₂ eps : ℝ} (heps : eps ≠ 0) (μ η : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (welanderField κ₁ κ₂ eps μ η)
      (vec2MatrixCLM (welanderJacobian κ₁ κ₂ eps η z)) z := by
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) coordCLM0 z := by
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) = coordCLM0 :=
      funext fun w ↦ (coordCLM0_apply w).symm
    rw [heq]
    exact coordCLM0.hasFDerivAt
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) coordCLM1 z := by
    have heq : (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) = coordCLM1 :=
      funext fun w ↦ (coordCLM1_apply w).symm
    rw [heq]
    exact coordCLM1.hasFDerivAt
  have hρ : HasFDerivAt density (coordCLM1 - coordCLM0) z := by
    have heq : density = fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1 - w 0 :=
      funext (density_def ·)
    rw [heq]
    exact h1.sub h0
  have hK : HasFDerivAt (convExchange2D κ₁ κ₂ eps η)
      (convExchangeDeriv1 κ₁ κ₂ eps η (density z) • (coordCLM1 - coordCLM0)) z := by
    have heq : convExchange2D κ₁ κ₂ eps η =
        fun w ↦ convExchange κ₁ κ₂ eps η (density w) :=
      funext (convExchange2D_def κ₁ κ₂ eps η)
    rw [heq]
    exact (hasDerivAt_convExchange κ₁ κ₂ eps η (density z) heps).comp_hasFDerivAt z hρ
  have hf0 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        1 - w 0 - convExchange2D κ₁ κ₂ eps η w * w 0)
      (welanderJacobian κ₁ κ₂ eps η z 0 0 • coordCLM0 +
        welanderJacobian κ₁ κ₂ eps η z 0 1 • coordCLM1) z := by
    refine ((hasFDerivAt_const (1 : ℝ) z).sub h0).sub (hK.mul h0) |>.congr_fderiv ?_
    ext v
    simp [coordCLM0_apply, coordCLM1_apply]
    ring
  have hf1 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        μ - convExchange2D κ₁ κ₂ eps η w * w 1)
      (welanderJacobian κ₁ κ₂ eps η z 1 0 • coordCLM0 +
        welanderJacobian κ₁ κ₂ eps η z 1 1 • coordCLM1) z := by
    refine (hasFDerivAt_const μ z).sub (hK.mul h1) |>.congr_fderiv ?_
    ext v
    simp [coordCLM0_apply, coordCLM1_apply]
    ring
  have hpair := (hf0.smul_const (vec2 1 0)).add (hf1.smul_const (vec2 0 1))
  have heq_f :
      ((fun w : EuclideanSpace ℝ (Fin 2) ↦
          (1 - w 0 - convExchange2D κ₁ κ₂ eps η w * w 0) • vec2 1 0) +
        fun w : EuclideanSpace ℝ (Fin 2) ↦
          (μ - convExchange2D κ₁ κ₂ eps η w * w 1) • vec2 0 1) =
      welanderField κ₁ κ₂ eps μ η := by
    ext w i
    fin_cases i <;> simp [welanderField_def]
  have heq_df :
      (welanderJacobian κ₁ κ₂ eps η z 0 0 • coordCLM0 +
          welanderJacobian κ₁ κ₂ eps η z 0 1 • coordCLM1).smulRight (vec2 1 0) +
        (welanderJacobian κ₁ κ₂ eps η z 1 0 • coordCLM0 +
          welanderJacobian κ₁ κ₂ eps η z 1 1 • coordCLM1).smulRight (vec2 0 1) =
      vec2MatrixCLM (welanderJacobian κ₁ κ₂ eps η z) := by
    ext v
    simp [vec2MatrixCLM, coordCLM0, coordCLM1]
  rwa [heq_f, heq_df] at hpair

/-- Exact derivative of the equilibrium curve `equilibriumMuOfDensity` with respect to `ρ`,
relating the fold condition `dμ_eq/dρ = 0` to `welanderDet = 0`. -/
theorem hasDerivAt_equilibriumMuOfDensity {κ₁ κ₂ eps : ℝ} (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂)
    (heps : eps ≠ 0) (η ρ : ℝ) :
    HasDerivAt (equilibriumMuOfDensity κ₁ κ₂ eps η)
      (welanderDet κ₁ κ₂ eps η (equilibriumPointOfDensity κ₁ κ₂ eps η ρ) /
        (1 + convExchange κ₁ κ₂ eps η ρ)) ρ := by
  have hK_pos : 0 < convExchange κ₁ κ₂ eps η ρ :=
    hκ₁.trans_le (convExchange_ge_left hκ eps η ρ)
  have h1K_pos : 0 < 1 + convExchange κ₁ κ₂ eps η ρ := by linarith
  have hK := hasDerivAt_convExchange κ₁ κ₂ eps η ρ heps
  have h1K : HasDerivAt (fun r ↦ 1 + convExchange κ₁ κ₂ eps η r)
      (convExchangeDeriv1 κ₁ κ₂ eps η ρ) ρ := hK.const_add 1
  have hinv : HasDerivAt (fun r ↦ 1 / (1 + convExchange κ₁ κ₂ eps η r))
      (-convExchangeDeriv1 κ₁ κ₂ eps η ρ / (1 + convExchange κ₁ κ₂ eps η ρ) ^ 2) ρ := by
    have hd := (hasDerivAt_const ρ (1 : ℝ)).div h1K h1K_pos.ne'
    refine hd.congr_deriv ?_
    ring
  have hfull := hK.mul ((hasDerivAt_id ρ).add hinv)
  have heq_fun : convExchange κ₁ κ₂ eps η *
      (id + fun r ↦ 1 / (1 + convExchange κ₁ κ₂ eps η r)) =
      equilibriumMuOfDensity κ₁ κ₂ eps η :=
    funext (equilibriumMuOfDensity_def κ₁ κ₂ eps η)
  rw [heq_fun] at hfull
  refine hfull.congr_deriv ?_
  rw [welanderDet_def]
  simp only [equilibriumPointOfDensity_def, convExchange2D_def, density_def,
    vec2_apply_zero, vec2_apply_one, add_sub_cancel_right, Pi.add_apply, id_eq]
  field_simp [h1K_pos.ne']
  ring

private def prodWelanderField (κ₁ κ₂ eps μ η : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let w := welanderField κ₁ κ₂ eps μ η (vec2 p.1 p.2)
  (w 0, w 1)

private def vec2ProdCLE : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := vec2 p.1 p.2
  invFun z := (z 0, z 1)
  left_inv _ := rfl
  right_inv z := vec2_eta z
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  continuous_toFun := (contDiff_vec2 (n := ⊤) contDiff_fst contDiff_snd).continuous
  continuous_invFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

private lemma vec2ProdCLE_apply (p : ℝ × ℝ) : vec2ProdCLE p = vec2 p.1 p.2 := rfl

private lemma vec2ProdCLE_symm_apply (z : EuclideanSpace ℝ (Fin 2)) :
    vec2ProdCLE.symm z = (z 0, z 1) := rfl

private lemma hasFDerivAt_prodWelanderField {κ₁ κ₂ eps : ℝ} (heps : eps ≠ 0) (μ η : ℝ)
    (p : ℝ × ℝ) :
    HasFDerivAt (prodWelanderField κ₁ κ₂ eps μ η)
      (ODE.prodMatrixCLM (welanderJacobian κ₁ κ₂ eps η (vec2 p.1 p.2))) p := by
  have hc := vec2ProdCLE.symm.hasFDerivAt.comp p
    ((hasFDerivAt_welanderField (κ₁ := κ₁) (κ₂ := κ₂) heps μ η (vec2 p.1 p.2)).comp p
      vec2ProdCLE.hasFDerivAt)
  refine hc.congr_fderiv ?_
  ext <;> simp [vec2ProdCLE_apply, vec2ProdCLE_symm_apply, ODE.prodMatrixCLM_apply]

/-- **Linear asymptotic stability of equilibria**: if `z` is an equilibrium of `welanderField`
(`eps ≠ 0`) with `welanderTrace < 0` and `0 < welanderDet`, then `z` is locally asymptotically
stable (`ODE.IsLocallyAsymptoticallyStable`). -/
theorem isLocallyAsymptoticallyStable_welanderEquilibrium
    {κ₁ κ₂ eps : ℝ} (heps : eps ≠ 0) {μ η : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (heq : IsWelanderEquilibrium κ₁ κ₂ eps μ η z)
    (htr : welanderTrace κ₁ κ₂ eps η z < 0)
    (hdet : 0 < welanderDet κ₁ κ₂ eps η z) :
    ODE.IsLocallyAsymptoticallyStable (welanderField κ₁ κ₂ eps μ η) z := by
  let p₀ : ℝ × ℝ := (z 0, z 1)
  have hp₀ : vec2 p₀.1 p₀.2 = z := vec2_eta z
  have hprod0 : prodWelanderField κ₁ κ₂ eps μ η p₀ = 0 := by
    simp [prodWelanderField, hp₀, show welanderField κ₁ κ₂ eps μ η z = 0 from heq]
  have hstab := ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz hprod0
    (hasFDerivAt_prodWelanderField heps μ η p₀)
    (by rw [hp₀, trace_welanderJacobian_eq]; exact htr)
    (by rw [hp₀, det_welanderJacobian_eq]; exact hdet)
  have hconj : (fun w : EuclideanSpace ℝ (Fin 2) ↦
      vec2ProdCLE (prodWelanderField κ₁ κ₂ eps μ η (vec2ProdCLE.symm w))) =
      welanderField κ₁ κ₂ eps μ η := by
    ext w i
    fin_cases i <;> simp [vec2ProdCLE_apply, vec2ProdCLE_symm_apply, prodWelanderField]
  have hres := (ODE.isLocallyAsymptoticallyStable_conj_iff vec2ProdCLE
    (prodWelanderField κ₁ κ₂ eps μ η) p₀).mpr hstab
  rwa [hconj, show vec2ProdCLE p₀ = z from hp₀] at hres

/-- **Saddle instability of equilibria**: if `z` is an equilibrium of `welanderField`
(`eps ≠ 0`) with `welanderDet < 0`, then `z` is not Lyapunov stable (`¬ ODE.IsLyapunovStable`). -/
theorem not_isLyapunovStable_welanderEquilibrium
    {κ₁ κ₂ eps : ℝ} (heps : eps ≠ 0) {μ η : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (heq : IsWelanderEquilibrium κ₁ κ₂ eps μ η z)
    (hdet : welanderDet κ₁ κ₂ eps η z < 0) :
    ¬ ODE.IsLyapunovStable (welanderField κ₁ κ₂ eps μ η) z := by
  let p₀ : ℝ × ℝ := (z 0, z 1)
  have hp₀ : vec2 p₀.1 p₀.2 = z := vec2_eta z
  have hprod0 : prodWelanderField κ₁ κ₂ eps μ η p₀ = 0 := by
    simp [prodWelanderField, hp₀, show welanderField κ₁ κ₂ eps μ η z = 0 from heq]
  have hprod_c1 : ContDiffAt ℝ 1 (prodWelanderField κ₁ κ₂ eps μ η) p₀ := by
    have heq_f : prodWelanderField κ₁ κ₂ eps μ η =
        fun p ↦ vec2ProdCLE.symm (welanderField κ₁ κ₂ eps μ η (vec2ProdCLE p)) := rfl
    rw [heq_f]
    exact vec2ProdCLE.symm.contDiff.contDiffAt.comp _
      (((contDiff_welanderField κ₁ κ₂ eps μ η heps).of_le (by norm_num)).contDiffAt.comp _
        vec2ProdCLE.contDiff.contDiffAt)
  have hunstab := ODE.not_isLyapunovStable_of_contDiffAt_det_neg hprod0 hprod_c1
    (hasFDerivAt_prodWelanderField heps μ η p₀)
    (by rw [hp₀, det_welanderJacobian_eq]; exact hdet)
  have hconj : (fun w : EuclideanSpace ℝ (Fin 2) ↦
      vec2ProdCLE (prodWelanderField κ₁ κ₂ eps μ η (vec2ProdCLE.symm w))) =
      welanderField κ₁ κ₂ eps μ η := by
    ext w i
    fin_cases i <;> simp [vec2ProdCLE_apply, vec2ProdCLE_symm_apply, prodWelanderField]
  intro hstab
  apply hunstab
  have hres := (ODE.isLyapunovStable_conj_iff vec2ProdCLE
    (prodWelanderField κ₁ κ₂ eps μ η) p₀).mp
  rw [hconj, show vec2ProdCLE p₀ = z from hp₀] at hres
  exact hres hstab

end EquilibriaAndLinearization

/-! ## 2. Hopf, Saddle-Node, and Bogdanov–Takens Bifurcation Loci -/

section BifurcationLoci

/-- Parameter `(μ, η)` lies on the Andronov–Hopf bifurcation locus `H` of `welanderField`. -/
def IsHopfBifurcationPoint (κ₁ κ₂ eps μ η : ℝ) : Prop :=
  ∃ z : EuclideanSpace ℝ (Fin 2),
    IsWelanderEquilibrium κ₁ κ₂ eps μ η z ∧
    welanderTrace κ₁ κ₂ eps η z = 0 ∧
    0 < welanderDet κ₁ κ₂ eps η z

/-- Parameter `(μ, η)` lies on the saddle-node equilibrium bifurcation locus `S`. -/
def IsSaddleNodeBifurcationPoint (κ₁ κ₂ eps μ η : ℝ) : Prop :=
  ∃ z : EuclideanSpace ℝ (Fin 2),
    IsWelanderEquilibrium κ₁ κ₂ eps μ η z ∧
    welanderDet κ₁ κ₂ eps η z = 0

/-- Parameter `(μ, η)` is a codimension-2 Bogdanov–Takens bifurcation point `BT`. -/
def IsBogdanovTakensPoint (κ₁ κ₂ eps μ η : ℝ) : Prop :=
  ∃ z : EuclideanSpace ℝ (Fin 2),
    IsWelanderEquilibrium κ₁ κ₂ eps μ η z ∧
    welanderTrace κ₁ κ₂ eps η z = 0 ∧
    welanderDet κ₁ κ₂ eps η z = 0

/-- **Negative density at every Hopf bifurcation**: when `0 < κ₁`, `κ₁ ≤ κ₂`, and `0 < eps`,
every equilibrium `z` with `welanderTrace = 0` satisfies `density z < 0`. -/
theorem density_neg_of_welanderTrace_eq_zero {κ₁ κ₂ eps : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps)
    {η : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (htr : welanderTrace κ₁ κ₂ eps η z = 0) :
    density z < 0 := by
  have hK : 0 < convExchange2D κ₁ κ₂ eps η z :=
    hκ₁.trans_le (convExchange_ge_left hκ eps η (density z))
  have hK'_nn : 0 ≤ convExchangeDeriv1 κ₁ κ₂ eps η (density z) := by
    rw [convExchangeDeriv1_def]
    exact div_nonneg (sub_nonneg.mpr hκ) (by positivity)
  rw [welanderTrace_def] at htr
  by_contra hge
  push Not at hge
  have hprod : 0 ≤ convExchangeDeriv1 κ₁ κ₂ eps η (density z) * density z :=
    mul_nonneg hK'_nn hge
  linarith

/-- Every Hopf bifurcation point occurs at an equilibrium with strictly negative density
`density z < 0`. -/
theorem density_neg_of_hopfBifurcationPoint {κ₁ κ₂ eps : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (heps : 0 < eps) {μ η : ℝ}
    (hhopf : IsHopfBifurcationPoint κ₁ κ₂ eps μ η) :
    ∃ z : EuclideanSpace ℝ (Fin 2),
      IsWelanderEquilibrium κ₁ κ₂ eps μ η z ∧ density z < 0 := by
  rcases hhopf with ⟨z, heq, htr, _⟩
  exact ⟨z, heq, density_neg_of_welanderTrace_eq_zero hκ₁ hκ heps htr⟩

private lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hsinh : ∀ y : ℝ, 0 ≤ y → y ≤ Real.sinh y := by
    let g : ℝ → ℝ := fun y ↦ Real.sinh y - y
    have hg_deriv : ∀ y : ℝ, HasDerivAt g (Real.cosh y - 1) y := fun y ↦
      (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
    have hg_mono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt)
        (fun y _ ↦ by rw [(hg_deriv y).deriv]; linarith [Real.one_le_cosh y])
    intro y hy
    have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) hy hy
    dsimp [g] at h0
    simp only [Real.sinh_zero, sub_zero] at h0
    linarith
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 + y ^ 2 / 2 ≤ Real.cosh y := by
    let f : ℝ → ℝ := fun y ↦ Real.cosh y - (1 + y ^ 2 / 2)
    have hf_cont : Continuous f :=
      Real.continuous_cosh.sub (continuous_const.add ((continuous_pow 2).div_const 2))
    have hf_deriv : ∀ y : ℝ, HasDerivAt f (Real.sinh y - y) y := fun y ↦ by
      have hsq1 := (hasDerivAt_id' y).pow 2
      have hsq := ((hsq1.div_const 2).const_add 1).congr_deriv (by ring)
      exact (Real.hasDerivAt_cosh y).sub hsq
    have hf_mono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
        (fun y _ ↦ (hf_deriv y).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [interior_Ici] at hy
          rw [(hf_deriv y).deriv]
          linarith [hsinh y hy.le])
    intro y hy
    have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hy hy
    dsimp [f] at h0
    simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, sub_self] at h0
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.cosh_neg, neg_sq] at h
    exact h

/-- **Existence of two Hopf bifurcations on the benchmark slice `η = -0.17` (Section 5.2,
Fig. 6(c))**: for `κ₁ = 0.1`, `κ₂ = 1.0`, `eps = 0.009`, and `η = -0.17`, there exist two
distinct virtual salinity fluxes `μ₁ < μ₂` at which `welanderField` undergoes a Hopf bifurcation
(`welanderTrace = 0`, `0 < welanderDet`). -/
theorem hopf_at_canonical_eta_neg :
    ∃ μ₁ μ₂ : ℝ, μ₁ < μ₂ ∧
      IsHopfBifurcationPoint canonicalKappa1 canonicalKappa2 0.009 μ₁ (-0.17) ∧
      IsHopfBifurcationPoint canonicalKappa1 canonicalKappa2 0.009 μ₂ (-0.17) := by
  let trOfRho : ℝ → ℝ := fun ρ ↦
    welanderTrace canonicalKappa1 canonicalKappa2 0.009 (-0.17)
      (equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ)
  have htr_eq : ∀ ρ : ℝ, trOfRho ρ =
      -(1 + 2 * convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ +
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ * ρ) := fun ρ ↦ by
    simp [trOfRho, welanderTrace_def, convExchange2D_def]
  have htr_cont : Continuous trOfRho := by
    have heq : trOfRho = fun ρ ↦
        -(1 + 2 * convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ +
          convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ * ρ) :=
      funext htr_eq
    rw [heq]
    have hK_cont : Continuous (convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17)) :=
      continuous_convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17)
    have hK'_cont :
        Continuous (convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17)) :=
      continuous_iff_continuousAt.mpr fun ρ ↦
        (hasDerivAt_convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ
          (by norm_num)).continuousAt
    exact ((continuous_const.add (continuous_const.mul hK_cont)).add
      (hK'_cont.mul continuous_id)).neg
  have htr_neg_left : trOfRho (-1) < 0 := by
    rw [htr_eq]
    have hK : canonicalKappa1 ≤ convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17) (-1) :=
      convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le 0.009 (-0.17) (-1)
    have hK_low : (1 / 10 : ℝ) ≤
        convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17) (-1) := by
      simpa [canonicalKappa1_def] using hK
    have hcosh_ge : 83 ≤ Real.cosh (((-1 : ℝ) - (-0.17)) / 0.009) := by
      have hquad := one_add_sq_div_two_le_cosh (((-1 : ℝ) - (-0.17)) / 0.009)
      nlinarith
    have hK'_small :
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17) (-1) ≤ 1 / 10 := by
      rw [convExchangeDeriv1_def, canonicalKappa1_def, canonicalKappa2_def]
      have hden_ge : 2 * (0.009 : ℝ) * 83 ^ 2 ≤
          2 * (0.009 : ℝ) * Real.cosh (((-1 : ℝ) - (-0.17)) / 0.009) ^ 2 := by
        nlinarith [Real.cosh_pos (((-1 : ℝ) - (-0.17)) / 0.009)]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hmul_neg1 :
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17) (-1) * (-1) =
          -convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17) (-1) := by ring
    linarith
  have htr_pos_mid : 0 < trOfRho (-0.17) := by
    rw [htr_eq]
    simp [convExchange_at_eta, convExchangeDeriv1_at_eta,
      canonicalKappa1_def, canonicalKappa2_def]
    norm_num
  have htr_neg_right : trOfRho 0 < 0 := by
    rw [htr_eq]
    have hK : canonicalKappa1 ≤ convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17) 0 :=
      convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le 0.009 (-0.17) 0
    have hK_low : (1 / 10 : ℝ) ≤
        convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17) 0 := by
      simpa [canonicalKappa1_def] using hK
    have hmul0 :
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17) 0 * (0 : ℝ) = 0 := by ring
    linarith
  obtain ⟨ρ₁, hρ₁_mem, htr₁⟩ :=
    intermediate_value_Ioo (a := (-1 : ℝ)) (b := (-0.17)) (by norm_num)
      htr_cont.continuousOn ⟨htr_neg_left, htr_pos_mid⟩
  obtain ⟨ρ₂, hρ₂_mem, htr₂⟩ :=
    intermediate_value_Ioo' (a := (-0.17 : ℝ)) (b := (0 : ℝ)) (by norm_num)
      htr_cont.continuousOn ⟨htr_neg_right, htr_pos_mid⟩
  have hdet_pos : ∀ ρ ∈ Set.Ioo (-1 : ℝ) 0,
      0 < welanderDet canonicalKappa1 canonicalKappa2 0.009 (-0.17)
        (equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ) := by
    intro ρ hρ
    rw [welanderDet_def]
    simp only [equilibriumPointOfDensity_def, convExchange2D_def, density_def,
      vec2_apply_zero, vec2_apply_one, add_sub_cancel_right]
    set K := convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ
    set K' := convExchangeDeriv1 canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ
    have hK_ge : canonicalKappa1 ≤ K :=
      convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le 0.009 (-0.17) ρ
    have hK_pos : 0 < K := canonicalKappa1_pos.trans_le hK_ge
    have h1K_pos : 0 < 1 + K := by linarith
    have hK'_nn : 0 ≤ K' :=
      (convExchangeDeriv1_pos canonicalKappa1_lt_canonicalKappa2 (by norm_num) (-0.17) ρ).le
    have hbr_eq : (1 + K) * (ρ + 1 / (1 + K)) - K * (1 / (1 + K)) =
        ((1 + K) ^ 2 * ρ + 1) / (1 + K) := by
      field_simp [h1K_pos.ne']
      ring
    rcases le_total (-0.24 : ℝ) ρ with hρ_ge | hρ_lt
    · have hK_lt : K < canonicalKappa2 :=
        convExchange_lt_right canonicalKappa1_lt_canonicalKappa2 (by norm_num) (-0.17) ρ
      rw [canonicalKappa2_def] at hK_lt
      have h1K_sq_lt : (1 + K) ^ 2 < 4 := by nlinarith
      have hbr_pos : 0 < (1 + K) * (ρ + 1 / (1 + K)) - K * (1 / (1 + K)) := by
        rw [hbr_eq, div_pos_iff_of_pos_right h1K_pos]
        nlinarith [hρ.2]
      nlinarith
    · have hK_lt_mid : K < (11 / 20 : ℝ) := by
        have hlt : ρ < -0.17 := by linarith
        have hmono := strictMono_convExchange (eps := (0.009 : ℝ))
          canonicalKappa1_lt_canonicalKappa2 (by norm_num) (-0.17) hlt
        dsimp [K]
        rw [convExchange_at_eta, canonicalKappa1_def, canonicalKappa2_def] at hmono
        rw [canonicalKappa1_def, canonicalKappa2_def]
        linarith
      have h1K_sq_lt : (1 + K) ^ 2 < 2.4025 := by nlinarith
      have hbr_ge : -(1.4025 : ℝ) < (1 + K) * (ρ + 1 / (1 + K)) - K * (1 / (1 + K)) := by
        rw [hbr_eq, lt_div_iff₀ h1K_pos]
        have h1K_ge : (1.1 : ℝ) ≤ 1 + K := by
          have : (1 / 10 : ℝ) ≤ K := by simpa [canonicalKappa1_def] using hK_ge
          linarith
        nlinarith [hρ.1]
      have hcosh_ge : (31 : ℝ) ≤ Real.cosh ((ρ - (-0.17 : ℝ)) / 0.009) := by
        have hquad := one_add_sq_div_two_le_cosh ((ρ - (-0.17 : ℝ)) / 0.009)
        have harg : (ρ - (-0.17 : ℝ)) / 0.009 ≤ -(70 / 9 : ℝ) := by
          rw [div_le_iff₀ (by norm_num)]
          linarith
        have hsq : (70 / 9 : ℝ) ^ 2 ≤ ((ρ - (-0.17 : ℝ)) / 0.009) ^ 2 := by nlinarith
        linarith
      have hK'_le : K' ≤ 55 / 1000 := by
        dsimp [K']
        rw [convExchangeDeriv1_def, canonicalKappa1_def, canonicalKappa2_def]
        have hden : 2 * (0.009 : ℝ) * 31 ^ 2 ≤
            2 * (0.009 : ℝ) * Real.cosh ((ρ - (-0.17 : ℝ)) / 0.009) ^ 2 := by
          nlinarith [Real.cosh_pos ((ρ - (-0.17 : ℝ)) / 0.009)]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hK_low : (1 / 10 : ℝ) ≤ K := by simpa [canonicalKappa1_def] using hK_ge
      nlinarith
  have hmono : StrictMonoOn
      (equilibriumMuOfDensity canonicalKappa1 canonicalKappa2 0.009 (-0.17))
      (Set.Ioo (-1 : ℝ) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 : ℝ) 0)
      (continuous_equilibriumMuOfDensity canonicalKappa1_pos
        canonicalKappa1_lt_canonicalKappa2.le 0.009 (-0.17)).continuousOn
      fun ρ hρ ↦ ?_
    rw [interior_Ioo] at hρ
    rw [(hasDerivAt_equilibriumMuOfDensity canonicalKappa1_pos
      canonicalKappa1_lt_canonicalKappa2.le (by norm_num) (-0.17) ρ).deriv]
    have hK_pos : 0 < convExchange canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ :=
      canonicalKappa1_pos.trans_le
        (convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le 0.009 (-0.17) ρ)
    exact div_pos (hdet_pos ρ hρ) (by linarith)
  have hρ₁_in : ρ₁ ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hρ₁_mem.1, hρ₁_mem.2.trans (by norm_num)⟩
  have hρ₂_in : ρ₂ ∈ Set.Ioo (-1 : ℝ) 0 :=
    ⟨(by norm_num : (-1 : ℝ) < -0.17).trans hρ₂_mem.1, hρ₂_mem.2⟩
  refine ⟨equilibriumMuOfDensity canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ₁,
    equilibriumMuOfDensity canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ₂,
    hmono hρ₁_in hρ₂_in (hρ₁_mem.2.trans hρ₂_mem.1),
    ⟨equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ₁,
      isWelanderEquilibrium_equilibriumPointOfDensity
        canonicalKappa1_pos canonicalKappa1_lt_canonicalKappa2.le 0.009 (-0.17) ρ₁,
      htr₁, hdet_pos ρ₁ hρ₁_in⟩,
    ⟨equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 0.009 (-0.17) ρ₂,
      isWelanderEquilibrium_equilibriumPointOfDensity
        canonicalKappa1_pos canonicalKappa1_lt_canonicalKappa2.le 0.009 (-0.17) ρ₂,
      htr₂, hdet_pos ρ₂ hρ₂_in⟩⟩

end BifurcationLoci

/-! ## 3. Four-Way Oscillation Regime Classification (`P_S`, `P₁`, `P₂`, `W`) -/

section FourRegimes

/-- Non-constant `T`-periodic solution predicate for `welanderField`. -/
def IsPeriodicWelanderOrbit (κ₁ κ₂ eps μ η T : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < T ∧
    (∀ t : ℝ, HasDerivAt z (welanderField κ₁ κ₂ eps μ η (z t)) t) ∧
    (∀ t : ℝ, z (t + T) = z t) ∧
    (∃ t₁ t₂ : ℝ, z t₁ ≠ z t₂)

/-- Trajectory `z` has a deep-decoupling phase, visiting `zoneR1` (`K_ε < L⁻`). -/
def HasDeepDecouplingPhase (κ₁ κ₂ eps η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t : ℝ, z t ∈ zoneR1 κ₁ κ₂ eps η

/-- Trajectory `z` has a deep-coupling phase, visiting `zoneR2` (`L⁺ < K_ε`). -/
def HasDeepCouplingPhase (κ₁ κ₂ eps η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ t : ℝ, z t ∈ zoneR2 κ₁ κ₂ eps η

/-- Strict switching-zone oscillation regime `P_S`: `z` remains inside the open switching zone
`zoneS` (`L⁻ < K_ε < L⁺`) for all time, exhibiting neither a deep-decoupling nor a deep-coupling
phase. -/
def IsRegimePS (κ₁ κ₂ eps η : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ t : ℝ, z t ∈ zoneS κ₁ κ₂ eps η

/-- Closed switching-zone regime (interior `P_S` together with tangency boundaries `T±` prior to
entering `zoneR1` or `zoneR2`): `z` exhibits neither a deep-decoupling nor a deep-coupling
phase. -/
def IsRegimeClosurePS (κ₁ κ₂ eps η : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ HasDeepDecouplingPhase κ₁ κ₂ eps η z ∧ ¬ HasDeepCouplingPhase κ₁ κ₂ eps η z

/-- Deep-decoupling oscillation regime `P₁`: `z` has a deep-decoupling phase in `zoneR1` and no
deep-coupling phase in `zoneR2`. -/
def IsRegimeP1 (κ₁ κ₂ eps η : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  HasDeepDecouplingPhase κ₁ κ₂ eps η z ∧ ¬ HasDeepCouplingPhase κ₁ κ₂ eps η z

/-- Deep-coupling oscillation regime `P₂`: `z` has a deep-coupling phase in `zoneR2` and no
deep-decoupling phase in `zoneR1`. -/
def IsRegimeP2 (κ₁ κ₂ eps η : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ¬ HasDeepDecouplingPhase κ₁ κ₂ eps η z ∧ HasDeepCouplingPhase κ₁ κ₂ eps η z

/-- Welander deep-(de)coupling oscillation regime `W`: `z` has both a deep-decoupling phase in
`zoneR1` and a deep-coupling phase in `zoneR2`. -/
def IsWelanderOscillation (κ₁ κ₂ eps η : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  HasDeepDecouplingPhase κ₁ κ₂ eps η z ∧ HasDeepCouplingPhase κ₁ κ₂ eps η z

/-- Strict `P_S` implies `IsRegimeClosurePS` when `κ₁ < κ₂` and `0 < eps`. -/
theorem isRegimeClosurePS_of_isRegimePS {κ₁ κ₂ eps : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps)
    {η : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hz : IsRegimePS κ₁ κ₂ eps η z) :
    IsRegimeClosurePS κ₁ κ₂ eps η z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    exact Set.disjoint_left.mp (disjoint_zoneR1_zoneS hκ heps η) ht (hz t)
  · rintro ⟨t, ht⟩
    exact Set.disjoint_left.mp (disjoint_zoneS_zoneR2 hκ heps η) (hz t) ht

/-- **Exhaustive and mutually exclusive four-way regime classification (Section 5.3, Fig. 6(a))**:
every trajectory `z` belongs to **exactly one** of the four regimes `IsRegimeClosurePS` (`P_S`),
`IsRegimeP1` (`P₁`), `IsRegimeP2` (`P₂`), or `IsWelanderOscillation` (`W`). -/
theorem periodicOrbit_four_regime_classification (κ₁ κ₂ eps η : ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (IsRegimeClosurePS κ₁ κ₂ eps η z ∧ ¬ IsRegimeP1 κ₁ κ₂ eps η z ∧
      ¬ IsRegimeP2 κ₁ κ₂ eps η z ∧ ¬ IsWelanderOscillation κ₁ κ₂ eps η z) ∨
    (¬ IsRegimeClosurePS κ₁ κ₂ eps η z ∧ IsRegimeP1 κ₁ κ₂ eps η z ∧
      ¬ IsRegimeP2 κ₁ κ₂ eps η z ∧ ¬ IsWelanderOscillation κ₁ κ₂ eps η z) ∨
    (¬ IsRegimeClosurePS κ₁ κ₂ eps η z ∧ ¬ IsRegimeP1 κ₁ κ₂ eps η z ∧
      IsRegimeP2 κ₁ κ₂ eps η z ∧ ¬ IsWelanderOscillation κ₁ κ₂ eps η z) ∨
    (¬ IsRegimeClosurePS κ₁ κ₂ eps η z ∧ ¬ IsRegimeP1 κ₁ κ₂ eps η z ∧
      ¬ IsRegimeP2 κ₁ κ₂ eps η z ∧ IsWelanderOscillation κ₁ κ₂ eps η z) := by
  by_cases h1 : HasDeepDecouplingPhase κ₁ κ₂ eps η z <;>
    by_cases h2 : HasDeepCouplingPhase κ₁ κ₂ eps η z
  · exact Or.inr (Or.inr (Or.inr
      ⟨fun h ↦ h.1 h1, fun h ↦ h.2 h2, fun h ↦ h.1 h1, ⟨h1, h2⟩⟩))
  · exact Or.inr (Or.inl
      ⟨fun h ↦ h.1 h1, ⟨h1, h2⟩, fun h ↦ h.1 h1, fun h ↦ h2 h.2⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨fun h ↦ h.2 h2, fun h ↦ h1 h.1, ⟨h1, h2⟩, fun h ↦ h1 h.1⟩))
  · exact Or.inl
      ⟨⟨h1, h2⟩, fun h ↦ h1 h.1, fun h ↦ h2 h.2, fun h ↦ h1 h.1⟩

private lemma exists_two_level_crossings {f : ℝ → ℝ} {T c : ℝ} (hT : 0 < T)
    (hcont : Continuous f) (hper : ∀ t : ℝ, f (t + T) = f t)
    (hlo : ∃ t₁ : ℝ, f t₁ < c) (hhi : ∃ t₂ : ℝ, c < f t₂) :
    ∃ s₁ ∈ Set.Ico 0 T, ∃ s₂ ∈ Set.Ico 0 T,
      s₁ ≠ s₂ ∧ f s₁ = c ∧ f s₂ = c := by
  have hshift : ∀ k : ℤ, ∀ t : ℝ, f (t + (k : ℝ) * T) = f t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ k ih =>
        intro t
        have heq : t + (((k : ℤ) + 1 : ℤ) : ℝ) * T = (t + ((k : ℤ) : ℝ) * T) + T := by
          push_cast; ring
        rw [heq, hper, ih]
    | pred k ih =>
        intro t
        have heq : t + ((-(k : ℤ) - 1 : ℤ) : ℝ) * T =
            (t - T) + ((-(k : ℤ) : ℤ) : ℝ) * T := by
          push_cast; ring
        rw [heq, ih (t - T), ← hper (t - T), sub_add_cancel]
  have modT : ∀ t : ℝ, ∃ r ∈ Set.Ico 0 T, f r = f t := by
    intro t
    let k : ℤ := ⌊t / T⌋
    let r : ℝ := t - (k : ℝ) * T
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · have hk : (k : ℝ) ≤ t / T := Int.floor_le (t / T)
      have hmul : (k : ℝ) * T ≤ t := (le_div_iff₀ hT).mp hk
      dsimp [r]; linarith
    · have hk : t / T < (k : ℝ) + 1 := Int.lt_floor_add_one (t / T)
      have hmul : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hk
      dsimp [r]; linarith
    · have heq : r = t + ((-k : ℤ) : ℝ) * T := by dsimp [r]; push_cast; ring
      rw [heq, hshift (-k) t]
  obtain ⟨t₁', ht₁'⟩ := hlo
  obtain ⟨t₂', ht₂'⟩ := hhi
  obtain ⟨a, ha_ico, ha_eq⟩ := modT t₁'
  obtain ⟨b, hb_ico, hb_eq⟩ := modT t₂'
  have ha : f a < c := ha_eq ▸ ht₁'
  have hb : c < f b := hb_eq ▸ ht₂'
  have hzero_Ioo : ∀ u v : ℝ, u < v → (f u < c ∧ c < f v ∨ c < f u ∧ f v < c) →
      ∃ s ∈ Set.Ioo u v, f s = c := by
    intro u v huv hsign
    rcases hsign with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc huv.le hcont.continuousOn ⟨hu.le, hv.le⟩
      have hsu : s ≠ u := fun h ↦ by rw [h] at hfs; linarith
      have hsv : s ≠ v := fun h ↦ by rw [h] at hfs; linarith
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 hsu.symm, lt_of_le_of_ne hs.2 hsv⟩, hfs⟩
    · obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' huv.le hcont.continuousOn ⟨hv.le, hu.le⟩
      have hsu : s ≠ u := fun h ↦ by rw [h] at hfs; linarith
      have hsv : s ≠ v := fun h ↦ by rw [h] at hfs; linarith
      exact ⟨s, ⟨lt_of_le_of_ne hs.1 hsu.symm, lt_of_le_of_ne hs.2 hsv⟩, hfs⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨s₁, hs₁, hfs₁⟩ := hzero_Ioo a b hab (Or.inl ⟨ha, hb⟩)
    have haT : f (a + T) < c := by simpa [hper a] using ha
    obtain ⟨s₂', hs₂', hfs₂'⟩ := hzero_Ioo b (a + T) (by linarith [hb_ico.2, ha_ico.1])
      (Or.inr ⟨hb, haT⟩)
    rcases lt_trichotomy s₂' T with hs₂T | rfl | hTs₂
    · exact ⟨s₁, ⟨ha_ico.1.trans hs₁.1.le, hs₁.2.trans hb_ico.2⟩,
        s₂', ⟨hb_ico.1.trans hs₂'.1.le, hs₂T⟩,
        ne_of_lt (hs₁.2.trans hs₂'.1), hfs₁, hfs₂'⟩
    · have hf0 : f 0 = c := by rw [← hper 0, zero_add]; exact hfs₂'
      exact ⟨s₁, ⟨ha_ico.1.trans hs₁.1.le, hs₁.2.trans hb_ico.2⟩,
        0, ⟨le_rfl, hT⟩, ne_of_gt (ha_ico.1.trans_lt hs₁.1), hfs₁, hf0⟩
    · let s₂ := s₂' - T
      have hfs₂ : f s₂ = c := by
        have heq : s₂' = s₂ + T := (sub_add_cancel s₂' T).symm
        rw [heq, hper s₂] at hfs₂'
        exact hfs₂'
      exact ⟨s₁, ⟨ha_ico.1.trans hs₁.1.le, hs₁.2.trans hb_ico.2⟩,
        s₂, ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith [hs₂'.2, ha_ico.2]⟩,
        ne_of_gt ((by dsimp [s₂]; linarith [hs₂'.2] : s₂ < a).trans hs₁.1), hfs₁, hfs₂⟩
  · linarith
  · obtain ⟨s₁, hs₁, hfs₁⟩ := hzero_Ioo b a hba (Or.inr ⟨hb, ha⟩)
    have hbT : c < f (b + T) := by simpa [hper b] using hb
    obtain ⟨s₂', hs₂', hfs₂'⟩ := hzero_Ioo a (b + T) (by linarith [ha_ico.2, hb_ico.1])
      (Or.inl ⟨ha, hbT⟩)
    rcases lt_trichotomy s₂' T with hs₂T | rfl | hTs₂
    · exact ⟨s₁, ⟨hb_ico.1.trans hs₁.1.le, hs₁.2.trans ha_ico.2⟩,
        s₂', ⟨ha_ico.1.trans hs₂'.1.le, hs₂T⟩,
        ne_of_lt (hs₁.2.trans hs₂'.1), hfs₁, hfs₂'⟩
    · have hf0 : f 0 = c := by rw [← hper 0, zero_add]; exact hfs₂'
      exact ⟨s₁, ⟨hb_ico.1.trans hs₁.1.le, hs₁.2.trans ha_ico.2⟩,
        0, ⟨le_rfl, hT⟩, ne_of_gt (hb_ico.1.trans_lt hs₁.1), hfs₁, hf0⟩
    · let s₂ := s₂' - T
      have hfs₂ : f s₂ = c := by
        have heq : s₂' = s₂ + T := (sub_add_cancel s₂' T).symm
        rw [heq, hper s₂] at hfs₂'
        exact hfs₂'
      exact ⟨s₁, ⟨hb_ico.1.trans hs₁.1.le, hs₁.2.trans ha_ico.2⟩,
        s₂, ⟨by dsimp [s₂]; linarith, by dsimp [s₂]; linarith [hs₂'.2, hb_ico.2]⟩,
        ne_of_gt ((by dsimp [s₂]; linarith [hs₂'.2] : s₂ < b).trans hs₁.1), hfs₁, hfs₂⟩

/-- Every Welander oscillation (`IsWelanderOscillation`) crosses the lower switching boundary `Σ⁻`,
passes through the open switching zone `zoneS`, and crosses the upper switching boundary `Σ⁺` at
least twice per period `T`. -/
theorem exists_crossings_of_isWelanderOscillation
    {κ₁ κ₂ eps η T : ℝ} (hκ : κ₁ < κ₂) (heps : 0 < eps) (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} (hcont : Continuous z)
    (hper : ∀ t : ℝ, z (t + T) = z t)
    (hW : IsWelanderOscillation κ₁ κ₂ eps η z) :
    (∃ s₁ ∈ Set.Ico 0 T, ∃ s₂ ∈ Set.Ico 0 T, s₁ ≠ s₂ ∧
      z s₁ ∈ switchingBoundaryLower κ₁ κ₂ eps η ∧ z s₂ ∈ switchingBoundaryLower κ₁ κ₂ eps η) ∧
    (∃ u₁ ∈ Set.Ico 0 T, ∃ u₂ ∈ Set.Ico 0 T, u₁ ≠ u₂ ∧
      z u₁ ∈ switchingBoundaryUpper κ₁ κ₂ eps η ∧ z u₂ ∈ switchingBoundaryUpper κ₁ κ₂ eps η) ∧
    (∃ v₁ ∈ Set.Ico 0 T, ∃ v₂ ∈ Set.Ico 0 T, v₁ ≠ v₂ ∧
      z v₁ ∈ zoneS κ₁ κ₂ eps η ∧ z v₂ ∈ zoneS κ₁ κ₂ eps η) := by
  obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hW
  have hL : lowerCurvatureLevel κ₁ κ₂ eps η < upperCurvatureLevel κ₁ κ₂ eps η :=
    lowerCurvatureLevel_lt_upperCurvatureLevel hκ heps η
  have hK_cont : Continuous (fun t ↦ convExchange2D κ₁ κ₂ eps η (z t)) :=
    (continuous_convExchange2D κ₁ κ₂ eps η).comp hcont
  have hK_per : ∀ t : ℝ, convExchange2D κ₁ κ₂ eps η (z (t + T)) =
      convExchange2D κ₁ κ₂ eps η (z t) := fun t ↦ by rw [hper t]
  have hmid : (lowerCurvatureLevel κ₁ κ₂ eps η + upperCurvatureLevel κ₁ κ₂ eps η) / 2 ∈
      Set.Ioo (lowerCurvatureLevel κ₁ κ₂ eps η) (upperCurvatureLevel κ₁ κ₂ eps η) :=
    ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · exact exists_two_level_crossings hT hK_cont hK_per ⟨t₁, ht₁⟩ ⟨t₂, hL.trans ht₂⟩
  · exact exists_two_level_crossings hT hK_cont hK_per ⟨t₁, ht₁.trans hL⟩ ⟨t₂, ht₂⟩
  · obtain ⟨v₁, hv₁, v₂, hv₂, hne, hfv₁, hfv₂⟩ :=
      exists_two_level_crossings hT hK_cont hK_per ⟨t₁, ht₁.trans hmid.1⟩ ⟨t₂, hmid.2.trans ht₂⟩
    exact ⟨v₁, hv₁, v₂, hv₂, hne,
      ⟨hfv₁ ▸ hmid.1, hfv₁ ▸ hmid.2⟩, ⟨hfv₂ ▸ hmid.1, hfv₂ ▸ hmid.2⟩⟩

end FourRegimes

end Papers.arxiv_2406_00646
