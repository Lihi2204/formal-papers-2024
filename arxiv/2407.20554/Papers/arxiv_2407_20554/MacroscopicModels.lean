module

/- Source paper attribution (adapted work):
   Title: An anisotropic traffic flow model with look-ahead effect for mixed autonomy traffic
   Creators: Shouwei Hui, Michael Zhang
   Source: arXiv:2407.20554v2 (2024-12-06), https://arxiv.org/abs/2407.20554
   Copyright: Copyright © 2024 Shouwei Hui, Michael Zhang
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import PaperLib.Analysis.PDE.PeriodicBurgers
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Macroscopic Non-Local Look-Ahead ARZ Traffic Flow Models

Formalization of the single-class macroscopic traffic flow PDEs and non-local look-ahead
operators from Sections 1–2 of Shouwei Hui and Michael Zhang, *An anisotropic traffic flow
model with look-ahead effect for mixed autonomy traffic* (`arXiv:2407.20554v2`, `draftTRR.tex`).

## Main declarations

- **Look-ahead density operators**: `lookAheadAvg`, `lookAheadAvgXT`,
  `weightedLookAheadAvg`, `weightedLookAheadAvgXT`,
  `IsNormalizedLookAheadWeight`, `printedWeightedNormalizeCond`,
  `lookAheadAvg_const`, `lookAheadAvg_mem_Icc`,
  `tendsto_lookAheadAvg_zero_right`, `lookAheadAvg_eq_ringMean_of_periodic`,
  `weightedLookAheadAvg_one_eq`, `weightedLookAheadAvg_const`,
  `errata_printedWeightedLookAheadAvg_const_ne`.
- **Classical PDE formulations**: `IsClassicalLWR`, `IsClassicalPW`,
  `IsClassicalARZ`, `IsClassicalLookAheadARZ`,
  `IsClassicalWeightedLookAheadARZ`, `conservativeFlux`,
  `isClassicalLWR_iff_isClassicalConservationSolution`,
  `hasDerivAt_conservativeFlux_of_arz`,
  `hasDerivAt_conservativeFlux_of_lookAheadARZ`,
  `isClassicalLookAheadARZ_const`,
  `tendsto_lookAheadARZ_relaxation_zero_right`,
  `periodicMass_const_of_continuity`,
  `lookAheadAvgXT_periodic_const`.
- **Relaxation-sign analysis (Eq. (4))**:
  `printedLookAheadRelaxation`, `repairedLookAheadRelaxation`,
  `printedLookAheadMomentumResidual`, `repairedLookAheadMomentumResidual`,
  `errata_printedLookAheadARZ_uniform_blowup`,
  `repairedLookAheadARZ_uniform_relaxation`.

## Source correspondence

Anchored to `draftTRR.tex`:
- Section 1 (lines 80–100): Eq. (1) (`IsClassicalLWR`), Eq. (2)
  (`IsClassicalPW`), and Eq. (3) (`IsClassicalARZ`).
- Section 2 (lines 171–194): Eq. (4) (`lookAheadAvg`,
  `lookAheadAvgXT`, `IsClassicalLookAheadARZ`, `tendsto_lookAheadARZ_relaxation_zero_right`),
  Remark 1 & Eq. (5) (`weightedLookAheadAvg`, `IsNormalizedLookAheadWeight`), and ring-road
  periodic reduction (`lookAheadAvg_eq_ringMean_of_periodic`, `lookAheadAvgXT_periodic_const`).
  See `README.md` (`## Formalization Notes`, items 1–2) for discussion of the relaxation sign
  in Eq. (4) and weight normalization in Remark 1.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_20554

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Non-Local Look-Ahead and Weighted Density Operators -/

section LookAheadOperators

/-- Unweighted spatial look-ahead average density over `[x, x + LD]`:
`LD⁻¹ * ∫ ξ in x..(x + LD), ρ ξ`. -/
def lookAheadAvg (LD : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  LD⁻¹ * ∫ ξ in x..(x + LD), ρ ξ

/-- Space-time look-ahead average density `ρ^*(t, x) = LD⁻¹ * ∫ ξ in x..(x + LD), ρ(t, ξ)`. -/
def lookAheadAvgXT (LD : ℝ) (ρ : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  lookAheadAvg LD (fun ξ ↦ ρ (t, ξ)) x

/-- Weighted spatial look-ahead average density from Remark 1:
`LD⁻¹ * ∫ ξ in x..(x + LD), w ξ * ρ ξ`. -/
def weightedLookAheadAvg (LD : ℝ) (w ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  LD⁻¹ * ∫ ξ in x..(x + LD), w ξ * ρ ξ

/-- Space-time weighted look-ahead average density. -/
def weightedLookAheadAvgXT (LD : ℝ) (w : ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  weightedLookAheadAvg LD w (fun ξ ↦ ρ (t, ξ)) x

/-- Consistent weight normalization `∫ ξ in x..(x + LD), w ξ = LD` so that dividing by `LD`
preserves constant density profiles and agrees with `w ≡ 1` in `\eqref{modARZ}`. -/
def IsNormalizedLookAheadWeight (LD : ℝ) (w : ℝ → ℝ) (x : ℝ) : Prop :=
  ∫ ξ in x..(x + LD), w ξ = LD

/-- Printed weight normalization condition in Remark 1 (line 187):
`∫ ξ in x..(x + LD), w ξ = LD⁻¹`. -/
def printedWeightedNormalizeCond (LD : ℝ) (w : ℝ → ℝ) (x : ℝ) : Prop :=
  ∫ ξ in x..(x + LD), w ξ = LD⁻¹

theorem lookAheadAvg_def (LD : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    lookAheadAvg LD ρ x = LD⁻¹ * ∫ ξ in x..(x + LD), ρ ξ := rfl

theorem lookAheadAvgXT_def (LD : ℝ) (ρ : ℝ × ℝ → ℝ) (t x : ℝ) :
    lookAheadAvgXT LD ρ t x = lookAheadAvg LD (fun ξ ↦ ρ (t, ξ)) x := rfl

theorem weightedLookAheadAvg_def (LD : ℝ) (w ρ : ℝ → ℝ) (x : ℝ) :
    weightedLookAheadAvg LD w ρ x = LD⁻¹ * ∫ ξ in x..(x + LD), w ξ * ρ ξ := rfl

theorem weightedLookAheadAvgXT_def (LD : ℝ) (w : ℝ → ℝ) (ρ : ℝ × ℝ → ℝ) (t x : ℝ) :
    weightedLookAheadAvgXT LD w ρ t x = weightedLookAheadAvg LD w (fun ξ ↦ ρ (t, ξ)) x := rfl

theorem isNormalizedLookAheadWeight_def (LD : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    IsNormalizedLookAheadWeight LD w x = (∫ ξ in x..(x + LD), w ξ = LD) := rfl

@[simp, grind =]
theorem isNormalizedLookAheadWeight_iff {LD : ℝ} {w : ℝ → ℝ} {x : ℝ} :
    IsNormalizedLookAheadWeight LD w x ↔ ∫ ξ in x..(x + LD), w ξ = LD := Iff.rfl

@[simp, grind =]
theorem lookAheadAvg_zero_len (ρ : ℝ → ℝ) (x : ℝ) : lookAheadAvg 0 ρ x = 0 := by
  simp [lookAheadAvg_def]

@[simp]
theorem lookAheadAvg_const {LD : ℝ} (hLD : LD ≠ 0) (c x : ℝ) :
    lookAheadAvg LD (fun _ ↦ c) x = c := by
  rw [lookAheadAvg_def, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hLD, one_mul]

@[simp]
theorem lookAheadAvgXT_const {LD : ℝ} (hLD : LD ≠ 0) (c t x : ℝ) :
    lookAheadAvgXT LD (fun _ ↦ c) t x = c :=
  lookAheadAvg_const hLD c x

@[simp, grind =]
theorem weightedLookAheadAvg_one_eq (LD : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    weightedLookAheadAvg LD (fun _ ↦ 1) ρ x = lookAheadAvg LD ρ x := by
  simp [weightedLookAheadAvg_def, lookAheadAvg_def]

theorem isNormalizedLookAheadWeight_one (LD x : ℝ) :
    IsNormalizedLookAheadWeight LD (fun _ ↦ 1) x := by
  rw [isNormalizedLookAheadWeight_iff, intervalIntegral.integral_const, add_sub_cancel_left,
    smul_eq_mul, mul_one]

/-- Under the consistent weight normalization `∫_x^{x + L_D} w = L_D`, the weighted look-ahead
operator preserves every constant density profile `ρ ≡ c`. -/
theorem weightedLookAheadAvg_const {LD : ℝ} (hLD : LD ≠ 0) {w : ℝ → ℝ} {x : ℝ}
    (hw : IsNormalizedLookAheadWeight LD w x) (c : ℝ) :
    weightedLookAheadAvg LD w (fun _ ↦ c) x = c := by
  rw [weightedLookAheadAvg_def, intervalIntegral.integral_mul_const,
    isNormalizedLookAheadWeight_iff.mp hw, ← mul_assoc, inv_mul_cancel₀ hLD, one_mul]

/-- Bounds preservation for the unweighted look-ahead density average on `[x, x + LD]`. -/
theorem lookAheadAvg_mem_Icc {LD : ℝ} (hLD : 0 < LD) {ρ : ℝ → ℝ} {x m M : ℝ}
    (hint : IntervalIntegrable ρ volume x (x + LD))
    (hbounds : ∀ ξ ∈ Set.Icc x (x + LD), m ≤ ρ ξ ∧ ρ ξ ≤ M) :
    m ≤ lookAheadAvg LD ρ x ∧ lookAheadAvg LD ρ x ≤ M := by
  have hle : x ≤ x + LD := le_add_of_nonneg_right hLD.le
  have h1 : ∫ ξ in x..(x + LD), m ≤ ∫ ξ in x..(x + LD), ρ ξ :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
      fun ξ hξ ↦ (hbounds ξ hξ).1
  have h2 : ∫ ξ in x..(x + LD), ρ ξ ≤ ∫ ξ in x..(x + LD), M :=
    intervalIntegral.integral_mono_on hle hint intervalIntegrable_const
      fun ξ hξ ↦ (hbounds ξ hξ).2
  rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h1 h2
  have hinv : 0 < LD⁻¹ := inv_pos.mpr hLD
  constructor
  · calc m = LD⁻¹ * (LD * m) := by field_simp [hLD.ne']
      _ ≤ LD⁻¹ * ∫ ξ in x..(x + LD), ρ ξ := mul_le_mul_of_nonneg_left h1 hinv.le
  · calc LD⁻¹ * ∫ ξ in x..(x + LD), ρ ξ ≤ LD⁻¹ * (LD * M) :=
        mul_le_mul_of_nonneg_left h2 hinv.le
      _ = M := by field_simp [hLD.ne']

/-- Bounds preservation for the weighted look-ahead density average when `w ≥ 0` on `[x, x + LD]`
and `∫_x^{x + L_D} w = L_D`. -/
theorem weightedLookAheadAvg_mem_Icc {LD : ℝ} (hLD : 0 < LD) {w ρ : ℝ → ℝ} {x m M : ℝ}
    (hw : IsNormalizedLookAheadWeight LD w x)
    (hw_nonneg : ∀ ξ ∈ Set.Icc x (x + LD), 0 ≤ w ξ)
    (hw_int : IntervalIntegrable w volume x (x + LD))
    (hwr_int : IntervalIntegrable (fun ξ ↦ w ξ * ρ ξ) volume x (x + LD))
    (hbounds : ∀ ξ ∈ Set.Icc x (x + LD), m ≤ ρ ξ ∧ ρ ξ ≤ M) :
    m ≤ weightedLookAheadAvg LD w ρ x ∧ weightedLookAheadAvg LD w ρ x ≤ M := by
  have hle : x ≤ x + LD := le_add_of_nonneg_right hLD.le
  have h1 : ∫ ξ in x..(x + LD), w ξ * m ≤ ∫ ξ in x..(x + LD), w ξ * ρ ξ :=
    intervalIntegral.integral_mono_on hle (hw_int.mul_const m) hwr_int
      fun ξ hξ ↦ mul_le_mul_of_nonneg_left (hbounds ξ hξ).1 (hw_nonneg ξ hξ)
  have h2 : ∫ ξ in x..(x + LD), w ξ * ρ ξ ≤ ∫ ξ in x..(x + LD), w ξ * M :=
    intervalIntegral.integral_mono_on hle hwr_int (hw_int.mul_const M)
      fun ξ hξ ↦ mul_le_mul_of_nonneg_left (hbounds ξ hξ).2 (hw_nonneg ξ hξ)
  rw [intervalIntegral.integral_mul_const, isNormalizedLookAheadWeight_iff.mp hw] at h1 h2
  have hinv : 0 < LD⁻¹ := inv_pos.mpr hLD
  constructor
  · calc m = LD⁻¹ * (LD * m) := by field_simp [hLD.ne']
      _ ≤ LD⁻¹ * ∫ ξ in x..(x + LD), w ξ * ρ ξ := mul_le_mul_of_nonneg_left h1 hinv.le
  · calc LD⁻¹ * ∫ ξ in x..(x + LD), w ξ * ρ ξ ≤ LD⁻¹ * (LD * M) :=
        mul_le_mul_of_nonneg_left h2 hinv.le
      _ = M := by field_simp [hLD.ne']

/-- **Erratum 2 counterexample (Remark 1, lines 185–187)**: for any `L_D > 0` with `L_D ≠ 1`,
the constant weight `w ≡ L_D⁻²` satisfies the printed normalization `∫_x^{x + L_D} w = L_D⁻¹`,
yet yields `weightedLookAheadAvg L_D w (fun _ ↦ ρ₀) x = ρ₀ / L_D ^ 2 ≠ ρ₀` whenever `ρ₀ ≠ 0`. -/
theorem errata_printedWeightedLookAheadAvg_const_ne {LD : ℝ} (hLD : 0 < LD) (hLD_ne : LD ≠ 1)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) (x : ℝ) :
    let w : ℝ → ℝ := fun _ ↦ LD⁻¹ ^ 2
    printedWeightedNormalizeCond LD w x ∧
      weightedLookAheadAvg LD w (fun _ ↦ ρ₀) x = ρ₀ / LD ^ 2 ∧
      weightedLookAheadAvg LD w (fun _ ↦ ρ₀) x ≠ ρ₀ := by
  intro w
  have hnorm : printedWeightedNormalizeCond LD w x := by
    rw [printedWeightedNormalizeCond, intervalIntegral.integral_const, add_sub_cancel_left,
      smul_eq_mul]
    field_simp [hLD.ne']
  have heval : weightedLookAheadAvg LD w (fun _ ↦ ρ₀) x = ρ₀ / LD ^ 2 := by
    simp only [weightedLookAheadAvg_def, w, intervalIntegral.integral_const, add_sub_cancel_left,
      smul_eq_mul]
    field_simp [hLD.ne']
  have hne : weightedLookAheadAvg LD w (fun _ ↦ ρ₀) x ≠ ρ₀ := by
    rw [heval]
    intro h
    have hsq : LD ^ 2 = 1 := by
      have hmul : ρ₀ = ρ₀ * LD ^ 2 := by
        calc ρ₀ = (ρ₀ / LD ^ 2) * LD ^ 2 := by field_simp [hLD.ne']
          _ = ρ₀ * LD ^ 2 := by rw [h]
      have hsub : ρ₀ * (LD ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with h0 | h1
      · exact absurd h0 hρ₀
      · linarith
    have hpos : LD = 1 ∨ LD = -1 := sq_eq_one_iff.mp hsq
    rcases hpos with rfl | hneg
    · exact hLD_ne rfl
    · linarith
  exact ⟨hnorm, heval, hne⟩

/-- **Short-range look-ahead limit (`L_D → 0⁺`, line 181)**: if `ρ` is continuous, then
`lookAheadAvg L_D ρ x → ρ x` as `L_D → 0⁺`. -/
theorem tendsto_lookAheadAvg_zero_right {ρ : ℝ → ℝ} {x : ℝ}
    (hρ_cont : Continuous ρ) :
    Tendsto (fun LD ↦ lookAheadAvg LD ρ x) (𝓝[>] 0) (𝓝 (ρ x)) := by
  have hderiv : HasDerivAt (fun u ↦ ∫ ξ in x..u, ρ ξ) (ρ x) x :=
    (hρ_cont.integral_hasStrictDerivAt x x).hasDerivAt
  have hslope := hderiv.tendsto_slope_zero_right
  have heq : (fun t : ℝ ↦ t⁻¹ • ((∫ ξ in x..(x + t), ρ ξ) - ∫ ξ in x..x, ρ ξ)) =
      fun t ↦ lookAheadAvg t ρ x := by
    ext t
    simp [lookAheadAvg_def, smul_eq_mul]
  rwa [heq] at hslope

/-- **Ring-road full-observation identity (line 192)**: for any `L`-periodic density profile `ρ`,
setting the look-ahead distance `L_D = L` reduces `lookAheadAvg L ρ x` to the
position-independent spatial ring average `L⁻¹ * periodicMass 0 L ρ`. -/
theorem lookAheadAvg_eq_ringMean_of_periodic (L : ℝ) {ρ : ℝ → ℝ}
    (hper : Function.Periodic ρ L) (x : ℝ) :
    lookAheadAvg L ρ x = L⁻¹ * TauCeti.PDE.periodicMass 0 L ρ := by
  rw [lookAheadAvg_def, TauCeti.PDE.periodicMass_def, hper.intervalIntegral_add_eq x 0, zero_add]

end LookAheadOperators

/-! ### 2. Classical Traffic Flow PDEs (LWR, PW, ARZ, and Look-Ahead ARZ) -/

section MacroscopicPDEs

/-- Classical solution of the Lighthill–Whitham–Richards (LWR) conservation law `\eqref{lwr}`
(line 81): `∂_t ρ + ∂_x (ρ V(ρ)) = 0` on `I × Ω`. -/
def IsClassicalLWR (V : ℝ → ℝ) (I Ω : Set ℝ) (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (t, y) * V (ρ (t, y))) x ∧
    deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * V (ρ (t, y))) x = 0

/-- Classical solution of the Payne–Whitham (PW) second-order model `\eqref{pw}` (lines 87–91)
on `I × Ω` with `τ ≠ 0` and non-vacuum density `ρ ≠ 0`:
`∂_t ρ + ∂_x (ρ v) = 0` and `∂_t v + v ∂_x v = (V(ρ) - v) / τ - (c₀² / ρ) ∂_x ρ`. -/
def IsClassicalPW (V : ℝ → ℝ) (τ c₀ : ℝ) (I Ω : Set ℝ) (ρ v : ℝ × ℝ → ℝ) : Prop :=
  τ ≠ 0 ∧
  ∀ t ∈ I, ∀ x ∈ Ω,
    ρ (t, x) ≠ 0 ∧
    DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x ∧
    DifferentiableAt ℝ (fun s ↦ v (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ v (t, y)) x ∧
    deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 ∧
    deriv (fun s ↦ v (s, x)) t + v (t, x) * deriv (fun y ↦ v (t, y)) x =
      (V (ρ (t, x)) - v (t, x)) / τ - (c₀ ^ 2 / ρ (t, x)) * deriv (fun y ↦ ρ (t, y)) x

/-- Classical solution of the inhomogeneous Aw–Rascle–Zhang (ARZ) model `\eqref{arz}`
(lines 95–98) on `I × Ω` with `τ ≠ 0`: `∂_t ρ + ∂_x (ρ v) = 0` and
`∂_t (v + h(ρ)) + v ∂_x (v + h(ρ)) = (V(ρ) - v) / τ`. -/
def IsClassicalARZ (h V : ℝ → ℝ) (τ : ℝ) (I Ω : Set ℝ) (ρ v : ℝ × ℝ → ℝ) : Prop :=
  τ ≠ 0 ∧
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (t, y) * v (t, y)) x ∧
    DifferentiableAt ℝ (fun s ↦ v (s, x) + h (ρ (s, x))) t ∧
    DifferentiableAt ℝ (fun y ↦ v (t, y) + h (ρ (t, y))) x ∧
    deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 ∧
    deriv (fun s ↦ v (s, x) + h (ρ (s, x))) t +
      v (t, x) * deriv (fun y ↦ v (t, y) + h (ρ (t, y))) x =
        (V (ρ (t, x)) - v (t, x)) / τ

/-- Consistent look-ahead relaxation term `(V(ρ^*) - v) / τ` matching `\eqref{arz}` and the
Section 3 linearization matrix. -/
def repairedLookAheadRelaxation (V : ℝ → ℝ) (τ LD : ℝ) (ρ v : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  (V (lookAheadAvgXT LD ρ t x) - v (t, x)) / τ

/-- Printed relaxation term `(v - V(ρ^*)) / τ` in `\eqref{modARZ}` (line 175). -/
def printedLookAheadRelaxation (V : ℝ → ℝ) (τ LD : ℝ) (ρ v : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  (v (t, x) - V (lookAheadAvgXT LD ρ t x)) / τ

/-- Repaired momentum-relaxation residual of `\eqref{modARZ}`:
`∂_t (v + h(ρ)) + v ∂_x (v + h(ρ)) - (V(ρ^*) - v) / τ`. -/
def repairedLookAheadMomentumResidual (h V : ℝ → ℝ) (τ LD : ℝ) (ρ v : ℝ × ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  deriv (fun s ↦ v (s, x) + h (ρ (s, x))) t +
    v (t, x) * deriv (fun y ↦ v (t, y) + h (ρ (t, y))) x -
      repairedLookAheadRelaxation V τ LD ρ v t x

theorem repairedLookAheadMomentumResidual_def (h V : ℝ → ℝ) (τ LD : ℝ) (ρ v : ℝ × ℝ → ℝ)
    (t x : ℝ) :
    repairedLookAheadMomentumResidual h V τ LD ρ v t x =
      deriv (fun s ↦ v (s, x) + h (ρ (s, x))) t +
        v (t, x) * deriv (fun y ↦ v (t, y) + h (ρ (t, y))) x -
          repairedLookAheadRelaxation V τ LD ρ v t x := rfl

/-- Printed momentum-relaxation residual of `\eqref{modARZ}` (line 175):
`∂_t (v + h(ρ)) + v ∂_x (v + h(ρ)) - (v - V(ρ^*)) / τ`. -/
def printedLookAheadMomentumResidual (h V : ℝ → ℝ) (τ LD : ℝ) (ρ v : ℝ × ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  deriv (fun s ↦ v (s, x) + h (ρ (s, x))) t +
    v (t, x) * deriv (fun y ↦ v (t, y) + h (ρ (t, y))) x -
      printedLookAheadRelaxation V τ LD ρ v t x

/-- Classical solution of the repaired extended ARZ model with look-ahead effect `\eqref{modARZ}`
on `I × Ω` with `τ ≠ 0` and `L_D ≠ 0`: `∂_t ρ + ∂_x (ρ v) = 0` and
`∂_t (v + h(ρ)) + v ∂_x (v + h(ρ)) = (V(ρ^*) - v) / τ`. -/
def IsClassicalLookAheadARZ (h V : ℝ → ℝ) (τ LD : ℝ) (I Ω : Set ℝ)
    (ρ v : ℝ × ℝ → ℝ) : Prop :=
  τ ≠ 0 ∧ LD ≠ 0 ∧
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (t, y) * v (t, y)) x ∧
    DifferentiableAt ℝ (fun s ↦ v (s, x) + h (ρ (s, x))) t ∧
    DifferentiableAt ℝ (fun y ↦ v (t, y) + h (ρ (t, y))) x ∧
    deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 ∧
    repairedLookAheadMomentumResidual h V τ LD ρ v t x = 0

/-- Classical solution of the weighted look-ahead ARZ extension (Remark 1) on `I × Ω`
with `τ ≠ 0` and `L_D ≠ 0`. -/
def IsClassicalWeightedLookAheadARZ (h V : ℝ → ℝ) (τ LD : ℝ) (w : ℝ → ℝ) (I Ω : Set ℝ)
    (ρ v : ℝ × ℝ → ℝ) : Prop :=
  τ ≠ 0 ∧ LD ≠ 0 ∧
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (t, y) * v (t, y)) x ∧
    DifferentiableAt ℝ (fun s ↦ v (s, x) + h (ρ (s, x))) t ∧
    DifferentiableAt ℝ (fun y ↦ v (t, y) + h (ρ (t, y))) x ∧
    deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0 ∧
    deriv (fun s ↦ v (s, x) + h (ρ (s, x))) t +
      v (t, x) * deriv (fun y ↦ v (t, y) + h (ρ (t, y))) x =
        (V (weightedLookAheadAvgXT LD w ρ t x) - v (t, x)) / τ

/-- Conserved ARZ flux variable `q = ρ (v + h(ρ))` introduced in Section 5 (line 258). -/
def conservativeFlux (h : ℝ → ℝ) (ρ v : ℝ × ℝ → ℝ) (t x : ℝ) : ℝ :=
  ρ (t, x) * (v (t, x) + h (ρ (t, x)))

theorem isClassicalLWR_def (V : ℝ → ℝ) (I Ω : Set ℝ) (ρ : ℝ × ℝ → ℝ) :
    IsClassicalLWR V I Ω ρ =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ (t, y) * V (ρ (t, y))) x ∧
        deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * V (ρ (t, y))) x = 0) := rfl

@[simp, grind =]
theorem repairedLookAheadRelaxation_apply (V : ℝ → ℝ) (τ LD : ℝ) (ρ v : ℝ × ℝ → ℝ) (t x : ℝ) :
    repairedLookAheadRelaxation V τ LD ρ v t x =
      (V (lookAheadAvgXT LD ρ t x) - v (t, x)) / τ := rfl

@[simp, grind =]
theorem printedLookAheadRelaxation_apply (V : ℝ → ℝ) (τ LD : ℝ) (ρ v : ℝ × ℝ → ℝ) (t x : ℝ) :
    printedLookAheadRelaxation V τ LD ρ v t x =
      (v (t, x) - V (lookAheadAvgXT LD ρ t x)) / τ := rfl

@[simp, grind =]
theorem conservativeFlux_apply (h : ℝ → ℝ) (ρ v : ℝ × ℝ → ℝ) (t x : ℝ) :
    conservativeFlux h ρ v t x = ρ (t, x) * (v (t, x) + h (ρ (t, x))) := rfl

/-- Exact equivalence between `TrafficFlow.IsClassicalLWR` and
`TauCeti.PDE.IsClassicalConservationSolution` with fundamental-diagram flux `r ↦ r * V r`. -/
theorem isClassicalLWR_iff_isClassicalConservationSolution (V : ℝ → ℝ) (I Ω : Set ℝ)
    (ρ : ℝ × ℝ → ℝ) :
    IsClassicalLWR V I Ω ρ ↔
      TauCeti.PDE.IsClassicalConservationSolution (fun r ↦ r * V r) I Ω ρ := by
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  rfl

/-- Domain monotonicity for classical solutions of the look-ahead ARZ system. -/
theorem IsClassicalLookAheadARZ.mono {h V : ℝ → ℝ} {τ LD : ℝ} {I₁ I₂ Ω₁ Ω₂ : Set ℝ}
    {ρ v : ℝ × ℝ → ℝ} (hsol : IsClassicalLookAheadARZ h V τ LD I₂ Ω₂ ρ v)
    (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsClassicalLookAheadARZ h V τ LD I₁ Ω₁ ρ v :=
  ⟨hsol.1, hsol.2.1, fun t ht x hx ↦ hsol.2.2 t (hI ht) x (hΩ hx)⟩

/-- Every spatially and temporally uniform equilibrium `(ρ, v) ≡ (ρ₀, V ρ₀)` solves
`IsClassicalLWR`, `IsClassicalPW` (when `τ ≠ 0` and `ρ₀ ≠ 0`), `IsClassicalARZ` (when `τ ≠ 0`),
`IsClassicalLookAheadARZ` (when `τ ≠ 0` and `LD ≠ 0`), and `IsClassicalWeightedLookAheadARZ`
under normalized weights `IsNormalizedLookAheadWeight`. -/
theorem isClassicalLookAheadARZ_const (h V : ℝ → ℝ) {τ LD : ℝ} (hτ : τ ≠ 0) (hLD : LD ≠ 0)
    (ρ₀ : ℝ) :
    IsClassicalLookAheadARZ h V τ LD univ univ (fun _ ↦ ρ₀) (fun _ ↦ V ρ₀) := by
  refine ⟨hτ, hLD, fun t _ x _ ↦ ?_⟩
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, ?_, ?_⟩
  · simp
  · simp [repairedLookAheadMomentumResidual, lookAheadAvgXT_const hLD]

theorem isClassicalARZ_const (h V : ℝ → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (ρ₀ : ℝ) :
    IsClassicalARZ h V τ univ univ (fun _ ↦ ρ₀) (fun _ ↦ V ρ₀) := by
  refine ⟨hτ, fun t _ x _ ↦ ?_⟩
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, by simp, by simp⟩

theorem isClassicalPW_const (V : ℝ → ℝ) {τ : ℝ} (hτ : τ ≠ 0) (c₀ : ℝ) {ρ₀ : ℝ}
    (hρ₀ : ρ₀ ≠ 0) :
    IsClassicalPW V τ c₀ univ univ (fun _ ↦ ρ₀) (fun _ ↦ V ρ₀) := by
  refine ⟨hτ, fun t _ x _ ↦ ?_⟩
  refine ⟨hρ₀, differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, by simp, by simp⟩

theorem isClassicalLWR_const (V : ℝ → ℝ) (ρ₀ : ℝ) :
    IsClassicalLWR V univ univ (fun _ ↦ ρ₀) := by
  intro t _ x _
  exact ⟨differentiableAt_const _, differentiableAt_const _, by simp⟩

theorem isClassicalWeightedLookAheadARZ_const (h V : ℝ → ℝ) {τ LD : ℝ} (hτ : τ ≠ 0)
    (hLD : LD ≠ 0) {w : ℝ → ℝ} (hw : ∀ x, IsNormalizedLookAheadWeight LD w x) (ρ₀ : ℝ) :
    IsClassicalWeightedLookAheadARZ h V τ LD w univ univ (fun _ ↦ ρ₀) (fun _ ↦ V ρ₀) := by
  refine ⟨hτ, hLD, fun t _ x _ ↦ ?_⟩
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, by simp, ?_⟩
  simp [weightedLookAheadAvgXT_def, weightedLookAheadAvg_const hLD (hw x)]

/-- **Conservative flux balance law bridge (`q = ρ (v + h(ρ))`)**: for any `C¹` pair `(ρ, v)`
satisfying the continuity equation `∂_t ρ + ∂_x (ρ v) = 0` and convective momentum equation
`∂_t (v + h(ρ)) + v ∂_x (v + h(ρ)) = R` at `(t, x)`, the conserved variable `q = ρ (v + h(ρ))`
satisfies `∂_t q + ∂_x (q v) = ρ R`. -/
theorem hasDerivAt_conservativeFlux_of_arz {h : ℝ → ℝ} {ρ v : ℝ × ℝ → ℝ} {t x R : ℝ}
    (hρt : DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t)
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v (t, y)) x)
    (hwt : DifferentiableAt ℝ (fun s ↦ v (s, x) + h (ρ (s, x))) t)
    (hwx : DifferentiableAt ℝ (fun y ↦ v (t, y) + h (ρ (t, y))) x)
    (hmass : deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0)
    (hmom : deriv (fun s ↦ v (s, x) + h (ρ (s, x))) t +
      v (t, x) * deriv (fun y ↦ v (t, y) + h (ρ (t, y))) x = R) :
    DifferentiableAt ℝ (fun s ↦ conservativeFlux h ρ v s x) t ∧
    DifferentiableAt ℝ (fun y ↦ conservativeFlux h ρ v t y * v (t, y)) x ∧
    deriv (fun s ↦ conservativeFlux h ρ v s x) t +
      deriv (fun y ↦ conservativeFlux h ρ v t y * v (t, y)) x = ρ (t, x) * R := by
  let w : ℝ × ℝ → ℝ := fun p ↦ v p + h (ρ p)
  have hqt : HasDerivAt (fun s ↦ conservativeFlux h ρ v s x)
      (deriv (fun s ↦ ρ (s, x)) t * w (t, x) + ρ (t, x) * deriv (fun s ↦ w (s, x)) t) t :=
    (hρt.hasDerivAt.fun_mul hwt.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ rfl)
  have hρvx : HasDerivAt (fun y ↦ ρ (t, y) * v (t, y))
      (deriv (fun y ↦ ρ (t, y)) x * v (t, x) + ρ (t, x) * deriv (fun y ↦ v (t, y)) x) x :=
    hρx.hasDerivAt.fun_mul hvx.hasDerivAt
  have hqx_prod : HasDerivAt (fun y ↦ (ρ (t, y) * v (t, y)) * w (t, y))
      (deriv (fun y ↦ ρ (t, y) * v (t, y)) x * w (t, x) +
        (ρ (t, x) * v (t, x)) * deriv (fun y ↦ w (t, y)) x) x := by
    refine (hρvx.fun_mul hwx.hasDerivAt).congr_deriv ?_
    rw [hρvx.deriv]
  have hqx : HasDerivAt (fun y ↦ conservativeFlux h ρ v t y * v (t, y))
      (deriv (fun y ↦ ρ (t, y) * v (t, y)) x * w (t, x) +
        (ρ (t, x) * v (t, x)) * deriv (fun y ↦ w (t, y)) x) x := by
    refine hqx_prod.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp [conservativeFlux, w]
    ring
  refine ⟨hqt.differentiableAt, hqx.differentiableAt, ?_⟩
  rw [hqt.deriv, hqx.deriv]
  calc deriv (fun s ↦ ρ (s, x)) t * w (t, x) + ρ (t, x) * deriv (fun s ↦ w (s, x)) t +
        (deriv (fun y ↦ ρ (t, y) * v (t, y)) x * w (t, x) +
          ρ (t, x) * v (t, x) * deriv (fun y ↦ w (t, y)) x)
      = (deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x) * w (t, x) +
          ρ (t, x) * (deriv (fun s ↦ w (s, x)) t +
            v (t, x) * deriv (fun y ↦ w (t, y)) x) := by ring
    _ = 0 * w (t, x) + ρ (t, x) * R := by rw [hmass, hmom]
    _ = ρ (t, x) * R := by ring

/-- Conservative source expression `(ρ * (V(ρ^*) + h(ρ)) - q) / τ` for `q = ρ(v + h(ρ))`
equals `ρ * ((V(ρ^*) - v) / τ)`. -/
theorem conservativeFlux_relaxation_eq (h V : ℝ → ℝ) (τ LD : ℝ) (ρ v : ℝ × ℝ → ℝ) (t x : ℝ) :
    (ρ (t, x) * (V (lookAheadAvgXT LD ρ t x) + h (ρ (t, x))) - conservativeFlux h ρ v t x) / τ =
      ρ (t, x) * repairedLookAheadRelaxation V τ LD ρ v t x := by
  simp [conservativeFlux_apply, repairedLookAheadRelaxation_apply]
  ring

/-- Conservative balance-law specialization for `IsClassicalLookAheadARZ`: any classical
solution of `\eqref{modARZ}` with spatially differentiable `(ρ, v)` at `(t, x)` satisfies
`∂_t q + ∂_x (q v) = (ρ (V(ρ^*) + h(ρ)) - q) / τ`. -/
theorem hasDerivAt_conservativeFlux_of_lookAheadARZ {h V : ℝ → ℝ} {τ LD : ℝ}
    {I Ω : Set ℝ} {ρ v : ℝ × ℝ → ℝ} {t x : ℝ}
    (hsol : IsClassicalLookAheadARZ h V τ LD I Ω ρ v) (ht : t ∈ I) (hx : x ∈ Ω)
    (hρx : DifferentiableAt ℝ (fun y ↦ ρ (t, y)) x)
    (hvx : DifferentiableAt ℝ (fun y ↦ v (t, y)) x) :
    DifferentiableAt ℝ (fun s ↦ conservativeFlux h ρ v s x) t ∧
    DifferentiableAt ℝ (fun y ↦ conservativeFlux h ρ v t y * v (t, y)) x ∧
    deriv (fun s ↦ conservativeFlux h ρ v s x) t +
      deriv (fun y ↦ conservativeFlux h ρ v t y * v (t, y)) x =
        (ρ (t, x) * (V (lookAheadAvgXT LD ρ t x) + h (ρ (t, x))) -
          conservativeFlux h ρ v t x) / τ := by
  obtain ⟨hρt, _, hwt, hwx, hmass, hmom⟩ := hsol.2.2 t ht x hx
  have hmom' : deriv (fun s ↦ v (s, x) + h (ρ (s, x))) t +
      v (t, x) * deriv (fun y ↦ v (t, y) + h (ρ (t, y))) x =
        repairedLookAheadRelaxation V τ LD ρ v t x := by
    rw [repairedLookAheadMomentumResidual] at hmom
    linarith
  obtain ⟨h1, h2, hbal⟩ :=
    hasDerivAt_conservativeFlux_of_arz hρt hρx hvx hwt hwx hmass hmom'
  exact ⟨h1, h2, hbal.trans (conservativeFlux_relaxation_eq h V τ LD ρ v t x).symm⟩

/-- **Reduction to classical ARZ as `L_D → 0⁺` (line 181)**: for spatially continuous `ρ(t, ·)` and
equilibrium speed `V` continuous at `ρ(t, x)`, the look-ahead relaxation term converges to the
classical local ARZ relaxation `(V(ρ(t, x)) - v(t, x)) / τ` as `L_D → 0⁺`. -/
theorem tendsto_lookAheadARZ_relaxation_zero_right {V : ℝ → ℝ} {τ : ℝ} {ρ v : ℝ × ℝ → ℝ}
    {t x : ℝ} (hρ_cont : Continuous (fun ξ ↦ ρ (t, ξ))) (hV_cont : ContinuousAt V (ρ (t, x))) :
    Tendsto (fun LD ↦ repairedLookAheadRelaxation V τ LD ρ v t x) (𝓝[>] 0)
      (𝓝 ((V (ρ (t, x)) - v (t, x)) / τ)) := by
  have havg : Tendsto (fun LD ↦ lookAheadAvgXT LD ρ t x) (𝓝[>] 0) (𝓝 (ρ (t, x))) :=
    tendsto_lookAheadAvg_zero_right hρ_cont
  exact (((hV_cont.tendsto.comp havg).sub tendsto_const_nhds).div_const τ)

/-- **Ring-road total mass conservation (Remark 2, line 235)**: if `(ρ, v)` is `L`-periodic in `x`
with `L > 0`, satisfies the continuity equation `∂_t ρ + ∂_x (ρ v) = 0` on `I × [0, L]` with `I`
convex, and `ρ`, `∂_t ρ` are jointly continuous on `I × [0, L]`, then the periodic mass
`∫_0^L ρ(t, x) dx` is constant for all `t ∈ I`. -/
theorem periodicMass_const_of_continuity {I : Set ℝ} {ρ v : ℝ × ℝ → ℝ} {L t₁ t₂ : ℝ}
    (hI : Convex ℝ I) (hL : 0 < L)
    (hρ_cont : ContinuousOn ρ (I ×ˢ uIcc 0 L))
    (hρt_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ρ (s, q.2)) q.1)
      (I ×ˢ uIcc 0 L))
    (hcont : ∀ t ∈ I, ∀ x ∈ uIcc 0 L,
      DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ ρ (t, y) * v (t, y)) x ∧
      deriv (fun s ↦ ρ (s, x)) t + deriv (fun y ↦ ρ (t, y) * v (t, y)) x = 0)
    (hρ_per : ∀ t ∈ I, ρ (t, L) = ρ (t, 0))
    (hv_per : ∀ t ∈ I, v (t, L) = v (t, 0))
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (t₁, x)) =
      TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (t₂, x)) := by
  have hsol_diff : ∀ t ∈ I, ∀ x ∈ uIcc 0 L,
      HasDerivAt (fun y ↦ -(ρ (t, y) * v (t, y))) (deriv (fun s ↦ ρ (s, x)) t) x := by
    intro t ht x hx
    obtain ⟨_, hfx, hpde⟩ := hcont t ht x hx
    exact hfx.hasDerivAt.neg.congr_deriv (by linarith)
  have hderiv_zero : ∀ s ∈ Ioo (min t₁ t₂) (max t₁ t₂),
      HasDerivAt (fun t ↦ TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (t, x))) 0 s := by
    intro t₀ ht₀
    have ht₀_I : t₀ ∈ I := hI.ordConnected.out (min_rec' (· ∈ I) ht₁ ht₂)
      (max_rec' (· ∈ I) ht₁ ht₂) (Ioo_subset_Icc_self ht₀)
    have hs_sub : Ioo (min t₁ t₂) (max t₁ t₂) ⊆ I :=
      Ioo_subset_Icc_self.trans (hI.ordConnected.out (min_rec' (· ∈ I) ht₁ ht₂)
        (max_rec' (· ∈ I) ht₁ ht₂))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds ht₀)
    set K : Set ℝ := Metric.closedBall t₀ (ε / 2)
    have hKs : K ⊆ Ioo (min t₁ t₂) (max t₁ t₂) :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hKI : K ⊆ I := hKs.trans hs_sub
    obtain ⟨C, hC⟩ :=
      ((isCompact_closedBall t₀ (ε / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn
        (hρt_cont.mono (prod_mono_left hKI))
    have hslice : ∀ t ∈ Ioo (min t₁ t₂) (max t₁ t₂),
        ContinuousOn (fun x ↦ ρ (t, x)) (uIcc 0 L) := fun t ht ↦
      (hρ_cont.mono (prod_mono_left hs_sub)).comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨ht, hx⟩
    have hu_meas : ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun x ↦ ρ (t, x)) (volume.restrict (uIoc 0 L)) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun t ht ↦
        ((hslice t ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    have hu_int : IntervalIntegrable (fun x ↦ ρ (t₀, x)) volume 0 L :=
      (hslice t₀ ht₀).intervalIntegrable
    have hut_meas : AEStronglyMeasurable (fun x ↦ deriv (fun s ↦ ρ (s, x)) t₀)
        (volume.restrict (uIoc 0 L)) :=
      (((hρt_cont.mono (prod_mono_left hs_sub)).comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx ↦ ⟨ht₀, hx⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    obtain ⟨hut_int, hleib⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds t₀ (by linarith)) hu_meas hu_int hut_meas
      (Eventually.of_forall fun x hx t ht ↦ hC (t, x) ⟨ht, uIoc_subset_uIcc hx⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun x hx t ht ↦
        (hcont t (hKI ht) x (uIoc_subset_uIcc hx)).1.hasDerivAt)
    have hint_zero : (∫ x in (0 : ℝ)..L, deriv (fun s ↦ ρ (s, x)) t₀) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (hsol_diff t₀ ht₀_I) hut_int,
        hρ_per t₀ ht₀_I, hv_per t₀ ht₀_I]
      ring
    rw [hint_zero] at hleib
    exact hleib.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp [TauCeti.PDE.periodicMass_def])
  have hcont_mass : ContinuousOn (fun t ↦ TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (t, x)))
      (Icc (min t₁ t₂) (max t₁ t₂)) := by
    have hIcc : Icc (min t₁ t₂) (max t₁ t₂) ⊆ I :=
      hI.ordConnected.out (min_rec' (· ∈ I) ht₁ ht₂) (max_rec' (· ∈ I) ht₁ ht₂)
    have hρ_sub := hρ_cont.mono (prod_mono_left hIcc)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hρ_sub
    have hfin : volume (uIoc (0 : ℝ) L) < ⊤ :=
      (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top
    have : Fact (volume (uIoc (0 : ℝ) L) < ⊤) := ⟨hfin⟩
    have hboch : ContinuousOn (fun t ↦ ∫ x in uIoc 0 L, ρ (t, x))
        (Icc (min t₁ t₂) (max t₁ t₂)) :=
      continuousOn_of_dominated
        (fun t ht ↦ ((hρ_sub.comp (continuousOn_const.prodMk continuousOn_id)
          (fun x hx ↦ ⟨ht, hx⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
        (fun t ht ↦ (ae_restrict_iff' measurableSet_uIoc).mpr <|
          Eventually.of_forall fun x hx ↦ hC (t, x) ⟨ht, uIoc_subset_uIcc hx⟩)
        (integrable_const C)
        ((ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun x hx ↦
          hρ_sub.comp (continuousOn_id.prodMk continuousOn_const)
            fun t ht ↦ ⟨ht, uIoc_subset_uIcc hx⟩)
    have hrew : (fun t ↦ TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (t, x))) =
        fun t ↦ ∫ x in uIoc 0 L, ρ (t, x) := by
      ext t
      rw [TauCeti.PDE.periodicMass_def, zero_add,
        intervalIntegral.intervalIntegral_eq_integral_uIoc,
        ite_eq_left_iff.mpr (fun h ↦ absurd hL.le h), one_smul]
    rw [hrew]
    exact hboch
  rcases eq_or_ne t₁ t₂ with rfl | hne
  · rfl
  have hlt : min t₁ t₂ < max t₁ t₂ := min_lt_max.mpr hne
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t ↦ TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (t, x))) (fun _ ↦ 0) hlt hcont_mass
    hderiv_zero
  have hzero : (TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (max t₁ t₂, x)) -
      TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (min t₁ t₂, x))) / (max t₁ t₂ - min t₁ t₂) = 0 :=
    hslope.symm
  rw [div_eq_zero_iff] at hzero
  have heq : TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (min t₁ t₂, x)) =
      TauCeti.PDE.periodicMass 0 L (fun x ↦ ρ (max t₁ t₂, x)) := by
    linarith [hzero.resolve_right (sub_ne_zero.mpr hlt.ne')]
  rcases le_total t₁ t₂ with hle | hle
  · simpa [min_eq_left hle, max_eq_right hle] using heq
  · simpa [min_eq_right hle, max_eq_left hle] using heq.symm

/-- **Full-observation ring-road invariance (Remark 2, line 235)**: when `L_D = L > 0` and `(ρ, v)`
is a periodic classical solution of `IsClassicalLookAheadARZ` on `I × ℝ`, the look-ahead density
`ρ^*(t, x)` is independent of both `t ∈ I` and `x ∈ ℝ` and equals `L⁻¹ ∫_0^L ρ(t₀, ξ) dξ`. -/
theorem lookAheadAvgXT_periodic_const {h V : ℝ → ℝ} {τ L : ℝ} {I : Set ℝ} {ρ v : ℝ × ℝ → ℝ}
    (hI : Convex ℝ I) (hL : 0 < L)
    (hρ_cont : ContinuousOn ρ (I ×ˢ uIcc 0 L))
    (hρt_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ρ (s, q.2)) q.1)
      (I ×ˢ uIcc 0 L))
    (hsol : IsClassicalLookAheadARZ h V τ L I univ ρ v)
    (hρ_per : ∀ t ∈ I, Function.Periodic (fun x ↦ ρ (t, x)) L)
    (hv_per : ∀ t ∈ I, v (t, L) = v (t, 0))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (x : ℝ) :
    lookAheadAvgXT L ρ t x = L⁻¹ * TauCeti.PDE.periodicMass 0 L (fun ξ ↦ ρ (t₀, ξ)) := by
  have hcont : ∀ s ∈ I, ∀ y ∈ uIcc 0 L,
      DifferentiableAt ℝ (fun r ↦ ρ (r, y)) s ∧
      DifferentiableAt ℝ (fun z ↦ ρ (s, z) * v (s, z)) y ∧
      deriv (fun r ↦ ρ (r, y)) s + deriv (fun z ↦ ρ (s, z) * v (s, z)) y = 0 := by
    intro s hs y _
    obtain ⟨h1, h2, _, _, h5, _⟩ := hsol.2.2 s hs y (mem_univ y)
    exact ⟨h1, h2, h5⟩
  have hmass := periodicMass_const_of_continuity hI hL hρ_cont hρt_cont hcont
    (fun s hs ↦ by simpa using hρ_per s hs 0) hv_per ht ht₀
  rw [lookAheadAvgXT_def, lookAheadAvg_eq_ringMean_of_periodic L (hρ_per t ht) x, hmass]

end MacroscopicPDEs

/-! ### 3. Erratum 1: Exponential Blowup Under the Printed Relaxation Sign -/

section RelaxationSignErratum

/-- **Erratum 1 counterexample (`\eqref{modARZ}`, line 175)**: for spatially uniform density
`ρ(t, x) ≡ ρ₀`, `τ > 0`, `L_D > 0`, and any initial velocity `v₀ ≠ V(ρ₀)`, the exponentially
diverging profile `v(t, x) = V(ρ₀) + (v₀ - V(ρ₀)) * exp (t / τ)` satisfies the printed momentum
equation `printedLookAheadMomentumResidual h V τ LD ρ v t x = 0` everywhere, while
`|v(t, x) - V(ρ₀)| > |v₀ - V(ρ₀)|` for every `t > 0`. -/
theorem errata_printedLookAheadARZ_uniform_blowup (h V : ℝ → ℝ) {τ LD : ℝ} (hτ : 0 < τ)
    (hLD : LD ≠ 0) (ρ₀ v₀ : ℝ) (hv₀ : v₀ ≠ V ρ₀) :
    let ρ : ℝ × ℝ → ℝ := fun _ ↦ ρ₀
    let v : ℝ × ℝ → ℝ := fun p ↦ V ρ₀ + (v₀ - V ρ₀) * Real.exp (p.1 / τ)
    (∀ t x, printedLookAheadMomentumResidual h V τ LD ρ v t x = 0) ∧
      ∀ {t : ℝ}, 0 < t → ∀ x, |v (t, x) - V ρ₀| > |v₀ - V ρ₀| := by
  intro ρ v
  refine ⟨fun t x ↦ ?_, fun {t} ht x ↦ ?_⟩
  · have hv_deriv : HasDerivAt (fun s ↦ v (s, x) + h ρ₀)
        ((v₀ - V ρ₀) * (Real.exp (t / τ) * (1 / τ))) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / τ) (1 / τ) t := by
        simpa using (hasDerivAt_id t).div_const τ
      have hmul := (hdiv.exp.const_mul (v₀ - V ρ₀)).const_add (V ρ₀)
      have hadd := hmul.add_const (h ρ₀)
      refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl) |>.congr_deriv ?_
      ring
    have hx_deriv : HasDerivAt (fun y ↦ v (t, y) + h (ρ (t, y))) 0 x := by
      simpa [ρ, v] using
        hasDerivAt_const x (V ρ₀ + (v₀ - V ρ₀) * Real.exp (t / τ) + h ρ₀)
    have havg : lookAheadAvgXT LD ρ t x = ρ₀ := lookAheadAvgXT_const hLD ρ₀ t x
    rw [printedLookAheadMomentumResidual, printedLookAheadRelaxation_apply, havg]
    have hdt : deriv (fun s ↦ v (s, x) + h (ρ (s, x))) t =
        (v₀ - V ρ₀) * (Real.exp (t / τ) * (1 / τ)) := hv_deriv.deriv
    rw [hdt, hx_deriv.deriv]
    simp only [v]
    ring
  · have hexp_gt : 1 < Real.exp (t / τ) := Real.one_lt_exp_iff.mpr (div_pos ht hτ)
    have hdiff_ne : |v₀ - V ρ₀| > 0 := abs_pos.mpr (sub_ne_zero.mpr hv₀)
    have hval : |v (t, x) - V ρ₀| = |v₀ - V ρ₀| * Real.exp (t / τ) := by
      have hsub : v (t, x) - V ρ₀ = (v₀ - V ρ₀) * Real.exp (t / τ) := by
        simp [v]
      rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (t / τ))]
    rw [hval]
    nlinarith

/-- **Repaired uniform relaxation (`IsClassicalLookAheadARZ`)**: under the consistent sign
`(V(ρ^*) - v) / τ`, the relaxing profile `v(t, x) = V(ρ₀) + (v₀ - V(ρ₀)) * exp (-t / τ)`
solves `IsClassicalLookAheadARZ` everywhere and decays strictly toward `V(ρ₀)` for all `t > 0`. -/
theorem repairedLookAheadARZ_uniform_relaxation (h V : ℝ → ℝ) {τ LD : ℝ} (hτ : 0 < τ)
    (hLD : LD ≠ 0) (ρ₀ v₀ : ℝ) :
    let ρ : ℝ × ℝ → ℝ := fun _ ↦ ρ₀
    let v : ℝ × ℝ → ℝ := fun p ↦ V ρ₀ + (v₀ - V ρ₀) * Real.exp (-p.1 / τ)
    IsClassicalLookAheadARZ h V τ LD univ univ ρ v ∧
      ∀ {t : ℝ}, 0 < t → ∀ x, |v (t, x) - V ρ₀| ≤ |v₀ - V ρ₀| ∧
        (v₀ ≠ V ρ₀ → |v (t, x) - V ρ₀| < |v₀ - V ρ₀|) := by
  intro ρ v
  refine ⟨⟨hτ.ne', hLD, fun t _ x _ ↦ ?_⟩, fun {t} ht x ↦ ?_⟩
  · have hv_deriv : HasDerivAt (fun s ↦ v (s, x) + h ρ₀)
        ((v₀ - V ρ₀) * (Real.exp (-t / τ) * (-1 / τ))) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ -s / τ) (-1 / τ) t := by
        simpa using (hasDerivAt_id t).neg.div_const τ
      have hmul := (hdiv.exp.const_mul (v₀ - V ρ₀)).const_add (V ρ₀)
      have hadd := hmul.add_const (h ρ₀)
      refine hadd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl) |>.congr_deriv ?_
      ring
    have hx_deriv : HasDerivAt (fun y ↦ ρ (t, y) * v (t, y)) 0 x := by
      simpa [ρ, v] using hasDerivAt_const x (ρ₀ * (V ρ₀ + (v₀ - V ρ₀) * Real.exp (-t / τ)))
    have hwx_deriv : HasDerivAt (fun y ↦ v (t, y) + h (ρ (t, y))) 0 x := by
      simpa [ρ, v] using hasDerivAt_const x (V ρ₀ + (v₀ - V ρ₀) * Real.exp (-t / τ) + h ρ₀)
    refine ⟨differentiableAt_const _, hx_deriv.differentiableAt, hv_deriv.differentiableAt,
      hwx_deriv.differentiableAt, ?_, ?_⟩
    · simp [ρ, hx_deriv.deriv]
    · rw [repairedLookAheadMomentumResidual, repairedLookAheadRelaxation_apply,
        lookAheadAvgXT_const hLD, hv_deriv.deriv, hwx_deriv.deriv]
      simp [v]
      ring
  · have hexp_lt : Real.exp (-t / τ) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hτ)
    have hval : |v (t, x) - V ρ₀| = |v₀ - V ρ₀| * Real.exp (-t / τ) := by
      have hsub : v (t, x) - V ρ₀ = (v₀ - V ρ₀) * Real.exp (-t / τ) := by simp [v]
      rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (-t / τ))]
    rw [hval]
    refine ⟨mul_le_of_le_one_right (abs_nonneg _) hexp_lt.le, fun hv₀ ↦ ?_⟩
    exact mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr hv₀)) hexp_lt

end RelaxationSignErratum

end Papers.arxiv_2407_20554
