module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Continuous Top-Hat Filters and Transfer Functions

This module formalizes the continuous volume-averaging and face-averaging top-hat filters,
their closed-form `sinc` transfer functions, and sharp comparison characterizations and witnesses
under standard Lean axioms from Syver Døving Agdestein and Benjamin Sanderse, *Discretize first,
filter next: learning divergence-consistent closure models for large-eddy simulation*
(`arXiv:2403.18088v2`).

## Main declarations

- **1D and multi-dimensional continuous top-hat filters**:
  `topHat1D`, `topHatBox`, `topHatKernel`, `topHatFilter`, `faceTopHatBox`, `faceTopHatFilter`,
  `topHatFilterComplex`, `faceTopHatFilterComplex`, `topHatFilter_taylorGreen_u`,
  `topHatFilter_taylorGreen_p`.
- **Transfer functions and comparison analysis**:
  `volTransfer`, `faceTransfer`, `volTransfer_eq_sinc_mul_faceTransfer`,
  `abs_volTransfer_le_abs_faceTransfer`, `volTransfer_le_faceTransfer_iff`,
  `volTransfer_lt_faceTransfer_iff`, `volTransfer_lt_faceTransfer_of_subFirstZero`,
  `volTransfer_unitBox_ne_periodTwo`, `exists_volTransfer_gt_faceTransfer_int3D`,
  `exists_same_norm_volTransfer_ne`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - Appendix E (`\label{sec:continuous_filtering}`, lines 3504–3594) and Appendix F.1
    (lines 3698–3736): `topHat1D`, `topHatFilter`, `faceTopHatFilter`, `volTransfer`,
    `faceTransfer`, `topHatFilter_taylorGreen_u`, `topHatFilter_taylorGreen_p`.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Real

namespace Papers.arxiv_2403_18088

section TopHatFilters

/-- One-dimensional continuous top-hat averaging filter of width `Δ`:
`Δ⁻¹ * ∫ y in (-Δ / 2)..(Δ / 2), f (x - y)`. Theorems guard `0 < Δ`. -/
noncomputable def topHat1D (Δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Δ⁻¹ * ∫ y in (-Δ / 2)..(Δ / 2), f (x - y)

/-- Unfolding identity for `topHat1D`. -/
theorem topHat1D_def (Δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    topHat1D Δ f x = Δ⁻¹ * ∫ y in (-Δ / 2)..(Δ / 2), f (x - y) := rfl

/-- Centered `d`-dimensional top-hat box `[-Δ / 2, Δ / 2]^d ⊂ ℝ^d`. -/
noncomputable def topHatBox (d : ℕ) (Δ : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (-Δ / 2) (Δ / 2))

/-- Unfolding identity for `topHatBox`. -/
theorem topHatBox_def (d : ℕ) (Δ : ℝ) :
    topHatBox d Δ = Set.pi Set.univ (fun _ ↦ Set.Icc (-Δ / 2) (Δ / 2)) := rfl

/-- Membership characterization for `topHatBox`. -/
@[simp, grind =]
theorem mem_topHatBox_iff {d : ℕ} {Δ : ℝ} {x : Fin d → ℝ} :
    x ∈ topHatBox d Δ ↔ ∀ α : Fin d, -Δ / 2 ≤ x α ∧ x α ≤ Δ / 2 := by
  simp only [topHatBox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

/-- Measurability of `topHatBox`. -/
theorem measurableSet_topHatBox (d : ℕ) (Δ : ℝ) : MeasurableSet (topHatBox d Δ) :=
  MeasurableSet.univ_pi (fun _ ↦ measurableSet_Icc)

/-- Compactness of `topHatBox`. -/
theorem isCompact_topHatBox (d : ℕ) (Δ : ℝ) : IsCompact (topHatBox d Δ) :=
  isCompact_univ_pi (fun _ ↦ isCompact_Icc)

/-- Normalized `d`-dimensional top-hat convolution kernel supported on `topHatBox d Δ`. -/
noncomputable def topHatKernel (d : ℕ) (Δ : ℝ) (x : Fin d → ℝ) : ℝ :=
  Set.indicator (topHatBox d Δ) (fun _ ↦ (Δ ^ d)⁻¹) x

/-- Unfolding identity for `topHatKernel`. -/
theorem topHatKernel_def (d : ℕ) (Δ : ℝ) (x : Fin d → ℝ) :
    topHatKernel d Δ x = Set.indicator (topHatBox d Δ) (fun _ ↦ (Δ ^ d)⁻¹) x := rfl

/-- Value of `topHatKernel` inside `topHatBox d Δ`. -/
theorem topHatKernel_of_mem {d : ℕ} {Δ : ℝ} {x : Fin d → ℝ} (hx : x ∈ topHatBox d Δ) :
    topHatKernel d Δ x = (Δ ^ d)⁻¹ :=
  Set.indicator_of_mem hx _

/-- Value of `topHatKernel` outside `topHatBox d Δ`. -/
theorem topHatKernel_of_notMem {d : ℕ} {Δ : ℝ} {x : Fin d → ℝ} (hx : x ∉ topHatBox d Δ) :
    topHatKernel d Δ x = 0 :=
  Set.indicator_of_notMem hx _

/-- Product-of-indicators representation of `topHatKernel`. -/
theorem topHatKernel_eq_prod_indicator (d : ℕ) (Δ : ℝ) (x : Fin d → ℝ) :
    topHatKernel d Δ x =
      (Δ ^ d)⁻¹ * ∏ α : Fin d, Set.indicator (Set.Icc (-Δ / 2) (Δ / 2)) (fun _ ↦ 1) (x α) := by
  by_cases hx : x ∈ topHatBox d Δ
  · have hα : ∀ α : Fin d, x α ∈ Set.Icc (-Δ / 2) (Δ / 2) := fun α ↦ mem_topHatBox_iff.mp hx α
    rw [topHatKernel_of_mem hx]
    simp [hα]
  · rw [topHatKernel_of_notMem hx]
    have hnot : ∃ α : Fin d, x α ∉ Set.Icc (-Δ / 2) (Δ / 2) := by
      by_contra hall
      push Not at hall
      exact hx (mem_topHatBox_iff.mpr hall)
    obtain ⟨α, hα⟩ := hnot
    rw [Finset.prod_eq_zero (Finset.mem_univ α) (Set.indicator_of_notMem hα _), mul_zero]

/-- Multi-dimensional continuous top-hat volume-averaging filter `g * φ`:
`(Δ ^ d)⁻¹ * ∫ y in topHatBox d Δ, φ (x - y)`. -/
noncomputable def topHatFilter (d : ℕ) (Δ : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (Δ ^ d)⁻¹ * ∫ y in topHatBox d Δ, φ (x - y)

/-- Unfolding identity for `topHatFilter`. -/
theorem topHatFilter_def (d : ℕ) (Δ : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    topHatFilter d Δ φ x = (Δ ^ d)⁻¹ * ∫ y in topHatBox d Δ, φ (x - y) := rfl

/-- Convolution formula expressing `topHatFilter` via `topHatKernel`. -/
theorem integral_topHatKernel_mul (d : ℕ) (Δ : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ∫ y : Fin d → ℝ, topHatKernel d Δ y * φ (x - y) = topHatFilter d Δ φ x := by
  have hind : (fun y : Fin d → ℝ ↦ topHatKernel d Δ y * φ (x - y)) =
      Set.indicator (topHatBox d Δ) (fun y ↦ (Δ ^ d)⁻¹ * φ (x - y)) := by
    ext y
    by_cases hy : y ∈ topHatBox d Δ <;> simp [topHatKernel, hy]
  rw [hind, MeasureTheory.integral_indicator (measurableSet_topHatBox d Δ),
    MeasureTheory.integral_const_mul, topHatFilter]

/-- Complex-valued multi-dimensional continuous top-hat volume-averaging filter. -/
noncomputable def topHatFilterComplex (d : ℕ) (Δ : ℝ) (φ : (Fin d → ℝ) → ℂ)
    (x : Fin d → ℝ) : ℂ :=
  (Δ ^ d : ℂ)⁻¹ * ∫ y in topHatBox d Δ, φ (x - y)

/-- Unfolding identity for `topHatFilterComplex`. -/
theorem topHatFilterComplex_def (d : ℕ) (Δ : ℝ) (φ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    topHatFilterComplex d Δ φ x = (Δ ^ d : ℂ)⁻¹ * ∫ y in topHatBox d Δ, φ (x - y) := rfl

/-- Compatibility of `topHatFilterComplex` with real-valued fields via `Complex.ofReal`. -/
theorem topHatFilterComplex_ofReal (d : ℕ) (Δ : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    topHatFilterComplex d Δ (fun z ↦ (φ z : ℂ)) x = (topHatFilter d Δ φ x : ℂ) := by
  rw [topHatFilterComplex, topHatFilter, integral_complex_ofReal]
  push_cast
  rfl

/-- Tangential `(d - 1)`-dimensional box `[-Δ / 2, Δ / 2]^{{β ≠ α}}` for face averaging normal to
direction `α`. -/
noncomputable def faceTopHatBox (d : ℕ) (Δ : ℝ) (α : Fin d) :
    Set ({β : Fin d // β ≠ α} → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (-Δ / 2) (Δ / 2))

/-- Unfolding identity for `faceTopHatBox`. -/
theorem faceTopHatBox_def (d : ℕ) (Δ : ℝ) (α : Fin d) :
    faceTopHatBox d Δ α = Set.pi Set.univ (fun _ ↦ Set.Icc (-Δ / 2) (Δ / 2)) := rfl

/-- Membership characterization for `faceTopHatBox`. -/
@[simp, grind =]
theorem mem_faceTopHatBox_iff {d : ℕ} {Δ : ℝ} {α : Fin d}
    {y : {β : Fin d // β ≠ α} → ℝ} :
    y ∈ faceTopHatBox d Δ α ↔ ∀ β : {β : Fin d // β ≠ α}, -Δ / 2 ≤ y β ∧ y β ≤ Δ / 2 := by
  simp only [faceTopHatBox, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

/-- Extension of a tangential offset vector `y : {β : Fin d // β ≠ α} → ℝ` by `0` in coordinate
`α`. -/
def faceOffset {d : ℕ} (α : Fin d) (y : {β : Fin d // β ≠ α} → ℝ) : Fin d → ℝ :=
  fun β ↦ if h : β = α then 0 else y ⟨β, h⟩

@[simp, grind =]
theorem faceOffset_self {d : ℕ} (α : Fin d) (y : {β : Fin d // β ≠ α} → ℝ) :
    faceOffset α y α = 0 := by simp [faceOffset]

@[simp, grind =]
theorem faceOffset_of_ne {d : ℕ} {α β : Fin d} (h : β ≠ α)
    (y : {β : Fin d // β ≠ α} → ℝ) :
    faceOffset α y β = y ⟨β, h⟩ := by simp [faceOffset, h]

/-- Continuous `α`-face-averaging top-hat filter `g^α * φ`: integrates over all tangential
coordinates `β ≠ α` in `[-Δ / 2, Δ / 2]` while keeping coordinate `x α` fixed. -/
noncomputable def faceTopHatFilter (d : ℕ) (Δ : ℝ) (α : Fin d)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (Δ ^ (d - 1))⁻¹ * ∫ y in faceTopHatBox d Δ α, φ (x - faceOffset α y)

/-- Unfolding identity for `faceTopHatFilter`. -/
theorem faceTopHatFilter_def (d : ℕ) (Δ : ℝ) (α : Fin d)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    faceTopHatFilter d Δ α φ x =
      (Δ ^ (d - 1))⁻¹ * ∫ y in faceTopHatBox d Δ α, φ (x - faceOffset α y) := rfl

/-- Complex-valued continuous `α`-face-averaging top-hat filter. -/
noncomputable def faceTopHatFilterComplex (d : ℕ) (Δ : ℝ) (α : Fin d)
    (φ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (Δ ^ (d - 1) : ℂ)⁻¹ * ∫ y in faceTopHatBox d Δ α, φ (x - faceOffset α y)

/-- Unfolding identity for `faceTopHatFilterComplex`. -/
theorem faceTopHatFilterComplex_def (d : ℕ) (Δ : ℝ) (α : Fin d)
    (φ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    faceTopHatFilterComplex d Δ α φ x =
      (Δ ^ (d - 1) : ℂ)⁻¹ * ∫ y in faceTopHatBox d Δ α, φ (x - faceOffset α y) := rfl

private theorem volume_Icc_half_width (Δ : ℝ) :
    volume (Set.Icc (-Δ / 2) (Δ / 2)) = ENNReal.ofReal Δ := by
  rw [Real.volume_Icc]
  ring_nf

private theorem card_subtype_ne_fin {d : ℕ} (α : Fin d) :
    Fintype.card {β : Fin d // β ≠ α} = d - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun β : Fin d ↦ β = α)
  simp only [Fintype.card_fin, Fintype.card_subtype_eq] at h
  exact h

private theorem measureReal_topHatBox {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) :
    volume.real (topHatBox d Δ) = Δ ^ d := by
  have hvol : volume (topHatBox d Δ) = ENNReal.ofReal (Δ ^ d) := by
    rw [topHatBox, MeasureTheory.volume_pi_pi]
    simp [volume_Icc_half_width Δ, ENNReal.ofReal_pow hΔ.le]
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (pow_nonneg hΔ.le d)]

private theorem measureReal_faceTopHatBox {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d) :
    volume.real (faceTopHatBox d Δ α) = Δ ^ (d - 1) := by
  have hcard : Fintype.card {β : Fin d // β ≠ α} = d - 1 := card_subtype_ne_fin α
  have hvol : volume (faceTopHatBox d Δ α) = ENNReal.ofReal (Δ ^ (d - 1)) := by
    rw [faceTopHatBox, MeasureTheory.volume_pi_pi]
    simp [volume_Icc_half_width Δ, hcard, ENNReal.ofReal_pow hΔ.le]
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (pow_nonneg hΔ.le _)]

/-- Constant fields are invariant under `topHat1D` whenever `0 < Δ`. -/
@[simp]
theorem topHat1D_const {Δ : ℝ} (hΔ : 0 < Δ) (c x : ℝ) :
    topHat1D Δ (fun _ ↦ c) x = c := by
  rw [topHat1D, intervalIntegral.integral_const, smul_eq_mul]
  have hsub : Δ / 2 - -Δ / 2 = Δ := by ring
  rw [hsub, ← mul_assoc, inv_mul_cancel₀ hΔ.ne', one_mul]

/-- Constant fields are invariant under `topHatFilter` whenever `0 < Δ`. -/
@[simp]
theorem topHatFilter_const {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (c : ℝ) (x : Fin d → ℝ) :
    topHatFilter d Δ (fun _ ↦ c) x = c := by
  rw [topHatFilter, MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_topHatBox hΔ,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hΔ.ne'), one_mul]

/-- Constant fields are invariant under `faceTopHatFilter` whenever `0 < Δ`. -/
@[simp]
theorem faceTopHatFilter_const {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d) (c : ℝ)
    (x : Fin d → ℝ) :
    faceTopHatFilter d Δ α (fun _ ↦ c) x = c := by
  rw [faceTopHatFilter, MeasureTheory.setIntegral_const, smul_eq_mul,
    measureReal_faceTopHatBox hΔ α, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΔ.ne'),
    one_mul]

/-- The `α`-face-averaging filter leaves signals depending only on coordinate `α` unchanged. -/
theorem faceTopHatFilter_eq_of_depends_only_on {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    {φ : (Fin d → ℝ) → ℝ} {ψ : ℝ → ℝ} (hφ : ∀ x, φ x = ψ (x α)) (x : Fin d → ℝ) :
    faceTopHatFilter d Δ α φ x = φ x := by
  have hconst : ∀ y : {β : Fin d // β ≠ α} → ℝ, φ (x - faceOffset α y) = φ x := by
    intro y
    rw [hφ (x - faceOffset α y), hφ x]
    simp [Pi.sub_apply, faceOffset_self]
  simp_rw [faceTopHatFilter, hconst]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, measureReal_faceTopHatBox hΔ α,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΔ.ne'), one_mul]

/-- Linearity of `topHatFilter` under addition of continuous scalar fields. -/
theorem topHatFilter_add {d : ℕ} (Δ : ℝ) {φ ψ : (Fin d → ℝ) → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) (x : Fin d → ℝ) :
    topHatFilter d Δ (fun z ↦ φ z + ψ z) x = topHatFilter d Δ φ x + topHatFilter d Δ ψ x := by
  have h1 : IntegrableOn (fun y ↦ φ (x - y)) (topHatBox d Δ) :=
    (hφ.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (isCompact_topHatBox d Δ)
  have h2 : IntegrableOn (fun y ↦ ψ (x - y)) (topHatBox d Δ) :=
    (hψ.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact
      (isCompact_topHatBox d Δ)
  simp only [topHatFilter]
  rw [MeasureTheory.integral_add h1 h2, mul_add]

/-- Scalar-multiplication equivariance of `topHatFilter`. -/
theorem topHatFilter_const_mul (d : ℕ) (Δ c : ℝ) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    topHatFilter d Δ (fun z ↦ c * φ z) x = c * topHatFilter d Δ φ x := by
  simp only [topHatFilter, MeasureTheory.integral_const_mul]
  ring

/-- Centered interval integral of `sin` over `[x - Δ / 2, x + Δ / 2]`. -/
theorem integral_sin_centered (x Δ : ℝ) :
    ∫ x' in (x - Δ / 2)..(x + Δ / 2), Real.sin x' = 2 * Real.sin x * Real.sin (Δ / 2) := by
  rw [integral_sin]
  linarith [Real.cos_sub x (Δ / 2), Real.cos_add x (Δ / 2)]

/-- Centered interval integral of `cos` over `[x - Δ / 2, x + Δ / 2]`. -/
theorem integral_cos_centered (x Δ : ℝ) :
    ∫ x' in (x - Δ / 2)..(x + Δ / 2), Real.cos x' = 2 * Real.cos x * Real.sin (Δ / 2) := by
  rw [integral_cos]
  linarith [Real.sin_add x (Δ / 2), Real.sin_sub x (Δ / 2)]

/-- Change of variables converting `∫ y in (-Δ/2)..(Δ/2), f (x - y)` to
`∫ x' in (x - Δ/2)..(x + Δ/2), f x'`. -/
theorem integral_sub_centered (f : ℝ → ℝ) (x Δ : ℝ) :
    ∫ y in (-Δ / 2)..(Δ / 2), f (x - y) = ∫ x' in (x - Δ / 2)..(x + Δ / 2), f x' := by
  rw [intervalIntegral.integral_comp_sub_left f x]
  have hb : x - (-Δ / 2) = x + Δ / 2 := by ring
  rw [hb]

/-- Exact `sinc` transfer factor for `topHat1D` applied to `z ↦ sin (ω * z)`. -/
theorem topHat1D_sin_mul {Δ : ℝ} (hΔ : 0 < Δ) (ω x : ℝ) :
    topHat1D Δ (fun z ↦ Real.sin (ω * z)) x = Real.sinc (ω * Δ / 2) * Real.sin (ω * x) := by
  rw [topHat1D, integral_sub_centered (fun z ↦ Real.sin (ω * z)) x Δ]
  by_cases hω : ω = 0
  · simp [hω]
  · have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u) hω
      (a := x - Δ / 2) (b := x + Δ / 2)
    simp only [smul_eq_mul] at hcomp
    have ha : ω * (x - Δ / 2) = ω * x - ω * Δ / 2 := by ring
    have hb : ω * (x + Δ / 2) = ω * x + ω * Δ / 2 := by ring
    rw [hcomp, ha, hb, integral_sin_centered, Real.sinc_of_ne_zero (by positivity)]
    field_simp [hΔ.ne', hω]

/-- Exact `sinc` transfer factor for `topHat1D` applied to `z ↦ cos (ω * z)`. -/
theorem topHat1D_cos_mul {Δ : ℝ} (hΔ : 0 < Δ) (ω x : ℝ) :
    topHat1D Δ (fun z ↦ Real.cos (ω * z)) x = Real.sinc (ω * Δ / 2) * Real.cos (ω * x) := by
  rw [topHat1D, integral_sub_centered (fun z ↦ Real.cos (ω * z)) x Δ]
  by_cases hω : ω = 0
  · simp only [hω, zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul,
      zero_div, Real.sinc_zero, mul_one]
    have hsub : x + Δ / 2 - (x - Δ / 2) = Δ := by ring
    rw [hsub, inv_mul_cancel₀ hΔ.ne']
  · have hcomp := intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u) hω
      (a := x - Δ / 2) (b := x + Δ / 2)
    simp only [smul_eq_mul] at hcomp
    have ha : ω * (x - Δ / 2) = ω * x - ω * Δ / 2 := by ring
    have hb : ω * (x + Δ / 2) = ω * x + ω * Δ / 2 := by ring
    rw [hcomp, ha, hb, integral_cos_centered, Real.sinc_of_ne_zero (by positivity)]
    field_simp [hΔ.ne', hω]

private theorem integral_cexp_centered {Δ : ℝ} (hΔ : 0 < Δ) (ω x : ℝ) :
    ∫ y in (-Δ / 2)..(Δ / 2), Complex.exp (Complex.I * ↑(ω * (x - y))) =
      ↑(Δ * Real.sinc (ω * Δ / 2)) * Complex.exp (Complex.I * ↑(ω * x)) := by
  let f1 : ℝ → ℂ := fun y ↦ (Real.cos (ω * (x - y)) : ℂ)
  let f2 : ℝ → ℂ := fun y ↦ (Real.sin (ω * (x - y)) : ℂ) * Complex.I
  have hsplit : (fun y : ℝ ↦ Complex.exp (Complex.I * ↑(ω * (x - y)))) = fun y ↦ f1 y + f2 y := by
    ext y; rw [mul_comm Complex.I, Complex.exp_mul_I]; simp [f1, f2]
  have hf1 : IntervalIntegrable f1 volume (-Δ / 2) (Δ / 2) :=
    (Complex.continuous_ofReal.comp (by fun_prop)).intervalIntegrable _ _
  have hf2 : IntervalIntegrable f2 volume (-Δ / 2) (Δ / 2) :=
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).intervalIntegrable _ _
  have hcos : ∫ y in (-Δ / 2)..(Δ / 2), Real.cos (ω * (x - y)) =
      Δ * (Real.sinc (ω * Δ / 2) * Real.cos (ω * x)) := by
    have h := congrArg (Δ * ·) (topHat1D_cos_mul hΔ ω x)
    rwa [topHat1D, ← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul] at h
  have hsin : ∫ y in (-Δ / 2)..(Δ / 2), Real.sin (ω * (x - y)) =
      Δ * (Real.sinc (ω * Δ / 2) * Real.sin (ω * x)) := by
    have h := congrArg (Δ * ·) (topHat1D_sin_mul hΔ ω x)
    rwa [topHat1D, ← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul] at h
  rw [hsplit, intervalIntegral.integral_add hf1 hf2]
  dsimp [f1, f2]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, hcos, hsin, mul_comm Complex.I, Complex.exp_mul_I]
  push_cast; ring

/-- Product-separable evaluation of `topHatFilter`: for `0 < Δ`, the `d`-dimensional top-hat
filter of a separable product `z ↦ ∏ α, φ α (z α)` factors into the product of 1D top-hat
averages. -/
theorem topHatFilter_prod {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (φ : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    topHatFilter d Δ (fun z ↦ ∏ α : Fin d, φ α (z α)) x =
      ∏ α : Fin d, topHat1D Δ (φ α) (x α) := by
  have hle : -Δ / 2 ≤ Δ / 2 := by linarith
  have hrestrict : (volume : Measure (Fin d → ℝ)).restrict (topHatBox d Δ) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (-Δ / 2) (Δ / 2))) := by
    rw [topHatBox, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [topHatFilter]
  simp only [Pi.sub_apply]
  rw [hrestrict, MeasureTheory.integral_fintype_prod_eq_prod (fun α y ↦ φ α (x α - y))]
  have hfactor : ∀ α : Fin d,
      (∫ y, φ α (x α - y) ∂(volume : Measure ℝ).restrict (Set.Icc (-Δ / 2) (Δ / 2))) =
        ∫ y in (-Δ / 2)..(Δ / 2), φ α (x α - y) := by
    intro α
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  simp_rw [hfactor, topHat1D, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

/-- Product-separable evaluation of `faceTopHatFilter` for `0 < Δ`. -/
theorem faceTopHatFilter_prod {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    (φ : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    faceTopHatFilter d Δ α (fun z ↦ ∏ β : Fin d, φ β (z β)) x =
      φ α (x α) * ∏ β ∈ Finset.univ.erase α, topHat1D Δ (φ β) (x β) := by
  have hle : -Δ / 2 ≤ Δ / 2 := by linarith
  have hrestrict :
      (volume : Measure ({β : Fin d // β ≠ α} → ℝ)).restrict (faceTopHatBox d Δ α) =
        Measure.pi (fun _ : {β : Fin d // β ≠ α} ↦
          (volume : Measure ℝ).restrict (Set.Icc (-Δ / 2) (Δ / 2))) := by
    rw [faceTopHatBox, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hprod_split : ∀ y : {β : Fin d // β ≠ α} → ℝ,
      (∏ β : Fin d, φ β (x β - faceOffset α y β)) =
        φ α (x α) * ∏ β : {β : Fin d // β ≠ α}, φ β.1 (x β.1 - y β) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]
    congr 1
    · simp [faceOffset_self]
    · have hsub :
          (∏ β ∈ Finset.univ.erase α, φ β (x β - faceOffset α y β)) =
            ∏ β : {β : Fin d // β ≠ α}, φ β.1 (x β.1 - faceOffset α y β.1) :=
        Finset.prod_subtype (Finset.univ.erase α) (by simp)
          (fun β ↦ φ β (x β - faceOffset α y β))
      rw [hsub]
      exact Finset.prod_congr rfl fun β _ ↦ by simp [faceOffset_of_ne β.2]
  rw [faceTopHatFilter]
  simp only [Pi.sub_apply]
  simp_rw [hprod_split]
  rw [MeasureTheory.integral_const_mul, hrestrict,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (β : {β : Fin d // β ≠ α}) y ↦ φ β.1 (x β.1 - y))]
  have hfactor : ∀ β : {β : Fin d // β ≠ α},
      (∫ y, φ β.1 (x β.1 - y) ∂(volume : Measure ℝ).restrict (Set.Icc (-Δ / 2) (Δ / 2))) =
        ∫ y in (-Δ / 2)..(Δ / 2), φ β.1 (x β.1 - y) := by
    intro β
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  simp_rw [hfactor]
  have hsub2 :
      (∏ β ∈ Finset.univ.erase α, topHat1D Δ (φ β) (x β)) =
        ∏ β : {β : Fin d // β ≠ α}, topHat1D Δ (φ β.1) (x β.1) :=
    Finset.prod_subtype (Finset.univ.erase α) (by simp) (fun β ↦ topHat1D Δ (φ β) (x β))
  rw [hsub2]
  simp_rw [topHat1D, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    card_subtype_ne_fin α, inv_pow]
  ring

/-- Taylor-Green continuous filtering of `u(x, y) = -sin x * cos y` (`0 < Δ`). -/
theorem topHatFilter_taylorGreen_u {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ (fun z ↦ -Real.sin (z 0) * Real.cos (z 1)) x =
      Real.sinc (Δ / 2) ^ 2 * (-Real.sin (x 0) * Real.cos (x 1)) := by
  let φ : Fin 2 → ℝ → ℝ := ![fun t ↦ -Real.sin t, Real.cos]
  have hprod : (fun z : Fin 2 → ℝ ↦ -Real.sin (z 0) * Real.cos (z 1)) =
      fun z ↦ ∏ α : Fin 2, φ α (z α) := by
    ext z; rw [Fin.prod_univ_two]; simp [φ]
  have hneg : topHat1D Δ (fun t ↦ -Real.sin t) (x 0) =
      -(topHat1D Δ (fun t ↦ Real.sin (1 * t)) (x 0)) := by
    simp [topHat1D, intervalIntegral.integral_neg]; ring
  rw [hprod, topHatFilter_prod hΔ, Fin.prod_univ_two]
  simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hneg, topHat1D_sin_mul hΔ 1 (x 0),
    show (Real.cos : ℝ → ℝ) = fun t ↦ Real.cos (1 * t) by ext t; simp,
    topHat1D_cos_mul hΔ 1 (x 1)]
  ring_nf

/-- Taylor-Green continuous filtering of `p(x, y) = (cos (2x) + cos (2y)) / 4` (`0 < Δ`). -/
theorem topHatFilter_taylorGreen_p {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ (fun z ↦ (Real.cos (2 * z 0) + Real.cos (2 * z 1)) / 4) x =
      Real.sinc Δ * ((Real.cos (2 * x 0) + Real.cos (2 * x 1)) / 4) := by
  have hrewrite :
      (fun z : Fin 2 → ℝ ↦ (Real.cos (2 * z 0) + Real.cos (2 * z 1)) / 4) =
        fun z ↦ (1 / 4 : ℝ) * (Real.cos (2 * z 0) + Real.cos (2 * z 1)) := by ext z; ring
  rw [hrewrite, topHatFilter_const_mul,
    topHatFilter_add Δ (φ := fun z : Fin 2 → ℝ ↦ Real.cos (2 * z 0))
      (ψ := fun z : Fin 2 → ℝ ↦ Real.cos (2 * z 1))
      (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 0)))
      (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 1)))]
  have h0 : (fun z : Fin 2 → ℝ ↦ Real.cos (2 * z 0)) =
      fun z ↦ ∏ α : Fin 2, (![fun t ↦ Real.cos (2 * t), fun _ ↦ (1 : ℝ)] α) (z α) := by
    ext z; rw [Fin.prod_univ_two]; simp
  have h1 : (fun z : Fin 2 → ℝ ↦ Real.cos (2 * z 1)) =
      fun z ↦ ∏ α : Fin 2, (![fun _ ↦ (1 : ℝ), fun t ↦ Real.cos (2 * t)] α) (z α) := by
    ext z; rw [Fin.prod_univ_two]; simp
  rw [h0, topHatFilter_prod hΔ, Fin.prod_univ_two, h1, topHatFilter_prod hΔ, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, topHat1D_const hΔ,
    topHat1D_cos_mul hΔ 2]
  have h2 : 2 * Δ / 2 = Δ := by ring
  rw [h2]; ring

end TopHatFilters

section TransferFunctions

/-- Continuous top-hat volume-averaging transfer function
`G_k = ∏ α, sinc (π * k α * Δ / 2)`. -/
noncomputable def volTransfer (d : ℕ) (Δ : ℝ) (k : Fin d → ℝ) : ℝ :=
  ∏ α : Fin d, Real.sinc (Real.pi * k α * Δ / 2)

/-- Unfolding identity for `volTransfer`. -/
theorem volTransfer_def (d : ℕ) (Δ : ℝ) (k : Fin d → ℝ) :
    volTransfer d Δ k = ∏ α : Fin d, Real.sinc (Real.pi * k α * Δ / 2) := rfl

/-- Continuous `α`-face-averaging transfer function
`G^α_k = ∏_{β ≠ α} sinc (π * k β * Δ / 2)`. -/
noncomputable def faceTransfer (d : ℕ) (Δ : ℝ) (α : Fin d) (k : Fin d → ℝ) : ℝ :=
  ∏ β ∈ Finset.univ.erase α, Real.sinc (Real.pi * k β * Δ / 2)

/-- Unfolding identity for `faceTransfer`. -/
theorem faceTransfer_def (d : ℕ) (Δ : ℝ) (α : Fin d) (k : Fin d → ℝ) :
    faceTransfer d Δ α k = ∏ β ∈ Finset.univ.erase α, Real.sinc (Real.pi * k β * Δ / 2) := rfl

/-- Factorization `G_k = sinc (π * k α * Δ / 2) * G^α_k`. -/
theorem volTransfer_eq_sinc_mul_faceTransfer (d : ℕ) (Δ : ℝ) (α : Fin d) (k : Fin d → ℝ) :
    volTransfer d Δ k = Real.sinc (Real.pi * k α * Δ / 2) * faceTransfer d Δ α k := by
  rw [volTransfer, faceTransfer, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ α)]

/-- Cylindrical independence of `faceTransfer` along the normal coordinate `α`. -/
@[simp, grind =]
theorem faceTransfer_update_self (d : ℕ) (Δ : ℝ) (α : Fin d) (k : Fin d → ℝ) (c : ℝ) :
    faceTransfer d Δ α (Function.update k α c) = faceTransfer d Δ α k :=
  Finset.prod_congr rfl fun β hβ ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hβ)]

/-- Volume and face transfer functions coincide whenever `k α = 0`. -/
theorem volTransfer_eq_faceTransfer_of_coord_zero {d : ℕ} (Δ : ℝ) {α : Fin d} {k : Fin d → ℝ}
    (hk : k α = 0) :
    volTransfer d Δ k = faceTransfer d Δ α k := by
  rw [volTransfer_eq_sinc_mul_faceTransfer d Δ α k, hk]; simp

/-- The `α`-face-averaging filter acts as the identity on modes orthogonal to all directions
`β ≠ α`. -/
theorem faceTransfer_eq_one_of_orthog_zero {d : ℕ} (Δ : ℝ) {α : Fin d} {k : Fin d → ℝ}
    (hk : ∀ β, β ≠ α → k β = 0) :
    faceTransfer d Δ α k = 1 :=
  Finset.prod_eq_one fun β hβ ↦ by rw [hk β (Finset.ne_of_mem_erase hβ)]; simp

/-- Unconditional magnitude damping inequality `|G_k| ≤ |G^α_k|`. -/
theorem abs_volTransfer_le_abs_faceTransfer (d : ℕ) (Δ : ℝ) (α : Fin d) (k : Fin d → ℝ) :
    |volTransfer d Δ k| ≤ |faceTransfer d Δ α k| := by
  rw [volTransfer_eq_sinc_mul_faceTransfer d Δ α k, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sinc_le_one _)

/-- Magnitude bound `|G_k| ≤ 1`. -/
theorem abs_volTransfer_le_one (d : ℕ) (Δ : ℝ) (k : Fin d → ℝ) :
    |volTransfer d Δ k| ≤ 1 := by
  rw [volTransfer, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_sinc_le_one _)

/-- Magnitude bound `|G^α_k| ≤ 1`. -/
theorem abs_faceTransfer_le_one (d : ℕ) (Δ : ℝ) (α : Fin d) (k : Fin d → ℝ) :
    |faceTransfer d Δ α k| ≤ 1 := by
  rw [faceTransfer, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ Real.abs_sinc_le_one _)

/-- Strict upper bound `Real.sinc x < 1` for every nonzero real `x`. -/
theorem sinc_lt_one_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinc x < 1 := by
  rcases hx.lt_or_gt with h | h
  · rw [← Real.sinc_neg, Real.sinc_of_ne_zero (neg_pos.mpr h).ne']
    exact (div_lt_one (neg_pos.mpr h)).mpr (Real.sin_lt (neg_pos.mpr h))
  · rw [Real.sinc_of_ne_zero h.ne']
    exact (div_lt_one h).mpr (Real.sin_lt h)

/-- Sharp signed comparison characterization for `G_k ≤ G^α_k` (`0 < Δ`). -/
theorem volTransfer_le_faceTransfer_iff {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    (k : Fin d → ℝ) :
    volTransfer d Δ k ≤ faceTransfer d Δ α k ↔ k α = 0 ∨ 0 ≤ faceTransfer d Δ α k := by
  rw [volTransfer_eq_sinc_mul_faceTransfer d Δ α k]
  by_cases hα : k α = 0
  · simp [hα]
  · have harg : Real.pi * k α * Δ / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα) hΔ.ne') two_ne_zero
    have hpos : 0 < 1 - Real.sinc (Real.pi * k α * Δ / 2) :=
      sub_pos.mpr (sinc_lt_one_of_ne_zero harg)
    constructor
    · intro hle
      exact Or.inr (nonneg_of_mul_nonneg_right (by linarith) hpos)
    · rintro (hk0 | hnonneg)
      · exact False.elim (hα hk0)
      · linarith [mul_nonneg hpos.le hnonneg]

/-- Sharp strict signed comparison characterization for `G_k < G^α_k` (`0 < Δ`). -/
theorem volTransfer_lt_faceTransfer_iff {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    (k : Fin d → ℝ) :
    volTransfer d Δ k < faceTransfer d Δ α k ↔ k α ≠ 0 ∧ 0 < faceTransfer d Δ α k := by
  rw [volTransfer_eq_sinc_mul_faceTransfer d Δ α k]
  by_cases hα : k α = 0
  · simp [hα]
  · have harg : Real.pi * k α * Δ / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα) hΔ.ne') two_ne_zero
    have hpos : 0 < 1 - Real.sinc (Real.pi * k α * Δ / 2) :=
      sub_pos.mpr (sinc_lt_one_of_ne_zero harg)
    constructor
    · intro hstrict
      exact ⟨hα, pos_of_mul_pos_right (by linarith) hpos.le⟩
    · rintro ⟨_, hface⟩
      linarith [mul_pos hpos hface]

/-- Positivity of `faceTransfer` in the sub-first-zero band `∀ β ≠ α, |k β| * Δ < 2`. -/
theorem faceTransfer_pos_of_subFirstZero {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    {k : Fin d → ℝ} (hk : ∀ β, β ≠ α → |k β| * Δ < 2) :
    0 < faceTransfer d Δ α k := by
  refine Finset.prod_pos fun β hβ ↦ Real.sinc_pos ?_
  have hlt : |k β| * Δ < 2 := hk β (Finset.ne_of_mem_erase hβ)
  have habs : |Real.pi * k β * Δ / 2| = Real.pi * (|k β| * Δ) / 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hΔ, abs_two]
    ring
  rw [habs]
  nlinarith [Real.pi_pos]

/-- Non-strict damping `G_k ≤ G^α_k` in the sub-first-zero band. -/
theorem volTransfer_le_faceTransfer_of_subFirstZero {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    {k : Fin d → ℝ} (hk : ∀ β, β ≠ α → |k β| * Δ < 2) :
    volTransfer d Δ k ≤ faceTransfer d Δ α k :=
  (volTransfer_le_faceTransfer_iff hΔ α k).mpr
    (Or.inr (faceTransfer_pos_of_subFirstZero hΔ α hk).le)

/-- Strict damping `G_k < G^α_k` in the sub-first-zero band when `0 < k α`. -/
theorem volTransfer_lt_faceTransfer_of_subFirstZero {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    {k : Fin d → ℝ} (hk : ∀ β, β ≠ α → |k β| * Δ < 2) (hα : 0 < k α) :
    volTransfer d Δ k < faceTransfer d Δ α k :=
  (volTransfer_lt_faceTransfer_iff hΔ α k).mpr
    ⟨hα.ne', faceTransfer_pos_of_subFirstZero hΔ α hk⟩

/-- Nyquist-band corollary (`|k β| ≤ 1 / (2 * Δ)`): `G_k ≤ G^α_k`. -/
theorem volTransfer_le_faceTransfer_of_nyquist {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    {k : Fin d → ℝ} (hk : ∀ β, β ≠ α → |k β| ≤ 1 / (2 * Δ)) :
    volTransfer d Δ k ≤ faceTransfer d Δ α k := by
  refine volTransfer_le_faceTransfer_of_subFirstZero hΔ α fun β hβα ↦ ?_
  have h1 : |k β| * Δ ≤ (1 / (2 * Δ)) * Δ := mul_le_mul_of_nonneg_right (hk β hβα) hΔ.le
  have h2 : (1 / (2 * Δ)) * Δ = 1 / 2 := by field_simp [hΔ.ne']
  linarith

/-- Product cosine mode eigenfunction property for `topHatFilter` (period-2 normalization). -/
theorem topHatFilter_prod_cos_pi {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (k x : Fin d → ℝ) :
    topHatFilter d Δ (fun z ↦ ∏ α : Fin d, Real.cos (Real.pi * k α * z α)) x =
      volTransfer d Δ k * ∏ α : Fin d, Real.cos (Real.pi * k α * x α) := by
  rw [topHatFilter_prod hΔ (fun α t ↦ Real.cos (Real.pi * k α * t)) x]
  simp_rw [topHat1D_cos_mul hΔ, Finset.prod_mul_distrib, volTransfer]

/-- Product cosine mode eigenfunction property for `faceTopHatFilter` (period-2 normalization). -/
theorem faceTopHatFilter_prod_cos_pi {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    (k x : Fin d → ℝ) :
    faceTopHatFilter d Δ α (fun z ↦ ∏ β : Fin d, Real.cos (Real.pi * k β * z β)) x =
      faceTransfer d Δ α k * ∏ β : Fin d, Real.cos (Real.pi * k β * x β) := by
  rw [faceTopHatFilter_prod hΔ α (fun β t ↦ Real.cos (Real.pi * k β * t)) x]
  simp_rw [topHat1D_cos_mul hΔ, Finset.prod_mul_distrib, faceTransfer]
  rw [← Finset.mul_prod_erase Finset.univ (fun β ↦ Real.cos (Real.pi * k β * x β))
    (Finset.mem_univ α)]
  ring

/-- Product cosine mode eigenfunction property for `topHatFilter` on `[0, 1]^d` (`2π` modes). -/
theorem topHatFilter_prod_cos_two_pi {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (k x : Fin d → ℝ) :
    topHatFilter d Δ (fun z ↦ ∏ α : Fin d, Real.cos (2 * Real.pi * k α * z α)) x =
      volTransfer d (2 * Δ) k * ∏ α : Fin d, Real.cos (2 * Real.pi * k α * x α) := by
  rw [topHatFilter_prod hΔ (fun α t ↦ Real.cos (2 * Real.pi * k α * t)) x]
  have hmul : ∀ α : Fin d,
      2 * Real.pi * k α * Δ / 2 = Real.pi * k α * (2 * Δ) / 2 := fun _ ↦ by ring
  simp_rw [topHat1D_cos_mul hΔ, hmul, Finset.prod_mul_distrib, volTransfer]

/-- Complex exponential eigenmode action of `topHatFilterComplex` (period-2 normalization). -/
theorem topHatFilterComplex_exp_pi {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (k x : Fin d → ℝ) :
    topHatFilterComplex d Δ
      (fun z ↦ Complex.exp (Complex.I * ↑(Real.pi * ∑ α : Fin d, k α * z α))) x =
      (volTransfer d Δ k : ℂ) *
        Complex.exp (Complex.I * ↑(Real.pi * ∑ α : Fin d, k α * x α)) := by
  have hle : -Δ / 2 ≤ Δ / 2 := by linarith
  have hrestrict : (volume : Measure (Fin d → ℝ)).restrict (topHatBox d Δ) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (-Δ / 2) (Δ / 2))) := by
    rw [topHatBox, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hprod_exp : ∀ z : Fin d → ℝ,
      Complex.exp (Complex.I * ↑(Real.pi * ∑ α : Fin d, k α * z α)) =
        ∏ α : Fin d, Complex.exp (Complex.I * ↑(Real.pi * k α * z α)) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [topHatFilterComplex]
  simp_rw [hprod_exp, Pi.sub_apply]
  rw [hrestrict, MeasureTheory.integral_fintype_prod_eq_prod
    (fun α y ↦ Complex.exp (Complex.I * ↑(Real.pi * k α * (x α - y))))]
  have hfactor : ∀ α : Fin d,
      (∫ y, Complex.exp (Complex.I * ↑(Real.pi * k α * (x α - y)))
        ∂(volume : Measure ℝ).restrict (Set.Icc (-Δ / 2) (Δ / 2))) =
        ↑(Δ * Real.sinc (Real.pi * k α * Δ / 2)) *
          Complex.exp (Complex.I * ↑(Real.pi * k α * x α)) := by
    intro α
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      integral_cexp_centered hΔ]
  simp_rw [hfactor, Finset.prod_mul_distrib]
  have hprod_sinc :
      (∏ α : Fin d, (↑(Δ * Real.sinc (Real.pi * k α * Δ / 2)) : ℂ)) =
        (Δ ^ d : ℂ) * (volTransfer d Δ k : ℂ) := by
    push_cast [volTransfer]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow_ne : (Δ : ℂ) ^ d ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.mpr hΔ.ne')
  rw [hprod_sinc, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]

/-- Complex exponential eigenmode action of `faceTopHatFilterComplex` (period-2 normalization). -/
theorem faceTopHatFilterComplex_exp_pi {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin d)
    (k x : Fin d → ℝ) :
    faceTopHatFilterComplex d Δ α
      (fun z ↦ Complex.exp (Complex.I * ↑(Real.pi * ∑ β : Fin d, k β * z β))) x =
      (faceTransfer d Δ α k : ℂ) *
        Complex.exp (Complex.I * ↑(Real.pi * ∑ β : Fin d, k β * x β)) := by
  have hle : -Δ / 2 ≤ Δ / 2 := by linarith
  have hrestrict :
      (volume : Measure ({β : Fin d // β ≠ α} → ℝ)).restrict (faceTopHatBox d Δ α) =
        Measure.pi (fun _ : {β : Fin d // β ≠ α} ↦
          (volume : Measure ℝ).restrict (Set.Icc (-Δ / 2) (Δ / 2))) := by
    rw [faceTopHatBox, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hsplit_exp : ∀ z : Fin d → ℝ,
      Complex.exp (Complex.I * ↑(Real.pi * ∑ β : Fin d, k β * z β)) =
        Complex.exp (Complex.I * ↑(Real.pi * k α * z α)) *
          ∏ β : {β : Fin d // β ≠ α}, Complex.exp (Complex.I * ↑(Real.pi * k β.1 * z β.1)) := by
    intro z
    have hsub :
        (∏ β ∈ Finset.univ.erase α, Complex.exp (Complex.I * ↑(Real.pi * k β * z β))) =
          ∏ β : {β : Fin d // β ≠ α}, Complex.exp (Complex.I * ↑(Real.pi * k β.1 * z β.1)) :=
      Finset.prod_subtype (Finset.univ.erase α) (by simp)
        (fun β ↦ Complex.exp (Complex.I * ↑(Real.pi * k β * z β)))
    rw [← hsub, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [Finset.mul_sum]; push_cast
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
    ring_nf
  have hprod_offset : ∀ y : {β : Fin d // β ≠ α} → ℝ,
      Complex.exp (Complex.I * ↑(Real.pi * ∑ β : Fin d, k β * (x - faceOffset α y) β)) =
        Complex.exp (Complex.I * ↑(Real.pi * k α * x α)) *
          ∏ β : {β : Fin d // β ≠ α},
            Complex.exp (Complex.I * ↑(Real.pi * k β.1 * (x β.1 - y β))) := by
    intro y
    rw [hsplit_exp (x - faceOffset α y)]
    congr 1
    · simp [Pi.sub_apply, faceOffset_self]
    · exact Finset.prod_congr rfl fun β _ ↦ by simp [Pi.sub_apply, faceOffset_of_ne β.2]
  rw [faceTopHatFilterComplex]
  simp_rw [hprod_offset]
  rw [MeasureTheory.integral_const_mul, hrestrict,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (β : {β : Fin d // β ≠ α}) y ↦
        Complex.exp (Complex.I * ↑(Real.pi * k β.1 * (x β.1 - y))))]
  have hfactor : ∀ β : {β : Fin d // β ≠ α},
      (∫ y, Complex.exp (Complex.I * ↑(Real.pi * k β.1 * (x β.1 - y)))
        ∂(volume : Measure ℝ).restrict (Set.Icc (-Δ / 2) (Δ / 2))) =
        ↑(Δ * Real.sinc (Real.pi * k β.1 * Δ / 2)) *
          Complex.exp (Complex.I * ↑(Real.pi * k β.1 * x β.1)) := by
    intro β
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
      integral_cexp_centered hΔ]
  simp_rw [hfactor, Finset.prod_mul_distrib]
  have hprod_sinc :
      (∏ β : {β : Fin d // β ≠ α}, (↑(Δ * Real.sinc (Real.pi * k β.1 * Δ / 2)) : ℂ)) =
        (Δ ^ (d - 1) : ℂ) * (faceTransfer d Δ α k : ℂ) := by
    have hsub :
        (∏ β ∈ Finset.univ.erase α, Real.sinc (Real.pi * k β * Δ / 2)) =
          ∏ β : {β : Fin d // β ≠ α}, Real.sinc (Real.pi * k β.1 * Δ / 2) :=
      Finset.prod_subtype (Finset.univ.erase α) (by simp)
        (fun β ↦ Real.sinc (Real.pi * k β * Δ / 2))
    rw [faceTransfer, hsub]
    push_cast
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_subtype_ne_fin α]
  have hpow_ne : (Δ : ℂ) ^ (d - 1) ≠ 0 := pow_ne_zero (d - 1) (Complex.ofReal_ne_zero.mpr hΔ.ne')
  calc
    (Δ ^ (d - 1) : ℂ)⁻¹ *
        (Complex.exp (Complex.I * ↑(Real.pi * k α * x α)) *
          ((∏ β : {β : Fin d // β ≠ α}, (↑(Δ * Real.sinc (Real.pi * k β.1 * Δ / 2)) : ℂ)) *
            ∏ β : {β : Fin d // β ≠ α},
              Complex.exp (Complex.I * ↑(Real.pi * k β.1 * x β.1))))
        = ((Δ ^ (d - 1) : ℂ)⁻¹ * ((Δ ^ (d - 1) : ℂ) * (faceTransfer d Δ α k : ℂ))) *
            (Complex.exp (Complex.I * ↑(Real.pi * k α * x α)) *
              ∏ β : {β : Fin d // β ≠ α},
                Complex.exp (Complex.I * ↑(Real.pi * k β.1 * x β.1))) := by
          rw [hprod_sinc]; ring
    _ = (faceTransfer d Δ α k : ℂ) *
          Complex.exp (Complex.I * ↑(Real.pi * ∑ β : Fin d, k β * x β)) := by
        rw [← hsplit_exp x, ← mul_assoc, inv_mul_cancel₀ hpow_ne, one_mul]

/-- Complex exponential eigenmode action of `topHatFilterComplex` on `[0, 1]^d` (`2π` modes),
evaluating to `volTransfer d (2 * Δ) k`. -/
theorem topHatFilterComplex_exp_two_pi {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (k x : Fin d → ℝ) :
    topHatFilterComplex d Δ
      (fun z ↦ Complex.exp (Complex.I * ↑(2 * Real.pi * ∑ α : Fin d, k α * z α))) x =
      (volTransfer d (2 * Δ) k : ℂ) *
        Complex.exp (Complex.I * ↑(2 * Real.pi * ∑ α : Fin d, k α * x α)) := by
  have h := topHatFilterComplex_exp_pi hΔ (fun α ↦ 2 * k α) x
  have hsum_eq : ∀ z : Fin d → ℝ,
      Real.pi * ∑ α : Fin d, (2 * k α) * z α = 2 * Real.pi * ∑ α : Fin d, k α * z α := by
    intro z
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hvol : volTransfer d Δ (fun α ↦ 2 * k α) = volTransfer d (2 * Δ) k :=
    Finset.prod_congr rfl fun _ _ ↦ by ring_nf
  simp_rw [hsum_eq] at h
  rwa [hvol] at h

/-- Discrepancy witness between period-2 and unit-box (`2π`) transfer factors at `Δ = 1 / 2`
and `k = ![1, 0]`: `volTransfer 2 (2 * (1 / 2)) ![1, 0] < volTransfer 2 (1 / 2) ![1, 0]`. -/
theorem volTransfer_unitBox_ne_periodTwo :
    volTransfer 2 (1 / 2) ![1, 0] ≠ volTransfer 2 (2 * (1 / 2)) ![1, 0] := by
  have hL : volTransfer 2 (1 / 2) ![1, 0] = 2 * Real.sqrt 2 / Real.pi := by
    rw [volTransfer, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, zero_div,
      Real.sinc_zero]
    have harg : Real.pi * (1 / 2) / 2 = Real.pi / 4 := by ring
    rw [harg, Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_four]
    field_simp [Real.pi_ne_zero]
    ring
  have hR : volTransfer 2 (2 * (1 / 2)) ![1, 0] = 2 / Real.pi := by
    rw [volTransfer, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_mul, zero_div,
      Real.sinc_zero]
    have harg : Real.pi * (2 * (1 / 2)) / 2 = Real.pi / 2 := by ring
    rw [harg, Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
    field_simp [Real.pi_ne_zero]
  have hsqrt : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlt : volTransfer 2 (2 * (1 / 2)) ![1, 0] < volTransfer 2 (1 / 2) ![1, 0] := by
    rw [hL, hR]
    exact div_lt_div_of_pos_right (by linarith) Real.pi_pos
  exact hlt.ne'

/-- Explicit 3D integer-wavenumber counterexample (`Δ = 1 / 128`, `k = ![1, 384, 0]`) refuting
unrestricted `G_k ≤ G^α_k` and `k_α > 0 → G_k < G^α_k`. -/
theorem exists_volTransfer_gt_faceTransfer_int3D :
    ∃ k : Fin 3 → ℤ, (0 : ℤ) < k 0 ∧
      faceTransfer 3 (1 / 128) 0 (fun i ↦ (k i : ℝ)) <
        volTransfer 3 (1 / 128) (fun i ↦ (k i : ℝ)) := by
  refine ⟨![1, 384, 0], by decide, ?_⟩
  have hk0 : (![1, 384, 0] : Fin 3 → ℤ) 0 = 1 := rfl
  have hk1 : (![1, 384, 0] : Fin 3 → ℤ) 1 = 384 := rfl
  have hk2 : (![1, 384, 0] : Fin 3 → ℤ) 2 = 0 := rfl
  have hface : faceTransfer 3 (1 / 128) 0 (fun i ↦ ((![1, 384, 0] : Fin 3 → ℤ) i : ℝ)) =
      -2 / (3 * Real.pi) := by
    have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    rw [faceTransfer, herase, Finset.prod_pair (by decide), hk1, hk2]
    push_cast
    have hzero : Real.pi * 0 * (1 / 128) / 2 = 0 := by ring
    have harg : Real.pi * 384 * (1 / 128) / 2 = Real.pi + Real.pi / 2 := by ring
    rw [hzero, Real.sinc_zero, mul_one, harg, Real.sinc_of_ne_zero (by positivity),
      Real.sin_add_pi_div_two, Real.cos_pi]
    field_simp [Real.pi_ne_zero]
    ring
  have hsinc_lt :
      Real.sinc (Real.pi * ((![1, 384, 0] : Fin 3 → ℤ) 0 : ℝ) * (1 / 128) / 2) < 1 := by
    rw [hk0, Int.cast_one, mul_one]
    exact sinc_lt_one_of_ne_zero (by positivity)
  rw [volTransfer_eq_sinc_mul_faceTransfer 3 (1 / 128) 0, hface]
  have hneg : (-2 : ℝ) / (3 * Real.pi) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  simpa using mul_lt_mul_of_neg_right hsinc_lt hneg

private lemma nonneg_of_nonneg_deriv {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hderiv : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, 0 ≤ t → 0 ≤ g' t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hderiv x).deriv]; rw [interior_Ici] at hx; exact hg' x hx.le)
  simpa [hg0] using hmono Set.self_mem_Ici ht ht

private lemma cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  let g (s : ℝ) : ℝ := 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s
  have hg : ∀ s, HasDerivAt g (Real.sin s - (s - s ^ 3 / 6)) s := by
    intro s
    have hd1 := (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
      ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
    convert hd1 using 1; ring
  have hnn : 0 ≤ g t := nonneg_of_nonneg_deriv (by simp [g]) hg
    (fun s hs ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube hs)) ht
  dsimp [g] at hnn; linarith

private lemma sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  let g (s : ℝ) : ℝ := s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s
  have hg : ∀ s, HasDerivAt g (1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) s := by
    intro s
    have hd1 : HasDerivAt g
        (1 - 3 * s ^ (3 - 1) / 6 + 5 * s ^ (5 - 1) / 120 - Real.cos s) s :=
      (((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
    exact hd1.congr_deriv (by ring)
  have hnn : 0 ≤ g t := nonneg_of_nonneg_deriv (by simp [g]) hg
    (fun s hs ↦ sub_nonneg.mpr (cos_le_taylor4 hs)) ht
  dsimp [g] at hnn; linarith

private lemma taylor6_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  let g (s : ℝ) : ℝ := Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)
  have hg : ∀ s, HasDerivAt g (s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s) s := by
    intro s
    have hd2 : HasDerivAt g
        (-Real.sin s - (0 - 2 * s ^ (2 - 1) / 2 + 4 * s ^ (4 - 1) / 24 -
          6 * s ^ (6 - 1) / 720)) s :=
      (Real.hasDerivAt_cos s).sub
        ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720))
    exact hd2.congr_deriv (by ring)
  have hnn : 0 ≤ g t := nonneg_of_nonneg_deriv (by simp [g]) hg
    (fun s hs ↦ sub_nonneg.mpr (sin_le_taylor5 hs)) ht
  dsimp [g] at hnn; linarith

private lemma taylor7_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  let g (s : ℝ) : ℝ := Real.sin s - (s - s ^ 3 / 6 + s ^ 5 / 120 - s ^ 7 / 5040)
  have hg : ∀ s, HasDerivAt g (Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) s := by
    intro s
    have hd2 : HasDerivAt g
        (Real.cos s - (1 - 3 * s ^ (3 - 1) / 6 + 5 * s ^ (5 - 1) / 120 -
          7 * s ^ (7 - 1) / 5040)) s :=
      (Real.hasDerivAt_sin s).sub
        ((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
          ((hasDerivAt_pow 5 s).div_const 120)).sub ((hasDerivAt_pow 7 s).div_const 5040))
    exact hd2.congr_deriv (by ring)
  have hnn : 0 ≤ g t := nonneg_of_nonneg_deriv (by simp [g]) hg
    (fun s hs ↦ sub_nonneg.mpr (taylor6_le_cos hs)) ht
  dsimp [g] at hnn; linarith

/-- Explicit 3D equal-norm anisotropy counterexample (`Δ = 1 / 128`, `k = ![3, 4, 0]`,
`k' = ![5, 0, 0]`): `‖k‖ = ‖k'‖ = 5`, yet `volTransfer 3 (1 / 128) k ≠ volTransfer 3 (1 / 128) k'`.
-/
theorem exists_same_norm_volTransfer_ne :
    ∃ k k' : Fin 3 → ℤ,
      (∑ i : Fin 3, (k i : ℝ) ^ 2 = ∑ i : Fin 3, (k' i : ℝ) ^ 2) ∧
      volTransfer 3 (1 / 128) (fun i ↦ (k i : ℝ)) ≠
        volTransfer 3 (1 / 128) (fun i ↦ (k' i : ℝ)) := by
  refine ⟨![3, 4, 0], ![5, 0, 0], by simp [Fin.sum_univ_three]; norm_num, ?_⟩
  let x : ℝ := Real.pi / 256
  have hx_pos : 0 < x := by positivity
  have hx_ub : x < 1 / 64 := by have := Real.pi_lt_four; dsimp [x]; linarith
  let y : ℝ := x ^ 2
  have hy_pos : 0 < y := sq_pos_of_pos hx_pos
  have hy_ub : y < 1 / 4096 := by dsimp [y]; nlinarith
  have hsinc_lb : ∀ c : ℝ, 0 < c →
      1 - c ^ 2 * y / 6 + c ^ 4 * y ^ 2 / 120 - c ^ 6 * y ^ 3 / 5040 ≤ Real.sinc (c * x) := by
    intro c hc
    have hcx : 0 < c * x := mul_pos hc hx_pos
    rw [Real.sinc_of_ne_zero hcx.ne', le_div_iff₀ hcx]
    have h7 := taylor7_le_sin hcx.le
    dsimp [y]; linarith [show c ^ 2 * x ^ 2 * (c * x) = (c * x) ^ 3 by ring,
      show c ^ 4 * (x ^ 2) ^ 2 * (c * x) = (c * x) ^ 5 by ring,
      show c ^ 6 * (x ^ 2) ^ 3 * (c * x) = (c * x) ^ 7 by ring]
  have hsinc_ub : ∀ c : ℝ, 0 < c →
      Real.sinc (c * x) ≤ 1 - c ^ 2 * y / 6 + c ^ 4 * y ^ 2 / 120 := by
    intro c hc
    have hcx : 0 < c * x := mul_pos hc hx_pos
    rw [Real.sinc_of_ne_zero hcx.ne', div_le_iff₀ hcx]
    have h5 := sin_le_taylor5 hcx.le
    dsimp [y]; linarith [show c ^ 2 * x ^ 2 * (c * x) = (c * x) ^ 3 by ring,
      show c ^ 4 * (x ^ 2) ^ 2 * (c * x) = (c * x) ^ 5 by ring]
  have hk_eq : volTransfer 3 (1 / 128) (fun i ↦ ((![3, 4, 0] : Fin 3 → ℤ) i : ℝ)) =
      Real.sinc (3 * x) * Real.sinc (4 * x) := by
    have h0 : (![3, 4, 0] : Fin 3 → ℤ) 0 = 3 := rfl
    have h1 : (![3, 4, 0] : Fin 3 → ℤ) 1 = 4 := rfl
    have h2 : (![3, 4, 0] : Fin 3 → ℤ) 2 = 0 := rfl
    rw [volTransfer, Fin.prod_univ_three, h0, h1, h2]; norm_cast
    rw [show Real.pi * 3 * (1 / 128) / 2 = 3 * x by dsimp [x]; ring,
      show Real.pi * 4 * (1 / 128) / 2 = 4 * x by dsimp [x]; ring,
      show Real.pi * 0 * (1 / 128) / 2 = 0 by ring, Real.sinc_zero, mul_one]
  have hk'_eq : volTransfer 3 (1 / 128) (fun i ↦ ((![5, 0, 0] : Fin 3 → ℤ) i : ℝ)) =
      Real.sinc (5 * x) := by
    have h0 : (![5, 0, 0] : Fin 3 → ℤ) 0 = 5 := rfl
    have h1 : (![5, 0, 0] : Fin 3 → ℤ) 1 = 0 := rfl
    have h2 : (![5, 0, 0] : Fin 3 → ℤ) 2 = 0 := rfl
    rw [volTransfer, Fin.prod_univ_three, h0, h1, h2]; norm_cast
    rw [show Real.pi * 5 * (1 / 128) / 2 = 5 * x by dsimp [x]; ring,
      show Real.pi * 0 * (1 / 128) / 2 = 0 by ring, Real.sinc_zero, mul_one, mul_one]
  let p3 : ℝ := 1 - 3 ^ 2 * y / 6 + 3 ^ 4 * y ^ 2 / 120 - 3 ^ 6 * y ^ 3 / 5040
  let p4 : ℝ := 1 - 4 ^ 2 * y / 6 + 4 ^ 4 * y ^ 2 / 120 - 4 ^ 6 * y ^ 3 / 5040
  let p5 : ℝ := 1 - 5 ^ 2 * y / 6 + 5 ^ 4 * y ^ 2 / 120
  have hp3_pos : 0 < p3 := by dsimp [p3]; nlinarith [pow_pos hy_pos 2, pow_pos hy_pos 3]
  have hp4_pos : 0 < p4 := by dsimp [p4]; nlinarith [pow_pos hy_pos 2, pow_pos hy_pos 3]
  have hp3_le : p3 ≤ Real.sinc (3 * x) := hsinc_lb 3 (by norm_num)
  have hp4_le : p4 ≤ Real.sinc (4 * x) := hsinc_lb 4 (by norm_num)
  have hp5_ge : Real.sinc (5 * x) ≤ p5 := hsinc_ub 5 (by norm_num)
  have hpoly : p5 < p3 * p4 := by
    have hdiff : p3 * p4 - p5 = y ^ 2 * (8 / 5 - 6005 / 1008 * y + 3197 / 1050 * y ^ 2 -
        6 / 7 * y ^ 3 + 144 / 1225 * y ^ 4) := by dsimp [p3, p4, p5]; ring
    have hcore : 0 < 8 / 5 - 6005 / 1008 * y + 3197 / 1050 * y ^ 2 -
        6 / 7 * y ^ 3 + 144 / 1225 * y ^ 4 := by
      have hy3 : y ^ 3 < 1 / 4096 := by nlinarith
      linarith [sq_nonneg y, pow_nonneg hy_pos.le 4]
    linarith [show 0 < p3 * p4 - p5 by rw [hdiff]; exact mul_pos (sq_pos_of_pos hy_pos) hcore]
  have hlt : volTransfer 3 (1 / 128) (fun i ↦ ((![5, 0, 0] : Fin 3 → ℤ) i : ℝ)) <
      volTransfer 3 (1 / 128) (fun i ↦ ((![3, 4, 0] : Fin 3 → ℤ) i : ℝ)) := by
    rw [hk_eq, hk'_eq]
    exact lt_of_le_of_lt hp5_ge (lt_of_lt_of_le hpoly
      (mul_le_mul hp3_le hp4_le hp4_pos.le (hp3_pos.le.trans hp3_le)))
  exact hlt.ne'

end TransferFunctions

end Papers.arxiv_2403_18088
