module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00838.StepPartitions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smooth Modica--Mortola Transition Profiles and Recovery Sequences (Section 3)

This module constructs `C¹(ℝ)` regularized Modica--Mortola transition-layer recovery sequences
(`exists_smooth_recovery_seq`) for alternating `{0, 1}` step functions on `(0, λ)` used in the
$\Gamma$-`limsup` proofs of Proposition 2 (`\label{prop2}`) and Proposition 3 (`\label{prop3}`)
in Section 3 of Healey, Paroni, and Rosakis (`arXiv:2403.00838`).

## Main declarations

* `Papers.«arxiv-2403.00838».regIntegrand`, `Papers.«arxiv-2403.00838».regTime`,
  `Papers.«arxiv-2403.00838».regProfile`: regularized Modica--Mortola integrand
  `√(2 W*(max τ 0) + η²)`, arc-length coordinate `S_η`, and local inverse `φ_η`.
* `Papers.«arxiv-2403.00838».transProfile`, `Papers.«arxiv-2403.00838».gluedProfile`:
  regularized `C¹(ℝ)` single-layer Modica--Mortola profile and telescoping multi-layer profile.
* `Papers.«arxiv-2403.00838».exists_smooth_recovery_seq`: existence of `C¹(ℝ)` recovery profiles
  `u_n(y) ∈ [δ_n, 1 - δ_n] ⊂ (0, 1)` with `∫_0^λ u_n dy = 1`, `u_n → stepFun t c` a.e. on
  `(0, λ)`, and Modica--Mortola energy `limsup ≤ C_{W*} (m - 1)`.

## Source correspondence

In `paper_jmps_5.tex`:
* Section 3, `\label{prop2}` (lines 446–467) and `\label{prop3}` (lines 726–764):
  `exists_smooth_recovery_seq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-! ### Regularized Modica--Mortola Transition Profile -/

/-- Regularized Modica--Mortola integrand `√(2 W*(max τ 0) + η²)`. -/
def regIntegrand (W : ℝ → ℝ) (η τ : ℝ) : ℝ :=
  Real.sqrt (2 * inverseStoredEnergy W (max τ 0) + η ^ 2)

/-- Unfolding identity for `regIntegrand`. -/
theorem regIntegrand_def (W : ℝ → ℝ) (η τ : ℝ) :
    regIntegrand W η τ = Real.sqrt (2 * inverseStoredEnergy W (max τ 0) + η ^ 2) := rfl

/-- Positivity of the regularized Modica--Mortola integrand. -/
lemma regIntegrand_pos {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ}
    (hη : 0 < η) (τ : ℝ) : 0 < regIntegrand W η τ := by
  unfold regIntegrand
  refine Real.sqrt_pos.mpr ?_
  have h0 : 0 ≤ 2 * inverseStoredEnergy W (max τ 0) :=
    mul_nonneg two_pos.le (inverseStoredEnergy_nonneg hW _)
  linarith [sq_pos_of_pos hη]

private lemma le_regIntegrand {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ}
    (hη : 0 < η) (τ : ℝ) : η ≤ regIntegrand W η τ := by
  calc
    η = Real.sqrt (η ^ 2) := (Real.sqrt_sq hη.le).symm
    _ ≤ regIntegrand W η τ := by
          unfold regIntegrand
          refine Real.sqrt_le_sqrt ?_
          have h0 : 0 ≤ 2 * inverseStoredEnergy W (max τ 0) :=
            mul_nonneg two_pos.le (inverseStoredEnergy_nonneg hW _)
          linarith

/-- Continuity of the regularized Modica--Mortola integrand. -/
lemma continuous_regIntegrand {W : ℝ → ℝ} (hW : IsStoredEnergy W) (η : ℝ) :
    Continuous (regIntegrand W η) := by
  unfold regIntegrand
  refine Real.continuous_sqrt.comp ((continuous_const.mul ?_).add continuous_const)
  exact (continuousOn_inverseStoredEnergy hW).comp_continuous
    (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)

/-- Regularized Modica--Mortola arc-length coordinate
`S_η(x) = ∫_{1/2}^x (regIntegrand W η τ)⁻¹ dτ`. -/
def regTime (W : ℝ → ℝ) (η x : ℝ) : ℝ :=
  ∫ τ in (1 / 2 : ℝ)..x, (regIntegrand W η τ)⁻¹

private lemma hasDerivAt_regTime {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ}
    (hη : 0 < η) (x : ℝ) :
    HasDerivAt (regTime W η) (regIntegrand W η x)⁻¹ x := by
  have hcont : Continuous (fun τ ↦ (regIntegrand W η τ)⁻¹) :=
    (continuous_regIntegrand hW η).inv₀ (fun τ ↦ (regIntegrand_pos hW hη τ).ne')
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (1 / 2) x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

private lemma contDiff_regTime {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ 1 (regTime W η) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_regTime hW hη x).differentiableAt, ?_⟩
  have hderiv : deriv (regTime W η) = fun x ↦ (regIntegrand W η x)⁻¹ :=
    funext fun x ↦ (hasDerivAt_regTime hW hη x).deriv
  rw [hderiv]
  exact (continuous_regIntegrand hW η).inv₀ (fun τ ↦ (regIntegrand_pos hW hη τ).ne')

private lemma strictMono_regTime {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ} (hη : 0 < η) :
    StrictMono (regTime W η) := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_regTime hW hη x).deriv]
  exact inv_pos.mpr (regIntegrand_pos hW hη x)

private lemma regTime_half (W : ℝ → ℝ) (η : ℝ) : regTime W η (1 / 2) = 0 :=
  intervalIntegral.integral_same

private lemma abs_regTime_le {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ} (hη : 0 < η) (x : ℝ) :
    |regTime W η x| ≤ η⁻¹ * |x - 1 / 2| := by
  have hbound : ∀ τ ∈ uIoc (1 / 2 : ℝ) x, ‖(regIntegrand W η τ)⁻¹‖ ≤ η⁻¹ := by
    intro τ _
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (regIntegrand_pos hW hη τ))]
    exact inv_anti₀ hη (le_regIntegrand hW hη τ)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs] at hle
  simpa [regTime, mul_comm] using hle

/-- Local inverse `φ_η` of `regTime W η` on `[regTime W η (-1), regTime W η 2]`. -/
def regProfile (W : ℝ → ℝ) (η s : ℝ) : ℝ := by
  classical
  exact if h : ∃ x ∈ Icc (-1 : ℝ) 2, regTime W η x = s then
    h.choose
  else if s < regTime W η (-1) then
    -1
  else
    2

private lemma regProfile_regTime {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ} (hη : 0 < η)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 2) :
    regProfile W η (regTime W η x) = x := by
  classical
  have hex : ∃ y ∈ Icc (-1 : ℝ) 2, regTime W η y = regTime W η x := ⟨x, hx, rfl⟩
  unfold regProfile
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (strictMono_regTime hW hη).injective hex.choose_spec.2

private lemma regTime_regProfile {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ} (hη : 0 < η)
    {s : ℝ} (hs : s ∈ Icc (regTime W η (-1)) (regTime W η 2)) :
    regTime W η (regProfile W η s) = s ∧ regProfile W η s ∈ Icc (-1 : ℝ) 2 := by
  classical
  have hex : ∃ x ∈ Icc (-1 : ℝ) 2, regTime W η x = s :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2)
      (contDiff_regTime hW hη).continuous.continuousOn hs
  unfold regProfile
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact ⟨hex.choose_spec.2, hex.choose_spec.1⟩

private lemma hasDerivAt_regProfile {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η : ℝ} (hη : 0 < η)
    {s : ℝ} (hs : s ∈ Ioo (regTime W η (-1)) (regTime W η 2)) :
    HasDerivAt (regProfile W η) (regIntegrand W η (regProfile W η s)) s := by
  obtain ⟨hS_eq, hx_mem⟩ := regTime_regProfile hW hη (Ioo_subset_Icc_self hs)
  set x : ℝ := regProfile W η s
  have hx_open : x ∈ Ioo (-1 : ℝ) 2 := by
    refine ⟨lt_of_le_of_ne hx_mem.1 ?_, lt_of_le_of_ne hx_mem.2 ?_⟩
    · intro h1; rw [← hS_eq, h1] at hs; exact lt_irrefl _ hs.1
    · intro h2; rw [← hS_eq, h2] at hs; exact lt_irrefl _ hs.2
  have hS_strict : HasStrictDerivAt (regTime W η) (regIntegrand W η x)⁻¹ x :=
    ((contDiff_regTime hW hη).hasStrictDerivAt (by simp)).congr_deriv
      (hasDerivAt_regTime hW hη x).deriv
  have hev : ∀ᶠ y in 𝓝 x, regProfile W η (regTime W η y) = y := by
    filter_upwards [Ioo_mem_nhds hx_open.1 hx_open.2] with y hy
    exact regProfile_regTime hW hη (Ioo_subset_Icc_self hy)
  have hinv := hS_strict.to_local_left_inverse
    (inv_ne_zero (regIntegrand_pos hW hη x).ne') hev
  rw [hS_eq, inv_inv] at hinv
  exact hinv.hasDerivAt

private lemma continuous_ite_le {f₁ f₂ : ℝ → ℝ} {y₀ : ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (heq : f₁ y₀ = f₂ y₀) :
    Continuous (fun y ↦ if y ≤ y₀ then f₁ y else f₂ y) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y y₀ with hlt | rfl | hgt
  · have hev : (fun z ↦ if z ≤ y₀ then f₁ z else f₂ z) =ᶠ[𝓝 y] f₁ := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      simp [le_of_lt hz]
    exact hf₁.continuousAt.congr hev.symm
  · have hsup : 𝓝[Iic y] y ⊔ 𝓝[Ici y] y = 𝓝 y := by
      rw [← nhdsWithin_union, Iic_union_Ici, nhdsWithin_univ]
    rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · refine hf₁.continuousWithinAt.mono Iio_subset_Iic_self |>.congr (fun z hz ↦ ?_) (by simp)
      simp [le_of_lt (show z < y from hz)]
    · refine hf₂.continuousWithinAt.mono Ioi_subset_Ici_self |>.congr
        (fun z hz ↦ ?_) (by simp [heq])
      simp [not_le.mpr (show y < z from hz)]
  · have hev : (fun z ↦ if z ≤ y₀ then f₁ z else f₂ z) =ᶠ[𝓝 y] f₂ := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      simp [not_le.mpr hz]
    exact hf₂.continuousAt.congr hev.symm

private lemma hasDerivAt_ite_le {f₁ f₂ : ℝ → ℝ} {d y₀ : ℝ}
    (hf₁ : HasDerivAt f₁ d y₀) (hf₂ : HasDerivAt f₂ d y₀) (heq : f₁ y₀ = f₂ y₀) :
    HasDerivAt (fun y ↦ if y ≤ y₀ then f₁ y else f₂ y) d y₀ := by
  have hsup : 𝓝[Iio y₀] y₀ ⊔ 𝓝[Ioi y₀] y₀ = 𝓝[≠] y₀ := by
    rw [← nhdsWithin_union, Iio_union_Ioi]
  rw [hasDerivAt_iff_tendsto_slope, ← hsup]
  refine Tendsto.sup ?_ ?_
  · have h1 := (hasDerivAt_iff_tendsto_slope.mp hf₁).mono_left
      (nhdsWithin_mono y₀ (s := Iio y₀) (t := {x | x ≠ y₀}) (fun _ h ↦ ne_of_lt h))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hlt : y < y₀ := hy
    simp [slope_def_field, le_of_lt hlt]
  · have h2 := (hasDerivAt_iff_tendsto_slope.mp hf₂).mono_left
      (nhdsWithin_mono y₀ (s := Ioi y₀) (t := {x | x ≠ y₀}) (fun _ h ↦ ne_of_gt h))
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hgt : y₀ < y := hy
    simp [slope_def_field, not_le.mpr hgt, heq]

/-- Regularized `C¹(ℝ)` transition profile from `δ / 2` to `1 - δ / 2` centered near `0`. -/
def transProfile (W : ℝ → ℝ) (η δ eps y : ℝ) : ℝ :=
  let sL := regTime W η δ
  let sR := regTime W η (1 - δ)
  let yL := eps * sL
  let yR := eps * sR
  let mL := regIntegrand W η δ / eps
  let mR := regIntegrand W η (1 - δ) / eps
  let wL := eps * δ / regIntegrand W η δ
  let wR := eps * δ / regIntegrand W η (1 - δ)
  if y ≤ yL - wL then
    δ / 2
  else if y ≤ yL then
    δ / 2 + (mL / (2 * wL)) * (y - (yL - wL)) ^ 2
  else if y ≤ yR then
    regProfile W η (y / eps)
  else if y ≤ yR + wR then
    (1 - δ / 2) - (mR / (2 * wR)) * ((yR + wR) - y) ^ 2
  else
    1 - δ / 2

/-- Derivative of `transProfile W η δ eps`. -/
def transProfileDeriv (W : ℝ → ℝ) (η δ eps y : ℝ) : ℝ :=
  let sL := regTime W η δ
  let sR := regTime W η (1 - δ)
  let yL := eps * sL
  let yR := eps * sR
  let mL := regIntegrand W η δ / eps
  let mR := regIntegrand W η (1 - δ) / eps
  let wL := eps * δ / regIntegrand W η δ
  let wR := eps * δ / regIntegrand W η (1 - δ)
  if y ≤ yL - wL then
    0
  else if y ≤ yL then
    (mL / wL) * (y - (yL - wL))
  else if y ≤ yR then
    regIntegrand W η (regProfile W η (y / eps)) / eps
  else if y ≤ yR + wR then
    (mR / wR) * ((yR + wR) - y)
  else
    0

/-- Half-width bound `R(η, δ, ε)` outside which `transProfile` equals its constant limits. -/
def transHalfWidth (W : ℝ → ℝ) (η δ eps : ℝ) : ℝ :=
  let sL := regTime W η δ
  let sR := regTime W η (1 - δ)
  let yL := eps * sL
  let yR := eps * sR
  let wL := eps * δ / regIntegrand W η δ
  let wR := eps * δ / regIntegrand W η (1 - δ)
  max (|yL| + wL) (|yR| + wR)

/-- Positivity of the transition half-width `transHalfWidth`. -/
lemma transHalfWidth_pos {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (heps : 0 < eps) :
    0 < transHalfWidth W η δ eps := by
  dsimp [transHalfWidth]
  have hwL : 0 < eps * δ / regIntegrand W η δ :=
    div_pos (mul_pos heps hδ0) (regIntegrand_pos hW hη δ)
  exact lt_of_lt_of_le (by linarith [abs_nonneg (eps * regTime W η δ)]) (le_max_left _ _)

/-- Upper bound on the transition half-width `transHalfWidth`. -/
lemma transHalfWidth_le {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps) :
    transHalfWidth W η δ eps ≤ eps * η⁻¹ * (1 / 2 + δ) := by
  dsimp [transHalfWidth]
  have hsL : |regTime W η δ| ≤ η⁻¹ * (1 / 2) := by
    refine (abs_regTime_le hW hη δ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hη.le)
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hsR : |regTime W η (1 - δ)| ≤ η⁻¹ * (1 / 2) := by
    refine (abs_regTime_le hW hη (1 - δ)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hη.le)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hwL : eps * δ / regIntegrand W η δ ≤ eps * η⁻¹ * δ := by
    rw [div_eq_mul_inv]
    have hinv := inv_anti₀ hη (le_regIntegrand hW hη δ)
    nlinarith [mul_pos heps hδ0]
  have hwR : eps * δ / regIntegrand W η (1 - δ) ≤ eps * η⁻¹ * δ := by
    rw [div_eq_mul_inv]
    have hinv := inv_anti₀ hη (le_regIntegrand hW hη (1 - δ))
    nlinarith [mul_pos heps hδ0]
  refine max_le ?_ ?_
  · rw [abs_mul, abs_of_pos heps]; nlinarith
  · rw [abs_mul, abs_of_pos heps]; nlinarith

private lemma transProfile_params {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps) :
    0 < regIntegrand W η δ / eps ∧
    0 < regIntegrand W η (1 - δ) / eps ∧
    0 < eps * δ / regIntegrand W η δ ∧
    0 < eps * δ / regIntegrand W η (1 - δ) ∧
    (regIntegrand W η δ / eps) * (eps * δ / regIntegrand W η δ) = δ ∧
    (regIntegrand W η (1 - δ) / eps) * (eps * δ / regIntegrand W η (1 - δ)) = δ ∧
    regTime W η (-1) < regTime W η δ ∧
    regTime W η δ < regTime W η (1 - δ) ∧
    regTime W η (1 - δ) < regTime W η 2 := by
  refine ⟨div_pos (regIntegrand_pos hW hη δ) heps,
    div_pos (regIntegrand_pos hW hη (1 - δ)) heps,
    div_pos (mul_pos heps hδ0) (regIntegrand_pos hW hη δ),
    div_pos (mul_pos heps hδ0) (regIntegrand_pos hW hη (1 - δ)),
    by field_simp [heps.ne', (regIntegrand_pos hW hη δ).ne'],
    by field_simp [heps.ne', (regIntegrand_pos hW hη (1 - δ)).ne'],
    strictMono_regTime hW hη (by linarith),
    strictMono_regTime hW hη (by linarith),
    strictMono_regTime hW hη (by linarith)⟩

/-- Pointwise derivative `HasDerivAt` of `transProfile` on `ℝ`. -/
lemma hasDerivAt_transProfile {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps) (y : ℝ) :
    HasDerivAt (transProfile W η δ eps) (transProfileDeriv W η δ eps y) y := by
  obtain ⟨_, _, hwL_pos, hwR_pos, hmLwL, hmRwR, hs_ord⟩ :=
    transProfile_params hW hη hδ0 hδ1 heps
  set sL := regTime W η δ
  set sR := regTime W η (1 - δ)
  set yL := eps * sL
  set yR := eps * sR
  set mL := regIntegrand W η δ / eps
  set mR := regIntegrand W η (1 - δ) / eps
  set wL := eps * δ / regIntegrand W η δ
  set wR := eps * δ / regIntegrand W η (1 - δ)
  have hy_ord : yL - wL < yL ∧ yL < yR ∧ yR < yR + wR :=
    ⟨by linarith, mul_lt_mul_of_pos_left hs_ord.2.1 heps, by linarith⟩
  let f₁ : ℝ → ℝ := fun _ ↦ δ / 2
  let f₂ : ℝ → ℝ := fun z ↦ δ / 2 + (mL / (2 * wL)) * (z - (yL - wL)) ^ 2
  let f₃ : ℝ → ℝ := fun z ↦ regProfile W η (z / eps)
  let f₄ : ℝ → ℝ := fun z ↦ (1 - δ / 2) - (mR / (2 * wR)) * ((yR + wR) - z) ^ 2
  let f₅ : ℝ → ℝ := fun _ ↦ 1 - δ / 2
  let d₁ : ℝ → ℝ := fun _ ↦ 0
  let d₂ : ℝ → ℝ := fun z ↦ (mL / wL) * (z - (yL - wL))
  let d₃ : ℝ → ℝ := fun z ↦ regIntegrand W η (regProfile W η (z / eps)) / eps
  let d₄ : ℝ → ℝ := fun z ↦ (mR / wR) * ((yR + wR) - z)
  let d₅ : ℝ → ℝ := fun _ ↦ 0
  have hd₂ : ∀ z, HasDerivAt f₂ (d₂ z) z := by
    intro z
    have hsub : HasDerivAt (fun x ↦ x - (yL - wL)) 1 z := (hasDerivAt_id z).sub_const _
    have hsq : HasDerivAt (fun x ↦ (x - (yL - wL)) ^ 2)
        ((2 : ℕ) * (z - (yL - wL)) ^ (2 - 1) * 1) z := hsub.pow 2
    convert (hsq.const_mul (mL / (2 * wL))).const_add (δ / 2) using 1
    dsimp [d₂]; field_simp [hwL_pos.ne']
  have hd₄ : ∀ z, HasDerivAt f₄ (d₄ z) z := by
    intro z
    have hsub : HasDerivAt (fun x ↦ (yR + wR) - x) (0 - 1) z :=
      (hasDerivAt_const z _).sub (hasDerivAt_id z)
    have hsq : HasDerivAt (fun x ↦ ((yR + wR) - x) ^ 2)
        ((2 : ℕ) * ((yR + wR) - z) ^ (2 - 1) * (0 - 1)) z := hsub.pow 2
    convert (hasDerivAt_const z (1 - δ / 2)).sub (hsq.const_mul (mR / (2 * wR))) using 1
    dsimp [d₄]; field_simp [hwR_pos.ne']; ring
  have hd₃_mid : ∀ z ∈ Icc yL yR, HasDerivAt f₃ (d₃ z) z := by
    intro z hz
    have hdiv : z / eps ∈ Ioo (regTime W η (-1)) (regTime W η 2) := by
      refine ⟨lt_of_lt_of_le hs_ord.1 ((le_div_iff₀ heps).mpr ?_),
              lt_of_le_of_lt ((div_le_iff₀ heps).mpr ?_) hs_ord.2.2⟩
      · simpa [yL, mul_comm] using hz.1
      · simpa [yR, mul_comm] using hz.2
    have hcomp := (hasDerivAt_regProfile hW hη hdiv).comp z ((hasDerivAt_id z).div_const eps)
    exact hcomp.congr_deriv (by dsimp [d₃]; ring)
  have hj1 : f₁ (yL - wL) = f₂ (yL - wL) := by dsimp [f₁, f₂]; ring
  have hj2 : f₂ yL = f₃ yL := by
    have hphi : f₃ yL = δ := by
      dsimp [f₃, yL]; rw [mul_div_cancel_left₀ _ heps.ne']
      exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
    rw [hphi]; dsimp [f₂]
    have hsq : (yL - (yL - wL)) ^ 2 = wL ^ 2 := by ring
    rw [hsq]
    calc
      δ / 2 + (mL / (2 * wL)) * wL ^ 2 = δ / 2 + (mL * wL) / 2 := by field_simp [hwL_pos.ne']
      _ = δ := by rw [hmLwL]; ring
  have hj3 : f₃ yR = f₄ yR := by
    have hphi : f₃ yR = 1 - δ := by
      dsimp [f₃, yR]; rw [mul_div_cancel_left₀ _ heps.ne']
      exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
    rw [hphi]; dsimp [f₄]
    have hsq : ((yR + wR) - yR) ^ 2 = wR ^ 2 := by ring
    rw [hsq]
    calc
      1 - δ = (1 - δ / 2) - (mR * wR) / 2 := by rw [hmRwR]; ring
      _ = (1 - δ / 2) - (mR / (2 * wR)) * wR ^ 2 := by field_simp [hwR_pos.ne']
  have hj4 : f₄ (yR + wR) = f₅ (yR + wR) := by dsimp [f₄, f₅]; ring
  have hdj1 : d₁ (yL - wL) = d₂ (yL - wL) := by dsimp [d₁, d₂]; ring
  have hdj2 : d₂ yL = d₃ yL := by
    have hphi : regProfile W η (yL / eps) = δ := by
      dsimp [yL]; rw [mul_div_cancel_left₀ _ heps.ne']
      exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
    dsimp [d₂, d₃, mL]; rw [hphi]
    have hsub : yL - (yL - wL) = wL := by ring
    rw [hsub, div_mul_cancel₀ _ hwL_pos.ne']
  have hdj3 : d₃ yR = d₄ yR := by
    have hphi : regProfile W η (yR / eps) = 1 - δ := by
      dsimp [yR]; rw [mul_div_cancel_left₀ _ heps.ne']
      exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
    dsimp [d₃, d₄, mR]; rw [hphi]
    have hsub : (yR + wR) - yR = wR := by ring
    rw [hsub, div_mul_cancel₀ _ hwR_pos.ne']
  have hdj4 : d₄ (yR + wR) = d₅ (yR + wR) := by dsimp [d₄, d₅]; ring
  change HasDerivAt
    (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
      else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z)
    (if y ≤ yL - wL then d₁ y else if y ≤ yL then d₂ y
      else if y ≤ yR then d₃ y else if y ≤ yR + wR then d₄ y else d₅ y) y
  rcases lt_trichotomy y (yL - wL) with h1 | rfl | h1
  · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
        else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 y] f₁ := by
      filter_upwards [Iio_mem_nhds h1] with z hz; simp [le_of_lt hz]
    simp only [le_of_lt h1, ↓reduceIte]
    exact (hasDerivAt_const y (δ / 2)).congr_of_eventuallyEq hev
  · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
        else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 (yL - wL)]
        (fun z ↦ if z ≤ yL - wL then f₁ z else f₂ z) := by
      filter_upwards [Iio_mem_nhds hy_ord.1] with z hz
      by_cases h1 : z ≤ yL - wL
      · simp [h1]
      · simp [h1, hz.le]
    simp only [le_rfl, ↓reduceIte, hdj1]
    exact (hasDerivAt_ite_le ((hasDerivAt_const (yL - wL) (δ / 2)).congr_deriv hdj1)
      (hd₂ (yL - wL)) hj1).congr_of_eventuallyEq hev
  · rcases lt_trichotomy y yL with h2 | rfl | h2
    · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
          else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 y] f₂ := by
        filter_upwards [Ioo_mem_nhds h1 h2] with z hz
        simp [not_le.mpr hz.1, le_of_lt hz.2]
      simp only [not_le.mpr h1, le_of_lt h2, ↓reduceIte]
      exact (hd₂ y).congr_of_eventuallyEq hev
    · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
          else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 yL]
          (fun z ↦ if z ≤ yL then f₂ z else f₃ z) := by
        filter_upwards [Ioo_mem_nhds hy_ord.1 hy_ord.2.1] with z hz
        simp [not_le.mpr hz.1, le_of_lt hz.2]
      simp only [not_le.mpr hy_ord.1, le_rfl, ↓reduceIte, hdj2]
      exact (hasDerivAt_ite_le ((hd₂ yL).congr_deriv hdj2)
        (hd₃_mid yL ⟨le_rfl, hy_ord.2.1.le⟩) hj2).congr_of_eventuallyEq hev
    · rcases lt_trichotomy y yR with h3 | rfl | h3
      · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
            else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 y] f₃ := by
          filter_upwards [Ioo_mem_nhds h2 h3] with z hz
          simp [not_le.mpr (hy_ord.1.trans hz.1), not_le.mpr hz.1, le_of_lt hz.2]
        simp only [not_le.mpr h1, not_le.mpr h2, le_of_lt h3, ↓reduceIte]
        exact (hd₃_mid y ⟨h2.le, h3.le⟩).congr_of_eventuallyEq hev
      · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
            else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 yR]
            (fun z ↦ if z ≤ yR then f₃ z else f₄ z) := by
          filter_upwards [Ioo_mem_nhds hy_ord.2.1 hy_ord.2.2] with z hz
          simp [not_le.mpr (hy_ord.1.trans hz.1), not_le.mpr hz.1, le_of_lt hz.2]
        simp only [not_le.mpr (hy_ord.1.trans hy_ord.2.1), not_le.mpr hy_ord.2.1,
          le_rfl, ↓reduceIte, hdj3]
        exact (hasDerivAt_ite_le ((hd₃_mid yR ⟨hy_ord.2.1.le, le_rfl⟩).congr_deriv hdj3)
          (hd₄ yR) hj3).congr_of_eventuallyEq hev
      · rcases lt_trichotomy y (yR + wR) with h4 | rfl | h4
        · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
              else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 y] f₄ := by
            filter_upwards [Ioo_mem_nhds h3 h4] with z hz
            simp [not_le.mpr (hy_ord.1.trans (hy_ord.2.1.trans hz.1)),
              not_le.mpr (hy_ord.2.1.trans hz.1), not_le.mpr hz.1, le_of_lt hz.2]
          simp only [not_le.mpr h1, not_le.mpr h2, not_le.mpr h3, le_of_lt h4, ↓reduceIte]
          exact (hd₄ y).congr_of_eventuallyEq hev
        · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
              else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 (yR + wR)]
              (fun z ↦ if z ≤ yR + wR then f₄ z else f₅ z) := by
            filter_upwards [Ioi_mem_nhds hy_ord.2.2] with z hz
            simp [not_le.mpr (hy_ord.1.trans (hy_ord.2.1.trans hz)),
              not_le.mpr (hy_ord.2.1.trans hz), not_le.mpr hz]
          simp only [not_le.mpr (hy_ord.1.trans (hy_ord.2.1.trans hy_ord.2.2)),
            not_le.mpr (hy_ord.2.1.trans hy_ord.2.2), not_le.mpr hy_ord.2.2,
            le_rfl, ↓reduceIte, hdj4]
          exact (hasDerivAt_ite_le ((hd₄ (yR + wR)).congr_deriv hdj4)
            (hasDerivAt_const (yR + wR) (1 - δ / 2)) hj4).congr_of_eventuallyEq hev
        · have hev : (fun z ↦ if z ≤ yL - wL then f₁ z else if z ≤ yL then f₂ z
              else if z ≤ yR then f₃ z else if z ≤ yR + wR then f₄ z else f₅ z) =ᶠ[𝓝 y] f₅ := by
            filter_upwards [Ioi_mem_nhds h4] with z hz
            simp [not_le.mpr (hy_ord.1.trans (hy_ord.2.1.trans (hy_ord.2.2.trans hz))),
              not_le.mpr (hy_ord.2.1.trans (hy_ord.2.2.trans hz)),
              not_le.mpr (hy_ord.2.2.trans hz), not_le.mpr hz]
          simp only [not_le.mpr h1, not_le.mpr h2, not_le.mpr h3, not_le.mpr h4, ↓reduceIte]
          exact (hasDerivAt_const y (1 - δ / 2)).congr_of_eventuallyEq hev

/-- Continuity of `transProfileDeriv` on `ℝ`. -/
lemma continuous_transProfileDeriv {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps) :
    Continuous (transProfileDeriv W η δ eps) := by
  obtain ⟨_, _, hwL_pos, hwR_pos, _, _, hs_ord⟩ := transProfile_params hW hη hδ0 hδ1 heps
  set sL := regTime W η δ
  set sR := regTime W η (1 - δ)
  set yL := eps * sL
  set yR := eps * sR
  set mL := regIntegrand W η δ / eps
  set mR := regIntegrand W η (1 - δ) / eps
  set wL := eps * δ / regIntegrand W η δ
  set wR := eps * δ / regIntegrand W η (1 - δ)
  have hy_ord : yL - wL < yL ∧ yL < yR ∧ yR < yR + wR :=
    ⟨by linarith, mul_lt_mul_of_pos_left hs_ord.2.1 heps, by linarith⟩
  let d₁ : ℝ → ℝ := fun _ ↦ 0
  let d₂ : ℝ → ℝ := fun z ↦ (mL / wL) * (z - (yL - wL))
  let d₃ : ℝ → ℝ := fun z ↦ regIntegrand W η (regProfile W η (z / eps)) / eps
  let d₄ : ℝ → ℝ := fun z ↦ (mR / wR) * ((yR + wR) - z)
  let d₅ : ℝ → ℝ := fun _ ↦ 0
  have hd₂_cont : Continuous d₂ := continuous_const.mul (continuous_id.sub continuous_const)
  have hd₄_cont : Continuous d₄ := continuous_const.mul (continuous_const.sub continuous_id)
  have hd₃_cont : ContinuousOn d₃ (Icc yL yR) := by
    intro z hz
    have hdiv : z * eps⁻¹ ∈ Ioo (regTime W η (-1)) (regTime W η 2) := by
      rw [← div_eq_mul_inv]
      refine ⟨lt_of_lt_of_le hs_ord.1 ((le_div_iff₀ heps).mpr ?_),
              lt_of_le_of_lt ((div_le_iff₀ heps).mpr ?_) hs_ord.2.2⟩
      · simpa [yL, mul_comm] using hz.1
      · simpa [yR, mul_comm] using hz.2
    have hdiv_cont : Continuous (fun x : ℝ ↦ x * eps⁻¹) := continuous_id.mul continuous_const
    have hphi_cont : ContinuousAt (fun x : ℝ ↦ regProfile W η (x * eps⁻¹)) z :=
      Filter.Tendsto.comp (g := regProfile W η) (f := fun x : ℝ ↦ x * eps⁻¹)
        (hasDerivAt_regProfile hW hη hdiv).continuousAt hdiv_cont.continuousAt
    have hreg_cont :
        ContinuousAt (fun x : ℝ ↦ regIntegrand W η (regProfile W η (x * eps⁻¹))) z :=
      Filter.Tendsto.comp (g := regIntegrand W η)
        (f := fun x : ℝ ↦ regProfile W η (x * eps⁻¹))
        (continuous_regIntegrand hW η).continuousAt hphi_cont
    have hquot_cont :
        ContinuousAt (fun x : ℝ ↦ regIntegrand W η (regProfile W η (x * eps⁻¹)) * eps⁻¹) z :=
      hreg_cont.mul continuousAt_const
    refine hquot_cont.continuousWithinAt.congr (fun x _ ↦ ?_) ?_
    · dsimp only [d₃]; simp only [div_eq_mul_inv]
    · dsimp only [d₃]; simp only [div_eq_mul_inv]
  have hdj1 : d₁ (yL - wL) = d₂ (yL - wL) := by dsimp [d₁, d₂]; ring
  have hdj2 : d₂ yL = d₃ yL := by
    have hphi : regProfile W η (yL / eps) = δ := by
      dsimp [yL]; rw [mul_div_cancel_left₀ _ heps.ne']
      exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
    dsimp [d₂, d₃, mL]; rw [hphi]
    have hsub : yL - (yL - wL) = wL := by ring
    rw [hsub, div_mul_cancel₀ _ hwL_pos.ne']
  have hdj3 : d₃ yR = d₄ yR := by
    have hphi : regProfile W η (yR / eps) = 1 - δ := by
      dsimp [yR]; rw [mul_div_cancel_left₀ _ heps.ne']
      exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
    dsimp [d₃, d₄, mR]; rw [hphi]
    have hsub : (yR + wR) - yR = wR := by ring
    rw [hsub, div_mul_cancel₀ _ hwR_pos.ne']
  have hdj4 : d₄ (yR + wR) = d₅ (yR + wR) := by dsimp [d₄, d₅]; ring
  let g₄₅ : ℝ → ℝ := fun z ↦ if z ≤ yR + wR then d₄ z else d₅ z
  have hg₄₅ : Continuous g₄₅ := continuous_ite_le hd₄_cont continuous_const hdj4
  let g₃₄₅ : ℝ → ℝ := fun z ↦ if z ≤ yR then d₃ z else g₄₅ z
  have hg₃₄₅ : ContinuousOn g₃₄₅ (Ici yL) := by
    intro z hz
    rcases lt_trichotomy z yR with hlt | rfl | hgt
    · have hev : g₃₄₅ =ᶠ[𝓝[Icc yL yR] z] d₃ := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with w hw
        simp [g₃₄₅, le_of_lt (show w < yR from hw)]
      have hsub : Icc yL yR ∈ 𝓝[Ici yL] z := by
        refine Filter.mem_of_superset (inter_mem_nhdsWithin (Ici yL) (Iio_mem_nhds hlt)) ?_
        rintro w ⟨hw1, hw2⟩; exact ⟨hw1, hw2.le⟩
      refine ((hd₃_cont z ⟨hz, hlt.le⟩).congr_of_eventuallyEq hev ?_).mono_of_mem_nhdsWithin hsub
      simp [g₃₄₅, hlt.le]
    · rw [continuousWithinAt_iff_continuous_left'_right']
      refine ⟨?_, ?_⟩
      · have hleft_d3 : ContinuousWithinAt d₃ (Ici yL ∩ Iio yR) yR :=
          (hd₃_cont yR ⟨hz, le_rfl⟩).mono (fun w hw ↦ ⟨hw.1, hw.2.le⟩)
        refine hleft_d3.congr (fun w hw ↦ ?_) ?_
        · dsimp only [g₃₄₅]; exact ite_eq_left_iff.mpr (fun h ↦ absurd (show w < yR from hw.2).le h)
        · dsimp only [g₃₄₅]; exact ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)
      · refine hg₄₅.continuousWithinAt.mono (inter_subset_right : Ici yL ∩ Ioi yR ⊆ Ioi yR)
          |>.congr (fun w hw ↦ ?_) ?_
        · simp [g₃₄₅, not_le.mpr (show yR < w from hw.2)]
        · dsimp only [g₃₄₅, g₄₅]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [hwR_pos] : yR ≤ yR + wR) h),
            hdj3.symm]
    · have hev : g₃₄₅ =ᶠ[𝓝 z] g₄₅ := by
        filter_upwards [Ioi_mem_nhds hgt] with w hw; simp [g₃₄₅, not_le.mpr hw]
      exact (hg₄₅.continuousAt.congr hev.symm).continuousWithinAt
  let g₂₃₄₅ : ℝ → ℝ := fun z ↦ if z ≤ yL then d₂ z else g₃₄₅ z
  have hg₂₃₄₅ : Continuous g₂₃₄₅ := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases lt_trichotomy z yL with hlt | rfl | hgt
    · have hev : g₂₃₄₅ =ᶠ[𝓝 z] d₂ := by
        filter_upwards [Iio_mem_nhds hlt] with w hw; simp [g₂₃₄₅, le_of_lt hw]
      exact hd₂_cont.continuousAt.congr hev.symm
    · rw [continuousAt_iff_continuous_left'_right']
      refine ⟨?_, ?_⟩
      · exact hd₂_cont.continuousWithinAt.mono Iio_subset_Iic_self |>.congr
          (fun w hw ↦ by simp [g₂₃₄₅, le_of_lt (show w < yL from hw)]) (by simp [g₂₃₄₅])
      · refine (hg₃₄₅ yL le_rfl).mono Ioi_subset_Ici_self |>.congr (fun w hw ↦ ?_) ?_
        · simp [g₂₃₄₅, not_le.mpr (show yL < w from hw)]
        · simp [g₂₃₄₅, g₃₄₅, hy_ord.2.1.le, hdj2]
    · have hev : g₂₃₄₅ =ᶠ[𝓝 z] g₃₄₅ := by
        filter_upwards [Ioi_mem_nhds hgt] with w hw; simp [g₂₃₄₅, not_le.mpr hw]
      exact ((hg₃₄₅.continuousAt (Ici_mem_nhds hgt))).congr hev.symm
  have hdj1_g : (0 : ℝ) = g₂₃₄₅ (yL - wL) := by
    dsimp [g₂₃₄₅]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_ord.1.le h), ← hdj1]
  exact continuous_ite_le continuous_const hg₂₃₄₅ hdj1_g

/-- Continuous differentiability `ContDiff ℝ 1` of the regularized single-layer profile. -/
lemma contDiff_transProfile {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps) :
    ContDiff ℝ 1 (transProfile W η δ eps) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_transProfile hW hη hδ0 hδ1 heps y).differentiableAt, ?_⟩
  have hderiv : deriv (transProfile W η δ eps) = transProfileDeriv W η δ eps :=
    funext fun y ↦ (hasDerivAt_transProfile hW hη hδ0 hδ1 heps y).deriv
  rw [hderiv]
  exact continuous_transProfileDeriv hW hη hδ0 hδ1 heps

/-- Pointwise bounds `δ / 2 ≤ transProfile ≤ 1 - δ / 2`. -/
lemma transProfile_bounds {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps) (y : ℝ) :
    δ / 2 ≤ transProfile W η δ eps y ∧ transProfile W η δ eps y ≤ 1 - δ / 2 := by
  obtain ⟨hmL_pos, hmR_pos, hwL_pos, hwR_pos, hmLwL, hmRwR, _⟩ :=
    transProfile_params hW hη hδ0 hδ1 heps
  set yL := eps * regTime W η δ
  set yR := eps * regTime W η (1 - δ)
  set mL := regIntegrand W η δ / eps
  set mR := regIntegrand W η (1 - δ) / eps
  set wL := eps * δ / regIntegrand W η δ
  set wR := eps * δ / regIntegrand W η (1 - δ)
  unfold transProfile
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact ⟨le_rfl, by linarith⟩
  · have hy_ge : 0 ≤ y - (yL - wL) := by linarith
    have hy_le : y - (yL - wL) ≤ wL := by linarith
    have hsq_nonneg : 0 ≤ (mL / (2 * wL)) * (y - (yL - wL)) ^ 2 := by positivity
    have hsq_le : (mL / (2 * wL)) * (y - (yL - wL)) ^ 2 ≤ δ / 2 := by
      calc
        (mL / (2 * wL)) * (y - (yL - wL)) ^ 2
            ≤ (mL / (2 * wL)) * wL ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_ge hy_le 2) (by positivity)
        _ = (mL * wL) / 2 := by field_simp [hwL_pos.ne']
        _ = δ / 2 := by rw [hmLwL]
    exact ⟨by linarith, by linarith⟩
  · have hs_mem : y / eps ∈ Icc (regTime W η (-1)) (regTime W η 2) := by
      have hsL_ge : regTime W η (-1) ≤ regTime W η δ :=
        (strictMono_regTime hW hη).monotone (by linarith)
      have hsR_le : regTime W η (1 - δ) ≤ regTime W η 2 :=
        (strictMono_regTime hW hη).monotone (by linarith)
      refine ⟨hsL_ge.trans ((le_div_iff₀ heps).mpr ?_),
              ((div_le_iff₀ heps).mpr ?_).trans hsR_le⟩
      · simpa [yL, mul_comm] using not_le.mp h2 |>.le
      · simpa [yR, mul_comm] using h3
    obtain ⟨hS_eq, _⟩ := regTime_regProfile hW hη hs_mem
    have hge_d : δ ≤ regProfile W η (y / eps) := by
      rw [← (strictMono_regTime hW hη).le_iff_le (a := δ) (b := regProfile W η (y / eps)),
        hS_eq]
      exact (le_div_iff₀ heps).mpr (by simpa [yL, mul_comm] using not_le.mp h2 |>.le)
    have hle_d : regProfile W η (y / eps) ≤ 1 - δ := by
      rw [← (strictMono_regTime hW hη).le_iff_le (a := regProfile W η (y / eps)) (b := 1 - δ),
        hS_eq]
      exact (div_le_iff₀ heps).mpr (by simpa [yR, mul_comm] using h3)
    exact ⟨by linarith, by linarith⟩
  · have hy_ge : 0 ≤ (yR + wR) - y := by linarith
    have hy_le : (yR + wR) - y ≤ wR := by linarith
    have hsq_nonneg : 0 ≤ (mR / (2 * wR)) * ((yR + wR) - y) ^ 2 := by positivity
    have hsq_le : (mR / (2 * wR)) * ((yR + wR) - y) ^ 2 ≤ δ / 2 := by
      calc
        (mR / (2 * wR)) * ((yR + wR) - y) ^ 2
            ≤ (mR / (2 * wR)) * wR ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy_ge hy_le 2) (by positivity)
        _ = (mR * wR) / 2 := by field_simp [hwR_pos.ne']
        _ = δ / 2 := by rw [hmRwR]
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩

/-- Constant left plateau value `δ / 2` of `transProfile` for `y ≤ -transHalfWidth`. -/
lemma transProfile_eq_left_of_le {W : ℝ → ℝ} {η δ eps y : ℝ}
    (hy : y ≤ -transHalfWidth W η δ eps) :
    transProfile W η δ eps y = δ / 2 ∧ transProfileDeriv W η δ eps y = 0 := by
  dsimp [transHalfWidth] at hy
  have hle : y ≤ eps * regTime W η δ - eps * δ / regIntegrand W η δ := by
    have h1 := neg_le_neg (le_max_left (|eps * regTime W η δ| + eps * δ / regIntegrand W η δ)
      (|eps * regTime W η (1 - δ)| + eps * δ / regIntegrand W η (1 - δ)))
    have h2 := neg_abs_le (eps * regTime W η δ)
    linarith
  simp [transProfile, transProfileDeriv, hle]

/-- Constant right plateau value `1 - δ / 2` of `transProfile` for `transHalfWidth ≤ y`. -/
lemma transProfile_eq_right_of_ge {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps) {y : ℝ}
    (hy : transHalfWidth W η δ eps ≤ y) :
    transProfile W η δ eps y = 1 - δ / 2 ∧ transProfileDeriv W η δ eps y = 0 := by
  set sL := regTime W η δ
  set sR := regTime W η (1 - δ)
  set yL := eps * sL
  set yR := eps * sR
  set wL := eps * δ / regIntegrand W η δ
  set wR := eps * δ / regIntegrand W η (1 - δ)
  change max (|yL| + wL) (|yR| + wR) ≤ y at hy
  have hwL_pos : 0 < wL := div_pos (mul_pos heps hδ0) (regIntegrand_pos hW hη δ)
  have hwR_pos : 0 < wR := div_pos (mul_pos heps hδ0) (regIntegrand_pos hW hη (1 - δ))
  have hs_lt : sL < sR := strictMono_regTime hW hη (by linarith)
  have hy_ge4 : yR + wR ≤ y := by
    have h1 : |yR| + wR ≤ y := (le_max_right (|yL| + wL) (|yR| + wR)).trans hy
    have h2 : yR ≤ |yR| := le_abs_self yR
    linarith
  have hy_gt3 : yR < y := by linarith
  have hy_gt2 : yL < y := lt_trans (mul_lt_mul_of_pos_left hs_lt heps) hy_gt3
  have hy_gt1 : yL - wL < y := by linarith
  have hn1 : ¬y ≤ yL - wL := not_le.mpr hy_gt1
  have hn2 : ¬y ≤ yL := not_le.mpr hy_gt2
  have hn3 : ¬y ≤ yR := not_le.mpr hy_gt3
  dsimp [transProfile, transProfileDeriv]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hn3),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hn3)]
  split_ifs with h4
  · have hy_eq : y = yR + wR := le_antisymm h4 hy_ge4
    subst hy_eq; refine ⟨by ring, by ring⟩
  · exact ⟨rfl, rfl⟩

/-- Single-layer Modica--Mortola energy upper bound on `[-R, R]`. -/
lemma transProfile_energy_le {W : ℝ → ℝ} (hW : IsStoredEnergy W) {η δ eps : ℝ}
    (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (heps : 0 < eps)
    (hW_small : ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ ∨ 1 - δ ≤ τ → inverseStoredEnergy W τ ≤ eps ^ 2) :
    let R := transHalfWidth W η δ eps
    ∫ y in (-R)..R, ((eps / 2) * (transProfileDeriv W η δ eps y) ^ 2 +
        (1 / eps) * inverseStoredEnergy W (transProfile W η δ eps y)) ≤
      (∫ τ in (0 : ℝ)..1, regIntegrand W η τ) +
        (δ / 2) * (regIntegrand W η δ + regIntegrand W η (1 - δ)) + 2 * R * eps := by
  intro R
  obtain ⟨hmL_pos, hmR_pos, hwL_pos, hwR_pos, hmLwL, hmRwR, hs_ord⟩ :=
    transProfile_params hW hη hδ0 hδ1 heps
  set yL := eps * regTime W η δ
  set yR := eps * regTime W η (1 - δ)
  set mL := regIntegrand W η δ / eps
  set mR := regIntegrand W η (1 - δ) / eps
  set wL := eps * δ / regIntegrand W η δ
  set wR := eps * δ / regIntegrand W η (1 - δ)
  have hs_lt : regTime W η δ < regTime W η (1 - δ) := hs_ord.2.1
  have hy_ord : yL - wL < yL ∧ yL < yR ∧ yR < yR + wR :=
    ⟨by linarith, mul_lt_mul_of_pos_left hs_lt heps, by linarith⟩
  have hR_ge : -R ≤ yL - wL ∧ yR + wR ≤ R := by
    change -max (|yL| + wL) (|yR| + wR) ≤ yL - wL ∧ yR + wR ≤ max (|yL| + wL) (|yR| + wR)
    refine ⟨?_, ?_⟩
    · have h1 := neg_le_neg (le_max_left (|yL| + wL) (|yR| + wR))
      have h2 := neg_abs_le yL
      linarith
    · have h1 := le_max_right (|yL| + wL) (|yR| + wR)
      have h2 := le_abs_self yR
      linarith
  let E : ℝ → ℝ := fun y ↦ (eps / 2) * (transProfileDeriv W η δ eps y) ^ 2 +
    (1 / eps) * inverseStoredEnergy W (transProfile W η δ eps y)
  have hE_cont : Continuous E := by
    refine ((continuous_const.mul ((continuous_transProfileDeriv hW hη hδ0 hδ1 heps).pow 2)).add
      (continuous_const.mul ?_))
    exact (continuousOn_inverseStoredEnergy hW).comp_continuous
      (contDiff_transProfile hW hη hδ0 hδ1 heps).continuous
      (fun y ↦ le_trans (by linarith) (transProfile_bounds hW hη hδ0 hδ1 heps y).1)
  have hsplit1 : (∫ y in (-R)..R, E y) =
      (∫ y in (-R)..(yL - wL), E y) + (∫ y in (yL - wL)..R, E y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hE_cont.intervalIntegrable (-R) (yL - wL))
      (hE_cont.intervalIntegrable (yL - wL) R)).symm
  have hsplit2 : (∫ y in (yL - wL)..R, E y) =
      (∫ y in (yL - wL)..yL, E y) + (∫ y in yL..R, E y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hE_cont.intervalIntegrable (yL - wL) yL)
      (hE_cont.intervalIntegrable yL R)).symm
  have hsplit3 : (∫ y in yL..R, E y) =
      (∫ y in yL..yR, E y) + (∫ y in yR..R, E y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hE_cont.intervalIntegrable yL yR)
      (hE_cont.intervalIntegrable yR R)).symm
  have hsplit4 : (∫ y in yR..R, E y) =
      (∫ y in yR..(yR + wR), E y) + (∫ y in (yR + wR)..R, E y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hE_cont.intervalIntegrable yR (yR + wR))
      (hE_cont.intervalIntegrable (yR + wR) R)).symm
  have hpiece1 : ∫ y in (-R)..(yL - wL), E y ≤ ((yL - wL) - (-R)) * eps := by
    refine (intervalIntegral.integral_mono_on (μ := volume) hR_ge.1
      (hE_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := eps)) fun y hy ↦ ?_).trans_eq
      (by simp [smul_eq_mul])
    have hd0 : transProfileDeriv W η δ eps y = 0 := by
      dsimp only [transProfileDeriv]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)
    have hu_eq : transProfile W η δ eps y = δ / 2 := by
      dsimp only [transProfile]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)
    have hW_le := hW_small (δ / 2) ⟨by linarith, by linarith⟩ (Or.inl (by linarith))
    dsimp [E]; rw [hd0, hu_eq]
    have hdiv : (1 / eps) * inverseStoredEnergy W (δ / 2) ≤ eps := by
      calc
        (1 / eps) * inverseStoredEnergy W (δ / 2) ≤ (1 / eps) * eps ^ 2 :=
          mul_le_mul_of_nonneg_left hW_le (by positivity)
        _ = eps := by field_simp [heps.ne']
    linarith
  have hpiece5 : ∫ y in (yR + wR)..R, E y ≤ (R - (yR + wR)) * eps := by
    refine (intervalIntegral.integral_mono_on (μ := volume) hR_ge.2
      (hE_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := eps)) fun y hy ↦ ?_).trans_eq
      (by simp [smul_eq_mul])
    have hn1 : ¬y ≤ yL - wL :=
      not_le.mpr (hy_ord.1.trans (hy_ord.2.1.trans (hy_ord.2.2.trans_le hy.1)))
    have hn2 : ¬y ≤ yL := not_le.mpr (hy_ord.2.1.trans (hy_ord.2.2.trans_le hy.1))
    have hn3 : ¬y ≤ yR := not_le.mpr (hy_ord.2.2.trans_le hy.1)
    by_cases heq : y = yR + wR
    · subst heq
      have hd0 : transProfileDeriv W η δ eps (yR + wR) = 0 := by
        dsimp only [transProfileDeriv]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn3),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
        ring
      have hu_eq : transProfile W η δ eps (yR + wR) = 1 - δ / 2 := by
        dsimp only [transProfile]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn3),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
        ring
      have hW_le := hW_small (1 - δ / 2) ⟨by linarith, by linarith⟩ (Or.inr (by linarith))
      dsimp [E]; rw [hd0, hu_eq]
      have hdiv : (1 / eps) * inverseStoredEnergy W (1 - δ / 2) ≤ eps := by
        calc
          (1 / eps) * inverseStoredEnergy W (1 - δ / 2) ≤ (1 / eps) * eps ^ 2 :=
            mul_le_mul_of_nonneg_left hW_le (by positivity)
          _ = eps := by field_simp [heps.ne']
      linarith
    · have hgt4 : yR + wR < y := lt_of_le_of_ne hy.1 (Ne.symm heq)
      have hn4 : ¬y ≤ yR + wR := not_le.mpr hgt4
      have hd0 : transProfileDeriv W η δ eps y = 0 := by
        dsimp only [transProfileDeriv]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn3),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn4)]
      have hu_eq : transProfile W η δ eps y = 1 - δ / 2 := by
        dsimp only [transProfile]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn3),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn4)]
      have hW_le := hW_small (1 - δ / 2) ⟨by linarith, by linarith⟩ (Or.inr (by linarith))
      dsimp [E]; rw [hd0, hu_eq]
      have hdiv : (1 / eps) * inverseStoredEnergy W (1 - δ / 2) ≤ eps := by
        calc
          (1 / eps) * inverseStoredEnergy W (1 - δ / 2) ≤ (1 / eps) * eps ^ 2 :=
            mul_le_mul_of_nonneg_left hW_le (by positivity)
          _ = eps := by field_simp [heps.ne']
      linarith
  have hpiece2 : ∫ y in (yL - wL)..yL, E y ≤
      (δ / 2) * regIntegrand W η δ + (yL - (yL - wL)) * eps := by
    refine (intervalIntegral.integral_mono_on (μ := volume) hy_ord.1.le
      (hE_cont.intervalIntegrable _ _) intervalIntegrable_const fun y hy ↦ ?_).trans_eq
      (by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          mul_div_cancel₀ _ (by linarith : yL - (yL - wL) ≠ 0)])
    have hbnd := transProfile_bounds hW hη hδ0 hδ1 heps y
    have hu_le_d : transProfile W η δ eps y ≤ δ := by
      by_cases h1 : y ≤ yL - wL
      · dsimp only [transProfile]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        linarith
      · dsimp only [transProfile]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
        have hdiff_nonneg : 0 ≤ y - (yL - wL) := sub_nonneg.mpr hy.1
        have hdiff_le : y - (yL - wL) ≤ wL := by linarith [hy.2]
        have hsq_le : (mL / (2 * wL)) * (y - (yL - wL)) ^ 2 ≤ δ / 2 := by
          calc
            (mL / (2 * wL)) * (y - (yL - wL)) ^ 2
                ≤ (mL / (2 * wL)) * wL ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hdiff_nonneg hdiff_le 2) (by positivity)
            _ = (mL * wL) / 2 := by field_simp [hwL_pos.ne']
            _ = δ / 2 := by rw [hmLwL]
        linarith
    have hd_sq : (transProfileDeriv W η δ eps y) ^ 2 ≤ mL ^ 2 := by
      by_cases h1 : y ≤ yL - wL
      · dsimp only [transProfileDeriv]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
        have hz : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [hz]; positivity
      · dsimp only [transProfileDeriv]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
        have hdiff_nonneg : 0 ≤ y - (yL - wL) := sub_nonneg.mpr hy.1
        have hdiff_le : y - (yL - wL) ≤ wL := by linarith [hy.2]
        have h0 : 0 ≤ (mL / wL) * (y - (yL - wL)) := by positivity
        have hle : (mL / wL) * (y - (yL - wL)) ≤ mL := by
          calc
            (mL / wL) * (y - (yL - wL)) ≤ (mL / wL) * wL :=
              mul_le_mul_of_nonneg_left hdiff_le (by positivity)
            _ = mL := div_mul_cancel₀ _ hwL_pos.ne'
        exact pow_le_pow_left₀ h0 hle 2
    have hW_le := hW_small (transProfile W η δ eps y)
      ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩ (Or.inl hu_le_d)
    have hkin : (eps / 2) * (transProfileDeriv W η δ eps y) ^ 2 ≤
        ((δ / 2) * regIntegrand W η δ) / (yL - (yL - wL)) := by
      have hsub : yL - (yL - wL) = wL := by ring
      rw [hsub]
      calc
        (eps / 2) * (transProfileDeriv W η δ eps y) ^ 2
            ≤ (eps / 2) * mL ^ 2 := mul_le_mul_of_nonneg_left hd_sq (by positivity)
        _ = ((δ / 2) * regIntegrand W η δ) / wL := by
              dsimp [mL, wL]; field_simp [heps.ne', (regIntegrand_pos hW hη δ).ne']
    have hpot : (1 / eps) * inverseStoredEnergy W (transProfile W η δ eps y) ≤ eps := by
      calc
        (1 / eps) * inverseStoredEnergy W (transProfile W η δ eps y)
            ≤ (1 / eps) * eps ^ 2 := mul_le_mul_of_nonneg_left hW_le (by positivity)
        _ = eps := by field_simp [heps.ne']
    dsimp [E]
    have hdiv_add : ((δ / 2) * regIntegrand W η δ) / (yL - (yL - wL)) + eps =
        ((δ / 2) * regIntegrand W η δ + (yL - (yL - wL)) * eps) / (yL - (yL - wL)) := by
      have hne : yL - (yL - wL) ≠ 0 := by linarith
      field_simp [hne]
    exact (add_le_add hkin hpot).trans_eq hdiv_add
  have hpiece4 : ∫ y in yR..(yR + wR), E y ≤
      (δ / 2) * regIntegrand W η (1 - δ) + ((yR + wR) - yR) * eps := by
    refine (intervalIntegral.integral_mono_on (μ := volume) hy_ord.2.2.le
      (hE_cont.intervalIntegrable _ _) intervalIntegrable_const fun y hy ↦ ?_).trans_eq
      (by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          mul_div_cancel₀ _ (by linarith : (yR + wR) - yR ≠ 0)])
    have hbnd := transProfile_bounds hW hη hδ0 hδ1 heps y
    have hu_ge_d : 1 - δ ≤ transProfile W η δ eps y := by
      by_cases h3 : y ≤ yR
      · have hy_eq : y = yR := le_antisymm h3 hy.1
        subst hy_eq
        have hn1 : ¬yR ≤ yL - wL := not_le.mpr (hy_ord.1.trans hy_ord.2.1)
        have hn2 : ¬yR ≤ yL := not_le.mpr hy_ord.2.1
        dsimp only [transProfile]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
        have hphi : regProfile W η (yR / eps) = 1 - δ := by
          dsimp [yR]; rw [mul_div_cancel_left₀ _ heps.ne']
          exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
        rw [hphi]
      · have hn1 : ¬y ≤ yL - wL := not_le.mpr (hy_ord.1.trans (hy_ord.2.1.trans (not_le.mp h3)))
        have hn2 : ¬y ≤ yL := not_le.mpr (hy_ord.2.1.trans (not_le.mp h3))
        dsimp only [transProfile]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
        have hdiff_nonneg : 0 ≤ (yR + wR) - y := sub_nonneg.mpr hy.2
        have hdiff_le : (yR + wR) - y ≤ wR := by linarith
        have hsq_le : (mR / (2 * wR)) * ((yR + wR) - y) ^ 2 ≤ δ / 2 := by
          calc
            (mR / (2 * wR)) * ((yR + wR) - y) ^ 2
                ≤ (mR / (2 * wR)) * wR ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hdiff_nonneg hdiff_le 2) (by positivity)
            _ = (mR * wR) / 2 := by field_simp [hwR_pos.ne']
            _ = δ / 2 := by rw [hmRwR]
        linarith
    have hd_sq : (transProfileDeriv W η δ eps y) ^ 2 ≤ mR ^ 2 := by
      by_cases h3 : y ≤ yR
      · have hy_eq : y = yR := le_antisymm h3 hy.1
        subst hy_eq
        have hn1 : ¬yR ≤ yL - wL := not_le.mpr (hy_ord.1.trans hy_ord.2.1)
        have hn2 : ¬yR ≤ yL := not_le.mpr hy_ord.2.1
        dsimp only [transProfileDeriv]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
        have hphi : regProfile W η (yR / eps) = 1 - δ := by
          dsimp [yR]; rw [mul_div_cancel_left₀ _ heps.ne']
          exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
        rw [hphi]
      · have hn1 : ¬y ≤ yL - wL := not_le.mpr (hy_ord.1.trans (hy_ord.2.1.trans (not_le.mp h3)))
        have hn2 : ¬y ≤ yL := not_le.mpr (hy_ord.2.1.trans (not_le.mp h3))
        dsimp only [transProfileDeriv]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h3),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
        have hdiff_nonneg : 0 ≤ (yR + wR) - y := sub_nonneg.mpr hy.2
        have h0 : 0 ≤ (mR / wR) * ((yR + wR) - y) := by positivity
        have hle : (mR / wR) * ((yR + wR) - y) ≤ mR := by
          calc
            (mR / wR) * ((yR + wR) - y) ≤ (mR / wR) * wR :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = mR := div_mul_cancel₀ _ hwR_pos.ne'
        exact pow_le_pow_left₀ h0 hle 2
    have hW_le := hW_small (transProfile W η δ eps y)
      ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩ (Or.inr hu_ge_d)
    have hkin : (eps / 2) * (transProfileDeriv W η δ eps y) ^ 2 ≤
        ((δ / 2) * regIntegrand W η (1 - δ)) / ((yR + wR) - yR) := by
      have hsub : (yR + wR) - yR = wR := by ring
      rw [hsub]
      calc
        (eps / 2) * (transProfileDeriv W η δ eps y) ^ 2
            ≤ (eps / 2) * mR ^ 2 := mul_le_mul_of_nonneg_left hd_sq (by positivity)
        _ = ((δ / 2) * regIntegrand W η (1 - δ)) / wR := by
              dsimp [mR, wR]; field_simp [heps.ne', (regIntegrand_pos hW hη (1 - δ)).ne']
    have hpot : (1 / eps) * inverseStoredEnergy W (transProfile W η δ eps y) ≤ eps := by
      calc
        (1 / eps) * inverseStoredEnergy W (transProfile W η δ eps y)
            ≤ (1 / eps) * eps ^ 2 := mul_le_mul_of_nonneg_left hW_le (by positivity)
        _ = eps := by field_simp [heps.ne']
    dsimp [E]
    have hdiv_add : ((δ / 2) * regIntegrand W η (1 - δ)) / ((yR + wR) - yR) + eps =
        ((δ / 2) * regIntegrand W η (1 - δ) + ((yR + wR) - yR) * eps) / ((yR + wR) - yR) := by
      have hne : (yR + wR) - yR ≠ 0 := by linarith
      field_simp [hne]
    exact (add_le_add hkin hpot).trans_eq hdiv_add
  have hpiece3 : ∫ y in yL..yR, E y ≤ ∫ τ in (0 : ℝ)..1, regIntegrand W η τ := by
    have hpt_le : ∫ y in yL..yR, E y ≤
        ∫ y in yL..yR, regIntegrand W η (transProfile W η δ eps y) *
          transProfileDeriv W η δ eps y := by
      refine intervalIntegral.integral_mono_on (μ := volume) hy_ord.2.1.le
        (hE_cont.intervalIntegrable _ _)
        (((continuous_regIntegrand hW η).comp
          (contDiff_transProfile hW hη hδ0 hδ1 heps).continuous).mul
          (continuous_transProfileDeriv hW hη hδ0 hδ1 heps) |>.intervalIntegrable _ _)
        fun y hy ↦ ?_
      have hbnd := transProfile_bounds hW hη hδ0 hδ1 heps y
      have h0_le : 0 ≤ transProfile W η δ eps y := by linarith [hbnd.1]
      have hd_eq : transProfileDeriv W η δ eps y =
          regIntegrand W η (transProfile W η δ eps y) / eps := by
        by_cases heq : y = yL
        · subst heq
          have hn1 : ¬yL ≤ yL - wL := not_le.mpr hy_ord.1
          dsimp [transProfile, transProfileDeriv]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
            ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
            ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
          have hsub : yL - (yL - wL) = wL := by ring
          rw [hsub]
          have hval : δ / 2 + (mL / (2 * wL)) * wL ^ 2 = δ := by
            calc
              δ / 2 + (mL / (2 * wL)) * wL ^ 2 = δ / 2 + (mL * wL) / 2 := by
                field_simp [hwL_pos.ne']
              _ = δ := by rw [hmLwL]; ring
          have hder : (mL / wL) * wL = regIntegrand W η δ / eps := by
            rw [div_mul_cancel₀ _ hwL_pos.ne']
          rw [hval, hder]
        · have hgt2 : yL < y := lt_of_le_of_ne hy.1 (Ne.symm heq)
          have hn1 : ¬y ≤ yL - wL := not_le.mpr (hy_ord.1.trans hgt2)
          have hn2 : ¬y ≤ yL := not_le.mpr hgt2
          dsimp [transProfile, transProfileDeriv]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
            ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
            ite_eq_left_iff.mpr (fun h ↦ absurd hy.2 h)]
      have hsq_id : (regIntegrand W η (transProfile W η δ eps y)) ^ 2 =
          2 * inverseStoredEnergy W (transProfile W η δ eps y) + η ^ 2 := by
        unfold regIntegrand
        rw [max_eq_left h0_le, Real.sq_sqrt]
        have hW0 := inverseStoredEnergy_nonneg hW (transProfile W η δ eps y)
        linarith [sq_pos_of_pos hη]
      dsimp [E]; rw [hd_eq]
      calc
        (eps / 2) * (regIntegrand W η (transProfile W η δ eps y) / eps) ^ 2 +
            (1 / eps) * inverseStoredEnergy W (transProfile W η δ eps y)
            = (2 * inverseStoredEnergy W (transProfile W η δ eps y) +
                (regIntegrand W η (transProfile W η δ eps y)) ^ 2) / (2 * eps) := by
              field_simp [heps.ne']; ring
        _ = (4 * inverseStoredEnergy W (transProfile W η δ eps y) + η ^ 2) / (2 * eps) := by
              rw [hsq_id]; ring
        _ ≤ (4 * inverseStoredEnergy W (transProfile W η δ eps y) + 2 * η ^ 2) / (2 * eps) := by
              refine div_le_div_of_nonneg_right ?_ (by positivity)
              linarith [sq_pos_of_pos hη]
        _ = (2 * inverseStoredEnergy W (transProfile W η δ eps y) + η ^ 2) / eps := by ring
        _ = (regIntegrand W η (transProfile W η δ eps y)) ^ 2 / eps := by rw [hsq_id]
        _ = regIntegrand W η (transProfile W η δ eps y) *
              (regIntegrand W η (transProfile W η δ eps y) / eps) := by ring
    have hcov := intervalIntegral.integral_comp_mul_deriv (a := yL) (b := yR)
      (fun y _ ↦ hasDerivAt_transProfile hW hη hδ0 hδ1 heps y)
      (continuous_transProfileDeriv hW hη hδ0 hδ1 heps).continuousOn
      (continuous_regIntegrand hW η)
    have huL : transProfile W η δ eps yL = δ := by
      have hn1 : ¬yL ≤ yL - wL := not_le.mpr hy_ord.1
      dsimp only [transProfile]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      have hsub : yL - (yL - wL) = wL := by ring
      rw [hsub]
      calc
        δ / 2 + (mL / (2 * wL)) * wL ^ 2 = δ / 2 + (mL * wL) / 2 := by field_simp [hwL_pos.ne']
        _ = δ := by rw [hmLwL]; ring
    have huR : transProfile W η δ eps yR = 1 - δ := by
      have hn1 : ¬yR ≤ yL - wL := not_le.mpr (hy_ord.1.trans hy_ord.2.1)
      have hn2 : ¬yR ≤ yL := not_le.mpr hy_ord.2.1
      dsimp only [transProfile]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      dsimp [yR]; rw [mul_div_cancel_left₀ _ heps.ne']
      exact regProfile_regTime hW hη ⟨by linarith, by linarith⟩
    dsimp only [Function.comp_def] at hcov
    rw [hcov, huL, huR] at hpt_le
    refine hpt_le.trans ?_
    have hs1 : (∫ τ in (0 : ℝ)..δ, regIntegrand W η τ) +
        (∫ τ in δ..1, regIntegrand W η τ) = ∫ τ in (0 : ℝ)..1, regIntegrand W η τ :=
      intervalIntegral.integral_add_adjacent_intervals
        ((continuous_regIntegrand hW η).intervalIntegrable 0 δ)
        ((continuous_regIntegrand hW η).intervalIntegrable δ 1)
    have hs2 : (∫ τ in δ..(1 - δ), regIntegrand W η τ) +
        (∫ τ in (1 - δ)..1, regIntegrand W η τ) = ∫ τ in δ..1, regIntegrand W η τ :=
      intervalIntegral.integral_add_adjacent_intervals
        ((continuous_regIntegrand hW η).intervalIntegrable δ (1 - δ))
        ((continuous_regIntegrand hW η).intervalIntegrable (1 - δ) 1)
    have hnonneg1 : 0 ≤ ∫ τ in (0 : ℝ)..δ, regIntegrand W η τ :=
      intervalIntegral.integral_nonneg (by linarith) (fun τ _ ↦ (regIntegrand_pos hW hη τ).le)
    have hnonneg2 : 0 ≤ ∫ τ in (1 - δ)..1, regIntegrand W η τ :=
      intervalIntegral.integral_nonneg (by linarith) (fun τ _ ↦ (regIntegrand_pos hW hη τ).le)
    linarith
  have hsum_len : ((yL - wL) - (-R)) + (yL - (yL - wL)) +
      ((yR + wR) - yR) + (R - (yR + wR)) ≤ 2 * R := by
    have : 0 ≤ yR - yL := sub_nonneg.mpr hy_ord.2.1.le
    linarith
  have hmul_len : ((yL - wL) - (-R)) * eps + (yL - (yL - wL)) * eps +
      ((yR + wR) - yR) * eps + (R - (yR + wR)) * eps ≤ 2 * R * eps := by
    have hmul := mul_le_mul_of_nonneg_right hsum_len heps.le
    linarith
  dsimp [E] at hsplit1 hsplit2 hsplit3 hsplit4 hpiece1 hpiece2 hpiece3 hpiece4 hpiece5
  linarith

end Papers.arxiv_2403_00838
