module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandan Maiti, Bhargava Rama Chilukuri, "An
   areal continuum model for mixed traffic", arXiv:2408.02353, https://arxiv.org/abs/2408.02353v1,
   DOI: https://doi.org/10.1016/j.physa.2026.131465. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Areal Continuum Conservation Law and Generalized Edie Areal Variables

This module formalizes the macroscopic vehicle-area conservation law and generalized Edie areal
traffic state variables from Section 2.1.1 and Section 2.1.2 of Nandan Maiti and Bhargava Rama
Chilukuri, *An areal continuum model for mixed traffic* (`arXiv:2408.02353v1`).

## Main declarations

* `entryBoundaryArealDensity`, `exitBoundaryArealDensity`, `entryBoundaryArealFlow`,
  `exitBoundaryArealFlow`, `area_conservation_box_iff_divided`,
  `area_conservation_box_iff_boundary_rates`, `area_conservation_box_iff_forward_diff`: boundary
  areal densities/flows and control-volume conservation equivalences.
* `IsClassicalArealContinuumSolution`, `isClassicalArealContinuumSolution_constitutive_zero_iff`,
  `tendsto_finite_diff_areal_continuum`, `integral_box_areal_continuum`: classical areal continuum
  PDE, bridge to `TauCeti.PDE.IsClassicalConservationSolution`, finite-difference limit, and
  integral box balance.
* `meanVehicleArea`, `edieArealFlow`, `edieArealDensity`, `arealSpeed`,
  `entryBoundaryArealFlow_eq_edieArealFlow`, `entryBoundaryArealDensity_eq_edieArealDensity`,
  `arealSpeed_edie_eq_spaceMeanSpeed`: generalized Edie areal variables and space-mean speed.
* `spatialPlatoonRegion`, `spatialPlatoonVolume`, `volume_spatialPlatoonRegion_ne_top`,
  `toReal_volume_spatialPlatoonRegion`, `spatialPlatoonArealFlow`, `spatialPlatoonArealDensity`,
  `spatialPlatoonArealFlow_ne_of_intermediate_ne`,
  `tendsto_spatialPlatoonArealFlow_short_distance`,
  `tendsto_spatialPlatoonArealDensity_short_distance`: genuine 3D Lebesgue volume, intermediate
  vehicle sensitivity, and short-distance limits over road length $X$.
* `temporalPlatoonRegion`, `temporalPlatoonVolume`, `printedTemporalPlatoonVolume`,
  `volume_temporalPlatoonRegion_ne_top`, `toReal_volume_temporalPlatoonRegion`,
  `printedTemporalPlatoonVolume_eq_iff`, `printedTemporalPlatoonVolume_ne_volume_highway`,
  `temporalPlatoonArealFlow`, `temporalPlatoonArealDensity`,
  `tendsto_temporalPlatoonArealFlow_short_time`,
  `tendsto_temporalPlatoonArealDensity_short_time`: genuine 3D Lebesgue volume, dimensional
  discrepancy analysis, and short-time limits over duration $T$.

## Source correspondence

- Staged source: `arXiv:2408.02353v1` (`cas-refs.tex`, lines 90–199).
- `\label{eq:litdiff}`, `\eqref{eq:cnt_eqn0}`–`\eqref{eq:cnt_eqn3}`:
  `entryBoundaryArealDensity`, `exitBoundaryArealDensity`, `entryBoundaryArealFlow`,
  `exitBoundaryArealFlow`, `area_conservation_box_iff_divided`,
  `area_conservation_box_iff_boundary_rates`, `area_conservation_box_iff_forward_diff`.
- `\eqref{eq:final_cont}`: `IsClassicalArealContinuumSolution`,
  `isClassicalArealContinuumSolution_constitutive_zero_iff`,
  `tendsto_finite_diff_areal_continuum`, `integral_box_areal_continuum`.
- `\eqref{eq:qa}`, `\eqref{eq:ka}`, `\eqref{eq:va}`: `meanVehicleArea`, `edieArealFlow`,
  `edieArealDensity`, `arealSpeed`, `entryBoundaryArealFlow_eq_edieArealFlow`,
  `entryBoundaryArealDensity_eq_edieArealDensity`, `arealSpeed_edie_eq_spaceMeanSpeed`.
- `\eqref{eq:ed_vol}`, `\eqref{eq:ed_q}`, `\eqref{eq:ed_kka}`: `spatialPlatoonRegion`,
  `spatialPlatoonVolume`, `volume_spatialPlatoonRegion_ne_top`,
  `toReal_volume_spatialPlatoonRegion`, `spatialPlatoonArealFlow`, `spatialPlatoonArealDensity`,
  `spatialPlatoonArealFlow_ne_of_intermediate_ne`,
  `tendsto_spatialPlatoonArealFlow_short_distance`,
  `tendsto_spatialPlatoonArealDensity_short_distance`.
- `\eqref{eq:ed_vol1}`: `temporalPlatoonRegion`, `temporalPlatoonVolume`,
  `printedTemporalPlatoonVolume`, `volume_temporalPlatoonRegion_ne_top`,
  `toReal_volume_temporalPlatoonRegion`, `printedTemporalPlatoonVolume_eq_iff`,
  `printedTemporalPlatoonVolume_ne_volume_highway`, `temporalPlatoonArealFlow`,
  `temporalPlatoonArealDensity`, `tendsto_temporalPlatoonArealFlow_short_time`,
  `tendsto_temporalPlatoonArealDensity_short_time`.

## Formalization Notes

- Statement discrepancy in `\eqref{eq:ed_vol1}` (dimensional discrepancy in the temporal platoon
  volume formula): for a platoon observed over $[0, T]$ within a road section of length $X$ and
  width $W$ with trailing and leading boundary speeds $v_N$ and $v_0$, three-dimensional Lebesgue
  integration yields `temporalPlatoonVolume T X W v0 vN = T * X * W - T ^ 2 * W / 2 * (v0 + vN)`,
  whereas `\eqref{eq:ed_vol1}` prints
  `printedTemporalPlatoonVolume T X W v0 vN = T * X * W - T ^ 2 * W / 2 * (1 / v0 + 1 / vN)` by
  retaining the reciprocal-speed factor from `\eqref{eq:ed_vol}`. For $T, W, v_0, v_N > 0$, the two
  expressions agree iff $v_0 + v_N = 1 / v_0 + 1 / v_N$ (equivalently $v_0 v_N = 1$), disagree on
  six-lane highway values ($W = 10.5\,\mathrm{m}$, $X = 100\,\mathrm{m}$, $T = 1\,\mathrm{s}$,
  $v_0 = 15\,\mathrm{m/s}$, $v_N = 10\,\mathrm{m/s}$), and share the same $T \to 0^+$ limit.
-/

public section

noncomputable section

namespace ArealContinuumTraffic

open Set Filter Topology MeasureTheory

/-! ### Space-time-width control-volume vehicle-area conservation -/

/-- Entry-time boundary areal density $k_a^e = (\sum_i e_i) / (\Delta x \, w)$ on a road segment of
length `dx` and width `w` occupied by `n` vehicles with projected areas `e`. -/
def entryBoundaryArealDensity (dx w : ℝ) {n : ℕ} (e : Fin n → ℝ) : ℝ := (∑ i, e i) / (dx * w)
theorem entryBoundaryArealDensity_def (dx w : ℝ) {n : ℕ} (e : Fin n → ℝ) :
    entryBoundaryArealDensity dx w e = (∑ i, e i) / (dx * w) := by rfl
@[simp, grind =] theorem entryBoundaryArealDensity_zero (dx w : ℝ) (n : ℕ) :
    entryBoundaryArealDensity dx w (0 : Fin n → ℝ) = 0 := by simp [entryBoundaryArealDensity_def]
@[simp] theorem entryBoundaryArealDensity_const (dx w : ℝ) (n : ℕ) (a : ℝ) :
    entryBoundaryArealDensity dx w (fun _ : Fin n ↦ a) = (n : ℝ) * a / (dx * w) := by
  simp [entryBoundaryArealDensity_def]
@[simp, grind =] theorem entryBoundaryArealDensity_smul (dx w r : ℝ) {n : ℕ} (e : Fin n → ℝ) :
    entryBoundaryArealDensity dx w (r • e) = r * entryBoundaryArealDensity dx w e := by
  rw [entryBoundaryArealDensity_def, entryBoundaryArealDensity_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp] theorem entryBoundaryArealDensity_const_mul (dx w r : ℝ) {n : ℕ} (e : Fin n → ℝ) :
    entryBoundaryArealDensity dx w (fun i ↦ r * e i) = r * entryBoundaryArealDensity dx w e :=
  entryBoundaryArealDensity_smul dx w r e

/-- Exit-time boundary areal density $k_a^c = (\sum_j c_j) / (\Delta x \, w)$ on a road segment of
length `dx` and width `w` occupied by `p` vehicles with projected areas `c`. -/
def exitBoundaryArealDensity (dx w : ℝ) {p : ℕ} (c : Fin p → ℝ) : ℝ := (∑ j, c j) / (dx * w)
theorem exitBoundaryArealDensity_def (dx w : ℝ) {p : ℕ} (c : Fin p → ℝ) :
    exitBoundaryArealDensity dx w c = (∑ j, c j) / (dx * w) := by rfl
@[simp, grind =] theorem exitBoundaryArealDensity_zero (dx w : ℝ) (p : ℕ) :
    exitBoundaryArealDensity dx w (0 : Fin p → ℝ) = 0 := by simp [exitBoundaryArealDensity_def]
@[simp] theorem exitBoundaryArealDensity_const (dx w : ℝ) (p : ℕ) (a : ℝ) :
    exitBoundaryArealDensity dx w (fun _ : Fin p ↦ a) = (p : ℝ) * a / (dx * w) := by
  simp [exitBoundaryArealDensity_def]
@[simp, grind =] theorem exitBoundaryArealDensity_smul (dx w r : ℝ) {p : ℕ} (c : Fin p → ℝ) :
    exitBoundaryArealDensity dx w (r • c) = r * exitBoundaryArealDensity dx w c := by
  rw [exitBoundaryArealDensity_def, exitBoundaryArealDensity_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp] theorem exitBoundaryArealDensity_const_mul (dx w r : ℝ) {p : ℕ} (c : Fin p → ℝ) :
    exitBoundaryArealDensity dx w (fun j ↦ r * c j) = r * exitBoundaryArealDensity dx w c :=
  exitBoundaryArealDensity_smul dx w r c

/-- Entry-location boundary areal flow $q_a^b = (\sum_i b_i) / (\Delta t \, w)$ across road width
`w` over duration `dt` for `m` entering vehicles with projected areas `b`. -/
def entryBoundaryArealFlow (dt w : ℝ) {m : ℕ} (b : Fin m → ℝ) : ℝ := (∑ i, b i) / (dt * w)
theorem entryBoundaryArealFlow_def (dt w : ℝ) {m : ℕ} (b : Fin m → ℝ) :
    entryBoundaryArealFlow dt w b = (∑ i, b i) / (dt * w) := by rfl
@[simp, grind =] theorem entryBoundaryArealFlow_zero (dt w : ℝ) (m : ℕ) :
    entryBoundaryArealFlow dt w (0 : Fin m → ℝ) = 0 := by simp [entryBoundaryArealFlow_def]
@[simp] theorem entryBoundaryArealFlow_const (dt w : ℝ) (m : ℕ) (a : ℝ) :
    entryBoundaryArealFlow dt w (fun _ : Fin m ↦ a) = (m : ℝ) * a / (dt * w) := by
  simp [entryBoundaryArealFlow_def]
@[simp, grind =] theorem entryBoundaryArealFlow_smul (dt w r : ℝ) {m : ℕ} (b : Fin m → ℝ) :
    entryBoundaryArealFlow dt w (r • b) = r * entryBoundaryArealFlow dt w b := by
  rw [entryBoundaryArealFlow_def, entryBoundaryArealFlow_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp] theorem entryBoundaryArealFlow_const_mul (dt w r : ℝ) {m : ℕ} (b : Fin m → ℝ) :
    entryBoundaryArealFlow dt w (fun i ↦ r * b i) = r * entryBoundaryArealFlow dt w b :=
  entryBoundaryArealFlow_smul dt w r b

/-- Exit-location boundary areal flow $q_a^d = (\sum_j d_j) / (\Delta t \, w)$ across road width `w`
over duration `dt` for `q` exiting vehicles with projected areas `d`. -/
def exitBoundaryArealFlow (dt w : ℝ) {q : ℕ} (d : Fin q → ℝ) : ℝ := (∑ j, d j) / (dt * w)
theorem exitBoundaryArealFlow_def (dt w : ℝ) {q : ℕ} (d : Fin q → ℝ) :
    exitBoundaryArealFlow dt w d = (∑ j, d j) / (dt * w) := by rfl
@[simp, grind =] theorem exitBoundaryArealFlow_zero (dt w : ℝ) (q : ℕ) :
    exitBoundaryArealFlow dt w (0 : Fin q → ℝ) = 0 := by simp [exitBoundaryArealFlow_def]
@[simp] theorem exitBoundaryArealFlow_const (dt w : ℝ) (q : ℕ) (a : ℝ) :
    exitBoundaryArealFlow dt w (fun _ : Fin q ↦ a) = (q : ℝ) * a / (dt * w) := by
  simp [exitBoundaryArealFlow_def]
@[simp, grind =] theorem exitBoundaryArealFlow_smul (dt w r : ℝ) {q : ℕ} (d : Fin q → ℝ) :
    exitBoundaryArealFlow dt w (r • d) = r * exitBoundaryArealFlow dt w d := by
  rw [exitBoundaryArealFlow_def, exitBoundaryArealFlow_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp] theorem exitBoundaryArealFlow_const_mul (dt w r : ℝ) {q : ℕ} (d : Fin q → ℝ) :
    exitBoundaryArealFlow dt w (fun j ↦ r * d j) = r * exitBoundaryArealFlow dt w d :=
  exitBoundaryArealFlow_smul dt w r d

/-- On a space-time-width control volume with `dx ≠ 0`, `dt ≠ 0`, and `w ≠ 0`, total projected
vehicle-area balance with source `δSource` and sink `δSink` is equivalent to the volume-normalized
difference identity obtained on dividing by `dx * dt * w`. -/
theorem area_conservation_box_iff_divided {dx dt w δSource δSink : ℝ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hw : w ≠ 0) {n m p q : ℕ}
    (e : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) (d : Fin q → ℝ) :
    (∑ i, e i) + (∑ i, b i) + δSource = (∑ j, c j) + (∑ j, d j) + δSink ↔
      ((∑ i, e i) - (∑ j, c j)) / (dx * dt * w) =
        -(((∑ i, b i) - (∑ j, d j)) / (dx * dt * w)) +
          (δSink - δSource) / (dx * dt * w) := by
  have hvol : dx * dt * w ≠ 0 := mul_ne_zero (mul_ne_zero hdx hdt) hw
  rw [← neg_div, ← add_div, div_left_inj₀ hvol]
  constructor <;> intro h <;> linarith

/-- On a space-time-width control volume with `dx ≠ 0`, `dt ≠ 0`, and `w ≠ 0`, total projected
vehicle-area balance is equivalent to the boundary rate equation relating entry and exit areal
densities and flows. -/
theorem area_conservation_box_iff_boundary_rates {dx dt w δSource δSink : ℝ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hw : w ≠ 0) {n m p q : ℕ}
    (e : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) (d : Fin q → ℝ) :
    (∑ i, e i) + (∑ i, b i) + δSource = (∑ j, c j) + (∑ j, d j) + δSink ↔
      (entryBoundaryArealDensity dx w e - exitBoundaryArealDensity dx w c) / dt =
        -((entryBoundaryArealFlow dt w b - exitBoundaryArealFlow dt w d) / dx) +
          (δSink - δSource) / (dx * dt * w) := by
  rw [area_conservation_box_iff_divided hdx hdt hw e b c d]
  have hd : (entryBoundaryArealDensity dx w e - exitBoundaryArealDensity dx w c) / dt =
      ((∑ i, e i) - (∑ j, c j)) / (dx * dt * w) := by
    rw [entryBoundaryArealDensity_def, exitBoundaryArealDensity_def, ← sub_div, div_div,
      mul_right_comm dx w dt]
  have hf : (entryBoundaryArealFlow dt w b - exitBoundaryArealFlow dt w d) / dx =
      ((∑ i, b i) - (∑ j, d j)) / (dx * dt * w) := by
    rw [entryBoundaryArealFlow_def, exitBoundaryArealFlow_def, ← sub_div, div_div]; ring
  rw [hd, hf]

/-- On a space-time-width control volume with `dx ≠ 0`, `dt ≠ 0`, and `w ≠ 0`, total projected
vehicle-area balance is equivalent to the forward-difference conservation identity for exit minus
entry areal density and flow with net source density `(δSource - δSink) / (dx * dt * w)`. -/
theorem area_conservation_box_iff_forward_diff {dx dt w δSource δSink : ℝ}
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hw : w ≠ 0) {n m p q : ℕ}
    (e : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ) (d : Fin q → ℝ) :
    (∑ i, e i) + (∑ i, b i) + δSource = (∑ j, c j) + (∑ j, d j) + δSink ↔
      (exitBoundaryArealDensity dx w c - entryBoundaryArealDensity dx w e) / dt =
        -((exitBoundaryArealFlow dt w d - entryBoundaryArealFlow dt w b) / dx) +
          (δSource - δSink) / (dx * dt * w) := by
  rw [area_conservation_box_iff_boundary_rates hdx hdt hw e b c d]
  constructor <;> intro h <;> · have hneg := congrArg Neg.neg h; ring_nf at hneg ⊢; linarith

/-! ### Classical areal continuum conservation PDE -/

/-- A triple `(kA, qA, f)` of areal density `kA`, areal flow `qA`, and net areal source rate `f` on
`ℝ × ℝ` (with time `t = p.1` and position `x = p.2`) is a classical solution of
$\partial_x q_a + \partial_t k_a = f$ on `I × Ω` if at every `(t, x) ∈ I × Ω` the slices
`s ↦ kA (s, x)` and `y ↦ qA (t, y)` are differentiable at `t` and `x` and
`deriv (fun y ↦ qA (t, y)) x + deriv (fun s ↦ kA (s, x)) t = f (t, x)`. -/
def IsClassicalArealContinuumSolution (I Ω : Set ℝ) (kA qA f : ℝ × ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ kA (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ qA (t, y)) x ∧
      deriv (fun y ↦ qA (t, y)) x + deriv (fun s ↦ kA (s, x)) t = f (t, x)

@[grind =] theorem isClassicalArealContinuumSolution_iff {I Ω : Set ℝ} {kA qA f : ℝ × ℝ → ℝ} :
    IsClassicalArealContinuumSolution I Ω kA qA f ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ kA (s, x)) t ∧
          DifferentiableAt ℝ (fun y ↦ qA (t, y)) x ∧
          deriv (fun y ↦ qA (t, y)) x + deriv (fun s ↦ kA (s, x)) t = f (t, x) := by rfl

/-- Domain monotonicity for classical solutions of the areal continuum PDE. -/
theorem IsClassicalArealContinuumSolution.mono {I₁ I₂ Ω₁ Ω₂ : Set ℝ} {kA qA f : ℝ × ℝ → ℝ}
    (h : IsClassicalArealContinuumSolution I₂ Ω₂ kA qA f) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsClassicalArealContinuumSolution I₁ Ω₁ kA qA f :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Pointwise addition of classical solutions of the areal continuum PDE. -/
theorem IsClassicalArealContinuumSolution.add {I Ω : Set ℝ}
    {kA₁ qA₁ f₁ kA₂ qA₂ f₂ : ℝ × ℝ → ℝ}
    (h₁ : IsClassicalArealContinuumSolution I Ω kA₁ qA₁ f₁)
    (h₂ : IsClassicalArealContinuumSolution I Ω kA₂ qA₂ f₂) :
    IsClassicalArealContinuumSolution I Ω (kA₁ + kA₂) (qA₁ + qA₂) (f₁ + f₂) := by
  intro t ht x hx
  obtain ⟨hk₁, hq₁, heq₁⟩ := h₁ t ht x hx
  obtain ⟨hk₂, hq₂, heq₂⟩ := h₂ t ht x hx
  have hk : HasDerivAt (fun s ↦ kA₁ (s, x) + kA₂ (s, x))
      (deriv (fun s ↦ kA₁ (s, x)) t + deriv (fun s ↦ kA₂ (s, x)) t) t :=
    hk₁.hasDerivAt.add hk₂.hasDerivAt
  have hq : HasDerivAt (fun y ↦ qA₁ (t, y) + qA₂ (t, y))
      (deriv (fun y ↦ qA₁ (t, y)) x + deriv (fun y ↦ qA₂ (t, y)) x) x :=
    hq₁.hasDerivAt.add hq₂.hasDerivAt
  refine ⟨hk.differentiableAt, hq.differentiableAt, ?_⟩
  change deriv (fun y ↦ qA₁ (t, y) + qA₂ (t, y)) x +
    deriv (fun s ↦ kA₁ (s, x) + kA₂ (s, x)) t = f₁ (t, x) + f₂ (t, x)
  rw [hq.deriv, hk.deriv]; linarith

/-- Scalar multiplication of a classical solution of the areal continuum PDE by a constant `c`. -/
theorem IsClassicalArealContinuumSolution.const_mul {I Ω : Set ℝ} {kA qA f : ℝ × ℝ → ℝ} (c : ℝ)
    (h : IsClassicalArealContinuumSolution I Ω kA qA f) :
    IsClassicalArealContinuumSolution I Ω
      (fun p ↦ c * kA p) (fun p ↦ c * qA p) (fun p ↦ c * f p) := by
  intro t ht x hx
  obtain ⟨hk, hq, heq⟩ := h t ht x hx
  have hkc := hk.hasDerivAt.const_mul c
  have hqc := hq.hasDerivAt.const_mul c
  refine ⟨hkc.differentiableAt, hqc.differentiableAt, ?_⟩
  rw [hqc.deriv, hkc.deriv, ← mul_add, heq]

/-- Under a constitutive flux law `qA p = Q (kA p)` and zero net source `f = 0`, classical areal
continuum solutions coincide with `TauCeti.PDE.IsClassicalConservationSolution`. -/
theorem isClassicalArealContinuumSolution_constitutive_zero_iff
    (Q : ℝ → ℝ) (I Ω : Set ℝ) (kA : ℝ × ℝ → ℝ) :
    IsClassicalArealContinuumSolution I Ω kA (fun p ↦ Q (kA p)) (fun _ ↦ 0) ↔
      TauCeti.PDE.IsClassicalConservationSolution Q I Ω kA := by
  rw [isClassicalArealContinuumSolution_iff, TauCeti.PDE.isClassicalConservationSolution_iff]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [add_comm]

/-- Forward finite-difference quotients `(Δk_a / Δt) + (Δq_a / Δx)` converge to the net areal
source rate `f (t, x)` as `(Δt, Δx) → (0⁺, 0⁺)` at every `(t, x) ∈ I × Ω` of a classical areal
continuum solution. -/
theorem tendsto_finite_diff_areal_continuum {I Ω : Set ℝ} {kA qA f : ℝ × ℝ → ℝ}
    (h : IsClassicalArealContinuumSolution I Ω kA qA f) {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    Tendsto
      (fun δ : ℝ × ℝ ↦
        (kA (t + δ.1, x) - kA (t, x)) / δ.1 + (qA (t, x + δ.2) - qA (t, x)) / δ.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (f (t, x))) := by
  obtain ⟨hk, hq, heq⟩ := h t ht x hx
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hu ↦ ne_of_gt hu
  have hkt_slope :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hk.hasDerivAt).mono_left (nhdsWithin_mono 0 hsub)
  have hqx_slope :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hq.hasDerivAt).mono_left (nhdsWithin_mono 0 hsub)
  have hkt_div : Tendsto (fun δ : ℝ × ℝ ↦ (kA (t + δ.1, x) - kA (t, x)) / δ.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun s ↦ kA (s, x)) t)) := by
    simpa only [smul_eq_mul, inv_mul_eq_div, Function.comp_def] using hkt_slope.comp tendsto_fst
  have hqx_div : Tendsto (fun δ : ℝ × ℝ ↦ (qA (t, x + δ.2) - qA (t, x)) / δ.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (deriv (fun y ↦ qA (t, y)) x)) := by
    simpa only [smul_eq_mul, inv_mul_eq_div, Function.comp_def] using hqx_slope.comp tendsto_snd
  rw [← heq, add_comm]
  exact hkt_div.add hqx_div

private lemma hasDerivAt_fst_slice {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t x : ℝ) :
    HasDerivAt (fun s ↦ g (s, x)) (fderiv ℝ g (t, x) (1, 0)) t :=
  (hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_snd_slice {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (t x : ℝ) :
    HasDerivAt (fun y ↦ g (t, y)) (fderiv ℝ g (t, x) (0, 1)) x :=
  (hg.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

/-- Integral vehicle-area conservation on a space-time-width box $[t_0, t_1] \times [x_0, x_1]
\times [0, w]$ for $C^1$ fields `kA` and `qA` solving the areal continuum PDE on
$[t_0, t_1] \times [x_0, x_1]$. -/
theorem integral_box_areal_continuum {kA qA f : ℝ × ℝ → ℝ}
    (hkA : ContDiff ℝ 1 kA) (hqA : ContDiff ℝ 1 qA)
    {t0 t1 x0 x1 : ℝ} (ht : t0 ≤ t1) (hx : x0 ≤ x1)
    (hsol : IsClassicalArealContinuumSolution (Icc t0 t1) (Icc x0 x1) kA qA f) (w : ℝ) :
    w * ((∫ x in x0..x1, kA (t1, x)) - ∫ x in x0..x1, kA (t0, x)) +
      w * ((∫ t in t0..t1, qA (t, x1)) - ∫ t in t0..t1, qA (t, x0)) =
      w * ∫ t in t0..t1, ∫ x in x0..x1, f (t, x) := by
  let gk : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ kA p (1, 0)
  let gq : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ qA p (0, 1)
  have hgk_cont : Continuous gk := (hkA.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgq_cont : Continuous gq := (hqA.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf_eq : ∀ t ∈ uIcc t0 t1, ∀ x ∈ uIcc x0 x1, f (t, x) = gq (t, x) + gk (t, x) := by
    rw [uIcc_of_le ht, uIcc_of_le hx]
    intro t ht_mem x hx_mem
    obtain ⟨_, _, heq⟩ := hsol t ht_mem x hx_mem
    rw [← heq, (hasDerivAt_snd_slice hqA t x).deriv, (hasDerivAt_fst_slice hkA t x).deriv]
  have h_inner : ∀ t ∈ uIcc t0 t1,
      ∫ x in x0..x1, f (t, x) = (qA (t, x1) - qA (t, x0)) + ∫ x in x0..x1, gk (t, x) := by
    intro t ht_mem
    have hgq_s : Continuous fun x ↦ gq (t, x) :=
      hgq_cont.comp (continuous_const.prodMk continuous_id)
    have hgk_s : Continuous fun x ↦ gk (t, x) :=
      hgk_cont.comp (continuous_const.prodMk continuous_id)
    rw [intervalIntegral.integral_congr fun x hx_mem ↦ hf_eq t ht_mem x hx_mem,
      intervalIntegral.integral_add (hgq_s.intervalIntegrable x0 x1)
        (hgk_s.intervalIntegrable x0 x1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_snd_slice hqA t x)
        (hgq_s.intervalIntegrable x0 x1)]
  have hq1_cont : Continuous fun t ↦ qA (t, x1) :=
    hqA.continuous.comp (continuous_id.prodMk continuous_const)
  have hq0_cont : Continuous fun t ↦ qA (t, x0) :=
    hqA.continuous.comp (continuous_id.prodMk continuous_const)
  have hqdiff_cont : Continuous fun t ↦ qA (t, x1) - qA (t, x0) := hq1_cont.sub hq0_cont
  have hgk_int_cont : Continuous fun t ↦ ∫ x in x0..x1, gk (t, x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hgk_cont x0 x1
  rw [intervalIntegral.integral_congr h_inner,
    intervalIntegral.integral_add (hqdiff_cont.intervalIntegrable t0 t1)
      (hgk_int_cont.intervalIntegrable t0 t1),
    intervalIntegral.integral_sub (hq1_cont.intervalIntegrable t0 t1)
      (hq0_cont.intervalIntegrable t0 t1)]
  have hgk_intOn : IntegrableOn (Function.uncurry fun t x ↦ gk (t, x))
      (uIoc t0 t1 ×ˢ uIoc x0 x1) :=
    (hgk_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hftc_k : ∀ x, ∫ t in t0..t1, gk (t, x) = kA (t1, x) - kA (t0, x) := fun x ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_fst_slice hkA t x)
      ((hgk_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable t0 t1)
  have hk1_cont : Continuous fun x ↦ kA (t1, x) :=
    hkA.continuous.comp (continuous_const.prodMk continuous_id)
  have hk0_cont : Continuous fun x ↦ kA (t0, x) :=
    hkA.continuous.comp (continuous_const.prodMk continuous_id)
  rw [intervalIntegral_intervalIntegral_swap hgk_intOn]
  simp_rw [hftc_k]
  rw [intervalIntegral.integral_sub (hk1_cont.intervalIntegrable x0 x1)
    (hk0_cont.intervalIntegrable x0 x1)]
  ring

/-- Non-degenerate global witness for `IsClassicalArealContinuumSolution` with spatially varying
nonzero source: `kA (t, x) = t * x` and `qA (t, x) = x ^ 2` satisfy `∂ₓ qA + ∂ₜ kA = 3 * x`. -/
theorem isClassicalArealContinuumSolution_linearSource :
    IsClassicalArealContinuumSolution univ univ
      (fun p ↦ p.1 * p.2) (fun p ↦ p.2 ^ 2) (fun p ↦ 3 * p.2) := by
  intro t _ x _
  have hk : HasDerivAt (fun s : ℝ ↦ s * x) (1 * x) t := (hasDerivAt_id t).mul_const x
  have hq : HasDerivAt (fun y : ℝ ↦ y ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  refine ⟨hk.differentiableAt, hq.differentiableAt, ?_⟩
  change deriv (fun y : ℝ ↦ y ^ 2) x + deriv (fun s : ℝ ↦ s * x) t = 3 * x
  rw [hq.deriv, hk.deriv]; ring

/-- Negative witness for `IsClassicalArealContinuumSolution`: purely temporal growth
`kA (t, x) = t` with zero flow `qA = 0` is not a source-free classical areal continuum solution on
`ℝ × ℝ`. -/
theorem not_isClassicalArealContinuumSolution_fst_zero :
    ¬ IsClassicalArealContinuumSolution univ univ Prod.fst (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro h
  obtain ⟨_, _, heq⟩ := h 0 (mem_univ 0) 0 (mem_univ 0)
  have hq : deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := deriv_const (0 : ℝ) (0 : ℝ)
  have hk : deriv (fun s : ℝ ↦ s) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  change deriv (fun _ : ℝ ↦ (0 : ℝ)) 0 + deriv (fun s : ℝ ↦ s) 0 = 0 at heq
  rw [hq, hk] at heq; norm_num at heq

/-! ### Generalized Edie areal traffic variables -/

/-- Arithmetic mean projected vehicle area $\bar{a} = (\sum_i a_i) / N$ of `N` vehicles. -/
def meanVehicleArea {N : ℕ} (a : Fin N → ℝ) : ℝ := (∑ i, a i) / (N : ℝ)
theorem meanVehicleArea_def {N : ℕ} (a : Fin N → ℝ) :
    meanVehicleArea a = (∑ i, a i) / (N : ℝ) := by rfl
@[simp, grind =] theorem meanVehicleArea_zero (N : ℕ) :
    meanVehicleArea (0 : Fin N → ℝ) = 0 := by simp [meanVehicleArea_def]
@[simp] theorem meanVehicleArea_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    meanVehicleArea (fun _ : Fin N ↦ c) = c := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [meanVehicleArea_def, mul_div_cancel_left₀ c hN']
@[simp, grind =] theorem meanVehicleArea_smul (r : ℝ) {N : ℕ} (a : Fin N → ℝ) :
    meanVehicleArea (r • a) = r * meanVehicleArea a := by
  rw [meanVehicleArea_def, meanVehicleArea_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp] theorem meanVehicleArea_const_mul (r : ℝ) {N : ℕ} (a : Fin N → ℝ) :
    meanVehicleArea (fun i ↦ r * a i) = r * meanVehicleArea a := meanVehicleArea_smul r a

/-- Generalized Edie areal flow $q_a = \bar{a} (\sum_i dx_i) / \mathrm{Vol}$ over a 3D
time-space-width region of volume `vol`, average vehicle area `avgArea`, and distances `dx`. -/
def edieArealFlow (vol avgArea : ℝ) {N : ℕ} (dx : Fin N → ℝ) : ℝ := avgArea * (∑ i, dx i) / vol
theorem edieArealFlow_def (vol avgArea : ℝ) {N : ℕ} (dx : Fin N → ℝ) :
    edieArealFlow vol avgArea dx = avgArea * (∑ i, dx i) / vol := by rfl
@[simp, grind =] theorem edieArealFlow_zero (vol avgArea : ℝ) (N : ℕ) :
    edieArealFlow vol avgArea (0 : Fin N → ℝ) = 0 := by simp [edieArealFlow_def]
@[simp] theorem edieArealFlow_const (vol avgArea : ℝ) (N : ℕ) (d : ℝ) :
    edieArealFlow vol avgArea (fun _ : Fin N ↦ d) = avgArea * ((N : ℝ) * d) / vol := by
  simp [edieArealFlow_def]
@[simp, grind =] theorem edieArealFlow_smul (vol avgArea r : ℝ) {N : ℕ} (dx : Fin N → ℝ) :
    edieArealFlow vol avgArea (r • dx) = r * edieArealFlow vol avgArea dx := by
  rw [edieArealFlow_def, edieArealFlow_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm avgArea r, mul_div_assoc]
@[simp] theorem edieArealFlow_const_mul (vol avgArea r : ℝ) {N : ℕ} (dx : Fin N → ℝ) :
    edieArealFlow vol avgArea (fun i ↦ r * dx i) = r * edieArealFlow vol avgArea dx :=
  edieArealFlow_smul vol avgArea r dx

/-- Generalized Edie areal density $k_a = \bar{a} (\sum_i dt_i) / \mathrm{Vol}$ over a 3D
time-space-width region of volume `vol`, average vehicle area `avgArea`, and times spent `dt`. -/
def edieArealDensity (vol avgArea : ℝ) {N : ℕ} (dt : Fin N → ℝ) : ℝ := avgArea * (∑ i, dt i) / vol
theorem edieArealDensity_def (vol avgArea : ℝ) {N : ℕ} (dt : Fin N → ℝ) :
    edieArealDensity vol avgArea dt = avgArea * (∑ i, dt i) / vol := by rfl
@[simp, grind =] theorem edieArealDensity_zero (vol avgArea : ℝ) (N : ℕ) :
    edieArealDensity vol avgArea (0 : Fin N → ℝ) = 0 := by simp [edieArealDensity_def]
@[simp] theorem edieArealDensity_const (vol avgArea : ℝ) (N : ℕ) (t : ℝ) :
    edieArealDensity vol avgArea (fun _ : Fin N ↦ t) = avgArea * ((N : ℝ) * t) / vol := by
  simp [edieArealDensity_def]
@[simp, grind =] theorem edieArealDensity_smul (vol avgArea r : ℝ) {N : ℕ} (dt : Fin N → ℝ) :
    edieArealDensity vol avgArea (r • dt) = r * edieArealDensity vol avgArea dt := by
  rw [edieArealDensity_def, edieArealDensity_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm avgArea r, mul_div_assoc]
@[simp] theorem edieArealDensity_const_mul (vol avgArea r : ℝ) {N : ℕ} (dt : Fin N → ℝ) :
    edieArealDensity vol avgArea (fun i ↦ r * dt i) = r * edieArealDensity vol avgArea dt :=
  edieArealDensity_smul vol avgArea r dt

/-- Areal speed $v_a = q_a / k_a$, representing the rate at which occupied road area is released. -/
def arealSpeed (qA kA : ℝ) : ℝ := qA / kA
theorem arealSpeed_def (qA kA : ℝ) : arealSpeed qA kA = qA / kA := by rfl
@[simp, grind =] theorem arealSpeed_zero_left (kA : ℝ) : arealSpeed 0 kA = 0 := by
  rw [arealSpeed_def, zero_div]
@[simp, grind =] theorem arealSpeed_zero_right (qA : ℝ) : arealSpeed qA 0 = 0 := by
  rw [arealSpeed_def, div_zero]
@[simp, grind =] theorem arealSpeed_const_mul_left (c qA kA : ℝ) :
    arealSpeed (c * qA) kA = c * arealSpeed qA kA := by
  rw [arealSpeed_def, arealSpeed_def, mul_div_assoc]

/-- Entry boundary areal flow over duration `dt` and width `w` for `m > 0` vehicles equals the
generalized Edie areal flow over the box volume `dt * dx * w` when each vehicle traverses `dx`. -/
theorem entryBoundaryArealFlow_eq_edieArealFlow {dx dt w : ℝ} {m : ℕ} (hm : 0 < m)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hw : w ≠ 0) (b : Fin m → ℝ) :
    entryBoundaryArealFlow dt w b =
      edieArealFlow (dt * dx * w) (meanVehicleArea b) (fun _ : Fin m ↦ dx) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [entryBoundaryArealFlow_def, edieArealFlow_const, meanVehicleArea_def,
    div_eq_div_iff (mul_ne_zero hdt hw) (mul_ne_zero (mul_ne_zero hdt hdx) hw)]
  calc
    (∑ i, b i) * (dt * dx * w) = ((∑ i, b i) / (m : ℝ) * (m : ℝ)) * dx * (dt * w) := by
      rw [div_mul_cancel₀ _ hm']; ring
    _ = (∑ i, b i) / (m : ℝ) * ((m : ℝ) * dx) * (dt * w) := by ring

/-- Entry boundary areal density over length `dx` and width `w` for `n > 0` vehicles equals the
generalized Edie areal density over the box volume `dt * dx * w` when each vehicle spends `dt`. -/
theorem entryBoundaryArealDensity_eq_edieArealDensity {dx dt w : ℝ} {n : ℕ} (hn : 0 < n)
    (hdx : dx ≠ 0) (hdt : dt ≠ 0) (hw : w ≠ 0) (e : Fin n → ℝ) :
    entryBoundaryArealDensity dx w e =
      edieArealDensity (dt * dx * w) (meanVehicleArea e) (fun _ : Fin n ↦ dt) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [entryBoundaryArealDensity_def, edieArealDensity_const, meanVehicleArea_def,
    div_eq_div_iff (mul_ne_zero hdx hw) (mul_ne_zero (mul_ne_zero hdt hdx) hw)]
  calc
    (∑ i, e i) * (dt * dx * w) = ((∑ i, e i) / (n : ℝ) * (n : ℝ)) * dt * (dx * w) := by
      rw [div_mul_cancel₀ _ hn']; ring
    _ = (∑ i, e i) / (n : ℝ) * ((n : ℝ) * dt) * (dx * w) := by ring

/-- For nonzero region volume `vol`, nonzero mean vehicle area `avgArea`, and nonzero total time
spent `∑ i, dt i`, `arealSpeed (edieArealFlow ...) (edieArealDensity ...)` equals Edie's space-mean
speed `(∑ i, dx i) / (∑ i, dt i)`. -/
theorem arealSpeed_edie_eq_spaceMeanSpeed {vol avgArea : ℝ} (hvol : vol ≠ 0) (harea : avgArea ≠ 0)
    {N : ℕ} (dx dt : Fin N → ℝ) (hdt : ∑ i, dt i ≠ 0) :
    arealSpeed (edieArealFlow vol avgArea dx) (edieArealDensity vol avgArea dt) =
      (∑ i, dx i) / (∑ i, dt i) := by
  rw [arealSpeed_def, edieArealFlow_def, edieArealDensity_def,
    div_eq_div_iff (div_ne_zero (mul_ne_zero harea hdt) hvol) hdt,
    div_mul_eq_mul_div, mul_div_left_comm]
  ring

private lemma tendsto_platoon_ratio {A D num B target : ℝ} (hA : A ≠ 0) (hD : D ≠ 0)
    {f : ℝ → ℝ} (hf : ∀ s, f s = num * s / (A * s - s ^ 2 * B))
    (htarget : num * D = target * A) :
    Tendsto f (𝓝[>] 0) (𝓝 (target / D)) := by
  have hcont : Continuous fun s : ℝ ↦ A - s * B :=
    continuous_const.sub (continuous_id.mul continuous_const)
  have hden : Tendsto (fun s : ℝ ↦ A - s * B) (𝓝[>] 0) (𝓝 A) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← (div_eq_div_iff hA hD).mpr htarget]
  have hdiv : Tendsto (fun s : ℝ ↦ num / (A - s * B)) (𝓝[>] 0) (𝓝 (num / A)) :=
    tendsto_const_nhds.div hden hA
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hfac : A * s - s ^ 2 * B = (A - s * B) * s := by ring
  rw [hf s, hfac, mul_div_mul_right _ _ hs.ne']

private lemma setLIntegral_ofReal_affine_mul {L W a b : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    {f : ℝ → ℝ} (hf : ∀ u, f u = a + b * u) (hnonneg : ∀ u ∈ Icc 0 L, 0 ≤ f u) :
    ∫⁻ u in Icc 0 L, ENNReal.ofReal (f u) * ENNReal.ofReal W =
      ENNReal.ofReal ((a * L + b * (L ^ 2 * (1 / 2))) * W) := by
  have hcongr : ∫⁻ u in Icc 0 L, ENNReal.ofReal (f u) * ENNReal.ofReal W =
      ∫⁻ u in Icc 0 L, ENNReal.ofReal ((a + b * u) * W) :=
    setLIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      rw [← ENNReal.ofReal_mul (hnonneg u hu), hf u]
  let g : ℝ → ℝ := fun u ↦ (a + b * u) * W
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul continuous_id)).mul continuous_const
  have hg_int : IntegrableOn g (Icc 0 L) :=
    hg_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hg_ae : 0 ≤ᵐ[volume.restrict (Icc 0 L)] g :=
    (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun u hu ↦ mul_nonneg (hf u ▸ hnonneg u hu) hW)
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_ae, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL]
  let G : ℝ → ℝ := fun u ↦ (a * u + b * (u ^ 2 * (1 / 2))) * W
  have hG_deriv : ∀ u ∈ uIcc 0 L, HasDerivAt G (g u) u := fun u _ ↦ by
    have hd1 : HasDerivAt (fun v : ℝ ↦ a * v) (a * 1) u := (hasDerivAt_id u).const_mul a
    have hd2 : HasDerivAt (fun v : ℝ ↦ b * (v ^ 2 * (1 / 2)))
        (b * (((2 : ℕ) * u ^ (2 - 1)) * (1 / 2))) u :=
      ((hasDerivAt_pow 2 u).mul_const (1 / 2 : ℝ)).const_mul b
    have hsum : HasDerivAt G ((a * 1 + b * (((2 : ℕ) * u ^ (2 - 1)) * (1 / 2))) * W) u :=
      (hd1.add hd2).mul_const W
    exact (by change _ = (a + b * u) * W; ring :
      (a * 1 + b * (((2 : ℕ) * u ^ (2 - 1)) * (1 / 2))) * W = g u) ▸ hsum
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg_cont.intervalIntegrable 0 L)]
  congr 1; simp only [G]; ring

/-! ### 3D spatio-temporal-width platoon region over distance `X` -/

/-- Three-dimensional spatio-temporal-width region `(t, x, y) ∈ ℝ × ℝ × ℝ` enclosed by a platoon
traversing `x ∈ [0, X]` across width `y ∈ [0, W]` within horizon `T`, bounded temporally by
`t = x / v0` and `t = T - (X - x) / vN`. -/
def spatialPlatoonRegion (T X W v0 vN : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ Icc 0 X ∧ p.2.2 ∈ Icc 0 W ∧ p.1 ∈ Icc (p.2.1 / v0) (T - (X - p.2.1) / vN)}

theorem spatialPlatoonRegion_def (T X W v0 vN : ℝ) :
    spatialPlatoonRegion T X W v0 vN =
      {p | p.2.1 ∈ Icc 0 X ∧ p.2.2 ∈ Icc 0 W ∧ p.1 ∈ Icc (p.2.1 / v0) (T - (X - p.2.1) / vN)} := by
  rfl

@[simp, grind =] theorem mem_spatialPlatoonRegion_iff {T X W v0 vN : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ spatialPlatoonRegion T X W v0 vN ↔
      p.2.1 ∈ Icc 0 X ∧ p.2.2 ∈ Icc 0 W ∧ p.1 ∈ Icc (p.2.1 / v0) (T - (X - p.2.1) / vN) := Iff.rfl

/-- Closed-form volume $T X W - \frac{1}{2} X^2 W (1 / v_0 + 1 / v_N)$ of `spatialPlatoonRegion`. -/
def spatialPlatoonVolume (T X W v0 vN : ℝ) : ℝ := T * X * W - X ^ 2 * W / 2 * (1 / v0 + 1 / vN)
theorem spatialPlatoonVolume_def (T X W v0 vN : ℝ) :
    spatialPlatoonVolume T X W v0 vN = T * X * W - X ^ 2 * W / 2 * (1 / v0 + 1 / vN) := by rfl

private lemma measurableSet_spatialPlatoonRegion (T X W v0 vN : ℝ) :
    MeasurableSet (spatialPlatoonRegion T X W v0 vN) := by
  have h1 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ∈ Icc 0 X} :=
    measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)
  have h2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc 0 W} :=
    measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)
  have h3 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 / v0 ≤ p.1} :=
    (isClosed_le ((continuous_fst.comp continuous_snd).div_const v0) continuous_fst).measurableSet
  have h4 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ≤ T - (X - p.2.1) / vN} :=
    (isClosed_le continuous_fst (continuous_const.sub
      ((continuous_const.sub (continuous_fst.comp continuous_snd)).div_const vN))).measurableSet
  convert (h1.inter h2).inter (h3.inter h4) using 1
  ext p; simp [mem_spatialPlatoonRegion_iff, mem_Icc, and_assoc]

/-- Exact 3D `ℝ≥0∞`-valued Lebesgue measure of `spatialPlatoonRegion` when `0 ≤ X`, `0 ≤ W`,
`0 < v0`, `0 < vN`, `X ≤ v0 * T`, and `X ≤ vN * T`. -/
theorem volume_spatialPlatoonRegion {T X W v0 vN : ℝ}
    (hX : 0 ≤ X) (hW : 0 ≤ W) (hv0 : 0 < v0) (hvN : 0 < vN)
    (hT0 : X ≤ v0 * T) (hTN : X ≤ vN * T) :
    volume (spatialPlatoonRegion T X W v0 vN) =
      ENNReal.ofReal (spatialPlatoonVolume T X W v0 vN) := by
  have hd0 : 0 ≤ T - X / v0 := sub_nonneg.mpr ((div_le_iff₀ hv0).mpr (by linarith))
  have hdN : 0 ≤ T - X / vN := sub_nonneg.mpr ((div_le_iff₀ hvN).mpr (by linarith))
  rw [Measure.volume_eq_prod,
    Measure.prod_apply_symm (measurableSet_spatialPlatoonRegion T X W v0 vN)]
  have hfiber : ∀ q : ℝ × ℝ,
      volume ((fun t : ℝ ↦ (t, q)) ⁻¹' spatialPlatoonRegion T X W v0 vN) =
        (Icc 0 X ×ˢ Icc 0 W).indicator
          (fun q : ℝ × ℝ ↦ ENNReal.ofReal (T - (X - q.1) / vN - q.1 / v0)) q := by
    rintro ⟨x, y⟩
    by_cases hxy : (x, y) ∈ Icc 0 X ×ˢ Icc 0 W
    · have hpre : (fun t : ℝ ↦ (t, (x, y))) ⁻¹' spatialPlatoonRegion T X W v0 vN =
          Icc (x / v0) (T - (X - x) / vN) := by
        ext t; simp only [mem_preimage, mem_spatialPlatoonRegion_iff]
        exact ⟨fun h ↦ h.2.2, fun ht ↦ ⟨hxy.1, hxy.2, ht⟩⟩
      rw [indicator_of_mem hxy, hpre, Real.volume_Icc]
    · have hpre : (fun t : ℝ ↦ (t, (x, y))) ⁻¹' spatialPlatoonRegion T X W v0 vN = ∅ := by
        ext t; simp only [mem_preimage, mem_spatialPlatoonRegion_iff, mem_empty_iff_false,
          iff_false]
        exact fun h ↦ hxy ⟨h.1, h.2.1⟩
      rw [indicator_of_notMem hxy, hpre, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc), Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod]
  · simp_rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Icc, sub_zero]
    have hslice : ∀ x ∈ Icc 0 X, 0 ≤ T - (X - x) / vN - x / v0 := fun x ⟨hx0, hxX⟩ ↦ by
      rcases eq_or_lt_of_le hX with rfl | hXpos
      · have hx_zero : x = 0 := le_antisymm hxX hx0
        subst hx_zero; simpa using hd0
      · have hcomb : 0 ≤ (X - x) * (T - X / vN) + x * (T - X / v0) :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr hxX) hdN) (mul_nonneg hx0 hd0)
        have hid : (X - x) * (T - X / vN) + x * (T - X / v0) =
            X * (T - (X - x) / vN - x / v0) := by ring
        nlinarith
    rw [setLIntegral_ofReal_affine_mul hX hW (a := T - X / vN) (b := 1 / vN - 1 / v0)
      (fun u ↦ by ring) hslice]
    congr 1; rw [spatialPlatoonVolume_def]; ring
  · have hcont : Continuous fun q : ℝ × ℝ ↦ T - (X - q.1) / vN - q.1 / v0 :=
      (continuous_const.sub ((continuous_const.sub continuous_fst).div_const vN)).sub
        (continuous_fst.div_const v0)
    exact ENNReal.measurable_ofReal.comp_aemeasurable hcont.measurable.aemeasurable

/-- The 3D Lebesgue measure of `spatialPlatoonRegion` is finite when `0 ≤ X`, `0 ≤ W`, `0 < v0`,
`0 < vN`, `X ≤ v0 * T`, and `X ≤ vN * T`. -/
theorem volume_spatialPlatoonRegion_ne_top {T X W v0 vN : ℝ}
    (hX : 0 ≤ X) (hW : 0 ≤ W) (hv0 : 0 < v0) (hvN : 0 < vN)
    (hT0 : X ≤ v0 * T) (hTN : X ≤ vN * T) :
    volume (spatialPlatoonRegion T X W v0 vN) ≠ ⊤ := by
  rw [volume_spatialPlatoonRegion hX hW hv0 hvN hT0 hTN]; exact ENNReal.ofReal_ne_top

/-- The real-valued 3D Lebesgue volume `(volume (spatialPlatoonRegion T X W v0 vN)).toReal` equals
`spatialPlatoonVolume T X W v0 vN` when `0 ≤ X`, `0 ≤ W`, `0 < v0`, `0 < vN`, `X ≤ v0 * T`, and
`X ≤ vN * T`. -/
theorem toReal_volume_spatialPlatoonRegion {T X W v0 vN : ℝ}
    (hX : 0 ≤ X) (hW : 0 ≤ W) (hv0 : 0 < v0) (hvN : 0 < vN)
    (hT0 : X ≤ v0 * T) (hTN : X ≤ vN * T) :
    (volume (spatialPlatoonRegion T X W v0 vN)).toReal = spatialPlatoonVolume T X W v0 vN := by
  have hd0 : 0 ≤ T - X / v0 := sub_nonneg.mpr ((div_le_iff₀ hv0).mpr (by linarith))
  have hdN : 0 ≤ T - X / vN := sub_nonneg.mpr ((div_le_iff₀ hvN).mpr (by linarith))
  rw [volume_spatialPlatoonRegion hX hW hv0 hvN hT0 hTN, ENNReal.toReal_ofReal]
  have hfac : spatialPlatoonVolume T X W v0 vN =
      X * W / 2 * ((T - X / v0) + (T - X / vN)) := by rw [spatialPlatoonVolume_def]; ring
  rw [hfac]
  exact mul_nonneg (div_nonneg (mul_nonneg hX hW) zero_le_two) (add_nonneg hd0 hdN)

/-- Generalized Edie areal flow of a platoon of `N` vehicles with projected areas `a` traversing
roadway length `X` across `spatialPlatoonVolume T X W v0 vN`. -/
def spatialPlatoonArealFlow (T X W v0 vN : ℝ) {N : ℕ} (a : Fin N → ℝ) : ℝ :=
  meanVehicleArea a * ((N : ℝ) * X) / spatialPlatoonVolume T X W v0 vN
theorem spatialPlatoonArealFlow_def (T X W v0 vN : ℝ) {N : ℕ} (a : Fin N → ℝ) :
    spatialPlatoonArealFlow T X W v0 vN a =
      meanVehicleArea a * ((N : ℝ) * X) / spatialPlatoonVolume T X W v0 vN := by rfl

/-- Generalized Edie areal density of a platoon of `N` vehicles with projected areas `a` and
speeds `v` traversing roadway length `X` across `spatialPlatoonVolume T X W v0 vN`. -/
def spatialPlatoonArealDensity (T X W v0 vN : ℝ) {N : ℕ} (a v : Fin N → ℝ) : ℝ :=
  meanVehicleArea a * (∑ i, X / v i) / spatialPlatoonVolume T X W v0 vN
theorem spatialPlatoonArealDensity_def (T X W v0 vN : ℝ) {N : ℕ} (a v : Fin N → ℝ) :
    spatialPlatoonArealDensity T X W v0 vN a v =
      meanVehicleArea a * (∑ i, X / v i) / spatialPlatoonVolume T X W v0 vN := by rfl

/-- Two three-vehicle platoons sharing identical first (`0`) and last (`2`) vehicle areas but
differing at the intermediate vehicle (`1`) have distinct `spatialPlatoonArealFlow` whenever
`X ≠ 0` and `spatialPlatoonVolume T X W v0 vN ≠ 0`. -/
theorem spatialPlatoonArealFlow_ne_of_intermediate_ne {T X W v0 vN : ℝ}
    {a₁ a₂ : Fin 3 → ℝ} (ha0 : a₁ 0 = a₂ 0) (ha2 : a₁ 2 = a₂ 2) (ha1 : a₁ 1 ≠ a₂ 1)
    (hX : X ≠ 0) (hvol : spatialPlatoonVolume T X W v0 vN ≠ 0) :
    spatialPlatoonArealFlow T X W v0 vN a₁ ≠ spatialPlatoonArealFlow T X W v0 vN a₂ := by
  intro heq
  rw [spatialPlatoonArealFlow_def, spatialPlatoonArealFlow_def, div_left_inj₀ hvol] at heq
  have h3X : ((3 : ℕ) : ℝ) * X ≠ 0 := mul_ne_zero (by norm_num) hX
  have hmean : meanVehicleArea a₁ = meanVehicleArea a₂ := mul_right_cancel₀ h3X heq
  rw [meanVehicleArea_def, meanVehicleArea_def, div_left_inj₀ (by norm_num : ((3 : ℕ) : ℝ) ≠ 0),
    Fin.sum_univ_three, Fin.sum_univ_three, ha0, ha2] at hmean
  exact ha1 (by linarith)

/-- Short-distance limit of `spatialPlatoonArealFlow` as `X → 0⁺` for `0 < T`, `0 < W`, `0 < v0`,
`0 < vN`, and `0 < dx`, recovering `meanVehicleArea a * (∑ _i : Fin N, dx) / (T * dx * W)`. -/
theorem tendsto_spatialPlatoonArealFlow_short_distance {T W v0 vN dx : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hv0 : 0 < v0) (hvN : 0 < vN) (hdx : 0 < dx)
    {N : ℕ} (a : Fin N → ℝ) :
    Tendsto (fun X ↦ spatialPlatoonArealFlow T X W v0 vN a) (𝓝[>] 0)
      (𝓝 (meanVehicleArea a * (∑ _i : Fin N, dx) / (T * dx * W))) := by
  have hc : 1 / v0 + 1 / vN = (v0 + vN) / (v0 * vN) := one_div_add_one_div hv0.ne' hvN.ne'
  refine tendsto_platoon_ratio (mul_ne_zero hT.ne' hW.ne')
    (mul_ne_zero (mul_ne_zero hT.ne' hdx.ne') hW.ne') (num := meanVehicleArea a * (N : ℝ))
    (B := W / 2 * ((v0 + vN) / (v0 * vN))) (fun X ↦ ?_) ?_
  · rw [spatialPlatoonArealFlow_def, spatialPlatoonVolume_def, hc]; ring
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Short-distance limit of `spatialPlatoonArealDensity` as `X → 0⁺` for `0 < T`, `0 < W`,
`0 < v0`, `0 < vN`, and `0 < dx`, recovering
`meanVehicleArea a * (∑ i, dx / v i) / (T * dx * W)`. -/
theorem tendsto_spatialPlatoonArealDensity_short_distance {T W v0 vN dx : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hv0 : 0 < v0) (hvN : 0 < vN) (hdx : 0 < dx)
    {N : ℕ} (a v : Fin N → ℝ) :
    Tendsto (fun X ↦ spatialPlatoonArealDensity T X W v0 vN a v) (𝓝[>] 0)
      (𝓝 (meanVehicleArea a * (∑ i, dx / v i) / (T * dx * W))) := by
  have hc : 1 / v0 + 1 / vN = (v0 + vN) / (v0 * vN) := one_div_add_one_div hv0.ne' hvN.ne'
  have hsum : ∀ r : ℝ, ∑ i, r / v i = r * ∑ i, 1 / v i := fun r ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine tendsto_platoon_ratio (mul_ne_zero hT.ne' hW.ne')
    (mul_ne_zero (mul_ne_zero hT.ne' hdx.ne') hW.ne')
    (num := meanVehicleArea a * ∑ i, 1 / v i) (B := W / 2 * ((v0 + vN) / (v0 * vN)))
    (fun X ↦ ?_) ?_
  · rw [spatialPlatoonArealDensity_def, spatialPlatoonVolume_def, hc, hsum X]; ring
  · rw [hsum dx]; ring

/-- Short-distance limit as `X → 0⁺` of the Edie areal flow normalized directly by the genuine 3D
Lebesgue measure `(volume (spatialPlatoonRegion T X W v0 vN)).toReal`. -/
theorem tendsto_edieArealFlow_spatialPlatoonRegion_short_distance {T W v0 vN dx : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hv0 : 0 < v0) (hvN : 0 < vN) (hdx : 0 < dx)
    {N : ℕ} (a : Fin N → ℝ) :
    Tendsto
      (fun X ↦ edieArealFlow (volume (spatialPlatoonRegion T X W v0 vN)).toReal
        (meanVehicleArea a) (fun _ : Fin N ↦ X))
      (𝓝[>] 0) (𝓝 (meanVehicleArea a * (∑ _i : Fin N, dx) / (T * dx * W))) := by
  refine (tendsto_spatialPlatoonArealFlow_short_distance hT hW hv0 hvN hdx a).congr' ?_
  have hev0 : ∀ᶠ X in 𝓝[>] (0 : ℝ), X ≤ v0 * T :=
    nhdsWithin_le_nhds (Iic_mem_nhds (mul_pos hv0 hT))
  have hevN : ∀ᶠ X in 𝓝[>] (0 : ℝ), X ≤ vN * T :=
    nhdsWithin_le_nhds (Iic_mem_nhds (mul_pos hvN hT))
  filter_upwards [self_mem_nhdsWithin, hev0, hevN] with X (hX : 0 < X) hXT0 hXTN
  rw [edieArealFlow_const, toReal_volume_spatialPlatoonRegion hX.le hW.le hv0 hvN hXT0 hXTN,
    spatialPlatoonArealFlow_def]

/-! ### 3D spatio-temporal-width platoon region over duration `T` and dimensional discrepancy -/

/-- Three-dimensional spatio-temporal-width region `(t, x, y) ∈ ℝ × ℝ × ℝ` enclosed by a platoon
observed over `t ∈ [0, T]` across road width `y ∈ [0, W]`, bounded spatially by `x = vN * t` and
`x = X - v0 * T + v0 * t`. -/
def temporalPlatoonRegion (T X W v0 vN : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 T ∧ p.2.2 ∈ Icc 0 W ∧ p.2.1 ∈ Icc (vN * p.1) (X - v0 * T + v0 * p.1)}

theorem temporalPlatoonRegion_def (T X W v0 vN : ℝ) :
    temporalPlatoonRegion T X W v0 vN =
      {p | p.1 ∈ Icc 0 T ∧ p.2.2 ∈ Icc 0 W ∧ p.2.1 ∈ Icc (vN * p.1) (X - v0 * T + v0 * p.1)} := by
  rfl

@[simp, grind =] theorem mem_temporalPlatoonRegion_iff {T X W v0 vN : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ temporalPlatoonRegion T X W v0 vN ↔
      p.1 ∈ Icc 0 T ∧ p.2.2 ∈ Icc 0 W ∧ p.2.1 ∈ Icc (vN * p.1) (X - v0 * T + v0 * p.1) := Iff.rfl

/-- Exact 3D Lebesgue volume $T X W - \frac{1}{2} T^2 W (v_0 + v_N)$ of `temporalPlatoonRegion`. -/
def temporalPlatoonVolume (T X W v0 vN : ℝ) : ℝ := T * X * W - T ^ 2 * W / 2 * (v0 + vN)
theorem temporalPlatoonVolume_def (T X W v0 vN : ℝ) :
    temporalPlatoonVolume T X W v0 vN = T * X * W - T ^ 2 * W / 2 * (v0 + vN) := by rfl

/-- Printed denominator expression $T X W - \frac{1}{2} T^2 W (1 / v_0 + 1 / v_N)$ for the
duration-$T$ platoon region in the source text, retaining reciprocal speeds in place of speeds. -/
def printedTemporalPlatoonVolume (T X W v0 vN : ℝ) : ℝ :=
  T * X * W - T ^ 2 * W / 2 * (1 / v0 + 1 / vN)
theorem printedTemporalPlatoonVolume_def (T X W v0 vN : ℝ) :
    printedTemporalPlatoonVolume T X W v0 vN = T * X * W - T ^ 2 * W / 2 * (1 / v0 + 1 / vN) := by
  rfl

private lemma measurableSet_temporalPlatoonRegion (T X W v0 vN : ℝ) :
    MeasurableSet (temporalPlatoonRegion T X W v0 vN) := by
  have h1 : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ∈ Icc 0 T} :=
    measurableSet_Icc.preimage measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc 0 W} :=
    measurableSet_Icc.preimage (measurable_snd.comp measurable_snd)
  have h3 : MeasurableSet {p : ℝ × ℝ × ℝ | vN * p.1 ≤ p.2.1} :=
    (isClosed_le (continuous_const.mul continuous_fst)
      (continuous_fst.comp continuous_snd)).measurableSet
  have h4 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 ≤ X - v0 * T + v0 * p.1} :=
    (isClosed_le (continuous_fst.comp continuous_snd)
      (continuous_const.add (continuous_const.mul continuous_fst))).measurableSet
  convert (h1.inter h2).inter (h3.inter h4) using 1
  ext p; simp [mem_temporalPlatoonRegion_iff, mem_Icc, and_assoc]

/-- Exact 3D `ℝ≥0∞`-valued Lebesgue measure of `temporalPlatoonRegion` when `0 ≤ T`, `0 ≤ W`,
`v0 * T ≤ X`, and `vN * T ≤ X`. -/
theorem volume_temporalPlatoonRegion {T X W v0 vN : ℝ}
    (hT : 0 ≤ T) (hW : 0 ≤ W) (hX0 : v0 * T ≤ X) (hXN : vN * T ≤ X) :
    volume (temporalPlatoonRegion T X W v0 vN) =
      ENNReal.ofReal (temporalPlatoonVolume T X W v0 vN) := by
  rw [Measure.volume_eq_prod,
    Measure.prod_apply (measurableSet_temporalPlatoonRegion T X W v0 vN)]
  have hfiber : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' temporalPlatoonRegion T X W v0 vN) =
        (Icc 0 T).indicator
          (fun t : ℝ ↦ ENNReal.ofReal (X - v0 * T + v0 * t - vN * t) * ENNReal.ofReal W) t := by
    intro t
    by_cases ht : t ∈ Icc 0 T
    · have hpre : Prod.mk t ⁻¹' temporalPlatoonRegion T X W v0 vN =
          Icc (vN * t) (X - v0 * T + v0 * t) ×ˢ Icc 0 W := by
        ext ⟨x, y⟩; simp only [mem_preimage, mem_temporalPlatoonRegion_iff, mem_prod]
        exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨ht, h.2, h.1⟩⟩
      rw [indicator_of_mem ht, hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        Real.volume_Icc, sub_zero]
    · have hpre : Prod.mk t ⁻¹' temporalPlatoonRegion T X W v0 vN = ∅ := by
        ext ⟨x, y⟩; simp only [mem_preimage, mem_temporalPlatoonRegion_iff,
          mem_empty_iff_false, iff_false]
        exact fun h ↦ ht h.1
      rw [indicator_of_notMem ht, hpre, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Icc]
  have hslice : ∀ t ∈ Icc 0 T, 0 ≤ X - v0 * T + v0 * t - vN * t := fun t ⟨ht0, htT⟩ ↦ by
    rcases eq_or_lt_of_le hT with rfl | hTpos
    · have ht_zero : t = 0 := le_antisymm htT ht0
      subst ht_zero; linarith
    · have hcomb : 0 ≤ (T - t) * (X - v0 * T) + t * (X - vN * T) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr htT) (sub_nonneg.mpr hX0))
          (mul_nonneg ht0 (sub_nonneg.mpr hXN))
      have hid : (T - t) * (X - v0 * T) + t * (X - vN * T) =
          T * (X - v0 * T + v0 * t - vN * t) := by ring
      nlinarith
  rw [setLIntegral_ofReal_affine_mul hT hW (a := X - v0 * T) (b := v0 - vN)
    (fun u ↦ by ring) hslice]
  congr 1; rw [temporalPlatoonVolume_def]; ring

/-- The 3D Lebesgue measure of `temporalPlatoonRegion` is finite when `0 ≤ T`, `0 ≤ W`,
`v0 * T ≤ X`, and `vN * T ≤ X`. -/
theorem volume_temporalPlatoonRegion_ne_top {T X W v0 vN : ℝ}
    (hT : 0 ≤ T) (hW : 0 ≤ W) (hX0 : v0 * T ≤ X) (hXN : vN * T ≤ X) :
    volume (temporalPlatoonRegion T X W v0 vN) ≠ ⊤ := by
  rw [volume_temporalPlatoonRegion hT hW hX0 hXN]; exact ENNReal.ofReal_ne_top

/-- The real-valued 3D Lebesgue volume `(volume (temporalPlatoonRegion T X W v0 vN)).toReal` equals
`temporalPlatoonVolume T X W v0 vN` when `0 ≤ T`, `0 ≤ W`, `v0 * T ≤ X`, and `vN * T ≤ X`. -/
theorem toReal_volume_temporalPlatoonRegion {T X W v0 vN : ℝ}
    (hT : 0 ≤ T) (hW : 0 ≤ W) (hX0 : v0 * T ≤ X) (hXN : vN * T ≤ X) :
    (volume (temporalPlatoonRegion T X W v0 vN)).toReal = temporalPlatoonVolume T X W v0 vN := by
  rw [volume_temporalPlatoonRegion hT hW hX0 hXN, ENNReal.toReal_ofReal]
  have hfac : temporalPlatoonVolume T X W v0 vN =
      T * W / 2 * ((X - v0 * T) + (X - vN * T)) := by rw [temporalPlatoonVolume_def]; ring
  rw [hfac]
  exact mul_nonneg (div_nonneg (mul_nonneg hT hW) zero_le_two)
    (add_nonneg (sub_nonneg.mpr hX0) (sub_nonneg.mpr hXN))

/-- For `0 < T`, `0 < W`, `0 < v0`, and `0 < vN`, `printedTemporalPlatoonVolume T X W v0 vN` agrees
with `temporalPlatoonVolume T X W v0 vN` if and only if `v0 + vN = 1 / v0 + 1 / vN`. -/
theorem printedTemporalPlatoonVolume_eq_iff {T X W v0 vN : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hv0 : 0 < v0) (hvN : 0 < vN) :
    printedTemporalPlatoonVolume T X W v0 vN = temporalPlatoonVolume T X W v0 vN ↔
      v0 + vN = 1 / v0 + 1 / vN := by
  have hc : 1 / v0 + 1 / vN = (v0 + vN) / (v0 * vN) := one_div_add_one_div hv0.ne' hvN.ne'
  rw [printedTemporalPlatoonVolume_def, temporalPlatoonVolume_def, hc]
  have hTW : T ^ 2 * W / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hT.ne') hW.ne') two_ne_zero
  constructor <;> intro h
  · exact (mul_left_cancel₀ hTW (by linarith)).symm
  · rw [← h]

/-- For `0 < T`, `0 < W`, `0 < v0`, and `0 < vN`, `printedTemporalPlatoonVolume` agrees with
`temporalPlatoonVolume` if and only if `v0 * vN = 1`. -/
theorem printedTemporalPlatoonVolume_eq_iff_mul_eq_one {T X W v0 vN : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hv0 : 0 < v0) (hvN : 0 < vN) :
    printedTemporalPlatoonVolume T X W v0 vN = temporalPlatoonVolume T X W v0 vN ↔
      v0 * vN = 1 := by
  rw [printedTemporalPlatoonVolume_eq_iff hT hW hv0 hvN, one_div_add_one_div hv0.ne' hvN.ne',
    eq_div_iff (mul_pos hv0 hvN).ne']
  constructor <;> intro h
  · exact mul_left_cancel₀ (add_pos hv0 hvN).ne' (by linarith)
  · rw [h, mul_one]

/-- Physical counterexample on a six-lane corridor (`W = 21 / 2 = 10.5` m, `X = 100` m, `T = 1` s,
`v0 = 15` m/s, `vN = 10` m/s): all positivity and trajectory-containment hypotheses hold, and the
genuine 3D Lebesgue volume of `temporalPlatoonRegion` disagrees with `printedTemporalPlatoonVolume`
(and similarly for longer duration `T = 6` s where `(15 + 10) * 6 > 100` while `15 * 6 ≤ 100` and
`10 * 6 ≤ 100`). -/
theorem printedTemporalPlatoonVolume_ne_volume_highway :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 21 / 2 ∧ (15 : ℝ) * 1 ≤ 100 ∧ (10 : ℝ) * 1 ≤ 100 ∧
      (volume (temporalPlatoonRegion 1 100 (21 / 2) 15 10)).toReal ≠
        printedTemporalPlatoonVolume 1 100 (21 / 2) 15 10 ∧
      (volume (temporalPlatoonRegion 6 100 (21 / 2) 15 10)).toReal ≠
        printedTemporalPlatoonVolume 6 100 (21 / 2) 15 10 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
    · rw [toReal_volume_temporalPlatoonRegion (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), temporalPlatoonVolume_def, printedTemporalPlatoonVolume_def]
      norm_num

/-- Generalized Edie areal flow of a platoon of `N` vehicles with projected areas `a` and speeds
`v` observed over duration `T` across `temporalPlatoonVolume T X W v0 vN`. -/
def temporalPlatoonArealFlow (T X W v0 vN : ℝ) {N : ℕ} (a v : Fin N → ℝ) : ℝ :=
  meanVehicleArea a * (∑ i, T * v i) / temporalPlatoonVolume T X W v0 vN
theorem temporalPlatoonArealFlow_def (T X W v0 vN : ℝ) {N : ℕ} (a v : Fin N → ℝ) :
    temporalPlatoonArealFlow T X W v0 vN a v =
      meanVehicleArea a * (∑ i, T * v i) / temporalPlatoonVolume T X W v0 vN := by rfl

/-- Generalized Edie areal density of a platoon of `N` vehicles with projected areas `a` observed
over duration `T` across `temporalPlatoonVolume T X W v0 vN`. -/
def temporalPlatoonArealDensity (T X W v0 vN : ℝ) {N : ℕ} (a : Fin N → ℝ) : ℝ :=
  meanVehicleArea a * ((N : ℝ) * T) / temporalPlatoonVolume T X W v0 vN
theorem temporalPlatoonArealDensity_def (T X W v0 vN : ℝ) {N : ℕ} (a : Fin N → ℝ) :
    temporalPlatoonArealDensity T X W v0 vN a =
      meanVehicleArea a * ((N : ℝ) * T) / temporalPlatoonVolume T X W v0 vN := by rfl

/-- Short-time limit of `temporalPlatoonArealFlow` as `T → 0⁺` for `0 < X`, `0 < W`, and `0 < dt`,
recovering `meanVehicleArea a * (∑ i, dt * v i) / (X * dt * W)`. -/
theorem tendsto_temporalPlatoonArealFlow_short_time {X W v0 vN dt : ℝ}
    (hX : 0 < X) (hW : 0 < W) (hdt : 0 < dt) {N : ℕ} (a v : Fin N → ℝ) :
    Tendsto (fun T ↦ temporalPlatoonArealFlow T X W v0 vN a v) (𝓝[>] 0)
      (𝓝 (meanVehicleArea a * (∑ i, dt * v i) / (X * dt * W))) := by
  refine tendsto_platoon_ratio (mul_ne_zero hX.ne' hW.ne')
    (mul_ne_zero (mul_ne_zero hX.ne' hdt.ne') hW.ne') (num := meanVehicleArea a * ∑ i, v i)
    (B := W / 2 * (v0 + vN)) (fun T ↦ ?_) ?_
  · rw [temporalPlatoonArealFlow_def, temporalPlatoonVolume_def, ← Finset.mul_sum]; ring
  · rw [← Finset.mul_sum]; ring

/-- Short-time limit of `temporalPlatoonArealDensity` as `T → 0⁺` for `0 < X`, `0 < W`, and
`0 < dt`, recovering `meanVehicleArea a * (∑ _i : Fin N, dt) / (X * W * dt)`. -/
theorem tendsto_temporalPlatoonArealDensity_short_time {X W v0 vN dt : ℝ}
    (hX : 0 < X) (hW : 0 < W) (hdt : 0 < dt) {N : ℕ} (a : Fin N → ℝ) :
    Tendsto (fun T ↦ temporalPlatoonArealDensity T X W v0 vN a) (𝓝[>] 0)
      (𝓝 (meanVehicleArea a * (∑ _i : Fin N, dt) / (X * W * dt))) := by
  have hXW : X * W ≠ 0 := mul_ne_zero hX.ne' hW.ne'
  refine tendsto_platoon_ratio hXW (mul_ne_zero hXW hdt.ne') (num := meanVehicleArea a * (N : ℝ))
    (B := W / 2 * (v0 + vN)) (fun T ↦ ?_) ?_
  · rw [temporalPlatoonArealDensity_def, temporalPlatoonVolume_def]; ring
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Normalizing the duration-`T` platoon areal flow by `printedTemporalPlatoonVolume T X W v0 vN`
(for `v0 ≠ 0`, `vN ≠ 0`) yields the same `T → 0⁺` limit as `temporalPlatoonArealFlow`. -/
theorem tendsto_printedTemporalPlatoonArealFlow_short_time {X W v0 vN dt : ℝ}
    (hX : 0 < X) (hW : 0 < W) (hv0 : v0 ≠ 0) (hvN : vN ≠ 0) (hdt : 0 < dt)
    {N : ℕ} (a v : Fin N → ℝ) :
    Tendsto
      (fun T ↦ meanVehicleArea a * (∑ i, T * v i) / printedTemporalPlatoonVolume T X W v0 vN)
      (𝓝[>] 0) (𝓝 (meanVehicleArea a * (∑ i, dt * v i) / (X * dt * W))) := by
  have hc : 1 / v0 + 1 / vN = (v0 + vN) / (v0 * vN) := one_div_add_one_div hv0 hvN
  refine tendsto_platoon_ratio (mul_ne_zero hX.ne' hW.ne')
    (mul_ne_zero (mul_ne_zero hX.ne' hdt.ne') hW.ne') (num := meanVehicleArea a * ∑ i, v i)
    (B := W / 2 * ((v0 + vN) / (v0 * vN))) (fun T ↦ ?_) ?_
  · rw [printedTemporalPlatoonVolume_def, hc, ← Finset.mul_sum]; ring
  · rw [← Finset.mul_sum]; ring

/-- Normalizing the duration-`T` platoon areal density by `printedTemporalPlatoonVolume T X W v0 vN`
(for `v0 ≠ 0`, `vN ≠ 0`) yields the same `T → 0⁺` limit as `temporalPlatoonArealDensity`. -/
theorem tendsto_printedTemporalPlatoonArealDensity_short_time {X W v0 vN dt : ℝ}
    (hX : 0 < X) (hW : 0 < W) (hv0 : v0 ≠ 0) (hvN : vN ≠ 0) (hdt : 0 < dt)
    {N : ℕ} (a : Fin N → ℝ) :
    Tendsto
      (fun T ↦ meanVehicleArea a * ((N : ℝ) * T) / printedTemporalPlatoonVolume T X W v0 vN)
      (𝓝[>] 0) (𝓝 (meanVehicleArea a * (∑ _i : Fin N, dt) / (X * W * dt))) := by
  have hc : 1 / v0 + 1 / vN = (v0 + vN) / (v0 * vN) := one_div_add_one_div hv0 hvN
  have hXW : X * W ≠ 0 := mul_ne_zero hX.ne' hW.ne'
  refine tendsto_platoon_ratio hXW (mul_ne_zero hXW hdt.ne') (num := meanVehicleArea a * (N : ℝ))
    (B := W / 2 * ((v0 + vN) / (v0 * vN))) (fun T ↦ ?_) ?_
  · rw [printedTemporalPlatoonVolume_def, hc]; ring
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Short-time limit as `T → 0⁺` of the Edie areal flow normalized directly by the genuine 3D
Lebesgue measure `(volume (temporalPlatoonRegion T X W v0 vN)).toReal`. -/
theorem tendsto_edieArealFlow_temporalPlatoonRegion_short_time {X W v0 vN dt : ℝ}
    (hX : 0 < X) (hW : 0 < W) (hdt : 0 < dt) {N : ℕ} (a v : Fin N → ℝ) :
    Tendsto
      (fun T ↦ edieArealFlow (volume (temporalPlatoonRegion T X W v0 vN)).toReal
        (meanVehicleArea a) (fun i ↦ T * v i))
      (𝓝[>] 0) (𝓝 (meanVehicleArea a * (∑ i, dt * v i) / (X * dt * W))) := by
  refine (tendsto_temporalPlatoonArealFlow_short_time (v0 := v0) (vN := vN) hX hW hdt a v).congr'
    ?_
  have hev0 : ∀ᶠ T in 𝓝[>] (0 : ℝ), v0 * T ≤ X := by
    have hcont : Continuous fun T : ℝ ↦ v0 * T := continuous_const.mul continuous_id
    have h0 : Tendsto (fun T : ℝ ↦ v0 * T) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto 0
    exact (h0.eventually (Iic_mem_nhds hX)).filter_mono nhdsWithin_le_nhds
  have hevN : ∀ᶠ T in 𝓝[>] (0 : ℝ), vN * T ≤ X := by
    have hcont : Continuous fun T : ℝ ↦ vN * T := continuous_const.mul continuous_id
    have h0 : Tendsto (fun T : ℝ ↦ vN * T) (𝓝 0) (𝓝 0) := by simpa using hcont.tendsto 0
    exact (h0.eventually (Iic_mem_nhds hX)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hev0, hevN] with T (hT : 0 < T) hTX0 hTXN
  rw [edieArealFlow_def, toReal_volume_temporalPlatoonRegion hT.le hW.le hTX0 hTXN,
    temporalPlatoonArealFlow_def]

end ArealContinuumTraffic

end
end
