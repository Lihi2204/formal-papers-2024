module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maxim Olshanii and Danshyl Boodhoo, "Can one hear the full nonlinearity of a PDE from its small
excitations?", arXiv:2407.05215v2 (SciPost Phys. Core 8, 055 (2025),
DOI: 10.21468/SciPostPhysCore.8.3.055), https://arxiv.org/abs/2407.05215v2. Original paper
copyright (c) 2024–2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Basic.Real.Sign
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Harmonic Oscillator and Dirac Delta Well Examples of Inverse Linearization

This file formalizes the harmonic oscillator and Dirac delta-well worked examples of the inverse
linearization procedure, recovering the blank-Gordon nonlinearity `F(u)` from the linear stability
potential `V(x)` and its ground-state eigenfunction `ψ(x)`.

For the harmonic oscillator (`V(x) = 4 x²`, `E₀ = 2`), the Gaussian ground state `exp (-x²)`
integrates to the Gauss error function `erf x`, yielding a nonanalytic nonlinearity expressed in
terms of the inverse error function `erfInv u`.

For the attractive Dirac delta well (`V(x) = -δ(x)`, `E₀ = -1/4`), the ground state
`exp (-|x| / 2)` integrates to the sawtooth-Gordon kink `sign(x) (1 - exp (-|x| / 2))` with
piecewise-linear nonlinearity `F(u) = (1 / 4) (u - sign(u))`. Alongside the classical pointwise
identities away from the origin, we establish the exact distributional identities in
`𝓓'((⊤ : Opens ℝ), ℝ)` for the singular Schrödinger equation, the blank-Gordon equation, and the
distributional derivatives of the sawtooth nonlinearity.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_05215.InverseLinearization`:

### Harmonic oscillator (`V(x) = 4 x²`, `E₀ = 2`)
* `harmonicGroundState` — the Gaussian ground state `x ↦ exp (-x²)`.
* `schrodinger_harmonicOscillator` — the stationary Schrödinger equation
  `-ψ''(x) + 4 x² ψ(x) = 2 ψ(x)`.
* `integral_Iic_harmonicGroundState` and `harmonic_kink_eq_erf` — the half-line integral yielding
  `erf x`.
* `harmonicNonlinearity` — the nonlinearity `u ↦ -(4 exp (-(erfInv u)²) erfInv u) / √π`.
* `harmonic_blankGordon` — `erf''(x) = harmonicNonlinearity (erf x)`.
* `hasDerivAt_harmonicNonlinearity` and `hasDerivAt_harmonicNonlinearity_erf` — the linearization
  identity `F'(erf x) = 4 x² - 2 = V(x) - E₀`.

### Dirac delta well and sawtooth-Gordon equation (`V(x) = -δ(x)`, `E₀ = -1/4`)
* `deltaWellGroundState` — the ground state `x ↦ exp (-|x| / 2)`.
* `sawtoothKink` — the kink `x ↦ sign(x) (1 - exp (-|x| / 2))`.
* `sawtoothNonlinearity` — the nonlinearity `u ↦ (1 / 4) (u - sign(u))`.
* `integral_Iic_deltaWellGroundState` and `deltaWell_kink_eq_sawtoothKink` — the half-line
  integral yielding `sawtoothKink x`.
* `hasDerivAt_sawtoothKink`, `strictMono_sawtoothKink`, and `range_sawtoothKink` — global `C¹`
  regularity, strict monotonicity, and image `(-1, 1)`.
* `sawtooth_blankGordon_of_ne_zero` and `hasDerivAt_sawtoothNonlinearity_of_ne_zero` — classical
  pointwise identities away from `0`.
* `distributional_schrodinger_deltaWell` — the distributional Schrödinger equation
  `-∂₁² T_ψ - δ₀ = (-1 / 4) • T_ψ` in `𝓓'((⊤ : Opens ℝ), ℝ)`.
* `distributional_blankGordon_sawtooth` — the distributional blank-Gordon equation
  `∂₁² T_{ubar} = T_{F ∘ ubar}`.
* `distributional_deriv_sawtoothNonlinearity` and
  `distributional_deriv_sawtoothNonlinearity_comp` — the distributional derivatives of `F` and
  `F ∘ ubar`.

## Source correspondence

Corresponds to `arXiv:2407.05215v2`, Table `\ref{tab:ground_state}` (rows 5 and 6) and the
accompanying discussion of the Dirac delta-well (sawtooth-Gordon) and harmonic oscillator examples.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped Distributions LineDeriv Topology

namespace Papers.arxiv_2407_05215.InverseLinearization

noncomputable section

/-! ### Harmonic oscillator (`V(x) = 4 x²`, `E₀ = 2`) -/

/-- The unnormalized ground-state eigenfunction `x ↦ exp (-x²)` of the harmonic oscillator
potential `V(x) = 4 x²` with eigenvalue `E₀ = 2`. -/
def harmonicGroundState (x : ℝ) : ℝ :=
  Real.exp (-x ^ 2)

/-- Unfolding lemma for `harmonicGroundState`. -/
theorem harmonicGroundState_def (x : ℝ) :
    harmonicGroundState x = Real.exp (-x ^ 2) :=
  rfl

@[simp]
theorem harmonicGroundState_zero : harmonicGroundState 0 = 1 := by
  simp [harmonicGroundState_def]

@[simp]
theorem harmonicGroundState_neg (x : ℝ) :
    harmonicGroundState (-x) = harmonicGroundState x := by
  simp [harmonicGroundState_def]

/-- The harmonic oscillator ground state is strictly positive everywhere. -/
theorem harmonicGroundState_pos (x : ℝ) : 0 < harmonicGroundState x := by
  rw [harmonicGroundState_def]
  exact Real.exp_pos _

/-- First derivative of `harmonicGroundState`. -/
theorem hasDerivAt_harmonicGroundState (x : ℝ) :
    HasDerivAt harmonicGroundState (-2 * x * harmonicGroundState x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x := by
    convert (hasDerivAt_pow 2 x).neg using 1
    simp [pow_one]
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
      (Real.exp (-x ^ 2) * (-(2 * x))) x :=
    h1.exp
  convert h2 using 1
  · ext t
    exact (harmonicGroundState_def t).symm
  · rw [harmonicGroundState_def]
    ring

/-- First derivative of `harmonicGroundState`, in `deriv` form. -/
theorem deriv_harmonicGroundState (x : ℝ) :
    deriv harmonicGroundState x = -2 * x * harmonicGroundState x :=
  (hasDerivAt_harmonicGroundState x).deriv

/-- Second derivative of `harmonicGroundState`. -/
theorem hasDerivAt_deriv_harmonicGroundState (x : ℝ) :
    HasDerivAt (deriv harmonicGroundState) ((4 * x ^ 2 - 2) * harmonicGroundState x) x := by
  have hfn : deriv harmonicGroundState = fun t ↦ -2 * t * harmonicGroundState t :=
    funext deriv_harmonicGroundState
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
  have hprod := hlin.mul (hasDerivAt_harmonicGroundState x)
  convert hprod using 1
  ring

/-- The Gaussian function `exp (-x²)` satisfies the stationary Schrödinger equation
`-ψ''(x) + 4 x² ψ(x) = 2 ψ(x)` for the harmonic oscillator potential `V(x) = 4 x²` with
ground-state energy `E₀ = 2`. -/
theorem schrodinger_harmonicOscillator (x : ℝ) :
    -deriv (deriv harmonicGroundState) x + (4 * x ^ 2) * harmonicGroundState x =
      2 * harmonicGroundState x := by
  rw [(hasDerivAt_deriv_harmonicGroundState x).deriv]
  ring

private theorem integral_Iic_zero_exp_neg_sq :
    ∫ t in Iic (0 : ℝ), Real.exp (-t ^ 2) = √Real.pi / 2 := by
  have hcomp : ∫ t in Iic (0 : ℝ), Real.exp (-t ^ 2) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
    have h := integral_comp_neg_Ioi (c := (0 : ℝ)) (fun t : ℝ ↦ Real.exp (-t ^ 2))
    simpa only [neg_zero, neg_sq] using h.symm
  rw [hcomp]
  simpa using integral_gaussian_Ioi (1 : ℝ)

/-- The half-line integral of `harmonicGroundState` evaluates to
`(√π / 2) * (1 + erf x)`. -/
theorem integral_Iic_harmonicGroundState (x : ℝ) :
    ∫ t in Iic x, harmonicGroundState t = √Real.pi / 2 * (1 + TauCeti.Real.erf x) := by
  have hf_int : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
  have hsplit : ∫ t in Iic x, Real.exp (-t ^ 2) =
      (∫ t in Iic (0 : ℝ), Real.exp (-t ^ 2)) + ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx,
        ← MeasureTheory.setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioc_eq_Iic hx]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
      have hu : ∫ t in Iic (0 : ℝ), Real.exp (-t ^ 2) =
          (∫ t in Iic x, Real.exp (-t ^ 2)) + ∫ t in Ioc x 0, Real.exp (-t ^ 2) := by
        rw [← MeasureTheory.setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hf_int.integrableOn hf_int.integrableOn, Iic_union_Ioc_eq_Iic hx]
      linarith
  have hpi : √Real.pi ≠ 0 := by positivity
  calc
    ∫ t in Iic x, harmonicGroundState t
      = ∫ t in Iic x, Real.exp (-t ^ 2) := by
          simp_rw [harmonicGroundState_def]
    _ = (∫ t in Iic (0 : ℝ), Real.exp (-t ^ 2)) + ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := hsplit
    _ = √Real.pi / 2 + ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
          rw [integral_Iic_zero_exp_neg_sq]
    _ = √Real.pi / 2 * (1 + TauCeti.Real.erf x) := by
          rw [TauCeti.Real.erf_def]
          field_simp

/-- The inverse-linearization kink integral for the harmonic oscillator with scaling
`A = 2 / √π` and shift `B = -√π / 2` recovers `TauCeti.Real.erf`. -/
theorem harmonic_kink_eq_erf (x : ℝ) :
    (2 / √Real.pi) * (-(√Real.pi / 2) + ∫ t in Iic x, harmonicGroundState t) =
      TauCeti.Real.erf x := by
  have hpi : √Real.pi ≠ 0 := by positivity
  rw [integral_Iic_harmonicGroundState]
  field_simp
  ring

/-- The blank-Gordon nonlinearity `u ↦ -(4 exp (-(erfInv u)²) erfInv u) / √π` associated with
the harmonic oscillator linear stability problem. -/
def harmonicNonlinearity (u : ℝ) : ℝ :=
  -(4 * Real.exp (-(Real.erfInv u) ^ 2) * Real.erfInv u) / √Real.pi

/-- Unfolding lemma for `harmonicNonlinearity`. -/
theorem harmonicNonlinearity_def (u : ℝ) :
    harmonicNonlinearity u =
      -(4 * Real.exp (-(Real.erfInv u) ^ 2) * Real.erfInv u) / √Real.pi :=
  rfl

@[simp]
theorem harmonicNonlinearity_zero : harmonicNonlinearity 0 = 0 := by
  simp [harmonicNonlinearity_def]

@[simp]
theorem harmonicNonlinearity_neg (u : ℝ) :
    harmonicNonlinearity (-u) = -harmonicNonlinearity u := by
  rw [harmonicNonlinearity_def, harmonicNonlinearity_def, Real.erfInv_neg]
  ring_nf

/-- The error function satisfies the stationary blank-Gordon equation
`erf''(x) = harmonicNonlinearity (erf x)` for all `x : ℝ`. -/
theorem harmonic_blankGordon (x : ℝ) :
    deriv (deriv TauCeti.Real.erf) x = harmonicNonlinearity (TauCeti.Real.erf x) := by
  have h1 : deriv TauCeti.Real.erf = fun t ↦ (2 / √Real.pi) * harmonicGroundState t := by
    ext t
    rw [TauCeti.Real.deriv_erf, harmonicGroundState_def]
  rw [h1]
  have hd : HasDerivAt (fun t ↦ (2 / √Real.pi) * harmonicGroundState t)
      ((2 / √Real.pi) * (-2 * x * harmonicGroundState x)) x :=
    (hasDerivAt_harmonicGroundState x).const_mul (2 / √Real.pi)
  rw [hd.deriv, harmonicNonlinearity_def, Real.erfInv_erf, harmonicGroundState_def]
  ring

/-- On `(-1, 1)`, the derivative of `harmonicNonlinearity` equals `4 * (erfInv u)² - 2`. -/
theorem hasDerivAt_harmonicNonlinearity {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt harmonicNonlinearity (4 * Real.erfInv u ^ 2 - 2) u := by
  let g : ℝ → ℝ := fun t ↦ -(4 / √Real.pi) * (Real.exp (-t ^ 2) * t)
  have hcomp : harmonicNonlinearity = g ∘ Real.erfInv := by
    ext v
    simp only [g, Function.comp_apply, harmonicNonlinearity_def]
    ring
  rw [hcomp]
  have hg : HasDerivAt g
      (-(4 / √Real.pi) * (Real.exp (-(Real.erfInv u) ^ 2) * (1 - 2 * Real.erfInv u ^ 2)))
      (Real.erfInv u) := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2))
        (Real.exp (-(Real.erfInv u) ^ 2) * (-(2 * Real.erfInv u))) (Real.erfInv u) := by
      have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * Real.erfInv u)) (Real.erfInv u) := by
        convert (hasDerivAt_pow 2 (Real.erfInv u)).neg using 1
        simp [pow_one]
      exact hsq.exp
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2) * t)
        (Real.exp (-(Real.erfInv u) ^ 2) * (1 - 2 * Real.erfInv u ^ 2)) (Real.erfInv u) := by
      convert hexp.mul (hasDerivAt_id (Real.erfInv u)) using 1
      · ext t
        simp [mul_comm]
      · simp [id_eq]
        ring
    exact hmul.const_mul (-(4 / √Real.pi))
  have hchain := hg.comp u (Real.hasDerivAt_erfInv hu)
  have hpi : √Real.pi ≠ 0 := by positivity
  have hexp_mul : Real.exp (-(Real.erfInv u) ^ 2) * Real.exp (Real.erfInv u ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  convert hchain using 1
  calc
    4 * Real.erfInv u ^ 2 - 2
      = -(4 / √Real.pi) * (1 - 2 * Real.erfInv u ^ 2) * (√Real.pi / 2) * 1 := by
          field_simp
          ring
    _ = -(4 / √Real.pi) * (1 - 2 * Real.erfInv u ^ 2) * (√Real.pi / 2) *
          (Real.exp (-(Real.erfInv u) ^ 2) * Real.exp (Real.erfInv u ^ 2)) := by
          rw [hexp_mul]
    _ = -(4 / √Real.pi) * (Real.exp (-(Real.erfInv u) ^ 2) * (1 - 2 * Real.erfInv u ^ 2)) *
          (√Real.pi / 2 * Real.exp (Real.erfInv u ^ 2)) := by
          ring

/-- Evaluating the derivative of `harmonicNonlinearity` along the kink `erf x` recovers the
shifted harmonic oscillator potential `V(x) - E₀ = 4 x² - 2`. -/
theorem hasDerivAt_harmonicNonlinearity_erf (x : ℝ) :
    HasDerivAt harmonicNonlinearity (4 * x ^ 2 - 2) (TauCeti.Real.erf x) := by
  have hx : TauCeti.Real.erf x ∈ Ioo (-1 : ℝ) 1 :=
    ⟨TauCeti.Real.neg_one_lt_erf x, TauCeti.Real.erf_lt_one x⟩
  simpa [Real.erfInv_erf] using hasDerivAt_harmonicNonlinearity hx

/-- The `deriv` form of `hasDerivAt_harmonicNonlinearity_erf`. -/
theorem deriv_harmonicNonlinearity_erf (x : ℝ) :
    deriv harmonicNonlinearity (TauCeti.Real.erf x) = 4 * x ^ 2 - 2 :=
  (hasDerivAt_harmonicNonlinearity_erf x).deriv

/-! ### Dirac delta well and sawtooth-Gordon equation (`V(x) = -δ(x)`, `E₀ = -1/4`) -/

/-- The unnormalized ground-state eigenfunction `x ↦ exp (-|x| / 2)` of the attractive Dirac
delta-well potential `V(x) = -δ(x)` with ground-state energy `E₀ = -1/4`. -/
def deltaWellGroundState (x : ℝ) : ℝ :=
  Real.exp (-|x| / 2)

/-- Unfolding lemma for `deltaWellGroundState`. -/
theorem deltaWellGroundState_def (x : ℝ) :
    deltaWellGroundState x = Real.exp (-|x| / 2) :=
  rfl

@[simp]
theorem deltaWellGroundState_zero : deltaWellGroundState 0 = 1 := by
  simp [deltaWellGroundState_def]

@[simp]
theorem deltaWellGroundState_neg (x : ℝ) :
    deltaWellGroundState (-x) = deltaWellGroundState x := by
  simp [deltaWellGroundState_def]

/-- The Dirac delta-well ground state is strictly positive everywhere. -/
theorem deltaWellGroundState_pos (x : ℝ) : 0 < deltaWellGroundState x := by
  rw [deltaWellGroundState_def]
  exact Real.exp_pos _

/-- The Dirac delta-well ground state is bounded above by `1`. -/
theorem deltaWellGroundState_le_one (x : ℝ) : deltaWellGroundState x ≤ 1 := by
  rw [deltaWellGroundState_def, Real.exp_le_one_iff]
  have h : 0 ≤ |x| := abs_nonneg x
  linarith

/-- The Dirac delta-well ground state is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_deltaWellGroundState : Continuous deltaWellGroundState := by
  have h : deltaWellGroundState = fun x ↦ Real.exp (-|x| / 2) := funext deltaWellGroundState_def
  rw [h]
  fun_prop

/-- The stationary kink soliton `x ↦ sign(x) * (1 - exp (-|x| / 2))` of the sawtooth-Gordon
equation. -/
def sawtoothKink (x : ℝ) : ℝ :=
  Real.sign x * (1 - Real.exp (-|x| / 2))

/-- Unfolding lemma for `sawtoothKink`. -/
theorem sawtoothKink_def (x : ℝ) :
    sawtoothKink x = Real.sign x * (1 - Real.exp (-|x| / 2)) :=
  rfl

@[simp]
theorem sawtoothKink_zero : sawtoothKink 0 = 0 := by
  simp [sawtoothKink_def]

@[simp]
theorem sawtoothKink_neg (x : ℝ) : sawtoothKink (-x) = -sawtoothKink x := by
  rw [sawtoothKink_def, sawtoothKink_def, Real.sign_neg, abs_neg]
  ring

/-- Formula for `sawtoothKink` on the nonnegative half-line. -/
theorem sawtoothKink_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    sawtoothKink x = 1 - Real.exp (-x / 2) := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [sawtoothKink_def, Real.sign_of_pos hpos, abs_of_pos hpos, one_mul]

/-- Formula for `sawtoothKink` on the nonpositive half-line. -/
theorem sawtoothKink_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    sawtoothKink x = Real.exp (x / 2) - 1 := by
  rcases hx.eq_or_lt with rfl | hneg
  · simp
  · rw [sawtoothKink_def, Real.sign_of_neg hneg, abs_of_neg hneg]
    ring_nf

/-- The piecewise-linear sawtooth-Gordon nonlinearity `u ↦ (1 / 4) * (u - sign(u))`. -/
def sawtoothNonlinearity (u : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (u - Real.sign u)

/-- Unfolding lemma for `sawtoothNonlinearity`. -/
theorem sawtoothNonlinearity_def (u : ℝ) :
    sawtoothNonlinearity u = (1 / 4 : ℝ) * (u - Real.sign u) :=
  rfl

@[simp]
theorem sawtoothNonlinearity_zero : sawtoothNonlinearity 0 = 0 := by
  simp [sawtoothNonlinearity_def]

@[simp]
theorem sawtoothNonlinearity_neg (u : ℝ) :
    sawtoothNonlinearity (-u) = -sawtoothNonlinearity u := by
  rw [sawtoothNonlinearity_def, sawtoothNonlinearity_def, Real.sign_neg]
  ring

/-- Composing `sawtoothNonlinearity` with `sawtoothKink` yields
`-(1 / 4) * sign(x) * deltaWellGroundState x` everywhere on `ℝ`. -/
theorem sawtoothNonlinearity_comp_sawtoothKink (x : ℝ) :
    sawtoothNonlinearity (sawtoothKink x) =
      -(1 / 4 : ℝ) * Real.sign x * deltaWellGroundState x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hlt : sawtoothKink x < 0 := by
      rw [sawtoothKink_of_nonpos hx.le]
      have : Real.exp (x / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [sawtoothNonlinearity_def, Real.sign_of_neg hlt, sawtoothKink_of_nonpos hx.le,
      Real.sign_of_neg hx, deltaWellGroundState_def, abs_of_neg hx]
    ring_nf
  · simp
  · have hgt : 0 < sawtoothKink x := by
      rw [sawtoothKink_of_nonneg hx.le]
      have : Real.exp (-x / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [sawtoothNonlinearity_def, Real.sign_of_pos hgt, sawtoothKink_of_nonneg hx.le,
      Real.sign_of_pos hx, deltaWellGroundState_def, abs_of_pos hx]
    ring

private theorem hasDerivAt_two_exp_half (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (s / 2)) (Real.exp (t / 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t :=
    (hasDerivAt_id t).div_const 2
  have h2 := h1.exp.const_mul (2 : ℝ)
  convert h2 using 1
  ring

private theorem hasDerivAt_neg_two_exp_neg_half (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (-s / 2)) (Real.exp (-t / 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2 : ℝ) t := by
    simpa using (hasDerivAt_id t).neg.div_const 2
  have h2 := h1.exp.const_mul (-2 : ℝ)
  convert h2 using 1
  ring

private theorem integrableOn_Iic_exp_half (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (t / 2)) (Iic x) volume := by
  have htend : Tendsto (fun t : ℝ ↦ 2 * Real.exp (t / 2)) atBot (𝓝 (0 : ℝ)) := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / 2) atBot atBot :=
      Filter.Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul (2 : ℝ)
  refine MeasureTheory.integrableOn_Iic_of_intervalIntegral_norm_tendsto
    (2 * Real.exp (x / 2)) x (fun a ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (t / 2)).integrableOn_Ioc) tendsto_id ?_
  have hlim : Tendsto (fun a : ℝ ↦ 2 * Real.exp (x / 2) - 2 * Real.exp (a / 2))
      atBot (𝓝 (2 * Real.exp (x / 2) - 0)) :=
    tendsto_const_nhds.sub htend
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_le_atBot x] with a ha
  have hnorm : ∫ t in a..x, ‖Real.exp (t / 2)‖ = ∫ t in a..x, Real.exp (t / 2) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact abs_of_nonneg (Real.exp_pos _).le
  change 2 * Real.exp (x / 2) - 2 * Real.exp (a / 2) = ∫ t in a..x, ‖Real.exp (t / 2)‖
  rw [hnorm, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_two_exp_half t)
    ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t / 2)).intervalIntegrable _ _)]

private theorem integral_Iic_exp_half (x : ℝ) :
    ∫ t in Iic x, Real.exp (t / 2) = 2 * Real.exp (x / 2) := by
  have htend : Tendsto (fun t : ℝ ↦ 2 * Real.exp (t / 2)) atBot (𝓝 (0 : ℝ)) := by
    have hdiv : Tendsto (fun t : ℝ ↦ t / 2) atBot atBot :=
      Filter.Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hdiv).const_mul (2 : ℝ)
  have h := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (f := fun t ↦ 2 * Real.exp (t / 2)) (f' := fun t ↦ Real.exp (t / 2)) (a := x) (m := 0)
    (fun t _ ↦ hasDerivAt_two_exp_half t) (integrableOn_Iic_exp_half x) htend
  simpa using h

private theorem intervalIntegral_zero_deltaWellGroundState (x : ℝ) :
    ∫ t in (0 : ℝ)..x, deltaWellGroundState t = 2 * sawtoothKink x := by
  rcases le_total 0 x with hx | hx
  · have hcongr : ∫ t in (0 : ℝ)..x, deltaWellGroundState t =
        ∫ t in (0 : ℝ)..x, Real.exp (-t / 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx] at ht
      rw [deltaWellGroundState_def, abs_of_nonneg ht.1]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_neg_two_exp_neg_half t)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t / 2)).intervalIntegrable _ _)]
    rw [sawtoothKink_of_nonneg hx]
    simp
    ring
  · have hcongr : ∫ t in (0 : ℝ)..x, deltaWellGroundState t =
        ∫ t in (0 : ℝ)..x, Real.exp (t / 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_ge hx] at ht
      rw [deltaWellGroundState_def, abs_of_nonpos ht.2]
      ring_nf
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_two_exp_half t)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t / 2)).intervalIntegrable _ _)]
    rw [sawtoothKink_of_nonpos hx]
    simp
    ring

private theorem integrableOn_Iic_deltaWellGroundState (x : ℝ) :
    IntegrableOn deltaWellGroundState (Iic x) volume := by
  have hneg : IntegrableOn deltaWellGroundState (Iic (0 : ℝ)) volume := by
    refine (integrableOn_Iic_exp_half 0).congr_fun (fun t ht ↦ ?_) measurableSet_Iic
    rw [deltaWellGroundState_def, abs_of_nonpos ht]
    ring_nf
  rcases le_total 0 x with hx | hx
  · rw [← Iic_union_Ioc_eq_Iic hx]
    exact hneg.union (continuous_deltaWellGroundState.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  · exact hneg.mono_set (Iic_subset_Iic.mpr hx)

/-- The half-line integral of `deltaWellGroundState` evaluates to `2 + 2 * sawtoothKink x`
for every `x : ℝ`. -/
theorem integral_Iic_deltaWellGroundState (x : ℝ) :
    ∫ t in Iic x, deltaWellGroundState t = 2 + 2 * sawtoothKink x := by
  have h0 : ∫ t in Iic (0 : ℝ), deltaWellGroundState t = 2 := by
    have hcongr : ∫ t in Iic (0 : ℝ), deltaWellGroundState t =
        ∫ t in Iic (0 : ℝ), Real.exp (t / 2) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun t ht ↦ ?_
      rw [deltaWellGroundState_def, abs_of_nonpos ht]
      ring_nf
    rw [hcongr, integral_Iic_exp_half]
    simp
  have hsplit : ∫ t in Iic x, deltaWellGroundState t =
      (∫ t in Iic (0 : ℝ), deltaWellGroundState t) + ∫ t in (0 : ℝ)..x, deltaWellGroundState t := by
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx,
        ← MeasureTheory.setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrableOn_Iic_deltaWellGroundState 0)
          (continuous_deltaWellGroundState.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
        Iic_union_Ioc_eq_Iic hx]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
      have hu : ∫ t in Iic (0 : ℝ), deltaWellGroundState t =
          (∫ t in Iic x, deltaWellGroundState t) + ∫ t in Ioc x 0, deltaWellGroundState t := by
        rw [← MeasureTheory.setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrableOn_Iic_deltaWellGroundState x)
          (continuous_deltaWellGroundState.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
          Iic_union_Ioc_eq_Iic hx]
      linarith
  rw [hsplit, h0, intervalIntegral_zero_deltaWellGroundState]

/-- The inverse-linearization kink integral for the Dirac delta well with scaling `A = 1/2` and
shift `B = -2` recovers `sawtoothKink` everywhere on `ℝ`. -/
theorem deltaWell_kink_eq_sawtoothKink (x : ℝ) :
    (1 / 2 : ℝ) * (-2 + ∫ t in Iic x, deltaWellGroundState t) = sawtoothKink x := by
  rw [integral_Iic_deltaWellGroundState]
  ring

/-- The sawtooth-Gordon kink is everywhere differentiable (including at `x = 0`), with derivative
`(1 / 2) * deltaWellGroundState x`. -/
theorem hasDerivAt_sawtoothKink (x : ℝ) :
    HasDerivAt sawtoothKink ((1 / 2 : ℝ) * deltaWellGroundState x) x := by
  have heq : sawtoothKink = fun t ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, deltaWellGroundState s := by
    ext t
    rw [intervalIntegral_zero_deltaWellGroundState]
    ring
  rw [heq]
  exact ((continuous_deltaWellGroundState.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul
    (1 / 2 : ℝ)

/-- The derivative of `sawtoothKink`, in `deriv` form. -/
theorem deriv_sawtoothKink (x : ℝ) :
    deriv sawtoothKink x = (1 / 2 : ℝ) * deltaWellGroundState x :=
  (hasDerivAt_sawtoothKink x).deriv

/-- The sawtooth-Gordon kink is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_sawtoothKink : Continuous sawtoothKink :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sawtoothKink x).continuousAt

/-- The sawtooth-Gordon kink is strictly increasing on `ℝ`. -/
theorem strictMono_sawtoothKink : StrictMono sawtoothKink :=
  strictMono_of_hasDerivAt_pos hasDerivAt_sawtoothKink fun x ↦ by
    have := deltaWellGroundState_pos x
    positivity

/-- The sawtooth-Gordon kink maps `ℝ` onto the open interval `(-1, 1)`. -/
theorem range_sawtoothKink : Set.range sawtoothKink = Ioo (-1 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rcases le_total 0 x with hx | hx
    · rw [sawtoothKink_of_nonneg hx]
      have hpos : 0 < Real.exp (-x / 2) := Real.exp_pos _
      have hle : Real.exp (-x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
    · rw [sawtoothKink_of_nonpos hx]
      have hpos : 0 < Real.exp (x / 2) := Real.exp_pos _
      have hle : Real.exp (x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact ⟨by linarith, by linarith⟩
  · intro y hy
    have htop : Tendsto sawtoothKink atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-x / 2)) atTop (𝓝 (1 - 0 : ℝ)) := by
        refine tendsto_const_nhds.sub ?_
        have hdiv : Tendsto (fun x : ℝ ↦ -x / 2) atTop atBot :=
          Filter.Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2) tendsto_neg_atTop_atBot
        exact Real.tendsto_exp_atBot.comp hdiv
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact (sawtoothKink_of_nonneg hx).symm
    have hbot : Tendsto sawtoothKink atBot (𝓝 (-1 : ℝ)) := by
      have h := (htop.comp tendsto_neg_atBot_atTop).neg
      refine h.congr fun x ↦ ?_
      simp [Function.comp_apply, sawtoothKink_neg]
    refine mem_range_of_exists_le_of_exists_ge continuous_sawtoothKink ?_ ?_
    · obtain ⟨x, hx⟩ := (hbot.eventually (gt_mem_nhds hy.1)).exists
      exact ⟨x, hx.le⟩
    · obtain ⟨x, hx⟩ := (htop.eventually (lt_mem_nhds hy.2)).exists
      exact ⟨x, hx.le⟩

/-- Away from the origin, `sawtoothKink` satisfies the classical blank-Gordon equation
`u''(x) = sawtoothNonlinearity (u(x))`. -/
theorem sawtooth_blankGordon_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv sawtoothKink) x = sawtoothNonlinearity (sawtoothKink x) := by
  rw [sawtoothNonlinearity_comp_sawtoothKink]
  have hfn : deriv sawtoothKink = fun t ↦ (1 / 2 : ℝ) * deltaWellGroundState t :=
    funext deriv_sawtoothKink
  rw [hfn]
  rcases hx.lt_or_gt with hneg | hpos
  · have hEq : (fun t ↦ (1 / 2 : ℝ) * deltaWellGroundState t) =ᶠ[𝓝 x]
        fun t ↦ (1 / 2 : ℝ) * Real.exp (t / 2) := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      rw [deltaWellGroundState_def, abs_of_neg ht]
      ring_nf
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (t / 2))
        ((1 / 4 : ℝ) * Real.exp (x / 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x :=
        (hasDerivAt_id x).div_const 2
      convert h1.exp.const_mul (1 / 2 : ℝ) using 1
      ring
    rw [(hd.congr_of_eventuallyEq hEq).deriv, Real.sign_of_neg hneg,
      deltaWellGroundState_def, abs_of_neg hneg]
    ring_nf
  · have hEq : (fun t ↦ (1 / 2 : ℝ) * deltaWellGroundState t) =ᶠ[𝓝 x]
        fun t ↦ (1 / 2 : ℝ) * Real.exp (-t / 2) := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      rw [deltaWellGroundState_def, abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-t / 2))
        (-(1 / 4 : ℝ) * Real.exp (-x / 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2 : ℝ) x := by
        simpa using (hasDerivAt_id x).neg.div_const 2
      convert h1.exp.const_mul (1 / 2 : ℝ) using 1
      ring
    rw [(hd.congr_of_eventuallyEq hEq).deriv, Real.sign_of_pos hpos,
      deltaWellGroundState_def, abs_of_pos hpos]
    ring

/-- Away from the origin, the sawtooth-Gordon nonlinearity has constant derivative `1 / 4`,
matching `V(x) - E₀ = 0 - (-1 / 4) = 1 / 4` off the delta singularity. -/
theorem hasDerivAt_sawtoothNonlinearity_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt sawtoothNonlinearity (1 / 4 : ℝ) u := by
  rcases hu.lt_or_gt with hneg | hpos
  · have hEq : sawtoothNonlinearity =ᶠ[𝓝 u] fun v ↦ (1 / 4 : ℝ) * (v + 1) := by
      filter_upwards [Iio_mem_nhds hneg] with v hv
      rw [sawtoothNonlinearity_def, Real.sign_of_neg hv]
      ring
    have hd : HasDerivAt (fun v : ℝ ↦ (1 / 4 : ℝ) * (v + 1)) (1 / 4 : ℝ) u := by
      simpa using ((hasDerivAt_id u).add_const (1 : ℝ)).const_mul (1 / 4 : ℝ)
    exact hd.congr_of_eventuallyEq hEq
  · have hEq : sawtoothNonlinearity =ᶠ[𝓝 u] fun v ↦ (1 / 4 : ℝ) * (v - 1) := by
      filter_upwards [Ioi_mem_nhds hpos] with v hv
      rw [sawtoothNonlinearity_def, Real.sign_of_pos hv]
    have hd : HasDerivAt (fun v : ℝ ↦ (1 / 4 : ℝ) * (v - 1)) (1 / 4 : ℝ) u := by
      simpa using ((hasDerivAt_id u).sub_const (1 : ℝ)).const_mul (1 / 4 : ℝ)
    exact hd.congr_of_eventuallyEq hEq

/-! ### Distributional identities for the Dirac delta well in `𝓓'((⊤ : Opens ℝ), ℝ)` -/

private lemma testFunction_lineDeriv_one_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    ((∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := by
  have h1 : ((∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x =
      lineDeriv ℝ (φ : ℝ → ℝ) x (1 : ℝ) := by
    change (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ : 𝓓((⊤ : Opens ℝ), ℝ)) x = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [h1]
  have hdiff : DifferentiableAt ℝ (φ : ℝ → ℝ) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  rw [hdiff.lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]

private lemma locallyIntegrableOn_of_piecewise_continuous {f fL fR : ℝ → ℝ}
    (hfL : ∀ x < 0, f x = fL x) (hfR : ∀ x > 0, f x = fR x)
    (hcL : Continuous fL) (hcR : Continuous fR) :
    LocallyIntegrableOn f (⊤ : Opens ℝ) volume := by
  have hloc : LocallyIntegrable (fun x : ℝ ↦ if x < 0 then fL x else fR x) volume := by
    rw [← locallyIntegrableOn_univ, locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
    intro k _ hk
    have hm : NullMeasurableSet (Iio (0 : ℝ)) (volume.restrict k) :=
      measurableSet_Iio.nullMeasurableSet
    have h1 : IntegrableOn (fun x ↦ if x ∈ Iio (0 : ℝ) then fL x else fR x) k volume := by
      rw [IntegrableOn]
      change Integrable ((Iio (0 : ℝ)).piecewise fL fR) (volume.restrict k)
      refine Integrable.piecewise hm ?_ ?_
      · exact (hcL.continuousOn.integrableOn_compact hk).integrable.mono_measure
          Measure.restrict_le_self
      · exact (hcR.continuousOn.integrableOn_compact hk).integrable.mono_measure
          Measure.restrict_le_self
    simpa [Set.mem_Iio] using h1
  have hae : (fun x : ℝ ↦ if x < 0 then fL x else fR x) =ᵐ[volume] f := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume :=
      mem_ae_iff.mpr (by simp)
    filter_upwards [h0] with x hx
    have hne : x ≠ 0 := hx
    rcases hne.lt_or_gt with hlt | hgt
    · rw [ite_eq_left hlt, hfL x hlt]
    · rw [ite_eq_right hgt.not_gt, hfR x hgt]
  exact (hloc.congr hae).locallyIntegrableOn _

/-- Distributional derivative of a piecewise `C¹` function with a jump at `0`:
`∂₁ T_f = T_g + (fR 0 - fL 0) • δ₀` in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
private lemma distributional_lineDeriv_piecewise {f g fL fR gL gR : ℝ → ℝ}
    (hfL : ∀ x < 0, f x = fL x) (hfR : ∀ x > 0, f x = fR x)
    (hgL : ∀ x < 0, g x = gL x) (hgR : ∀ x > 0, g x = gR x)
    (hdL : ∀ x, HasDerivAt fL (gL x) x) (hdR : ∀ x, HasDerivAt fR (gR x) x)
    (hcL : Continuous gL) (hcR : Continuous gR) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤) =
      Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤ +
        (fR 0 - fL 0) • Distribution.delta 0 := by
  have hc_fL : Continuous fL := continuous_iff_continuousAt.mpr fun x ↦ (hdL x).continuousAt
  have hc_fR : Continuous fR := continuous_iff_continuousAt.mpr fun x ↦ (hdR x).continuousAt
  have hf_loc : LocallyIntegrableOn f (⊤ : Opens ℝ) volume :=
    locallyIntegrableOn_of_piecewise_continuous hfL hfR hc_fL hc_fR
  have hg_loc : LocallyIntegrableOn g (⊤ : Opens ℝ) volume :=
    locallyIntegrableOn_of_piecewise_continuous hgL hgR hcL hcR
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, Distribution.ofFun_apply hf_loc,
    add_apply, smul_apply, Distribution.ofFun_apply hg_loc, Distribution.delta_apply, smul_eq_mul]
  -- Choose `R > 0` with `tsupport φ ⊆ Ioo (-R) R`.
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : ℝ)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have htsupp : tsupport (φ : ℝ → ℝ) ⊆ Ioo (-R) R := by
    intro x hx
    have hball : x ∈ Metric.ball (0 : ℝ) R :=
      Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ hx)
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    exact hball
  have hφ_zero : ∀ x ∉ Ioo (-R) R, (φ : ℝ → ℝ) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (htsupp hmem)
  have hφ'_zero : ∀ x ∉ Ioo (-R) R, deriv (φ : ℝ → ℝ) x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport (deriv (φ : ℝ → ℝ)) := fun hmem ↦
      hx (htsupp (tsupport_deriv_subset hmem))
    exact image_eq_zero_of_notMem_tsupport hnot
  have hφ_negR : (φ : ℝ → ℝ) (-R) = 0 := hφ_zero (-R) (by simp)
  have hφ_R : (φ : ℝ → ℝ) R = 0 := hφ_zero R (by simp)
  have hφ_diff : ∀ x, HasDerivAt (φ : ℝ → ℝ) (deriv (φ : ℝ → ℝ) x) x := fun x ↦
    ((φ.contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
  have hφ_cont : Continuous (φ : ℝ → ℝ) := φ.contDiff.continuous
  have hφ'_cont : Continuous (deriv (φ : ℝ → ℝ)) :=
    (φ.contDiff.continuous_deriv (by simp))
  -- Rewrite the LHS integral on `ℝ` as an interval integral on `(-R)..R`.
  have hlhs_eq :
      (∫ x, (-∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) x • f x) =
        -(∫ x in (-R)..R, f x * deriv (φ : ℝ → ℝ) x) := by
    have hpt : ∀ x, ((-∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) x • f x) =
        -(f x * deriv (φ : ℝ → ℝ) x) := fun x ↦ by
      change -((∂_{(1 : ℝ)} φ : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) x * f x = _
      rw [testFunction_lineDeriv_one_apply]
      ring
    simp_rw [hpt, integral_neg]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ Ioo (-R) R := fun h ↦ hx (Ioo_subset_Ioc_self h)
    simp [hφ'_zero x hnot]
  -- Rewrite the RHS integral on `ℝ` as an interval integral on `(-R)..R`.
  have hrhs_eq :
      (∫ x, (φ : ℝ → ℝ) x • g x) = ∫ x in (-R)..R, g x * (φ : ℝ → ℝ) x := by
    have hpt : ∀ x, (φ : ℝ → ℝ) x • g x = g x * (φ : ℝ → ℝ) x := fun x ↦ by
      rw [smul_eq_mul, mul_comm]
    simp_rw [hpt]
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ Ioo (-R) R := fun h ↦ hx (Ioo_subset_Ioc_self h)
    simp [hφ_zero x hnot]
  -- Split both interval integrals at `0` and replace `f, g` with `fL, gL` and `fR, gR`.
  have h0_ae : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := mem_ae_iff.mpr (by simp)
  have hf_int_L : IntervalIntegrable (fun x ↦ f x * deriv (φ : ℝ → ℝ) x) volume (-R) 0 := by
    refine ((hc_fL.mul hφ'_cont).intervalIntegrable (-R) 0).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h0_ae] with x hx hmem
    rw [uIoc_of_le (by linarith : -R ≤ 0)] at hmem
    change fL x * deriv (φ : ℝ → ℝ) x = f x * deriv (φ : ℝ → ℝ) x
    rw [hfL x (lt_of_le_of_ne hmem.2 hx)]
  have hf_int_R : IntervalIntegrable (fun x ↦ f x * deriv (φ : ℝ → ℝ) x) volume 0 R := by
    refine ((hc_fR.mul hφ'_cont).intervalIntegrable 0 R).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hmem
    rw [uIoc_of_le hR_pos.le] at hmem
    change fR x * deriv (φ : ℝ → ℝ) x = f x * deriv (φ : ℝ → ℝ) x
    rw [hfR x hmem.1]
  have hg_int_L : IntervalIntegrable (fun x ↦ g x * (φ : ℝ → ℝ) x) volume (-R) 0 := by
    refine ((hcL.mul hφ_cont).intervalIntegrable (-R) 0).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h0_ae] with x hx hmem
    rw [uIoc_of_le (by linarith : -R ≤ 0)] at hmem
    change gL x * (φ : ℝ → ℝ) x = g x * (φ : ℝ → ℝ) x
    rw [hgL x (lt_of_le_of_ne hmem.2 hx)]
  have hg_int_R : IntervalIntegrable (fun x ↦ g x * (φ : ℝ → ℝ) x) volume 0 R := by
    refine ((hcR.mul hφ_cont).intervalIntegrable 0 R).congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hmem
    rw [uIoc_of_le hR_pos.le] at hmem
    change gR x * (φ : ℝ → ℝ) x = g x * (φ : ℝ → ℝ) x
    rw [hgR x hmem.1]
  have hL_f : ∫ x in (-R)..0, f x * deriv (φ : ℝ → ℝ) x =
      ∫ x in (-R)..0, fL x * deriv (φ : ℝ → ℝ) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h0_ae] with x hx hmem
    rw [uIoc_of_le (by linarith : -R ≤ 0)] at hmem
    rw [hfL x (lt_of_le_of_ne hmem.2 hx)]
  have hR_f : ∫ x in (0 : ℝ)..R, f x * deriv (φ : ℝ → ℝ) x =
      ∫ x in (0 : ℝ)..R, fR x * deriv (φ : ℝ → ℝ) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hmem
    rw [uIoc_of_le hR_pos.le] at hmem
    rw [hfR x hmem.1]
  have hL_g : ∫ x in (-R)..0, g x * (φ : ℝ → ℝ) x =
      ∫ x in (-R)..0, gL x * (φ : ℝ → ℝ) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h0_ae] with x hx hmem
    rw [uIoc_of_le (by linarith : -R ≤ 0)] at hmem
    rw [hgL x (lt_of_le_of_ne hmem.2 hx)]
  have hR_g : ∫ x in (0 : ℝ)..R, g x * (φ : ℝ → ℝ) x =
      ∫ x in (0 : ℝ)..R, gR x * (φ : ℝ → ℝ) x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hmem
    rw [uIoc_of_le hR_pos.le] at hmem
    rw [hgR x hmem.1]
  -- Apply integration by parts on `(-R)..0` and `0..R`.
  have hibp_L : ∫ x in (-R)..0, fL x * deriv (φ : ℝ → ℝ) x =
      fL 0 * (φ : ℝ → ℝ) 0 - fL (-R) * (φ : ℝ → ℝ) (-R) -
        ∫ x in (-R)..0, gL x * (φ : ℝ → ℝ) x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hdL x) (fun x _ ↦ hφ_diff x)
      (hcL.intervalIntegrable (-R) 0) (hφ'_cont.intervalIntegrable (-R) 0)
  have hibp_R : ∫ x in (0 : ℝ)..R, fR x * deriv (φ : ℝ → ℝ) x =
      fR R * (φ : ℝ → ℝ) R - fR 0 * (φ : ℝ → ℝ) 0 -
        ∫ x in (0 : ℝ)..R, gR x * (φ : ℝ → ℝ) x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x _ ↦ hdR x) (fun x _ ↦ hφ_diff x)
      (hcR.intervalIntegrable 0 R) (hφ'_cont.intervalIntegrable 0 R)
  rw [hlhs_eq, hrhs_eq, ← intervalIntegral.integral_add_adjacent_intervals hf_int_L hf_int_R,
    ← intervalIntegral.integral_add_adjacent_intervals hg_int_L hg_int_R,
    hL_f, hR_f, hL_g, hR_g, hibp_L, hibp_R, hφ_negR, hφ_R]
  ring

private lemma hasDerivAt_exp_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (t / 2)) ((1 / 2 : ℝ) * Real.exp (x / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x :=
    (hasDerivAt_id x).div_const 2
  convert h1.exp using 1
  ring

private lemma hasDerivAt_exp_neg_half (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2)) (-(1 / 2 : ℝ) * Real.exp (-x / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2 : ℝ) x := by
    simpa using (hasDerivAt_id x).neg.div_const 2
  convert h1.exp using 1
  ring

private lemma lineDeriv_deltaWellGroundState :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) deltaWellGroundState volume ⊤) =
      Distribution.ofFun (⊤ : Opens ℝ)
        (fun x ↦ -(1 / 2 : ℝ) * Real.sign x * deltaWellGroundState x) volume ⊤ := by
  have h := distributional_lineDeriv_piecewise
    (f := deltaWellGroundState)
    (g := fun x ↦ -(1 / 2 : ℝ) * Real.sign x * deltaWellGroundState x)
    (fL := fun x ↦ Real.exp (x / 2))
    (fR := fun x ↦ Real.exp (-x / 2))
    (gL := fun x ↦ (1 / 2 : ℝ) * Real.exp (x / 2))
    (gR := fun x ↦ -(1 / 2 : ℝ) * Real.exp (-x / 2))
    (fun x hx ↦ by rw [deltaWellGroundState_def, abs_of_neg hx]; ring_nf)
    (fun x hx ↦ by rw [deltaWellGroundState_def, abs_of_pos hx])
    (fun x hx ↦ by rw [Real.sign_of_neg hx, deltaWellGroundState_def, abs_of_neg hx]; ring_nf)
    (fun x hx ↦ by rw [Real.sign_of_pos hx, deltaWellGroundState_def, abs_of_pos hx]; ring)
    hasDerivAt_exp_half
    hasDerivAt_exp_neg_half
    (by fun_prop)
    (by fun_prop)
  simpa using h

private lemma lineDeriv_neg_half_sign_deltaWellGroundState :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ)
        (fun x ↦ -(1 / 2 : ℝ) * Real.sign x * deltaWellGroundState x) volume ⊤) =
      (1 / 4 : ℝ) • Distribution.ofFun (⊤ : Opens ℝ) deltaWellGroundState volume ⊤ -
        Distribution.delta 0 := by
  have h := distributional_lineDeriv_piecewise
    (f := fun x ↦ -(1 / 2 : ℝ) * Real.sign x * deltaWellGroundState x)
    (g := fun x ↦ (1 / 4 : ℝ) * deltaWellGroundState x)
    (fL := fun x ↦ (1 / 2 : ℝ) * Real.exp (x / 2))
    (fR := fun x ↦ -(1 / 2 : ℝ) * Real.exp (-x / 2))
    (gL := fun x ↦ (1 / 4 : ℝ) * Real.exp (x / 2))
    (gR := fun x ↦ (1 / 4 : ℝ) * Real.exp (-x / 2))
    (fun x hx ↦ by rw [Real.sign_of_neg hx, deltaWellGroundState_def, abs_of_neg hx]; ring_nf)
    (fun x hx ↦ by rw [Real.sign_of_pos hx, deltaWellGroundState_def, abs_of_pos hx]; ring)
    (fun x hx ↦ by rw [deltaWellGroundState_def, abs_of_neg hx]; ring_nf)
    (fun x hx ↦ by rw [deltaWellGroundState_def, abs_of_pos hx])
    (fun x ↦ by
      convert (hasDerivAt_exp_half x).const_mul (1 / 2 : ℝ) using 1
      ring)
    (fun x ↦ by
      convert (hasDerivAt_exp_neg_half x).const_mul (-(1 / 2 : ℝ)) using 1
      ring)
    (by fun_prop)
    (by fun_prop)
  have hsmul : Distribution.ofFun (⊤ : Opens ℝ)
      (fun x ↦ (1 / 4 : ℝ) * deltaWellGroundState x) volume ⊤ =
      (1 / 4 : ℝ) • Distribution.ofFun (⊤ : Opens ℝ) deltaWellGroundState volume ⊤ := by
    simpa [Pi.smul_def, smul_eq_mul] using
      Distribution.ofFun_smul (Ω := (⊤ : Opens ℝ)) (f := deltaWellGroundState)
        (μ := volume) (n := ⊤) (1 / 4 : ℝ)
  rw [h, hsmul]
  have hc : -(1 / 2 : ℝ) * Real.exp (-0 / 2) - (1 / 2 : ℝ) * Real.exp (0 / 2) = -1 := by
    norm_num
  rw [hc, neg_one_smul, sub_eq_add_neg]

private lemma lineDeriv_sawtoothKink :
    ∂_{(1 : ℝ)} (Distribution.ofFun (⊤ : Opens ℝ) sawtoothKink volume ⊤) =
      (1 / 2 : ℝ) • Distribution.ofFun (⊤ : Opens ℝ) deltaWellGroundState volume ⊤ := by
  have h := distributional_lineDeriv_piecewise
    (f := sawtoothKink)
    (g := fun x ↦ (1 / 2 : ℝ) * deltaWellGroundState x)
    (fL := fun x ↦ Real.exp (x / 2) - 1)
    (fR := fun x ↦ 1 - Real.exp (-x / 2))
    (gL := fun x ↦ (1 / 2 : ℝ) * Real.exp (x / 2))
    (gR := fun x ↦ (1 / 2 : ℝ) * Real.exp (-x / 2))
    (fun x hx ↦ sawtoothKink_of_nonpos hx.le)
    (fun x hx ↦ sawtoothKink_of_nonneg hx.le)
    (fun x hx ↦ by rw [deltaWellGroundState_def, abs_of_neg hx]; ring_nf)
    (fun x hx ↦ by rw [deltaWellGroundState_def, abs_of_pos hx])
    (fun x ↦ (hasDerivAt_exp_half x).sub_const 1)
    (fun x ↦ by
      convert (hasDerivAt_exp_neg_half x).const_sub 1 using 1
      ring)
    (by fun_prop)
    (by fun_prop)
  have hsmul : Distribution.ofFun (⊤ : Opens ℝ)
      (fun x ↦ (1 / 2 : ℝ) * deltaWellGroundState x) volume ⊤ =
      (1 / 2 : ℝ) • Distribution.ofFun (⊤ : Opens ℝ) deltaWellGroundState volume ⊤ := by
    simpa [Pi.smul_def, smul_eq_mul] using
      Distribution.ofFun_smul (Ω := (⊤ : Opens ℝ)) (f := deltaWellGroundState)
        (μ := volume) (n := ⊤) (1 / 2 : ℝ)
  rw [h, hsmul]
  norm_num

/-- The ground state `deltaWellGroundState` satisfies the attractive Dirac delta-well Schrödinger
equation `-∂₁² T_ψ - δ₀ = (-1 / 4) • T_ψ` in `𝓓'((⊤ : Opens ℝ), ℝ)` (using `ψ(0) = 1`, so
`δ(x) ψ(x) = δ₀`). -/
theorem distributional_schrodinger_deltaWell :
    -∂_{(1 : ℝ)}
        (∂_{(1 : ℝ)}
          (Distribution.ofFun (⊤ : Opens ℝ) deltaWellGroundState MeasureTheory.volume ⊤)) -
        Distribution.delta 0 =
      (-1 / 4 : ℝ) •
        Distribution.ofFun (⊤ : Opens ℝ) deltaWellGroundState MeasureTheory.volume ⊤ := by
  rw [lineDeriv_deltaWellGroundState, lineDeriv_neg_half_sign_deltaWellGroundState]
  ext φ
  simp
  ring

/-- The sawtooth-Gordon kink satisfies the stationary blank-Gordon equation
`∂₁² T_{ubar} = T_{F ∘ ubar}` in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
theorem distributional_blankGordon_sawtooth :
    ∂_{(1 : ℝ)}
        (∂_{(1 : ℝ)}
          (Distribution.ofFun (⊤ : Opens ℝ) sawtoothKink MeasureTheory.volume ⊤)) =
      Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ sawtoothNonlinearity (sawtoothKink x))
        MeasureTheory.volume ⊤ := by
  rw [lineDeriv_sawtoothKink, LineDeriv.lineDerivOp_smul, lineDeriv_deltaWellGroundState]
  have hfn : (fun x ↦ sawtoothNonlinearity (sawtoothKink x)) =
      (1 / 2 : ℝ) • fun x ↦ -(1 / 2 : ℝ) * Real.sign x * deltaWellGroundState x := by
    ext x
    rw [sawtoothNonlinearity_comp_sawtoothKink, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfn, Distribution.ofFun_smul]

/-- The distributional derivative of the sawtooth-Gordon nonlinearity in `𝓓'((⊤ : Opens ℝ), ℝ)`
equals `(1 / 4) • T_1 - (1 / 2) • δ₀`. -/
theorem distributional_deriv_sawtoothNonlinearity :
    ∂_{(1 : ℝ)}
        (Distribution.ofFun (⊤ : Opens ℝ) sawtoothNonlinearity MeasureTheory.volume ⊤) =
      (1 / 4 : ℝ) •
          Distribution.ofFun (⊤ : Opens ℝ) (fun _ ↦ (1 : ℝ)) MeasureTheory.volume ⊤ -
        (1 / 2 : ℝ) • Distribution.delta 0 := by
  have h := distributional_lineDeriv_piecewise
    (f := sawtoothNonlinearity)
    (g := fun _ ↦ (1 / 4 : ℝ))
    (fL := fun u ↦ (1 / 4 : ℝ) * (u + 1))
    (fR := fun u ↦ (1 / 4 : ℝ) * (u - 1))
    (gL := fun _ ↦ (1 / 4 : ℝ))
    (gR := fun _ ↦ (1 / 4 : ℝ))
    (fun u hu ↦ by rw [sawtoothNonlinearity_def, Real.sign_of_neg hu]; ring)
    (fun u hu ↦ by rw [sawtoothNonlinearity_def, Real.sign_of_pos hu])
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun u ↦ by simpa using ((hasDerivAt_id u).add_const (1 : ℝ)).const_mul (1 / 4 : ℝ))
    (fun u ↦ by simpa using ((hasDerivAt_id u).sub_const (1 : ℝ)).const_mul (1 / 4 : ℝ))
    continuous_const
    continuous_const
  have hsmul : Distribution.ofFun (⊤ : Opens ℝ) (fun _ ↦ (1 / 4 : ℝ)) volume ⊤ =
      (1 / 4 : ℝ) • Distribution.ofFun (⊤ : Opens ℝ) (fun _ ↦ (1 : ℝ)) volume ⊤ := by
    simpa [Pi.smul_def, smul_eq_mul] using
      Distribution.ofFun_smul (Ω := (⊤ : Opens ℝ)) (f := fun _ : ℝ ↦ (1 : ℝ))
        (μ := volume) (n := ⊤) (1 / 4 : ℝ)
  rw [h, hsmul]
  ext φ
  simp
  ring

/-- The distributional derivative of the composite nonlinearity `F ∘ ubar` in
`𝓓'((⊤ : Opens ℝ), ℝ)` equals `(1 / 4) • T_{ubar'} - (1 / 2) • δ₀`, matching
`(V - E₀) ubar'` in the sense of distributions since `ubar'(0) = 1 / 2`. -/
theorem distributional_deriv_sawtoothNonlinearity_comp :
    ∂_{(1 : ℝ)}
        (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ sawtoothNonlinearity (sawtoothKink x))
          MeasureTheory.volume ⊤) =
      (1 / 4 : ℝ) •
          Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ (1 / 2 : ℝ) * deltaWellGroundState x)
            MeasureTheory.volume ⊤ -
        (1 / 2 : ℝ) • Distribution.delta 0 := by
  have hfn : (fun x ↦ sawtoothNonlinearity (sawtoothKink x)) =
      (1 / 2 : ℝ) • fun x ↦ -(1 / 2 : ℝ) * Real.sign x * deltaWellGroundState x := by
    ext x
    rw [sawtoothNonlinearity_comp_sawtoothKink, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfn, Distribution.ofFun_smul, LineDeriv.lineDerivOp_smul,
    lineDeriv_neg_half_sign_deltaWellGroundState]
  have hsmul : Distribution.ofFun (⊤ : Opens ℝ)
      (fun x ↦ (1 / 2 : ℝ) * deltaWellGroundState x) volume ⊤ =
      (1 / 2 : ℝ) • Distribution.ofFun (⊤ : Opens ℝ) deltaWellGroundState volume ⊤ := by
    simpa [Pi.smul_def, smul_eq_mul] using
      Distribution.ofFun_smul (Ω := (⊤ : Opens ℝ)) (f := deltaWellGroundState)
        (μ := volume) (n := ⊤) (1 / 2 : ℝ)
  rw [hsmul]
  ext φ
  simp
  ring

end

end Papers.arxiv_2407_05215.InverseLinearization

end
