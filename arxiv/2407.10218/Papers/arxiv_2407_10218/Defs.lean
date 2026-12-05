module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization

/-!
# Definitions for Degenerate Bacterial-Growth Reaction-Diffusion Wavefronts

Core definitions, traveling-wave PDE reduction, weak and classical/sharp solution notions,
characteristic exponential rates, threshold parameter `τ`, and spatial shift invariance under
standard Lean axioms for the degenerate reaction-diffusion system of Kawasaki et al. studied by
Malaguti and Sovrano (`arXiv:2407.10218v1`):

`n_t = n_xx - n b`, `b_t = (D n b b_x)_x + n b` (`D > 0`),

in wave coordinates `ξ = x - c t`, `n(x, t) = η(ξ)`, `b(x, t) = β(ξ)`:

`η'' + c η' - η β = 0`, `(D η β β')' + c β' + η β = 0`.

## Main declarations

* `Papers.«arxiv-2407.10218».LocallyACOn`: local absolute continuity on a set `J ⊆ ℝ`.
* `Papers.«arxiv-2407.10218».IsNutrientODE`: `η` is `C²` on `J` and solves `η'' + c η' - η β = 0`.
* `Papers.«arxiv-2407.10218».IsBacteriaWeak`: `β` is continuous on `J`, `β²` is locally absolutely
  continuous on `J`, `β` is a.e. differentiable on `J` with `β β' ∈ L¹_loc(J)`, and satisfies the
  distributional weak equation against smooth compactly supported test functions.
* `Papers.«arxiv-2407.10218».IsWavefront`, `Papers.«arxiv-2407.10218».IsSemiWavefrontNeg`,
  `Papers.«arxiv-2407.10218».IsSemiWavefrontPos`: global wavefronts on `ℝ` and semi-wavefronts on
  half-lines.
* `Papers.«arxiv-2407.10218».IsClassicalWavefront`, `Papers.«arxiv-2407.10218».IsSharpWavefront`:
  classical and sharp wavefront regularity.
* `Papers.«arxiv-2407.10218».waveThreshold`, `Papers.«arxiv-2407.10218».ltThresholdSet`: the
  positivity threshold `τ = sup {ξ > 0 | β(ξ) > 0}` in `ℝ≥0∞` and the open interval `(-∞, τ)`.
* `Papers.«arxiv-2407.10218».sigmaRate`, `Papers.«arxiv-2407.10218».sigmaTwo`,
  `Papers.«arxiv-2407.10218».waveBoundConst`, `Papers.«arxiv-2407.10218».kappaThreshold`:
  characteristic rates and comparison constants.
* `Papers.«arxiv-2407.10218».IsWavefront.shift`: translation invariance of global wavefronts.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Sections 1–3):
  `eq-sys`, `wf`, `eq-sys-1`, `eq-bc`, `def-wave`, `eq-weak`, `def-2`, `eq-tau`, `prop-bound`,
  `eq-sigma`, and `e:defb`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

section Definitions

/-- Local absolute continuity of `β : ℝ → ℝ` on every compact subinterval `[a, b] ⊆ J`. -/
def LocallyACOn (β : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → AbsolutelyContinuousOnInterval β a b

theorem locallyACOn_def (β : ℝ → ℝ) (J : Set ℝ) :
    LocallyACOn β J = ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → AbsolutelyContinuousOnInterval β a b := by
  rfl

@[simp, grind =]
theorem locallyACOn_iff {β : ℝ → ℝ} {J : Set ℝ} :
    LocallyACOn β J ↔ ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → AbsolutelyContinuousOnInterval β a b := by
  rfl

/-- Monotonicity of `LocallyACOn` under subset inclusion. -/
theorem LocallyACOn.mono {β : ℝ → ℝ} {J₁ J₂ : Set ℝ} (h : LocallyACOn β J₂) (hsub : J₁ ⊆ J₂) :
    LocallyACOn β J₁ :=
  fun a b hab hIcc ↦ h a b hab (hIcc.trans hsub)

/-- Nutrient traveling-wave ODE on `J ⊆ ℝ`: `η` is `C²` on `J` and satisfies
`η'' + c η' - η β = 0` on `J` using derivatives within `J`. -/
def IsNutrientODE (c : ℝ) (J : Set ℝ) (η β : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 η J ∧
    ∀ ξ ∈ J, derivWithin (derivWithin η J) J ξ + c * derivWithin η J ξ - η ξ * β ξ = 0

theorem isNutrientODE_def (c : ℝ) (J : Set ℝ) (η β : ℝ → ℝ) :
    IsNutrientODE c J η β = (ContDiffOn ℝ 2 η J ∧
      ∀ ξ ∈ J, derivWithin (derivWithin η J) J ξ + c * derivWithin η J ξ - η ξ * β ξ = 0) := by
  rfl

@[simp, grind =]
theorem isNutrientODE_iff {c : ℝ} {J : Set ℝ} {η β : ℝ → ℝ} :
    IsNutrientODE c J η β ↔ ContDiffOn ℝ 2 η J ∧
      ∀ ξ ∈ J, derivWithin (derivWithin η J) J ξ + c * derivWithin η J ξ - η ξ * β ξ = 0 := by
  rfl

/-- Weak formulation of the degenerate bacteria equation `(D η β β')' + c β' + η β = 0` on `J ⊆ ℝ`:
`β` is continuous on `J`, `β²` is locally absolutely continuous on `J`, `β` is differentiable
almost everywhere on `J` with `β β' ∈ L¹_loc(J)`, and for every smooth compactly supported test
function `ψ` with `tsupport ψ ⊆ interior J`,
`∫ ξ in J, ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ - η ξ * β ξ * ψ ξ) = 0`. -/
def IsBacteriaWeak (D c : ℝ) (J : Set ℝ) (η β : ℝ → ℝ) : Prop :=
  ContinuousOn β J ∧
    LocallyACOn (fun ξ ↦ β ξ ^ 2) J ∧
    (∀ᵐ ξ ∂(volume.restrict J), DifferentiableAt ℝ β ξ) ∧
    LocallyIntegrableOn (fun ξ ↦ β ξ * deriv β ξ) J ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior J →
      ∫ ξ in J, ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ -
        η ξ * β ξ * ψ ξ) = 0

theorem isBacteriaWeak_def (D c : ℝ) (J : Set ℝ) (η β : ℝ → ℝ) :
    IsBacteriaWeak D c J η β = (ContinuousOn β J ∧
      LocallyACOn (fun ξ ↦ β ξ ^ 2) J ∧
      (∀ᵐ ξ ∂(volume.restrict J), DifferentiableAt ℝ β ξ) ∧
      LocallyIntegrableOn (fun ξ ↦ β ξ * deriv β ξ) J ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior J →
        ∫ ξ in J, ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ -
          η ξ * β ξ * ψ ξ) = 0) := by
  rfl

@[simp, grind =]
theorem isBacteriaWeak_iff {D c : ℝ} {J : Set ℝ} {η β : ℝ → ℝ} :
    IsBacteriaWeak D c J η β ↔ ContinuousOn β J ∧
      LocallyACOn (fun ξ ↦ β ξ ^ 2) J ∧
      (∀ᵐ ξ ∂(volume.restrict J), DifferentiableAt ℝ β ξ) ∧
      LocallyIntegrableOn (fun ξ ↦ β ξ * deriv β ξ) J ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ interior J →
        ∫ ξ in J, ((D * η ξ * β ξ * deriv β ξ + c * β ξ) * deriv ψ ξ -
          η ξ * β ξ * ψ ξ) = 0 := by
  rfl

/-- Left asymptotic boundary condition: `η(-∞) = 0` and `β(-∞) = 1`. -/
def HasLeftBC (η β : ℝ → ℝ) : Prop :=
  Tendsto η atBot (𝓝 0) ∧ Tendsto β atBot (𝓝 1)

theorem hasLeftBC_def (η β : ℝ → ℝ) :
    HasLeftBC η β = (Tendsto η atBot (𝓝 0) ∧ Tendsto β atBot (𝓝 1)) := by
  rfl

@[simp, grind =]
theorem hasLeftBC_iff {η β : ℝ → ℝ} :
    HasLeftBC η β ↔ Tendsto η atBot (𝓝 0) ∧ Tendsto β atBot (𝓝 1) := by
  rfl

/-- Right asymptotic boundary condition: `η(+∞) = 1` and `β(+∞) = 0`. -/
def HasRightBC (η β : ℝ → ℝ) : Prop :=
  Tendsto η atTop (𝓝 1) ∧ Tendsto β atTop (𝓝 0)

theorem hasRightBC_def (η β : ℝ → ℝ) :
    HasRightBC η β = (Tendsto η atTop (𝓝 1) ∧ Tendsto β atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem hasRightBC_iff {η β : ℝ → ℝ} :
    HasRightBC η β ↔ Tendsto η atTop (𝓝 1) ∧ Tendsto β atTop (𝓝 0) := by
  rfl

/-- Non-constancy on `J`: there exist `ξ₁, ξ₂ ∈ J` where the function takes distinct values. -/
def NonConstantOn (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∃ ξ₁ ∈ J, ∃ ξ₂ ∈ J, f ξ₁ ≠ f ξ₂

theorem nonConstantOn_def (f : ℝ → ℝ) (J : Set ℝ) :
    NonConstantOn f J = ∃ ξ₁ ∈ J, ∃ ξ₂ ∈ J, f ξ₁ ≠ f ξ₂ := by
  rfl

@[simp, grind =]
theorem nonConstantOn_iff {f : ℝ → ℝ} {J : Set ℝ} :
    NonConstantOn f J ↔ ∃ ξ₁ ∈ J, ∃ ξ₂ ∈ J, f ξ₁ ≠ f ξ₂ := by
  rfl

/-- A global wavefront profile `(η, β)` on `ℝ` with wave speed `c`: non-constant monotone
functions solving the nutrient ODE classically and the degenerate bacteria equation weakly on `ℝ`,
connecting `(0, 1)` at `-∞` to `(1, 0)` at `+∞`. -/
def IsWavefront (D c : ℝ) (η β : ℝ → ℝ) : Prop :=
  NonConstantOn η univ ∧
    NonConstantOn β univ ∧
    Monotone η ∧
    Antitone β ∧
    IsNutrientODE c univ η β ∧
    IsBacteriaWeak D c univ η β ∧
    HasLeftBC η β ∧
    HasRightBC η β

theorem isWavefront_def (D c : ℝ) (η β : ℝ → ℝ) :
    IsWavefront D c η β = (NonConstantOn η univ ∧
      NonConstantOn β univ ∧
      Monotone η ∧
      Antitone β ∧
      IsNutrientODE c univ η β ∧
      IsBacteriaWeak D c univ η β ∧
      HasLeftBC η β ∧
      HasRightBC η β) := by
  rfl

@[simp, grind =]
theorem isWavefront_iff {D c : ℝ} {η β : ℝ → ℝ} :
    IsWavefront D c η β ↔ NonConstantOn η univ ∧
      NonConstantOn β univ ∧
      Monotone η ∧
      Antitone β ∧
      IsNutrientODE c univ η β ∧
      IsBacteriaWeak D c univ η β ∧
      HasLeftBC η β ∧
      HasRightBC η β := by
  rfl

/-- A semi-wavefront profile `(η, β)` on a negative half-line `J` (such as `Iio a`, `Iic a`,
or `univ`) with wave speed `c` satisfying the left boundary condition `(η(-∞), β(-∞)) = (0, 1)`. -/
def IsSemiWavefrontNeg (D c : ℝ) (J : Set ℝ) (η β : ℝ → ℝ) : Prop :=
  NonConstantOn η J ∧
    NonConstantOn β J ∧
    MonotoneOn η J ∧
    AntitoneOn β J ∧
    IsNutrientODE c J η β ∧
    IsBacteriaWeak D c J η β ∧
    HasLeftBC η β

theorem isSemiWavefrontNeg_def (D c : ℝ) (J : Set ℝ) (η β : ℝ → ℝ) :
    IsSemiWavefrontNeg D c J η β = (NonConstantOn η J ∧
      NonConstantOn β J ∧
      MonotoneOn η J ∧
      AntitoneOn β J ∧
      IsNutrientODE c J η β ∧
      IsBacteriaWeak D c J η β ∧
      HasLeftBC η β) := by
  rfl

@[simp, grind =]
theorem isSemiWavefrontNeg_iff {D c : ℝ} {J : Set ℝ} {η β : ℝ → ℝ} :
    IsSemiWavefrontNeg D c J η β ↔ NonConstantOn η J ∧
      NonConstantOn β J ∧
      MonotoneOn η J ∧
      AntitoneOn β J ∧
      IsNutrientODE c J η β ∧
      IsBacteriaWeak D c J η β ∧
      HasLeftBC η β := by
  rfl

/-- A semi-wavefront profile `(η, β)` on a positive half-line `J` (such as `Ioi a` or `Ici a`)
with wave speed `c` satisfying the right boundary condition `(η(+∞), β(+∞)) = (1, 0)`. -/
def IsSemiWavefrontPos (D c : ℝ) (J : Set ℝ) (η β : ℝ → ℝ) : Prop :=
  NonConstantOn η J ∧
    NonConstantOn β J ∧
    MonotoneOn η J ∧
    AntitoneOn β J ∧
    IsNutrientODE c J η β ∧
    IsBacteriaWeak D c J η β ∧
    HasRightBC η β

theorem isSemiWavefrontPos_def (D c : ℝ) (J : Set ℝ) (η β : ℝ → ℝ) :
    IsSemiWavefrontPos D c J η β = (NonConstantOn η J ∧
      NonConstantOn β J ∧
      MonotoneOn η J ∧
      AntitoneOn β J ∧
      IsNutrientODE c J η β ∧
      IsBacteriaWeak D c J η β ∧
      HasRightBC η β) := by
  rfl

@[simp, grind =]
theorem isSemiWavefrontPos_iff {D c : ℝ} {J : Set ℝ} {η β : ℝ → ℝ} :
    IsSemiWavefrontPos D c J η β ↔ NonConstantOn η J ∧
      NonConstantOn β J ∧
      MonotoneOn η J ∧
      AntitoneOn β J ∧
      IsNutrientODE c J η β ∧
      IsBacteriaWeak D c J η β ∧
      HasRightBC η β := by
  rfl

/-- Classical wavefront regularity: `(η, β)` is a global wavefront, `β` is differentiable
everywhere on `ℝ`, `β β'` is locally absolutely continuous on `ℝ`, and
`(D η β β')' + c β' + η β = 0` holds almost everywhere on `ℝ`. -/
def IsClassicalWavefront (D c : ℝ) (η β : ℝ → ℝ) : Prop :=
  IsWavefront D c η β ∧
    Differentiable ℝ β ∧
    LocallyACOn (fun ξ ↦ β ξ * deriv β ξ) univ ∧
    ∀ᵐ ξ, deriv (fun s ↦ D * η s * β s * deriv β s) ξ + c * deriv β ξ + η ξ * β ξ = 0

theorem isClassicalWavefront_def (D c : ℝ) (η β : ℝ → ℝ) :
    IsClassicalWavefront D c η β = (IsWavefront D c η β ∧
      Differentiable ℝ β ∧
      LocallyACOn (fun ξ ↦ β ξ * deriv β ξ) univ ∧
      ∀ᵐ ξ, deriv (fun s ↦ D * η s * β s * deriv β s) ξ + c * deriv β ξ + η ξ * β ξ = 0) := by
  rfl

@[simp, grind =]
theorem isClassicalWavefront_iff {D c : ℝ} {η β : ℝ → ℝ} :
    IsClassicalWavefront D c η β ↔ IsWavefront D c η β ∧
      Differentiable ℝ β ∧
      LocallyACOn (fun ξ ↦ β ξ * deriv β ξ) univ ∧
      ∀ᵐ ξ, deriv (fun s ↦ D * η s * β s * deriv β s) ξ + c * deriv β ξ + η ξ * β ξ = 0 := by
  rfl

/-- Sharp wavefront regularity at `l ∈ {0, 1}`: `(η, β)` is a global wavefront, there exists
`ξl ∈ ℝ` with `β(ξl) = l`, `β` is not differentiable at `ξl`, `β` is differentiable on
`ℝ \ {ξl}`, `β β'` is locally absolutely continuous away from `ξl`, and
`(D η β β')' + c β' + η β = 0` holds almost everywhere on `ℝ`. -/
def IsSharpWavefront (D c l : ℝ) (η β : ℝ → ℝ) : Prop :=
  IsWavefront D c η β ∧
    (l = 0 ∨ l = 1) ∧
    ∃ ξl : ℝ, β ξl = l ∧
      ¬DifferentiableAt ℝ β ξl ∧
      (∀ ξ ≠ ξl, DifferentiableAt ℝ β ξ) ∧
      LocallyACOn (fun ξ ↦ β ξ * deriv β ξ) {ξl}ᶜ ∧
      ∀ᵐ ξ, deriv (fun s ↦ D * η s * β s * deriv β s) ξ + c * deriv β ξ + η ξ * β ξ = 0

theorem isSharpWavefront_def (D c l : ℝ) (η β : ℝ → ℝ) :
    IsSharpWavefront D c l η β = (IsWavefront D c η β ∧
      (l = 0 ∨ l = 1) ∧
      ∃ ξl : ℝ, β ξl = l ∧
        ¬DifferentiableAt ℝ β ξl ∧
        (∀ ξ ≠ ξl, DifferentiableAt ℝ β ξ) ∧
        LocallyACOn (fun ξ ↦ β ξ * deriv β ξ) {ξl}ᶜ ∧
        ∀ᵐ ξ, deriv (fun s ↦ D * η s * β s * deriv β s) ξ + c * deriv β ξ + η ξ * β ξ = 0) := by
  rfl

@[simp, grind =]
theorem isSharpWavefront_iff {D c l : ℝ} {η β : ℝ → ℝ} :
    IsSharpWavefront D c l η β ↔ IsWavefront D c η β ∧
      (l = 0 ∨ l = 1) ∧
      ∃ ξl : ℝ, β ξl = l ∧
        ¬DifferentiableAt ℝ β ξl ∧
        (∀ ξ ≠ ξl, DifferentiableAt ℝ β ξ) ∧
        LocallyACOn (fun ξ ↦ β ξ * deriv β ξ) {ξl}ᶜ ∧
        ∀ᵐ ξ, deriv (fun s ↦ D * η s * β s * deriv β s) ξ + c * deriv β ξ + η ξ * β ξ = 0 := by
  rfl

/-- Every global wavefront is a negative-half-line semi-wavefront on `ℝ`. -/
theorem IsWavefront.isSemiWavefrontNeg_univ {D c : ℝ} {η β : ℝ → ℝ} (h : IsWavefront D c η β) :
    IsSemiWavefrontNeg D c univ η β := by
  rw [isWavefront_iff] at h
  rw [isSemiWavefrontNeg_iff]
  exact ⟨h.1, h.2.1, h.2.2.1.monotoneOn _, h.2.2.2.1.antitoneOn _,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Traveling-wave reduction for the nutrient PDE: if `(η, β)` solves `IsNutrientODE c univ η β`,
then `n(x, t) = η(x - c * t)` and `b(x, t) = β(x - c * t)` satisfy `∂_t n = ∂_{xx} n - n b`
for all `x, t ∈ ℝ`. -/
theorem IsNutrientODE.travelingWave_pde {c : ℝ} {η β : ℝ → ℝ}
    (h : IsNutrientODE c univ η β) (x t : ℝ) :
    deriv (fun s ↦ η (x - c * s)) t =
      deriv (fun y ↦ deriv (fun z ↦ η (z - c * t)) y) x - η (x - c * t) * β (x - c * t) := by
  rw [isNutrientODE_iff] at h
  have hC2 : ContDiff ℝ 2 η := contDiffOn_univ.mp h.1
  have hC1 : ContDiff ℝ 1 (deriv η) := ContDiff.deriv' hC2
  have hdt : HasDerivAt (fun s ↦ η (x - c * s)) (-c * deriv η (x - c * t)) t := by
    have hdη : DifferentiableAt ℝ η (x - c * t) :=
      (hC2.differentiable (by norm_num)).differentiableAt
    have hlin : HasDerivAt (fun s ↦ x - c * s) (-c) t := by
      have h0 := (hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul c)
      refine h0.congr_deriv ?_
      ring
    simpa [Function.comp_def, mul_comm] using hdη.hasDerivAt.comp t hlin
  have hdx1 : ∀ y : ℝ, deriv (fun z ↦ η (z - c * t)) y = deriv η (y - c * t) := fun y ↦ by
    have hdη : DifferentiableAt ℝ η (y - c * t) :=
      (hC2.differentiable (by norm_num)).differentiableAt
    have hd : HasDerivAt (fun z ↦ η (z - c * t)) (deriv η (y - c * t)) y := by
      simpa [Function.comp_def] using hdη.hasDerivAt.comp y ((hasDerivAt_id y).sub_const (c * t))
    exact hd.deriv
  have hdx2 : HasDerivAt (fun y ↦ deriv η (y - c * t)) (deriv (deriv η) (x - c * t)) x := by
    have hd2 : DifferentiableAt ℝ (deriv η) (x - c * t) :=
      (hC1.differentiable one_ne_zero).differentiableAt
    simpa [Function.comp_def] using hd2.hasDerivAt.comp x ((hasDerivAt_id x).sub_const (c * t))
  rw [hdt.deriv, (funext hdx1 : (fun y ↦ deriv (fun z ↦ η (z - c * t)) y) =
    fun y ↦ deriv η (y - c * t)), hdx2.deriv]
  have hode := h.2 (x - c * t) (mem_univ _)
  simp only [derivWithin_univ] at hode
  linarith

/-- Characteristic positive spatial decay rate `2 m / (c + √(c² + 4 m))` of
`u'' + c u' - m u = 0`. -/
noncomputable def sigmaRate (c m : ℝ) : ℝ :=
  2 * m / (c + √(c ^ 2 + 4 * m))

theorem sigmaRate_def (c m : ℝ) :
    sigmaRate c m = 2 * m / (c + √(c ^ 2 + 4 * m)) := by
  rfl

@[simp]
theorem sigmaRate_apply (c m : ℝ) :
    sigmaRate c m = 2 * m / (c + √(c ^ 2 + 4 * m)) := by
  rfl

/-- Asymptotic nutrient spatial rate `σ₂ = 2 / (c + √(c² + 4))` at `-∞`. -/
noncomputable def sigmaTwo (c : ℝ) : ℝ :=
  2 / (c + √(c ^ 2 + 4))

theorem sigmaTwo_def (c : ℝ) :
    sigmaTwo c = 2 / (c + √(c ^ 2 + 4)) := by
  rfl

@[simp]
theorem sigmaTwo_eq_sigmaRate_one (c : ℝ) :
    sigmaTwo c = sigmaRate c 1 := by
  simp [sigmaTwo_def]

/-- Lower-bound comparison constant `L(c) = (c² + c √(c² + 4)) / (2 + c² + c √(c² + 4))`. -/
noncomputable def waveBoundConst (c : ℝ) : ℝ :=
  (c ^ 2 + c * √(c ^ 2 + 4)) / (2 + c ^ 2 + c * √(c ^ 2 + 4))

theorem waveBoundConst_def (c : ℝ) :
    waveBoundConst c = (c ^ 2 + c * √(c ^ 2 + 4)) / (2 + c ^ 2 + c * √(c ^ 2 + 4)) := by
  rfl

/-- Lower bacteria barrier parameter `κ = 1 - η₀ (c + σ₂) / c` on `(-∞, 0]`. -/
noncomputable def kappaThreshold (c η₀ : ℝ) : ℝ :=
  1 - η₀ * (c + sigmaTwo c) / c

theorem kappaThreshold_def (c η₀ : ℝ) :
    kappaThreshold c η₀ = 1 - η₀ * (c + sigmaTwo c) / c := by
  rfl

/-- Positivity of `sigmaRate c m` for `c > 0` and `m > 0`. -/
theorem sigmaRate_pos {c m : ℝ} (hc : 0 < c) (hm : 0 < m) : 0 < sigmaRate c m := by
  rw [sigmaRate_def]
  positivity

/-- Characteristic quadratic equation `ν² + c ν = m` for `ν = sigmaRate c m` (`c > 0`, `m ≥ 0`). -/
theorem sigmaRate_sq_add_mul {c m : ℝ} (hc : 0 < c) (hm : 0 ≤ m) :
    sigmaRate c m ^ 2 + c * sigmaRate c m = m := by
  rw [sigmaRate_def]
  set s := √(c ^ 2 + 4 * m)
  have hs_pos : 0 < c + s := by positivity
  have hs_sq : s ^ 2 = c ^ 2 + 4 * m := Real.sq_sqrt (by positivity)
  have h1 : (2 * m / (c + s)) ^ 2 + c * (2 * m / (c + s)) =
      (4 * m ^ 2 + 2 * m * c * (c + s)) / (c + s) ^ 2 := by
    field_simp [hs_pos.ne']
    ring
  rw [h1, div_eq_iff (sq_pos_of_pos hs_pos).ne']
  calc 4 * m ^ 2 + 2 * m * c * (c + s)
      = m * (2 * c ^ 2 + 2 * c * s + 4 * m) := by ring
    _ = m * (c ^ 2 + 2 * c * s + s ^ 2) := by rw [hs_sq]; ring
    _ = m * (c + s) ^ 2 := by ring

/-- Positivity and upper bound `sigmaTwo c < 1` for `c > 0`. -/
theorem sigmaTwo_pos {c : ℝ} (hc : 0 < c) : 0 < sigmaTwo c := by
  rw [sigmaTwo_eq_sigmaRate_one]
  exact sigmaRate_pos hc zero_lt_one

/-- For `c > 0`, `sigmaTwo c < 1`. -/
theorem sigmaTwo_lt_one {c : ℝ} (hc : 0 < c) : sigmaTwo c < 1 := by
  rw [sigmaTwo_def, div_lt_one (by positivity)]
  have h2 : (2 : ℝ) ≤ √(c ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Characteristic identity `sigmaTwo c ^ 2 + c * sigmaTwo c = 1` for `c > 0`. -/
theorem sigmaTwo_sq_add_mul {c : ℝ} (hc : 0 < c) :
    sigmaTwo c ^ 2 + c * sigmaTwo c = 1 := by
  rw [sigmaTwo_eq_sigmaRate_one]
  exact sigmaRate_sq_add_mul hc zero_le_one

/-- Positivity of `waveBoundConst c` for `c > 0`. -/
theorem waveBoundConst_pos {c : ℝ} (hc : 0 < c) : 0 < waveBoundConst c := by
  rw [waveBoundConst_def]
  positivity

/-- Reciprocal identity `(waveBoundConst c)⁻¹ = 1 + sigmaTwo c / c` for `c > 0`. -/
theorem inv_waveBoundConst_eq {c : ℝ} (hc : 0 < c) :
    (waveBoundConst c)⁻¹ = 1 + sigmaTwo c / c := by
  rw [waveBoundConst_def, sigmaTwo_def]
  set s := √(c ^ 2 + 4)
  have h1 : 0 < c + s := by positivity
  have h2 : 0 < c ^ 2 + c * s := by positivity
  field_simp [hc.ne', h1.ne', h2.ne']
  ring

/-- The positivity threshold `τ = sup {ξ > 0 | β(ξ) > 0}` in `ℝ≥0∞`. -/
noncomputable def waveThreshold (β : ℝ → ℝ) : ℝ≥0∞ :=
  sSup ((fun ξ : ℝ≥0 ↦ (ξ : ℝ≥0∞)) '' {ξ : ℝ≥0 | 0 < ξ ∧ 0 < β ξ})

theorem waveThreshold_def (β : ℝ → ℝ) :
    waveThreshold β = sSup ((fun ξ : ℝ≥0 ↦ (ξ : ℝ≥0∞)) '' {ξ : ℝ≥0 | 0 < ξ ∧ 0 < β ξ}) := by
  rfl

/-- The open interval `(-∞, τ)` associated with `τ : ℝ≥0∞`: equals `univ` when `τ = ⊤` and
`Iio (t : ℝ)` when `τ = (t : ℝ≥0)`. -/
def ltThresholdSet (τ : ℝ≥0∞) : Set ℝ :=
  {ξ : ℝ | ∀ t : ℝ≥0, τ = (t : ℝ≥0∞) → ξ < (t : ℝ)}

theorem ltThresholdSet_def (τ : ℝ≥0∞) :
    ltThresholdSet τ = {ξ : ℝ | ∀ t : ℝ≥0, τ = (t : ℝ≥0∞) → ξ < (t : ℝ)} := by
  rfl

@[simp, grind =]
theorem mem_ltThresholdSet_iff {τ : ℝ≥0∞} {ξ : ℝ} :
    ξ ∈ ltThresholdSet τ ↔ ∀ t : ℝ≥0, τ = (t : ℝ≥0∞) → ξ < (t : ℝ) := by
  rfl

@[simp]
theorem ltThresholdSet_top : ltThresholdSet (⊤ : ℝ≥0∞) = univ := by
  ext ξ
  simp only [mem_ltThresholdSet_iff, mem_univ, iff_true]
  intro t ht
  exact absurd ht (by simp)

@[simp]
theorem ltThresholdSet_coe (t : ℝ≥0) : ltThresholdSet (t : ℝ≥0∞) = Iio (t : ℝ) := by
  ext ξ
  simp only [mem_ltThresholdSet_iff, ENNReal.coe_inj, mem_Iio]
  exact ⟨fun h ↦ h t rfl, fun h s hs ↦ hs ▸ h⟩

/-- `ltThresholdSet τ` is always open in `ℝ`. -/
theorem isOpen_ltThresholdSet (τ : ℝ≥0∞) : IsOpen (ltThresholdSet τ) := by
  rcases eq_or_ne τ ⊤ with rfl | hne
  · simp
  · lift τ to ℝ≥0 using hne
    rw [ltThresholdSet_coe]
    exact isOpen_Iio

end Definitions

section ThresholdProperties

/-- Every point `ξ > 0` with `β(ξ) > 0` satisfies `(Real.toNNReal ξ : ℝ≥0∞) ≤ waveThreshold β`. -/
theorem toNNReal_le_waveThreshold {β : ℝ → ℝ} {ξ : ℝ} (hξ : 0 < ξ) (hβ : 0 < β ξ) :
    (Real.toNNReal ξ : ℝ≥0∞) ≤ waveThreshold β := by
  rw [waveThreshold_def]
  exact le_sSup ⟨Real.toNNReal ξ, ⟨Real.toNNReal_pos.mpr hξ, by
    simpa [Real.coe_toNNReal ξ hξ.le] using hβ⟩, rfl⟩

/-- If `β` is continuous at `0` with `β 0 > 0`, then `0 < waveThreshold β`. -/
theorem waveThreshold_pos {β : ℝ → ℝ} (hcont : ContinuousAt β 0) (h0 : 0 < β 0) :
    0 < waveThreshold β := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (β 0 / 2) (half_pos h0)
  have hmem := hball (x := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  rw [Real.dist_eq] at hmem
  have hpos : 0 < β (δ / 2) := by linarith [(abs_lt.mp hmem).1]
  have hle := toNNReal_le_waveThreshold (half_pos hδ) hpos
  have h0' : (0 : ℝ≥0∞) < Real.toNNReal (δ / 2) := by
    exact_mod_cast Real.toNNReal_pos.mpr (half_pos hδ)
  exact lt_of_lt_of_le h0' hle

/-- If `0 < waveThreshold β`, then `Iic 0 ⊆ ltThresholdSet (waveThreshold β)`. -/
theorem Iic_zero_subset_ltThresholdSet {β : ℝ → ℝ} (hpos : 0 < waveThreshold β) :
    Iic 0 ⊆ ltThresholdSet (waveThreshold β) := by
  intro ξ hξ t ht
  have ht0 : (0 : ℝ≥0) < t := ENNReal.coe_pos.mp (ht ▸ hpos)
  exact (mem_Iic.mp hξ).trans_lt (NNReal.coe_pos.mpr ht0)

/-- If `β` is antitone on `Ici 0` and `ξ ∈ ltThresholdSet (waveThreshold β)` with `0 ≤ ξ`, then
`0 < β ξ`. -/
theorem pos_of_mem_ltThresholdSet {β : ℝ → ℝ} (hanti : AntitoneOn β (Ici 0))
    {ξ : ℝ} (hξ : 0 ≤ ξ) (hmem : ξ ∈ ltThresholdSet (waveThreshold β)) : 0 < β ξ := by
  by_contra hle
  push Not at hle
  have hle' : waveThreshold β ≤ (Real.toNNReal ξ : ℝ≥0∞) := by
    rw [waveThreshold_def]
    refine sSup_le ?_
    rintro _ ⟨ζ, ⟨_, hζ_β⟩, rfl⟩
    refine ENNReal.coe_le_coe.mpr ?_
    by_contra! hgt
    have hgtR : ξ < (ζ : ℝ) := by
      have h1 : (Real.toNNReal ξ : ℝ) < ζ := hgt
      rwa [Real.coe_toNNReal ξ hξ] at h1
    have hmono : β (ζ : ℝ) ≤ β ξ := hanti hξ ζ.2 hgtR.le
    exact not_lt.mpr (hmono.trans hle) hζ_β
  rcases eq_or_ne (waveThreshold β) ⊤ with htop | hne
  · rw [htop] at hle'
    exact absurd hle' (not_le_of_gt ENNReal.coe_lt_top)
  · lift (waveThreshold β) to ℝ≥0 using hne with t ht
    have hlt := (mem_ltThresholdSet_iff.mp hmem) t rfl
    have hleR : (t : ℝ) ≤ ξ := by
      have ht' : (t : ℝ) ≤ (Real.toNNReal ξ : ℝ) := ENNReal.coe_le_coe.mp hle'
      rwa [Real.coe_toNNReal ξ hξ] at ht'
    linarith

/-- If `β` is antitone on `Ici 0`, `β > 0` on `Iic 0`, and
`ξ ∈ ltThresholdSet (waveThreshold β)`, then `0 < β ξ`. -/
theorem pos_of_mem_ltThresholdSet_of_pos {β : ℝ → ℝ} (hanti : AntitoneOn β (Ici 0))
    (hnonneg : ∀ ξ ≤ 0, 0 < β ξ)
    {ξ : ℝ} (hmem : ξ ∈ ltThresholdSet (waveThreshold β)) : 0 < β ξ := by
  rcases le_or_gt ξ 0 with hξ | hξ
  · exact hnonneg ξ hξ
  · exact pos_of_mem_ltThresholdSet hanti hξ.le hmem

/-- If `waveThreshold β = (t : ℝ≥0∞)` for `t : ℝ≥0` and `β` is continuous at `t` with `0 < β 0`
and `0 ≤ β t`, then `β t = 0`. -/
theorem apply_waveThreshold_eq_zero {β : ℝ → ℝ} {t : ℝ≥0}
    (ht : waveThreshold β = (t : ℝ≥0∞)) (hcont0 : ContinuousAt β 0) (h0 : 0 < β 0)
    (hcont : ContinuousAt β t) (hnn : 0 ≤ β t) :
    β t = 0 := by
  have ht_pos : 0 < (t : ℝ) :=
    NNReal.coe_pos.mpr (ENNReal.coe_pos.mp (ht ▸ waveThreshold_pos hcont0 h0))
  refine le_antisymm ?_ hnn
  by_contra! hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (β t / 2) (half_pos hpos)
  have hmem := hball (x := (t : ℝ) + δ / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith)
  rw [Real.dist_eq] at hmem
  have hpos' : 0 < β ((t : ℝ) + δ / 2) := by linarith [(abs_lt.mp hmem).1]
  have hle := toNNReal_le_waveThreshold (by linarith : 0 < (t : ℝ) + δ / 2) hpos'
  rw [ht, ENNReal.coe_le_coe] at hle
  have hleR : (t : ℝ) + δ / 2 ≤ t := by
    have : (Real.toNNReal ((t : ℝ) + δ / 2) : ℝ) ≤ t := hle
    rwa [Real.coe_toNNReal _ (by linarith)] at this
  linarith

/-- If `waveThreshold β = (t : ℝ≥0∞)` and `0 ≤ β ξ` for `ξ > t`, then `β ξ = 0`. -/
theorem eq_zero_of_gt_waveThreshold {β : ℝ → ℝ} {t : ℝ≥0}
    (ht : waveThreshold β = (t : ℝ≥0∞)) {ξ : ℝ} (hξ : (t : ℝ) < ξ) (hnn : 0 ≤ β ξ) :
    β ξ = 0 := by
  refine le_antisymm ?_ hnn
  by_contra! hpos
  have hξ_pos : 0 < ξ := lt_of_le_of_lt t.2 hξ
  have hle := toNNReal_le_waveThreshold hξ_pos hpos
  rw [ht, ENNReal.coe_le_coe] at hle
  have hleR : ξ ≤ t := by
    have : (Real.toNNReal ξ : ℝ) ≤ t := hle
    rwa [Real.coe_toNNReal ξ hξ_pos.le] at this
  linarith

end ThresholdProperties

section ShiftInvariance

/-- Shifting `β` by `ξ₀` preserves `LocallyACOn` on `univ`. -/
theorem LocallyACOn.comp_add_const {β : ℝ → ℝ} (h : LocallyACOn β univ) (ξ₀ : ℝ) :
    LocallyACOn (fun ξ ↦ β (ξ + ξ₀)) univ := by
  rw [locallyACOn_iff] at h ⊢
  intro a b hab _
  have hcomp := h (a + ξ₀) (b + ξ₀) (by linarith) (subset_univ _)
  let shiftE : ℕ × (ℕ → ℝ × ℝ) → ℕ × (ℕ → ℝ × ℝ) :=
    fun E ↦ (E.1, fun i ↦ ((E.2 i).1 + ξ₀, (E.2 i).2 + ξ₀))
  have h_len : Tendsto shiftE AbsolutelyContinuousOnInterval.totalLengthFilter
      AbsolutelyContinuousOnInterval.totalLengthFilter := by
    dsimp only [AbsolutelyContinuousOnInterval.totalLengthFilter]
    rw [tendsto_comap_iff]
    simpa only [Function.comp_def, shiftE, dist_add_right, add_sub_add_right_eq_sub] using
      tendsto_comap
  have h_disj : MapsTo shiftE (AbsolutelyContinuousOnInterval.disjWithin a b)
      (AbsolutelyContinuousOnInterval.disjWithin (a + ξ₀) (b + ξ₀)) := by
    intro E hE
    dsimp only [AbsolutelyContinuousOnInterval.disjWithin, mem_ofPred_eq, shiftE] at hE ⊢
    rcases hE with ⟨h1, h2⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi1 := h1 i hi
      simp only [uIcc_of_le hab, uIcc_of_le (by linarith : a + ξ₀ ≤ b + ξ₀),
        mem_Icc, add_le_add_iff_right] at hi1 ⊢
      exact hi1
    · intro i hi j hj hij
      have hd : Disjoint (uIoc (E.2 i).1 (E.2 i).2) (uIoc (E.2 j).1 (E.2 j).2) :=
        h2 hi hj hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left] at hd ⊢
      intro z hz1 hz2
      dsimp only [Set.uIoc] at hz1 hz2
      rw [min_add_add_right, max_add_add_right] at hz1 hz2
      exact hd
        (show z - ξ₀ ∈ uIoc (E.2 i).1 (E.2 i).2 from ⟨by linarith [hz1.1], by linarith [hz1.2]⟩)
        (show z - ξ₀ ∈ uIoc (E.2 j).1 (E.2 j).2 from ⟨by linarith [hz2.1], by linarith [hz2.2]⟩)
  have h_tendsto : Tendsto shiftE
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin (a + ξ₀) (b + ξ₀))) :=
    tendsto_inf.2
      ⟨h_len.mono_left inf_le_left, (tendsto_principal_principal.2 h_disj).mono_left inf_le_right⟩
  exact hcomp.comp h_tendsto

/-- Shifting `η, β` by `ξ₀` preserves `IsNutrientODE` on `univ`. -/
theorem IsNutrientODE.comp_add_const {c : ℝ} {η β : ℝ → ℝ}
    (h : IsNutrientODE c univ η β) (ξ₀ : ℝ) :
    IsNutrientODE c univ (fun ξ ↦ η (ξ + ξ₀)) (fun ξ ↦ β (ξ + ξ₀)) := by
  rw [isNutrientODE_iff] at h ⊢
  have hC2 : ContDiff ℝ 2 η := contDiffOn_univ.mp h.1
  have hshift : ContDiff ℝ 2 (fun ξ : ℝ ↦ ξ + ξ₀) := contDiff_id.add contDiff_const
  refine ⟨(hC2.comp hshift).contDiffOn, fun ξ _ ↦ ?_⟩
  simp only [derivWithin_univ]
  have hd1 : deriv (fun y ↦ η (y + ξ₀)) = fun x ↦ deriv η (x + ξ₀) := by
    ext x
    have hdiff : DifferentiableAt ℝ η (x + ξ₀) :=
      (hC2.differentiable (by norm_num)).differentiableAt
    have hd : HasDerivAt (fun y ↦ η (y + ξ₀)) (deriv η (x + ξ₀)) x := by
      simpa [Function.comp_def] using hdiff.hasDerivAt.comp x ((hasDerivAt_id x).add_const ξ₀)
    exact hd.deriv
  rw [hd1]
  have hd1_at : HasDerivAt (fun x ↦ deriv η (x + ξ₀)) (deriv (deriv η) (ξ + ξ₀)) ξ := by
    have hC1 : ContDiff ℝ 1 (deriv η) := ContDiff.deriv' hC2
    have hdiff2 : DifferentiableAt ℝ (deriv η) (ξ + ξ₀) :=
      (hC1.differentiable one_ne_zero).differentiableAt
    simpa [Function.comp_def] using hdiff2.hasDerivAt.comp ξ ((hasDerivAt_id ξ).add_const ξ₀)
  rw [hd1_at.deriv]
  have h0 := h.2 (ξ + ξ₀) (mem_univ _)
  simpa only [derivWithin_univ] using h0

/-- Shifting `η, β` by `ξ₀` preserves `IsBacteriaWeak` on `univ`. -/
theorem IsBacteriaWeak.comp_add_const {D c : ℝ} {η β : ℝ → ℝ}
    (h : IsBacteriaWeak D c univ η β) (ξ₀ : ℝ) :
    IsBacteriaWeak D c univ (fun ξ ↦ η (ξ + ξ₀)) (fun ξ ↦ β (ξ + ξ₀)) := by
  rw [isBacteriaWeak_iff] at h ⊢
  have hmp : MeasurePreserving (fun ξ : ℝ ↦ ξ + ξ₀) volume volume :=
    measurePreserving_add_right volume ξ₀
  have hderiv_eq : ∀ ξ, deriv (fun y ↦ β (y + ξ₀)) ξ = deriv β (ξ + ξ₀) := fun ξ ↦ by
    by_cases hdiff : DifferentiableAt ℝ β (ξ + ξ₀)
    · have hd : HasDerivAt (fun y ↦ β (y + ξ₀)) (deriv β (ξ + ξ₀)) ξ := by
        simpa [Function.comp_def] using hdiff.hasDerivAt.comp ξ ((hasDerivAt_id ξ).add_const ξ₀)
      exact hd.deriv
    · have hnd : ¬DifferentiableAt ℝ (fun y ↦ β (y + ξ₀)) ξ := fun hc ↦ by
        have h1 : DifferentiableAt ℝ (fun y ↦ y - ξ₀) (ξ + ξ₀) :=
          differentiableAt_id.sub_const ξ₀
        have hc' : DifferentiableAt ℝ (fun y ↦ β (y + ξ₀)) ((ξ + ξ₀) - ξ₀) := by
          simpa using hc
        have h2 := hc'.comp (ξ + ξ₀) h1
        apply hdiff
        convert h2 using 1
        ext z; simp
      rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hnd]
  refine ⟨h.1.comp (continuous_id.add continuous_const).continuousOn (mapsTo_univ _ _),
    h.2.1.comp_add_const ξ₀, ?_, ?_, ?_⟩
  · have hae : ∀ᵐ ξ, DifferentiableAt ℝ β ξ := by simpa using h.2.2.1
    rw [Measure.restrict_univ]
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with ξ hξ
    exact hξ.comp ξ ((differentiableAt_id).add_const ξ₀)
  · have hloc : LocallyIntegrable (fun ξ ↦ β ξ * deriv β ξ) := by
      simpa [locallyIntegrableOn_univ] using h.2.2.2.1
    rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
    intro K hK
    have hK' : IsCompact ((· + ξ₀) '' K) := hK.image (continuous_id.add continuous_const)
    have hint' : IntegrableOn (fun ξ ↦ β (ξ + ξ₀) * deriv β (ξ + ξ₀)) K := by
      have h_int := (hmp.integrableOn_comp_preimage
        (Homeomorph.addRight ξ₀).measurableEmbedding).mpr (hloc.integrableOn_isCompact hK')
      have hpre : (fun ξ ↦ ξ + ξ₀) ⁻¹' ((· + ξ₀) '' K) = K := by
        ext x; simp
      simpa only [Function.comp_def, hpre] using h_int
    refine hint'.congr_fun ?_ hK.measurableSet
    intro ξ _
    simp [hderiv_eq]
  · intro ψ hψ hsupp _
    let φ : ℝ → ℝ := fun y ↦ ψ (y - ξ₀)
    have hφ : ContDiff ℝ ∞ φ := hψ.comp (contDiff_id.sub contDiff_const)
    have hφ_supp : HasCompactSupport φ :=
      hsupp.comp_homeomorph (Homeomorph.subRight ξ₀)
    have heq := h.2.2.2.2 φ hφ hφ_supp (by simp)
    simp only [Measure.restrict_univ] at heq ⊢
    have hderiv_φ : ∀ y, deriv φ y = deriv ψ (y - ξ₀) := fun y ↦ by
      have hdiff : DifferentiableAt ℝ ψ (y - ξ₀) :=
        (hψ.differentiable (by simp)).differentiableAt
      have hd : HasDerivAt φ (deriv ψ (y - ξ₀)) y := by
        simpa [φ, Function.comp_def] using
          hdiff.hasDerivAt.comp y ((hasDerivAt_id y).sub_const ξ₀)
      exact hd.deriv
    simp_rw [hderiv_eq]
    rw [← integral_add_right_eq_self _ ξ₀] at heq
    convert heq using 2 with y
    simp [φ, hderiv_φ]

/-- Shifting a global wavefront by any `ξ₀ : ℝ` yields a global wavefront. -/
theorem IsWavefront.shift {D c : ℝ} {η β : ℝ → ℝ} (h : IsWavefront D c η β) (ξ₀ : ℝ) :
    IsWavefront D c (fun ξ ↦ η (ξ + ξ₀)) (fun ξ ↦ β (ξ + ξ₀)) := by
  rw [isWavefront_iff] at h ⊢
  have hbot : Tendsto (fun ξ : ℝ ↦ ξ + ξ₀) atBot atBot :=
    Filter.tendsto_atBot_add_const_right atBot ξ₀ tendsto_id
  have htop : Tendsto (fun ξ : ℝ ↦ ξ + ξ₀) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop ξ₀ tendsto_id
  refine ⟨?_, ?_, ?_, ?_, h.2.2.2.2.1.comp_add_const ξ₀, h.2.2.2.2.2.1.comp_add_const ξ₀,
    ?_, ?_⟩
  · obtain ⟨ξ₁, _, ξ₂, _, hne⟩ := nonConstantOn_iff.mp h.1
    exact nonConstantOn_iff.mpr ⟨ξ₁ - ξ₀, mem_univ _, ξ₂ - ξ₀, mem_univ _, by simpa using hne⟩
  · obtain ⟨ξ₁, _, ξ₂, _, hne⟩ := nonConstantOn_iff.mp h.2.1
    exact nonConstantOn_iff.mpr ⟨ξ₁ - ξ₀, mem_univ _, ξ₂ - ξ₀, mem_univ _, by simpa using hne⟩
  · intro x y hxy
    exact h.2.2.1 (by linarith)
  · intro x y hxy
    exact h.2.2.2.1 (by linarith)
  · rw [hasLeftBC_iff] at h ⊢
    exact ⟨h.2.2.2.2.2.2.1.1.comp hbot, h.2.2.2.2.2.2.1.2.comp hbot⟩
  · rw [hasRightBC_iff] at h ⊢
    exact ⟨h.2.2.2.2.2.2.2.1.comp htop, h.2.2.2.2.2.2.2.2.comp htop⟩

end ShiftInvariance

end Papers.arxiv_2407_10218
