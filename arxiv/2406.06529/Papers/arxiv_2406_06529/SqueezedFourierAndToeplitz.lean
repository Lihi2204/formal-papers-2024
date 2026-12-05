module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Mielnik, Jesús Fuentes, "Conceptual
   Problems in Quantum Squeezing", arXiv:2406.06529 (v1), https://arxiv.org/abs/2406.06529v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.InverseHillReconstruction
public import PaperLib.Analysis.ODE.UnitaryPropagator
public import PaperLib.Analysis.UnboundedOperator.HeisenbergAlgebra
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Squeezed Fourier Transformations, Palindromic Toeplitz Algebra, and Soft Squeezing

This module formalizes Sections 5 and 6 (`manuscript.tex`,
`arXiv:2406.06529v1`) on constant-oscillator propagators, squeezed Fourier transformations,
two-step pure squeezing, the palindromic `2 × 2` Toeplitz matrix algebra, the symmetric-interval
anti-commutator ODE and inverse Hill formula, the Section 6 regularity and conservation lemma
(Lemma 2), and explicit globally smooth (`C^∞`) realizations of soft quantum squeezing, verified
under standard Lean axioms.

## Main declarations

* **Section 5**:
  * `Papers.arxiv_2406_06529.harmonicRotationMatrix`,
    `Papers.arxiv_2406_06529.linearPropagator_const_hillCompanion` (`\eqref{sprot}`, compiled
    Eq. (5)).
  * `Papers.arxiv_2406_06529.squeezedFourierMatrix`,
    `Papers.arxiv_2406_06529.harmonicRotationMatrix_eq_squeezedFourier_of_cos_eq_zero`
    (`\eqref{sqF}`, compiled Eq. (6)).
  * `Papers.arxiv_2406_06529.harmonicRotationMatrix_squeezed_mul`,
    `Papers.arxiv_2406_06529.twoStep_constantHill_leftOrderedProd`,
    `Papers.arxiv_2406_06529.diagSL2`,
    `Papers.arxiv_2406_06529.lct1DSchwartzEquiv_diagSL2_heisenberg`,
    `Papers.arxiv_2406_06529.lct1DLIE_diagSL2_heisenberg` (`\eqref{squeeze}`, compiled Eq. (7)).
* **Section 6**:
  * `Papers.arxiv_2406_06529.isToeplitz_fin_two_iff`,
    `Papers.arxiv_2406_06529.isToeplitz_antiComm_fin_two`,
    `Papers.arxiv_2406_06529.isToeplitz_sandwich_fin_two`,
    `Papers.arxiv_2406_06529.palindromicProd`,
    `Papers.arxiv_2406_06529.isToeplitz_and_det_palindromicProd`,
    `Papers.arxiv_2406_06529.squeezedFourier_of_isToeplitz_det_one_trace_zero`
    (`\eqref{eq:12}`, compiled Eq. (8)).
  * `Papers.arxiv_2406_06529.symmetricHill_antiComm_ode`,
    `Papers.arxiv_2406_06529.symmetricHill_antiComm_expanded`,
    `Papers.arxiv_2406_06529.symmetricHill_one_zero_and_eq_15`,
    `Papers.arxiv_2406_06529.symmetricHill_inverse_hill_potential`,
    `Papers.arxiv_2406_06529.symmetricHill_forward_from_inverse`
    (`\eqref{eq:13}`–`\eqref{beta}`, compiled Eqs. (9)–(13)).
  * `Papers.arxiv_2406_06529.inverseHill_slope_at_zero_of_continuousAt`,
    `Papers.arxiv_2406_06529.inverseHill_conservation_law`,
    `Papers.arxiv_2406_06529.deriv_regularizedInverseHillPotential_eq_zero_iff`,
    `Papers.arxiv_2406_06529.hasDerivAt_regularizedInverseHillPotential_at_zero`,
    `Papers.arxiv_2406_06529.symmetricHill_squeezedFourier_at_critical_of_potential`,
    `Papers.arxiv_2406_06529.symmetricHill_squeezedFourier_at_critical_of_trajectory`
    (Lemma 2, `manuscript.tex:240–260`).
  * `Papers.arxiv_2406_06529.polySqueezeTraj`,
    `Papers.arxiv_2406_06529.polySqueezePotential_smooth_and_propagator`,
    `Papers.arxiv_2406_06529.softSqueezePotential`,
    `Papers.arxiv_2406_06529.linearPropagator_hillCompanion_affine_rescale`,
    `Papers.arxiv_2406_06529.linearPropagator_softSqueezePotential`,
    `Papers.arxiv_2406_06529.softSqueezePotential_quantum_squeezing`.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06529v1`), Section 5
  (`\label{sec:fourier}`, lines 176–195) and Section 6 (`\label{sec:soft}`, lines 196–263).

## Formalization Notes

* In Section 6, Lemma 2 (`manuscript.tex:240–245`), three-times differentiability (`C³`) ensures
  continuity of the regularized inverse Hill potential across simple zeros where `θ'(τ₀) = ±2`,
  while `C⁴` regularity is needed for differentiability across simple zeros. Moreover, in item
  `ii.`, the manuscript claims `θ'''(τ) = 0 → β'(τ) = 0`; for `C³` `θ` with `θ(τ) ≠ 0`, the exact
  conservation law is `θ(τ) β'(τ) + 2 θ'(τ) β(τ) = -(1 / 2) θ'''(τ)`, so when `θ'''(τ) = 0` we
  have `β'(τ) = 0 ↔ θ'(τ) = 0 ∨ β(τ) = 0`, and at simple zeros `θ(τ₀) = 0` under `C⁴` regularity,
  `β'(τ₀) = (-(θ'(τ₀) θ^(4)(τ₀)) + θ''(τ₀) θ'''(τ₀)) / 24`.
-/

public section

namespace Papers.arxiv_2406_06529

noncomputable section

open Filter MeasureTheory SchwartzMap Set TauCeti
open scoped ContDiff Matrix.Norms.Operator MatrixGroups Topology

/-! ### 1. Constant-Oscillator Propagator, Squeezed Fourier, and Two-Step Squeezing -/

section ConstantOscillatorAndSqueezedFourier

/-- Symplectic rotation matrix of a constant harmonic oscillator `β = κ ^ 2` over elapsed
time `τ`. -/
def harmonicRotationMatrix (κ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos (κ * τ) else Real.sin (κ * τ) / κ)
    else (if j = 0 then -κ * Real.sin (κ * τ) else Real.cos (κ * τ))

/-- Definitional formula for `harmonicRotationMatrix`. -/
theorem harmonicRotationMatrix_def (κ τ : ℝ) :
    harmonicRotationMatrix κ τ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then Real.cos (κ * τ) else Real.sin (κ * τ) / κ)
        else (if j = 0 then -κ * Real.sin (κ * τ) else Real.cos (κ * τ)) := by rfl

/-- Entrywise evaluation of `harmonicRotationMatrix`. -/
@[simp, grind =]
theorem harmonicRotationMatrix_apply (κ τ : ℝ) (i j : Fin 2) :
    harmonicRotationMatrix κ τ i j =
      if i = 0 then (if j = 0 then Real.cos (κ * τ) else Real.sin (κ * τ) / κ)
      else (if j = 0 then -κ * Real.sin (κ * τ) else Real.cos (κ * τ)) := by rfl

/-- At `τ = 0`, `harmonicRotationMatrix κ 0` is the identity matrix. -/
@[simp]
theorem harmonicRotationMatrix_zero (κ : ℝ) : harmonicRotationMatrix κ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Trace of `harmonicRotationMatrix κ τ`. -/
@[simp]
theorem trace_harmonicRotationMatrix (κ τ : ℝ) :
    (harmonicRotationMatrix κ τ).trace = 2 * Real.cos (κ * τ) := by
  rw [Matrix.trace_fin_two]
  simp only [harmonicRotationMatrix_apply, Fin.isValue, ite_true, one_ne_zero, ite_false]
  ring

/-- For `κ ≠ 0`, `harmonicRotationMatrix κ τ` has determinant `1`. -/
theorem det_harmonicRotationMatrix {κ : ℝ} (hκ : κ ≠ 0) (τ : ℝ) :
    (harmonicRotationMatrix κ τ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [harmonicRotationMatrix_apply, Fin.isValue, ite_true, one_ne_zero, ite_false]
  have htrig := Real.cos_sq_add_sin_sq (κ * τ)
  field_simp; linear_combination htrig

/-- Every `harmonicRotationMatrix κ τ` is a `2 × 2` Toeplitz matrix. -/
theorem isToeplitz_harmonicRotationMatrix (κ τ : ℝ) :
    (harmonicRotationMatrix κ τ).IsToeplitz := by
  intro i j i' j' hij
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp_all

/-- Constant-oscillator propagator: for `κ ≠ 0`, `linearPropagator` of `hillCompanionMatrix`
with constant potential `κ ^ 2` equals `harmonicRotationMatrix κ (τ - τ₀)`. -/
theorem linearPropagator_const_hillCompanion {κ : ℝ} (hκ : κ ≠ 0) (τ τ₀ : ℝ) :
    linearPropagator (Matrix.hillCompanionMatrix (fun _ ↦ κ ^ 2)) τ τ₀ =
      harmonicRotationMatrix κ (τ - τ₀) := by
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ harmonicRotationMatrix κ (t - τ₀)
  have hcont : Continuous (Matrix.hillCompanionMatrix (fun _ ↦ κ ^ 2)) :=
    Matrix.continuous_hillCompanionMatrix continuous_const
  have hderiv : ∀ t : ℝ,
      HasDerivAt Y (Matrix.hillCompanionMatrix (fun _ ↦ κ ^ 2) t * Y t) t := fun t ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ κ * (s - τ₀)) κ t := by
      simpa using ((hasDerivAt_id t).sub_const τ₀).const_mul κ
    have hcos : HasDerivAt (fun s ↦ Real.cos (κ * (s - τ₀)))
        (-κ * Real.sin (κ * (t - τ₀))) t := by
      simpa [mul_comm, neg_mul] using harg.cos
    have hsin : HasDerivAt (fun s ↦ Real.sin (κ * (s - τ₀)) / κ)
        (Real.cos (κ * (t - τ₀))) t :=
      (harg.sin.div_const κ).congr_deriv (by field_simp)
    have hnsin : HasDerivAt (fun s ↦ -κ * Real.sin (κ * (s - τ₀)))
        (-(κ ^ 2) * Real.cos (κ * (t - τ₀))) t :=
      (harg.sin.const_mul (-κ)).congr_deriv (by ring)
    let he : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun a b ↦
      Matrix.of fun i j ↦ if i = a ∧ j = b then (1 : ℝ) else 0
    have hsum := (((hcos.smul_const (he 0 0)).add (hsin.smul_const (he 0 1))).add
      (hnsin.smul_const (he 1 0))).add (hcos.smul_const (he 1 1))
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Y, he]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Y, he, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
  have heq := eq_linearPropagator_mul hcont hderiv τ τ₀
  have hY0 : Y τ₀ = 1 := by simp [Y]
  rw [hY0, mul_one] at heq
  exact heq.symm

/-- Specialization of `linearPropagator_const_hillCompanion` for `0 < κ`. -/
theorem linearPropagator_const_hillCompanion_pos {κ : ℝ} (hκ : 0 < κ) (τ τ₀ : ℝ) :
    linearPropagator (Matrix.hillCompanionMatrix (fun _ ↦ κ ^ 2)) τ τ₀ =
      harmonicRotationMatrix κ (τ - τ₀) :=
  linearPropagator_const_hillCompanion hκ.ne' τ τ₀

/-- General squeezed Fourier matrix with upper-right entry `b` and lower-left entry `-b⁻¹`. -/
def squeezedFourierMatrix (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else b) else (if j = 0 then -b⁻¹ else 0)

/-- Definitional formula for `squeezedFourierMatrix`. -/
theorem squeezedFourierMatrix_def (b : ℝ) :
    squeezedFourierMatrix b =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else b) else (if j = 0 then -b⁻¹ else 0) := by rfl

/-- Entrywise evaluation of `squeezedFourierMatrix`. -/
@[simp, grind =]
theorem squeezedFourierMatrix_apply (b : ℝ) (i j : Fin 2) :
    squeezedFourierMatrix b i j =
      if i = 0 then (if j = 0 then 0 else b) else (if j = 0 then -b⁻¹ else 0) := by rfl

/-- For `b ≠ 0`, `squeezedFourierMatrix b` has determinant `1`. -/
theorem det_squeezedFourierMatrix {b : ℝ} (hb : b ≠ 0) :
    (squeezedFourierMatrix b).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [squeezedFourierMatrix_apply, Fin.isValue, ite_true, one_ne_zero, ite_false]
  field_simp; ring

/-- Every `squeezedFourierMatrix b` has trace `0`. -/
@[simp]
theorem trace_squeezedFourierMatrix (b : ℝ) : (squeezedFourierMatrix b).trace = 0 := by
  rw [Matrix.trace_fin_two]; simp

/-- Every `squeezedFourierMatrix b` is Toeplitz. -/
theorem isToeplitz_squeezedFourierMatrix (b : ℝ) : (squeezedFourierMatrix b).IsToeplitz := by
  intro i j i' j' hij
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp_all

/-- At any angle `κ * τ` where `Real.cos (κ * τ) = 0` (`κ ≠ 0`), we have `Real.sin (κ * τ) = ±1`,
`harmonicRotationMatrix κ τ` takes the squeezed Fourier form, has determinant `1`, and has
trace `0`. -/
theorem harmonicRotationMatrix_eq_squeezedFourier_of_cos_eq_zero {κ τ : ℝ} (hκ : κ ≠ 0)
    (hcos : Real.cos (κ * τ) = 0) :
    (Real.sin (κ * τ) = 1 ∨ Real.sin (κ * τ) = -1) ∧
      harmonicRotationMatrix κ τ = squeezedFourierMatrix (Real.sin (κ * τ) / κ) ∧
      (harmonicRotationMatrix κ τ).det = 1 ∧
      (harmonicRotationMatrix κ τ).trace = 0 := by
  have hsq : Real.sin (κ * τ) ^ 2 = 1 := by
    have h := Real.cos_sq_add_sin_sq (κ * τ)
    rw [hcos, zero_pow two_ne_zero, zero_add] at h; exact h
  have hsin : Real.sin (κ * τ) = 1 ∨ Real.sin (κ * τ) = -1 := sq_eq_one_iff.1 hsq
  refine ⟨hsin, ?_, det_harmonicRotationMatrix hκ τ, by simp [hcos]⟩
  rcases hsin with hs | hs <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [harmonicRotationMatrix_apply, squeezedFourierMatrix_apply, Fin.isValue,
      hcos, hs] <;> field_simp

/-- Quarter-period specialization (`κ * τ = π / 2`) of
`harmonicRotationMatrix_eq_squeezedFourier_of_cos_eq_zero`. -/
theorem harmonicRotationMatrix_pi_div_two {κ τ : ℝ} (hκ : κ ≠ 0) (hkt : κ * τ = Real.pi / 2) :
    harmonicRotationMatrix κ τ = squeezedFourierMatrix (1 / κ) := by
  have h := (harmonicRotationMatrix_eq_squeezedFourier_of_cos_eq_zero hκ
    (by rw [hkt, Real.cos_pi_div_two])).2.1
  rwa [hkt, Real.sin_pi_div_two] at h

/-- Product of two squeezed Fourier matrices is a unimodular diagonal scaling matrix. -/
theorem squeezedFourierMatrix_mul_squeezedFourierMatrix {b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0)
    (hb₂ : b₂ ≠ 0) :
    squeezedFourierMatrix b₁ * squeezedFourierMatrix b₂ =
      Matrix.diagonal ![-(b₁ / b₂), (-(b₁ / b₂))⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- Two-step composition of quarter-period harmonic rotations yields the diagonal squeezing
matrix `diag(λ, λ⁻¹)` with `λ = -(s₁ * s₂) * (κ₂ / κ₁)` where `sᵢ = sin (κᵢ * τᵢ) = ±1`. -/
theorem harmonicRotationMatrix_squeezed_mul {κ₁ κ₂ τ₁ τ₂ : ℝ} (hκ₁ : κ₁ ≠ 0) (hκ₂ : κ₂ ≠ 0)
    (hc₁ : Real.cos (κ₁ * τ₁) = 0) (hc₂ : Real.cos (κ₂ * τ₂) = 0) :
    let s₁ := Real.sin (κ₁ * τ₁)
    let s₂ := Real.sin (κ₂ * τ₂)
    let lam := -(s₁ * s₂) * (κ₂ / κ₁)
    harmonicRotationMatrix κ₁ τ₁ * harmonicRotationMatrix κ₂ τ₂ =
      Matrix.diagonal ![lam, lam⁻¹] := by
  intro s₁ s₂ lam
  have hr₁ := harmonicRotationMatrix_eq_squeezedFourier_of_cos_eq_zero hκ₁ hc₁
  have hr₂ := harmonicRotationMatrix_eq_squeezedFourier_of_cos_eq_zero hκ₂ hc₂
  have hs₁_ne : s₁ ≠ 0 := by rcases hr₁.1 with h | h <;> simp [s₁, h]
  have hs₂_ne : s₂ ≠ 0 := by rcases hr₂.1 with h | h <;> simp [s₂, h]
  rw [hr₁.2.1, hr₂.2.1, squeezedFourierMatrix_mul_squeezedFourierMatrix
    (div_ne_zero hs₁_ne hκ₁) (div_ne_zero hs₂_ne hκ₂)]
  have hs₂_sq : s₂ ^ 2 = 1 := by rcases hr₂.1 with h | h <;> simp [s₂, h]
  have hlam : -(s₁ / κ₁ / (s₂ / κ₂)) = lam := by
    dsimp only [lam]; field_simp; rw [hs₂_sq]
  rw [hlam]

/-- When the two squeezed Fourier sine signs agree (`sin (κ₁ * τ₁) = sin (κ₂ * τ₂)`), two-step
composition yields `diag(-κ₂ / κ₁, (-κ₂ / κ₁)⁻¹)`. -/
theorem harmonicRotationMatrix_squeezed_mul_eq_neg_div {κ₁ κ₂ τ₁ τ₂ : ℝ} (hκ₁ : κ₁ ≠ 0)
    (hκ₂ : κ₂ ≠ 0) (hc₁ : Real.cos (κ₁ * τ₁) = 0) (hc₂ : Real.cos (κ₂ * τ₂) = 0)
    (hs : Real.sin (κ₁ * τ₁) = Real.sin (κ₂ * τ₂)) :
    harmonicRotationMatrix κ₁ τ₁ * harmonicRotationMatrix κ₂ τ₂ =
      Matrix.diagonal ![-(κ₂ / κ₁), (-(κ₂ / κ₁))⁻¹] := by
  have hr₁ := harmonicRotationMatrix_eq_squeezedFourier_of_cos_eq_zero hκ₁ hc₁
  have h := harmonicRotationMatrix_squeezed_mul hκ₁ hκ₂ hc₁ hc₂
  dsimp only at h
  have hsq : Real.sin (κ₁ * τ₁) * Real.sin (κ₂ * τ₂) = 1 := by
    rw [← hs]; rcases hr₁.1 with h1 | h1 <;> rw [h1] <;> norm_num
  rw [hsq] at h; simpa using h

/-- Piecewise-constant Hill propagator composition via `TauCeti.leftOrderedProd` for two
quarter-period constant-oscillator segments. -/
theorem twoStep_constantHill_leftOrderedProd {κ₁ κ₂ τ₁ τ₂ t₀ t₁ : ℝ} (hκ₁ : κ₁ ≠ 0)
    (hκ₂ : κ₂ ≠ 0) (hc₁ : Real.cos (κ₁ * τ₁) = 0) (hc₂ : Real.cos (κ₂ * τ₂) = 0) :
    let step : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      if k = 0 then linearPropagator (Matrix.hillCompanionMatrix (fun _ ↦ κ₂ ^ 2)) (t₀ + τ₂) t₀
      else linearPropagator (Matrix.hillCompanionMatrix (fun _ ↦ κ₁ ^ 2)) (t₁ + τ₁) t₁
    let lam := -(Real.sin (κ₁ * τ₁) * Real.sin (κ₂ * τ₂)) * (κ₂ / κ₁)
    leftOrderedProd 2 step = Matrix.diagonal ![lam, lam⁻¹] := by
  intro step lam
  rw [leftOrderedProd_succ, leftOrderedProd_succ, leftOrderedProd_zero, mul_one]
  dsimp only [step]
  simp only [one_ne_zero, ↓reduceIte]
  rw [linearPropagator_const_hillCompanion hκ₁, linearPropagator_const_hillCompanion hκ₂,
    add_sub_cancel_left, add_sub_cancel_left]
  exact harmonicRotationMatrix_squeezed_mul hκ₁ hκ₂ hc₁ hc₂

/-- Gluing two consecutive squeezed Fourier intervals of a continuous potential `β` via
`TauCeti.linearPropagator_mul_linearPropagator`. -/
theorem linearPropagator_twoStep_squeezed_of_continuous {β : ℝ → ℝ} (hβ : Continuous β)
    {t₀ t₁ t₂ b₁ b₂ : ℝ} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hstep₁ : linearPropagator (Matrix.hillCompanionMatrix β) t₁ t₀ = squeezedFourierMatrix b₂)
    (hstep₂ : linearPropagator (Matrix.hillCompanionMatrix β) t₂ t₁ = squeezedFourierMatrix b₁) :
    linearPropagator (Matrix.hillCompanionMatrix β) t₂ t₀ =
      Matrix.diagonal ![-(b₁ / b₂), (-(b₁ / b₂))⁻¹] := by
  rw [← linearPropagator_mul_linearPropagator (Matrix.continuous_hillCompanionMatrix hβ) t₂ t₁ t₀,
    hstep₂, hstep₁]
  exact squeezedFourierMatrix_mul_squeezedFourierMatrix hb₁ hb₂

/-- Lift of a nonzero diagonal squeezing matrix `diag(lam, lam⁻¹)` to `SL(2, ℝ)`. -/
def diagSL2 (lam : ℝ) (hlam : lam ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.diagonal ![lam, lam⁻¹], by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_inv_cancel₀ hlam⟩

/-- Underlying matrix of `diagSL2 lam hlam`. -/
theorem diagSL2_def (lam : ℝ) (hlam : lam ≠ 0) :
    (diagSL2 lam hlam : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![lam, lam⁻¹] := by rfl

/-- Top-left entry of `diagSL2 lam hlam`. -/
@[simp, grind =]
theorem diagSL2_apply_zero_zero (lam : ℝ) (hlam : lam ≠ 0) : (diagSL2 lam hlam) 0 0 = lam := by
  simp [diagSL2_def]

/-- Top-right entry of `diagSL2 lam hlam`. -/
@[simp, grind =]
theorem diagSL2_apply_zero_one (lam : ℝ) (hlam : lam ≠ 0) : (diagSL2 lam hlam) 0 1 = 0 := by
  simp [diagSL2_def]

/-- Bottom-left entry of `diagSL2 lam hlam`. -/
@[simp, grind =]
theorem diagSL2_apply_one_zero (lam : ℝ) (hlam : lam ≠ 0) : (diagSL2 lam hlam) 1 0 = 0 := by
  simp [diagSL2_def]

/-- Bottom-right entry of `diagSL2 lam hlam`. -/
@[simp, grind =]
theorem diagSL2_apply_one_one (lam : ℝ) (hlam : lam ≠ 0) : (diagSL2 lam hlam) 1 1 = lam⁻¹ := by
  simp [diagSL2_def]

/-- When `0 < lam`, `diagSL2 lam` equals `dilation (2 * Real.log |lam|)` (and its inverse is
`dilation (-2 * Real.log |lam|)`), corresponding to `exp[-i σ (pq + qp) / 2]` with
`σ = Real.log |lam|`. -/
theorem diagSL2_pos_eq_dilation {lam : ℝ} (hlam : 0 < lam) :
    diagSL2 lam hlam.ne' = Matrix.SpecialLinearGroup.dilation (2 * Real.log |lam|) ∧
      (diagSL2 lam hlam.ne')⁻¹ = Matrix.SpecialLinearGroup.dilation (-2 * Real.log |lam|) := by
  have hd : diagSL2 lam hlam.ne' =
      Matrix.SpecialLinearGroup.dilation (2 * Real.log |lam|) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [abs_of_pos hlam, Real.exp_neg, Real.exp_log hlam]
  refine ⟨hd, ?_⟩
  rw [hd, Matrix.SpecialLinearGroup.dilation_inv, neg_mul_eq_neg_mul]

/-- When `lam < 0`, `diagSL2 lam` equals `-dilation (2 * Real.log |lam|)`, with metaplectic
inverse `-dilation (-2 * Real.log |lam|)`. -/
theorem diagSL2_neg_eq_neg_dilation {lam : ℝ} (hlam : lam < 0) :
    diagSL2 lam hlam.ne = -Matrix.SpecialLinearGroup.dilation (2 * Real.log |lam|) ∧
      (diagSL2 lam hlam.ne)⁻¹ = -Matrix.SpecialLinearGroup.dilation (-2 * Real.log |lam|) := by
  have hd : diagSL2 lam hlam.ne =
      -Matrix.SpecialLinearGroup.dilation (2 * Real.log |lam|) := by
    have hexp : Real.exp (Real.log lam) = -lam := by
      rw [← Real.log_neg_eq_log, Real.exp_log (neg_pos.2 hlam)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_dilation,
        Real.exp_neg, hexp]
  refine ⟨hd, ?_⟩
  rw [hd]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [neg_mul_neg, ← Matrix.SpecialLinearGroup.dilation_add,
    show 2 * Real.log |lam| + -2 * Real.log |lam| = 0 by ring,
    Matrix.SpecialLinearGroup.dilation_zero]

/-- Unitary canonical squeezing of position and momentum on Schwartz space `𝓢(ℝ, ℂ)` induced by
`diagSL2 lam hlam`. -/
theorem lct1DSchwartzEquiv_diagSL2_heisenberg {lam : ℝ} (hlam : lam ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (lct1DSchwartzEquiv (diagSL2 lam hlam)).symm
        (positionSchwartzCLM (lct1DSchwartzEquiv (diagSL2 lam hlam) f)) =
      (lam : ℂ) • positionSchwartzCLM f ∧
    (lct1DSchwartzEquiv (diagSL2 lam hlam)).symm
        (momentumSchwartzCLM (lct1DSchwartzEquiv (diagSL2 lam hlam) f)) =
      (lam⁻¹ : ℂ) • momentumSchwartzCLM f := by
  refine ⟨?_, ?_⟩
  · rw [lct1DSchwartzEquiv_symm_positionSchwartzCLM]; simp
  · rw [lct1DSchwartzEquiv_symm_momentumSchwartzCLM]; simp

/-- Unitary canonical squeezing of unbounded `positionOp` and `momentumOp` on the Schwartz core of
`L²(ℝ)` via `MeasureTheory.lct1DLIE (diagSL2 lam hlam)`. -/
theorem lct1DLIE_diagSL2_heisenberg {lam : ℝ} (hlam : lam ≠ 0) (f : 𝓢(ℝ, ℂ)) :
    (lct1DLIE (diagSL2 lam hlam)).symm
        (positionOp ⟨lct1DLIE (diagSL2 lam hlam) (f.toLp 2),
          lct1DLIE_toLp_mem_positionOp_domain (diagSL2 lam hlam) f⟩) =
      (lam : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ ∧
    (lct1DLIE (diagSL2 lam hlam)).symm
        (momentumOp ⟨lct1DLIE (diagSL2 lam hlam) (f.toLp 2),
          lct1DLIE_toLp_mem_momentumOp_domain (diagSL2 lam hlam) f⟩) =
      (lam⁻¹ : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩ := by
  refine ⟨?_, ?_⟩
  · rw [lct1DLIE_symm_positionOp_lct1DLIE_toLp]; simp
  · rw [lct1DLIE_symm_momentumOp_lct1DLIE_toLp]; simp

/-- When `lam < 0`, `lct1DLIE (diagSL2 lam _)` exhibits the metaplectic sign flip on `L²(ℝ)`. -/
theorem lct1DLIE_diagSL2_neg_inv_comp {lam : ℝ} (hlam : lam < 0)
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    lct1DLIE (diagSL2 lam hlam.ne)⁻¹ (lct1DLIE (diagSL2 lam hlam.ne) g) = -g :=
  lct1DLIE_inv_comp_of_neg (diagSL2_apply_zero_one lam hlam.ne)
    (by rw [diagSL2_apply_one_one]; exact inv_lt_zero.2 hlam) g

end ConstantOscillatorAndSqueezedFourier

/-! ### 2. Palindromic `2 × 2` Toeplitz Algebra -/

section PalindromicToeplitz

/-- A `2 × 2` matrix is Toeplitz (`Matrix.IsToeplitz`) if and only if its diagonal entries
agree. -/
theorem isToeplitz_fin_two_iff (u : Matrix (Fin 2) (Fin 2) ℝ) :
    u.IsToeplitz ↔ u 0 0 = u 1 1 := by
  rw [Matrix.isToeplitz_iff]
  refine ⟨fun h ↦ h 0 0 1 1 rfl, fun h i j i' j' hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp_all

/-- A `2 × 2` real matrix is Toeplitz iff both diagonal entries equal `(1 / 2) * u.trace`. -/
theorem isToeplitz_fin_two_iff_half_trace (u : Matrix (Fin 2) (Fin 2) ℝ) :
    u.IsToeplitz ↔ u 0 0 = (1 / 2 : ℝ) * u.trace ∧ u 1 1 = (1 / 2 : ℝ) * u.trace := by
  rw [isToeplitz_fin_two_iff, Matrix.trace_fin_two]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ by linarith⟩

/-- Closure of `2 × 2` real Toeplitz matrices under the anti-commutator `u * v + v * u`. -/
theorem isToeplitz_antiComm_fin_two {u v : Matrix (Fin 2) (Fin 2) ℝ} (hu : u.IsToeplitz)
    (hv : v.IsToeplitz) : (u * v + v * u).IsToeplitz := by
  rw [isToeplitz_fin_two_iff] at hu hv ⊢
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, hu, hv]; ring

/-- Closure of `2 × 2` real Toeplitz matrices under the symmetric sandwich `u * v * u`. -/
theorem isToeplitz_sandwich_fin_two {u v : Matrix (Fin 2) (Fin 2) ℝ} (hu : u.IsToeplitz)
    (hv : v.IsToeplitz) : (u * v * u).IsToeplitz := by
  rw [isToeplitz_fin_two_iff] at hu hv ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hu, hv]; ring

/-- Palindromic matrix product `v n * ... * v 1 * v 0 * v 1 * ... * v n`. -/
def palindromicProd : ℕ → (ℕ → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ
  | 0, v => v 0
  | n + 1, v => v (n + 1) * palindromicProd n v * v (n + 1)

/-- Recursive unfolding of `palindromicProd`. -/
theorem palindromicProd_def (n : ℕ) (v : ℕ → Matrix (Fin 2) (Fin 2) ℝ) :
    palindromicProd n v =
      Nat.rec (v 0) (fun k ih ↦ v (k + 1) * ih * v (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [palindromicProd, ih]

/-- Base evaluation `palindromicProd 0 v = v 0`. -/
@[simp, grind =]
theorem palindromicProd_zero (v : ℕ → Matrix (Fin 2) (Fin 2) ℝ) :
    palindromicProd 0 v = v 0 := by rfl

/-- Step evaluation `palindromicProd (n + 1) v = v (n + 1) * palindromicProd n v * v (n + 1)`. -/
@[simp, grind =]
theorem palindromicProd_succ (n : ℕ) (v : ℕ → Matrix (Fin 2) (Fin 2) ℝ) :
    palindromicProd (n + 1) v = v (n + 1) * palindromicProd n v * v (n + 1) := by rfl

/-- General palindromic product theorem: any finite palindromic product of unimodular `2 × 2`
Toeplitz matrices remains Toeplitz and unimodular. -/
theorem isToeplitz_and_det_palindromicProd {n : ℕ} {v : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (ht : ∀ k ≤ n, (v k).IsToeplitz) (hdet : ∀ k ≤ n, (v k).det = 1) :
    (palindromicProd n v).IsToeplitz ∧ (palindromicProd n v).det = 1 := by
  induction n with
  | zero => exact ⟨ht 0 le_rfl, hdet 0 le_rfl⟩
  | succ k ih =>
    obtain ⟨iht, ihd⟩ := ih (fun m hm ↦ ht m (Nat.le_succ_of_le hm))
      (fun m hm ↦ hdet m (Nat.le_succ_of_le hm))
    refine ⟨?_, ?_⟩
    · rw [palindromicProd_succ]; exact isToeplitz_sandwich_fin_two (ht (k + 1) le_rfl) iht
    · rw [palindromicProd_succ, Matrix.det_mul, Matrix.det_mul, hdet (k + 1) le_rfl, ihd]; ring

/-- Every trace-zero unimodular `2 × 2` Toeplitz matrix is a squeezed Fourier matrix. -/
theorem squeezedFourier_of_isToeplitz_det_one_trace_zero {u : Matrix (Fin 2) (Fin 2) ℝ}
    (ht : u.IsToeplitz) (hdet : u.det = 1) (htr : u.trace = 0) :
    u 0 0 = 0 ∧ u 1 1 = 0 ∧ u 0 1 ≠ 0 ∧ u 1 0 = -(u 0 1)⁻¹ ∧
      u = squeezedFourierMatrix (u 0 1) := by
  rw [isToeplitz_fin_two_iff_half_trace, htr, mul_zero] at ht
  rcases ht with ⟨h00, h11⟩
  rw [Matrix.det_fin_two, h00, h11, zero_mul, zero_sub] at hdet
  have hmul : u 0 1 * u 1 0 = -1 := by linarith
  have h01 : u 0 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; norm_num at hmul
  have h10 : u 1 0 = -(u 0 1)⁻¹ := by field_simp; linarith
  refine ⟨h00, h11, h01, h10, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h10]

end PalindromicToeplitz

/-! ### 3. Anti-Commutator ODE and Inverse Hill Formula -/

section AntiCommutatorAndInverseHill

/-- Symmetric-interval anti-commutator ODE for continuous even potentials `β`. -/
theorem symmetricHill_antiComm_ode {β : ℝ → ℝ} (hβ : Continuous β) (heven : ∀ τ, β (-τ) = β τ)
    (τ : ℝ) :
    HasDerivAt (ODE.symmetricHillPropagator β)
      (Matrix.hillCompanionMatrix β τ * ODE.symmetricHillPropagator β τ +
        ODE.symmetricHillPropagator β τ * Matrix.hillCompanionMatrix β τ) τ :=
  ODE.hasDerivAt_symmetricHillPropagator_antiComm hβ heven τ

/-- Expanded anti-commutator ODE `dU/dτ = (U₁₀ - β U₀₁) I + (Tr U) Λ(τ)`. -/
theorem symmetricHill_antiComm_expanded {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    HasDerivAt (ODE.symmetricHillPropagator β)
      (((ODE.symmetricHillPropagator β τ) 1 0 - β τ * (ODE.symmetricHillPropagator β τ) 0 1) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (ODE.symmetricHillPropagator β τ).trace • Matrix.hillCompanionMatrix β τ) τ := by
  simpa only [← ODE.hillCompanionMatrix_antiComm] using
    ODE.hasDerivAt_symmetricHillPropagator_antiComm hβ heven τ

/-- For continuous even `β`, `U(τ) = ODE.symmetricHillPropagator β τ` is Toeplitz with
`U₀₀ = (1/2) Tr U = θ'(τ) / 2`. -/
theorem symmetricHill_toeplitz_and_entries {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    (ODE.symmetricHillPropagator β τ).IsToeplitz ∧
      (ODE.symmetricHillPropagator β τ) 0 0 =
        (1 / 2 : ℝ) * (ODE.symmetricHillPropagator β τ).trace ∧
      (ODE.symmetricHillPropagator β τ) 0 0 =
        deriv (fun s ↦ (ODE.symmetricHillPropagator β s) 0 1) τ / 2 :=
  ⟨ODE.isToeplitz_symmetricHillPropagator hβ heven τ,
    ODE.symmetricHillPropagator_zero_zero_eq_half_trace hβ heven τ,
    ODE.symmetricHillPropagator_zero_zero_eq_deriv hβ heven τ⟩

/-- Exact relation `β U₀₁ = U₁₀ - dU₀₀/dτ` and determinant formula for `U₁₀` when `θ(τ) ≠ 0`. -/
theorem symmetricHill_one_zero_and_eq_15 {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    let U := ODE.symmetricHillPropagator β
    let θ := fun s ↦ U s 0 1
    β τ * θ τ = U τ 1 0 - deriv (fun s ↦ U s 0 0) τ ∧
      (θ τ ≠ 0 → U τ 1 0 = ((deriv θ τ / 2) ^ 2 - 1) / θ τ) := by
  intro U θ
  have h00_eq : (fun s ↦ U s 0 0) = fun s ↦ deriv θ s / 2 :=
    funext fun s ↦ ODE.symmetricHillPropagator_zero_zero_eq_deriv hβ heven s
  have h2 := ODE.iteratedDeriv_two_symmetricHillPropagator_zero_one hβ heven τ
  refine ⟨?_, fun hne ↦ ODE.symmetricHillPropagator_one_zero_eq hβ heven hne⟩
  rw [h00_eq, deriv_div_const, ← iteratedDeriv_one (f := θ), ← iteratedDeriv_succ]
  dsimp only [θ, U] at h2 ⊢
  rw [h2]
  ring

/-- Inverse Hill formula for `C¹` even potentials `β` on `ℝ`. -/
theorem symmetricHill_inverse_hill_potential {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    ((ODE.symmetricHillPropagator β τ) 0 1 ≠ 0 →
        β τ = ODE.inverseHillPotential (fun s ↦ (ODE.symmetricHillPropagator β s) 0 1) τ) ∧
      β τ =
        ODE.regularizedInverseHillPotential (fun s ↦ (ODE.symmetricHillPropagator β s) 0 1) τ :=
  ⟨fun hne ↦ ODE.eq_inverseHillPotential_of_symmetricHillPropagator hβ.continuous heven hne,
    ODE.eq_regularizedInverseHillPotential_of_symmetricHillPropagator hβ heven τ⟩

/-- Forward-from-inverse reconstruction for `C³` odd trajectories `θ`. -/
theorem symmetricHill_forward_from_inverse {θ : ℝ → ℝ} (hθ : ContDiff ℝ 3 θ)
    (hodd : ∀ τ, θ (-τ) = -θ τ) (hd0 : deriv θ 0 = 2)
    (hslope : ∀ τ, θ τ = 0 → deriv θ τ = 2 ∨ deriv θ τ = -2) :
    let β := ODE.regularizedInverseHillPotential θ
    Continuous β ∧ (∀ τ, β (-τ) = β τ) ∧
      ∀ τ, (ODE.symmetricHillPropagator β τ) 0 1 = θ τ ∧
        (ODE.symmetricHillPropagator β τ) 0 0 = deriv θ τ / 2 ∧
        (ODE.symmetricHillPropagator β τ) 1 1 = deriv θ τ / 2 :=
  ODE.symmetricHillPropagator_eq_of_regularizedInverseHillPotential hθ hodd hd0 hslope

end AntiCommutatorAndInverseHill

/-! ### 4. Inverse Hill Regularity, Conservation Law, and Critical-Point Squeezing -/

section InverseHillRegularityAndCriticalPoints

/-- Slope necessity at zeros (finite-limit form): a `C²` zero of `θ` where
`ODE.inverseHillPotential θ` has a finite punctured limit forces `deriv θ τ₀ = ±2`. -/
theorem inverseHill_slope_at_zero_of_tendsto {θ : ℝ → ℝ} {τ₀ L : ℝ} (hθ : ContDiffAt ℝ 2 θ τ₀)
    (h0 : θ τ₀ = 0) (hne : ∃ᶠ t in 𝓝[≠] τ₀, θ t ≠ 0)
    (htend : Tendsto (ODE.inverseHillPotential θ) (𝓝[≠] τ₀) (𝓝 L)) :
    deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2 :=
  ODE.deriv_eq_two_or_neg_two_of_tendsto_limit hθ h0 hne htend

/-- Slope necessity at zeros (continuity form): continuity of
`ODE.regularizedInverseHillPotential` at a `C²` non-identically-zero zero `θ τ₀ = 0` forces
`deriv θ τ₀ = ±2`. -/
theorem inverseHill_slope_at_zero_of_continuousAt {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : ContDiffAt ℝ 2 θ τ₀) (h0 : θ τ₀ = 0) (hne : ∃ᶠ t in 𝓝[≠] τ₀, θ t ≠ 0)
    (hcont : ContinuousAt (ODE.regularizedInverseHillPotential θ) τ₀) :
    deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2 := by
  have hθ0 : Tendsto θ (𝓝[≠] τ₀) (𝓝 0) := by
    simpa [h0] using hθ.continuousAt.continuousWithinAt.tendsto
  have hprod : Tendsto (fun t ↦ θ t ^ 2 * ODE.regularizedInverseHillPotential θ t)
      (𝓝[≠] τ₀) (𝓝 0) := by
    simpa using (hθ0.pow 2).mul hcont.continuousWithinAt.tendsto
  have heq : (fun t ↦ θ t ^ 2 * ODE.regularizedInverseHillPotential θ t) =
      fun t ↦ θ t ^ 2 * ODE.inverseHillPotential θ t := by
    ext t; by_cases ht : θ t = 0
    · simp [ht]
    · rw [ODE.regularizedInverseHillPotential_of_ne_zero ht]
  rw [heq] at hprod
  exact ODE.deriv_eq_two_or_neg_two_of_tendsto_inverseHillPotential hθ h0 hne hprod

/-- Regularity bridge for `C³` trajectories on `[-T, T]`. -/
theorem regularizedInverseHillPotential_continuousOn_of_contDiff {θ : ℝ → ℝ} {T : ℝ}
    (hθ : ∀ τ ∈ Icc (-T) T, ContDiffAt ℝ 3 θ τ)
    (hslope : ∀ τ ∈ Icc (-T) T, θ τ = 0 → deriv θ τ = 2 ∨ deriv θ τ = -2) :
    ContinuousOn (ODE.regularizedInverseHillPotential θ) (Icc (-T) T) := fun τ hτ ↦
  (ODE.continuousAt_regularizedInverseHillPotential (hθ τ hτ) (hslope τ hτ)).continuousWithinAt

/-- Regularity bridge for `C⁴` trajectories on `[-T, T]`. -/
theorem regularizedInverseHillPotential_differentiableAt_of_contDiff {θ : ℝ → ℝ} {T : ℝ}
    (hθ : ∀ τ ∈ Icc (-T) T, ContDiffAt ℝ 4 θ τ)
    (hslope : ∀ τ ∈ Icc (-T) T, θ τ = 0 → deriv θ τ = 2 ∨ deriv θ τ = -2) :
    ∀ τ ∈ Icc (-T) T, DifferentiableAt ℝ (ODE.regularizedInverseHillPotential θ) τ :=
  fun τ hτ ↦ ODE.differentiableAt_regularizedInverseHillPotential (hθ τ hτ) (hslope τ hτ)

/-- Exact differential conservation law for inverse Hill potentials: for `C³` `θ` at `τ` with
`θ τ ≠ 0`, `θ τ * deriv β τ + 2 * deriv θ τ * β τ = -(1 / 2) * iteratedDeriv 3 θ τ`. -/
theorem inverseHill_conservation_law {θ : ℝ → ℝ} {τ : ℝ} (hθ : ContDiffAt ℝ 3 θ τ)
    (hne : θ τ ≠ 0) :
    θ τ * deriv (ODE.inverseHillPotential θ) τ +
        2 * deriv θ τ * ODE.inverseHillPotential θ τ = -(1 / 2 : ℝ) * iteratedDeriv 3 θ τ ∧
      θ τ * deriv (ODE.regularizedInverseHillPotential θ) τ +
        2 * deriv θ τ * ODE.regularizedInverseHillPotential θ τ =
        -(1 / 2 : ℝ) * iteratedDeriv 3 θ τ := by
  have hlaw := ODE.mul_deriv_inverseHillPotential_add hθ hne
  have hev : ODE.regularizedInverseHillPotential θ =ᶠ[𝓝 τ] ODE.inverseHillPotential θ :=
    (hθ.continuousAt.eventually_ne hne).mono fun _ hs ↦
      ODE.regularizedInverseHillPotential_of_ne_zero hs
  refine ⟨hlaw, ?_⟩
  rw [hev.deriv_eq, ODE.regularizedInverseHillPotential_of_ne_zero hne]; exact hlaw

/-- Sharp characterization at points where `θ'''(τ) = 0` and `θ(τ) ≠ 0`:
`β'(τ) = 0 ↔ θ'(τ) = 0 ∨ β(τ) = 0`. -/
theorem deriv_regularizedInverseHillPotential_eq_zero_iff {θ : ℝ → ℝ} {τ : ℝ}
    (hθ : ContDiffAt ℝ 3 θ τ) (hne : θ τ ≠ 0) (hd3 : iteratedDeriv 3 θ τ = 0) :
    deriv (ODE.regularizedInverseHillPotential θ) τ = 0 ↔
      deriv θ τ = 0 ∨ ODE.regularizedInverseHillPotential θ τ = 0 := by
  have hlaw := (inverseHill_conservation_law hθ hne).2
  rw [hd3, mul_zero] at hlaw
  have hmul : θ τ * deriv (ODE.regularizedInverseHillPotential θ) τ =
      -2 * deriv θ τ * ODE.regularizedInverseHillPotential θ τ := by linarith
  have h1 : deriv (ODE.regularizedInverseHillPotential θ) τ = 0 ↔
      θ τ * deriv (ODE.regularizedInverseHillPotential θ) τ = 0 :=
    ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.1 h).resolve_left hne⟩
  rw [h1, hmul, mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (-2 : ℝ) ≠ 0), mul_eq_zero]

/-- Exact derivative of `ODE.regularizedInverseHillPotential θ` at a simple zero `θ(τ₀) = 0` for
`C⁴` trajectories, with specialization when `θ'''(τ₀) = 0`. -/
theorem hasDerivAt_regularizedInverseHillPotential_at_zero {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : ContDiffAt ℝ 4 θ τ₀) (h0 : θ τ₀ = 0)
    (hslope : deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2) :
    HasDerivAt (ODE.regularizedInverseHillPotential θ)
        ((-(deriv θ τ₀ * iteratedDeriv 4 θ τ₀) +
          iteratedDeriv 2 θ τ₀ * iteratedDeriv 3 θ τ₀) / 24) τ₀ ∧
      (iteratedDeriv 3 θ τ₀ = 0 →
        deriv (ODE.regularizedInverseHillPotential θ) τ₀ =
          -(deriv θ τ₀ * iteratedDeriv 4 θ τ₀) / 24) := by
  have hd := ODE.hasDerivAt_regularizedInverseHillPotential_of_eq_zero hθ h0 hslope
  refine ⟨hd, fun hd3 ↦ ?_⟩
  rw [hd.deriv, hd3, mul_zero, add_zero]

/-- Squeezed Fourier realization at critical points (direct propagator form): whenever
`θ(τ) = U₀₁(τ) ≠ 0` and `θ'(τ) = 0`, `U(τ)` is a squeezed Fourier matrix and
`β(τ) θ(τ)² = -(1 / 2) θ''(τ) θ(τ) - 1`. -/
theorem symmetricHill_squeezedFourier_at_critical_of_potential {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ s, β (-s) = β s) {τ : ℝ} (hne : (ODE.symmetricHillPropagator β τ) 0 1 ≠ 0)
    (hd : deriv (fun s ↦ (ODE.symmetricHillPropagator β s) 0 1) τ = 0) :
    let U := ODE.symmetricHillPropagator β
    let θ := fun s ↦ U s 0 1
    U τ 0 0 = 0 ∧ U τ 1 1 = 0 ∧ U τ 0 1 = θ τ ∧ U τ 1 0 = -(θ τ)⁻¹ ∧
      U τ = squeezedFourierMatrix (θ τ) ∧
      β τ * θ τ ^ 2 = -(1 / 2 : ℝ) * iteratedDeriv 2 θ τ * θ τ - 1 ∧
      β τ * θ τ + iteratedDeriv 2 θ τ / 2 + 1 / θ τ = 0 ∧
      (iteratedDeriv 2 θ τ * θ τ = -2 → β τ = 0) := by
  intro U θ
  have h00 : U τ 0 0 = 0 := by
    dsimp only [U]
    rw [ODE.symmetricHillPropagator_zero_zero_eq_deriv hβ heven τ, hd, zero_div]
  have h11 : U τ 1 1 = 0 :=
    (ODE.symmetricHillPropagator_zero_zero_eq_one_one hβ heven τ).symm.trans h00
  have h10 : U τ 1 0 = -(θ τ)⁻¹ := by
    dsimp only [U, θ]
    rw [ODE.symmetricHillPropagator_one_zero_eq hβ heven hne, hd, zero_div, zero_pow two_ne_zero,
      zero_sub, neg_div, one_div]
  have hmat : U τ = squeezedFourierMatrix (θ τ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h10, θ]
  have hθ_ne : θ τ ≠ 0 := hne
  have hβeq : β τ = -(iteratedDeriv 2 θ τ) / (2 * θ τ) - 1 / θ τ ^ 2 := by
    dsimp only [θ, U]
    rw [ODE.eq_inverseHillPotential_of_symmetricHillPropagator hβ heven hne,
      ODE.inverseHillPotential_def, hd, zero_div, zero_pow two_ne_zero, zero_sub, neg_div]
    ring
  have hsq_eq : β τ * θ τ ^ 2 = -(1 / 2 : ℝ) * iteratedDeriv 2 θ τ * θ τ - 1 := by
    rw [hβeq]; field_simp [hθ_ne]
  have hlin_eq : β τ * θ τ + iteratedDeriv 2 θ τ / 2 + 1 / θ τ = 0 := by
    rw [hβeq]; field_simp [hθ_ne]; ring
  refine ⟨h00, h11, rfl, h10, hmat, hsq_eq, hlin_eq, fun h2 ↦ ?_⟩
  have hzero : β τ * θ τ ^ 2 = 0 := by
    rw [hsq_eq, show -(1 / 2 : ℝ) * iteratedDeriv 2 θ τ * θ τ - 1 =
      -(1 / 2 : ℝ) * (iteratedDeriv 2 θ τ * θ τ) - 1 by ring, h2]
    norm_num
  exact (mul_eq_zero.1 hzero).resolve_right (pow_ne_zero 2 hθ_ne)

/-- Squeezed Fourier realization at critical points (inverse-trajectory form): for `C³` odd `θ`
with `θ'(0) = 2` and `θ'(s) = ±2` at zeros, whenever `θ(τ) ≠ 0` and `θ'(τ) = 0`, the
reconstructed propagator at `τ` is `squeezedFourierMatrix (θ τ)` and
`β(τ) θ(τ)² = -(1 / 2) θ''(τ) θ(τ) - 1`. -/
theorem symmetricHill_squeezedFourier_at_critical_of_trajectory {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 3 θ) (hodd : ∀ s, θ (-s) = -θ s) (hd0 : deriv θ 0 = 2)
    (hslope : ∀ s, θ s = 0 → deriv θ s = 2 ∨ deriv θ s = -2)
    {τ : ℝ} (hne : θ τ ≠ 0) (hd : deriv θ τ = 0) :
    let β := ODE.regularizedInverseHillPotential θ
    let U := ODE.symmetricHillPropagator β
    U τ 0 0 = 0 ∧ U τ 1 1 = 0 ∧ U τ 0 1 = θ τ ∧ U τ 1 0 = -(θ τ)⁻¹ ∧
      U τ = squeezedFourierMatrix (θ τ) ∧
      β τ * θ τ ^ 2 = -(1 / 2 : ℝ) * iteratedDeriv 2 θ τ * θ τ - 1 ∧
      β τ * θ τ + iteratedDeriv 2 θ τ / 2 + 1 / θ τ = 0 ∧
      (iteratedDeriv 2 θ τ * θ τ = -2 → β τ = 0) := by
  intro β U
  obtain ⟨hβ_cont, hβ_even, hrec⟩ :=
    ODE.symmetricHillPropagator_eq_of_regularizedInverseHillPotential hθ hodd hd0 hslope
  have hθ_eq :
      (fun s ↦ ODE.symmetricHillPropagator (ODE.regularizedInverseHillPotential θ) s 0 1) = θ :=
    funext fun s ↦ (hrec s).1
  have hne' : ODE.symmetricHillPropagator (ODE.regularizedInverseHillPotential θ) τ 0 1 ≠ 0 := by
    rwa [(hrec τ).1]
  have hd' :
      deriv (fun s ↦
        ODE.symmetricHillPropagator (ODE.regularizedInverseHillPotential θ) s 0 1) τ = 0 := by
    rwa [hθ_eq]
  have hres := symmetricHill_squeezedFourier_at_critical_of_potential hβ_cont hβ_even hne' hd'
  dsimp only at hres
  dsimp only [U, β]
  simpa only [hθ_eq, (hrec τ).1] using hres

end InverseHillRegularityAndCriticalPoints

/-! ### 5. Soft Smooth Quantum Squeezing Realization -/

section SoftSmoothSqueezing

/-- Global polynomial odd trajectory `θ_poly(τ) = 2 τ - τ³ + τ⁵ / 5`. -/
def polySqueezeTraj (τ : ℝ) : ℝ := 2 * τ - τ ^ 3 + τ ^ 5 / 5

/-- Definitional formula for `polySqueezeTraj`. -/
theorem polySqueezeTraj_def (τ : ℝ) :
    polySqueezeTraj τ = 2 * τ - τ ^ 3 + τ ^ 5 / 5 := by rfl

/-- Evaluation formula for `polySqueezeTraj`. -/
@[simp, grind =]
theorem polySqueezeTraj_apply (τ : ℝ) :
    polySqueezeTraj τ = 2 * τ - τ ^ 3 + τ ^ 5 / 5 := by rfl

/-- Regularized inverse Hill potential of `polySqueezeTraj`. -/
def polySqueezePotential (τ : ℝ) : ℝ :=
  ODE.regularizedInverseHillPotential polySqueezeTraj τ

/-- Definitional formula for `polySqueezePotential`. -/
theorem polySqueezePotential_def (τ : ℝ) :
    polySqueezePotential τ = ODE.regularizedInverseHillPotential polySqueezeTraj τ := by rfl

/-- Evaluation formula for `polySqueezePotential`. -/
@[simp, grind =]
theorem polySqueezePotential_apply (τ : ℝ) :
    polySqueezePotential τ = ODE.regularizedInverseHillPotential polySqueezeTraj τ := by rfl

private theorem polySqueezeTraj_derivs :
    deriv polySqueezeTraj = (fun τ ↦ 2 - 3 * τ ^ 2 + τ ^ 4) ∧
      iteratedDeriv 2 polySqueezeTraj = (fun τ ↦ -6 * τ + 4 * τ ^ 3) ∧
      iteratedDeriv 3 polySqueezeTraj = fun τ ↦ -6 + 12 * τ ^ 2 := by
  have hd1 : deriv polySqueezeTraj = fun τ ↦ 2 - 3 * τ ^ 2 + τ ^ 4 := funext fun τ ↦
    ((((hasDerivAt_id τ).const_mul 2).sub ((hasDerivAt_id τ).pow 3)).add
      (((hasDerivAt_id τ).pow 5).div_const 5)).congr_deriv (by simp) |>.deriv
  have hd2 : iteratedDeriv 2 polySqueezeTraj = fun τ ↦ -6 * τ + 4 * τ ^ 3 := funext fun τ ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_const τ 2).sub (((hasDerivAt_id τ).pow 2).const_mul 3)).add
      ((hasDerivAt_id τ).pow 4)).congr_deriv (by simp; ring) |>.deriv
  have hd3 : iteratedDeriv 3 polySqueezeTraj = fun τ ↦ -6 + 12 * τ ^ 2 := funext fun τ ↦ by
    rw [iteratedDeriv_succ, hd2]
    exact (((hasDerivAt_id τ).const_mul (-6)).add
      (((hasDerivAt_id τ).pow 3).const_mul 4)).congr_deriv (by simp; ring) |>.deriv
  exact ⟨hd1, hd2, hd3⟩

private theorem polySqueezeFactor_pos (τ : ℝ) : (3 / 4 : ℝ) ≤ 2 - τ ^ 2 + τ ^ 4 / 5 := by
  have hsq : 0 ≤ (1 / 5 : ℝ) * (τ ^ 2 - 5 / 2) ^ 2 := by positivity
  linarith [show 2 - τ ^ 2 + τ ^ 4 / 5 = (1 / 5 : ℝ) * (τ ^ 2 - 5 / 2) ^ 2 + 3 / 4 by ring]

/-- Explicit everywhere-nonsingular rational expression for `polySqueezePotential`. -/
theorem polySqueezePotential_eq (τ : ℝ) :
    polySqueezePotential τ =
      (12 - 15 * τ ^ 2 + (22 / 5 : ℝ) * τ ^ 4 - (3 / 5 : ℝ) * τ ^ 6) /
        (4 * (2 - τ ^ 2 + τ ^ 4 / 5) ^ 2) := by
  obtain ⟨hd1, hd2, hd3⟩ := polySqueezeTraj_derivs
  by_cases h0 : τ = 0
  · subst h0
    rw [polySqueezePotential_apply, ODE.regularizedInverseHillPotential_of_eq_zero (by simp),
      hd1, hd3]; norm_num
  · have hpos : (0 : ℝ) < 2 - τ ^ 2 + τ ^ 4 / 5 :=
      lt_of_lt_of_le (by norm_num) (polySqueezeFactor_pos τ)
    have hne : polySqueezeTraj τ ≠ 0 := by
      rw [show polySqueezeTraj τ = τ * (2 - τ ^ 2 + τ ^ 4 / 5) by simp; ring]
      exact mul_ne_zero h0 hpos.ne'
    rw [polySqueezePotential_apply, ODE.regularizedInverseHillPotential_of_ne_zero hne,
      ODE.inverseHillPotential_def, hd1, hd2, polySqueezeTraj_apply]
    have hden : 2 - τ ^ 2 + τ ^ 4 / 5 ≠ 0 := hpos.ne'
    field_simp; ring

/-- The polynomial pulse `polySqueezePotential` is globally `C^∞` and even, and realizes
`squeezedFourierMatrix (6 / 5)` at `τ = 1`. -/
theorem polySqueezePotential_smooth_and_propagator :
    ContDiff ℝ ∞ polySqueezePotential ∧
      (∀ τ, polySqueezePotential (-τ) = polySqueezePotential τ) ∧
      ODE.symmetricHillPropagator polySqueezePotential 1 = squeezedFourierMatrix (6 / 5) := by
  have hfun : polySqueezePotential = fun τ ↦
      (12 - 15 * τ ^ 2 + (22 / 5 : ℝ) * τ ^ 4 - (3 / 5 : ℝ) * τ ^ 6) /
        (4 * (2 - τ ^ 2 + τ ^ 4 / 5) ^ 2) := funext polySqueezePotential_eq
  have hnum : ContDiff ℝ ∞
      (fun τ : ℝ ↦ 12 - 15 * τ ^ 2 + (22 / 5 : ℝ) * τ ^ 4 - (3 / 5 : ℝ) * τ ^ 6) := by fun_prop
  have hden : ContDiff ℝ ∞ (fun τ : ℝ ↦ 4 * (2 - τ ^ 2 + τ ^ 4 / 5) ^ 2) := by fun_prop
  have hsmooth : ContDiff ℝ ∞ polySqueezePotential := by
    rw [hfun]
    exact hnum.div hden fun τ ↦ by
      have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) (polySqueezeFactor_pos τ); positivity
  have heven : ∀ τ, polySqueezePotential (-τ) = polySqueezePotential τ := fun τ ↦ by
    rw [polySqueezePotential_eq, polySqueezePotential_eq]; ring
  have hθ_c3 : ContDiff ℝ 3 polySqueezeTraj := by
    rw [show polySqueezeTraj = fun τ : ℝ ↦ 2 * τ - τ ^ 3 + τ ^ 5 / 5 from rfl]; fun_prop
  have hodd : ∀ τ, polySqueezeTraj (-τ) = -polySqueezeTraj τ := fun τ ↦ by simp; ring
  obtain ⟨hd1, _, _⟩ := polySqueezeTraj_derivs
  have hd0 : deriv polySqueezeTraj 0 = 2 := by simp [hd1]
  have hslope : ∀ τ, polySqueezeTraj τ = 0 →
      deriv polySqueezeTraj τ = 2 ∨ deriv polySqueezeTraj τ = -2 := fun τ hτ ↦ by
    have hpos : (0 : ℝ) < 2 - τ ^ 2 + τ ^ 4 / 5 :=
      lt_of_lt_of_le (by norm_num) (polySqueezeFactor_pos τ)
    rw [show polySqueezeTraj τ = τ * (2 - τ ^ 2 + τ ^ 4 / 5) by simp; ring, mul_eq_zero] at hτ
    rcases hτ with rfl | h0
    · exact Or.inl hd0
    · exact absurd h0 hpos.ne'
  have hd1_1 : deriv polySqueezeTraj 1 = 0 := by simp [hd1]; norm_num
  have hval_1 : polySqueezeTraj 1 = 6 / 5 := by simp; norm_num
  have hsf := (symmetricHill_squeezedFourier_at_critical_of_trajectory hθ_c3 hodd hd0 hslope
    (by rw [hval_1]; norm_num) hd1_1).2.2.2.2.1
  have hβ_eq : ODE.regularizedInverseHillPotential polySqueezeTraj = polySqueezePotential :=
    funext fun τ ↦ (polySqueezePotential_def τ).symm
  refine ⟨hsmooth, heven, ?_⟩
  rw [hβ_eq, hval_1] at hsf
  exact hsf

/-- Smooth bump plateau equal to `0` for `t ≤ 1/4` or `t ≥ 3/2`, and `1` on `[1/2, 5/4]`. -/
def smoothPlateau (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1) * (1 - Real.smoothTransition (4 * t - 5))

/-- Definitional formula for `smoothPlateau`. -/
theorem smoothPlateau_def (t : ℝ) :
    smoothPlateau t =
      Real.smoothTransition (4 * t - 1) * (1 - Real.smoothTransition (4 * t - 5)) := by rfl

/-- Evaluation formula for `smoothPlateau`. -/
@[simp, grind =]
theorem smoothPlateau_apply (t : ℝ) :
    smoothPlateau t =
      Real.smoothTransition (4 * t - 1) * (1 - Real.smoothTransition (4 * t - 5)) := by rfl

private theorem contDiff_smoothPlateau : ContDiff ℝ ∞ smoothPlateau := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.smoothTransition (4 * t - 1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 - Real.smoothTransition (4 * t - 5)) :=
    contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  exact h1.mul h2

private theorem smoothPlateau_bounds (t : ℝ) : 0 ≤ smoothPlateau t ∧ smoothPlateau t ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (4 * t - 1)
  have h1' := Real.smoothTransition.le_one (4 * t - 1)
  have h2 := Real.smoothTransition.nonneg (4 * t - 5)
  have h2' := Real.smoothTransition.le_one (4 * t - 5)
  refine ⟨mul_nonneg h1 (sub_nonneg.2 h2'), ?_⟩
  have hm := mul_le_mul_of_nonneg_right h1' (sub_nonneg.2 h2')
  rw [smoothPlateau_apply]; linarith

private theorem smoothPlateau_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : smoothPlateau t = 0 := by
  rw [smoothPlateau_apply, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private theorem smoothPlateau_eq_zero_of_ge {t : ℝ} (ht : 3 / 2 ≤ t) : smoothPlateau t = 0 := by
  rw [smoothPlateau_apply, Real.smoothTransition.one_of_one_le (x := 4 * t - 5) (by linarith),
    sub_self, mul_zero]

private theorem smoothPlateau_eq_one_of_mem {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 5 / 4) :
    smoothPlateau t = 1 := by
  rw [smoothPlateau_apply, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- Positive-half smooth blend between `2 * t` and `2 - (t - 1) ^ 2 / 2`. -/
def softPosTraj (t : ℝ) : ℝ :=
  (1 - smoothPlateau t) * (2 * t) + smoothPlateau t * (2 - (t - 1) ^ 2 / 2)

/-- Definitional formula for `softPosTraj`. -/
theorem softPosTraj_def (t : ℝ) :
    softPosTraj t =
      (1 - smoothPlateau t) * (2 * t) + smoothPlateau t * (2 - (t - 1) ^ 2 / 2) := by rfl

/-- Evaluation formula for `softPosTraj`. -/
@[simp, grind =]
theorem softPosTraj_apply (t : ℝ) :
    softPosTraj t =
      (1 - smoothPlateau t) * (2 * t) + smoothPlateau t * (2 - (t - 1) ^ 2 / 2) := by rfl

/-- Globally `C^∞` odd trajectory `θ₁(t) = θ_pos(t) - θ_pos(-t) - 2 t`. -/
def softOddTraj (t : ℝ) : ℝ := softPosTraj t - softPosTraj (-t) - 2 * t

/-- Definitional formula for `softOddTraj`. -/
theorem softOddTraj_def (t : ℝ) :
    softOddTraj t = softPosTraj t - softPosTraj (-t) - 2 * t := by rfl

/-- Evaluation formula for `softOddTraj`. -/
@[simp, grind =]
theorem softOddTraj_apply (t : ℝ) :
    softOddTraj t = softPosTraj t - softPosTraj (-t) - 2 * t := by rfl

private theorem contDiff_softPosTraj : ContDiff ℝ ∞ softPosTraj := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ ↦ 2 - (t - 1) ^ 2 / 2) := by fun_prop
  exact ((contDiff_const.sub contDiff_smoothPlateau).mul (contDiff_const.mul contDiff_id)).add
    (contDiff_smoothPlateau.mul hc)

private theorem contDiff_softOddTraj : ContDiff ℝ ∞ softOddTraj :=
  (contDiff_softPosTraj.sub (contDiff_softPosTraj.comp contDiff_neg)).sub
    (contDiff_const.mul contDiff_id)

private theorem softOddTraj_neg (t : ℝ) : softOddTraj (-t) = -softOddTraj t := by
  simp only [softOddTraj_apply, neg_neg]; ring

private theorem softOddTraj_eq_two_mul_of_le {t : ℝ} (ht : t ≤ 1 / 4) (ht' : -(1 / 4) ≤ t) :
    softOddTraj t = 2 * t := by
  rw [softOddTraj_apply, softPosTraj_apply, softPosTraj_apply,
    smoothPlateau_eq_zero_of_le ht, smoothPlateau_eq_zero_of_le (by linarith)]; ring

private theorem softOddTraj_eq_softPosTraj_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    softOddTraj t = softPosTraj t := by
  rw [softOddTraj_apply, softPosTraj_apply (t := -t), smoothPlateau_eq_zero_of_le (by linarith)]
  ring

private theorem softOddTraj_eq_quad_of_mem {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 5 / 4) :
    softOddTraj t = 2 - (t - 1) ^ 2 / 2 := by
  rw [softOddTraj_eq_softPosTraj_of_nonneg (by linarith), softPosTraj_apply,
    smoothPlateau_eq_one_of_mem h1 h2]; ring

private theorem softOddTraj_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < softOddTraj t := by
  rw [softOddTraj_eq_softPosTraj_of_nonneg ht.le, softPosTraj_apply]
  rcases le_or_gt t (1 / 4) with hle | hgt
  · rw [smoothPlateau_eq_zero_of_le hle]; linarith
  · rcases le_or_gt (3 / 2) t with hge | hlt
    · rw [smoothPlateau_eq_zero_of_ge hge]; linarith
    · obtain ⟨hb0, hb1⟩ := smoothPlateau_bounds t
      have hlin : 0 ≤ (1 - smoothPlateau t) * (2 * t) :=
        mul_nonneg (sub_nonneg.2 hb1) (by linarith)
      have hq : 0 < 2 - (t - 1) ^ 2 / 2 := by nlinarith
      by_cases hbpos : 0 < smoothPlateau t
      · linarith [mul_pos hbpos hq]
      · rw [le_antisymm (not_lt.1 hbpos) hb0]; linarith

private theorem softOddTraj_eq_zero_iff (t : ℝ) : softOddTraj t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · have hp := softOddTraj_pos_of_pos (neg_pos.2 hneg)
      rw [softOddTraj_neg, h, neg_zero] at hp; exact absurd hp (lt_irrefl 0)
    · rfl
    · exact absurd h (softOddTraj_pos_of_pos hpos).ne'
  · rintro rfl; have h := softOddTraj_neg 0; rw [neg_zero] at h; linarith

private theorem softOddTraj_deriv_zero : deriv softOddTraj 0 = 2 := by
  have hev : softOddTraj =ᶠ[𝓝 (0 : ℝ)] fun t ↦ 2 * t :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun t ht ↦
      softOddTraj_eq_two_mul_of_le ht.2.le ht.1.le
  rw [hev.deriv_eq]; simp

private theorem regularizedInverseHillPotential_softOddTraj_zero_on_Ioo_small {t : ℝ}
    (ht : t ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4)) :
    ODE.regularizedInverseHillPotential softOddTraj t = 0 := by
  have h1 : ∀ s ∈ Ioo (-(1 / 4 : ℝ)) (1 / 4), deriv softOddTraj s = 2 := fun s hs ↦ by
    have hev : softOddTraj =ᶠ[𝓝 s] fun u ↦ 2 * u :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu ↦
        softOddTraj_eq_two_mul_of_le hu.2.le hu.1.le
    rw [hev.deriv_eq]; simp
  have hd1 : deriv softOddTraj t = 2 := h1 t ht
  have hd1_ev : deriv softOddTraj =ᶠ[𝓝 t] fun _ ↦ 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) h1
  have hd2 : iteratedDeriv 2 softOddTraj t = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq, deriv_const]
  have hd2_ev : iteratedDeriv 2 softOddTraj =ᶠ[𝓝 t] fun _ ↦ 0 :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
      have hs1 : deriv softOddTraj =ᶠ[𝓝 s] fun _ ↦ 2 :=
        Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) h1
      rw [iteratedDeriv_succ, iteratedDeriv_one, hs1.deriv_eq, deriv_const]
  have hd3 : iteratedDeriv 3 softOddTraj t = 0 := by
    rw [iteratedDeriv_succ, hd2_ev.deriv_eq, deriv_const]
  by_cases h0 : softOddTraj t = 0
  · rw [ODE.regularizedInverseHillPotential_of_eq_zero h0, hd3, hd1]; norm_num
  · rw [ODE.regularizedInverseHillPotential_of_ne_zero h0, ODE.inverseHillPotential_def, hd1, hd2]
    ring

private theorem regularizedInverseHillPotential_softOddTraj_zero_on_Ioo_mid {t : ℝ}
    (ht : t ∈ Ioo (1 / 2 : ℝ) (5 / 4)) :
    ODE.regularizedInverseHillPotential softOddTraj t = 0 := by
  have h1 : ∀ s ∈ Ioo (1 / 2 : ℝ) (5 / 4), deriv softOddTraj s = -(s - 1) := fun s hs ↦ by
    have hev : softOddTraj =ᶠ[𝓝 s] fun u ↦ 2 - (u - 1) ^ 2 / 2 :=
      Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun u hu ↦
        softOddTraj_eq_quad_of_mem hu.1.le hu.2.le
    rw [hev.deriv_eq]
    exact (((hasDerivAt_const s 2).sub
      ((((hasDerivAt_id s).sub_const 1).pow 2).div_const 2)).congr_deriv (by simp)).deriv
  have hd1 : deriv softOddTraj t = -(t - 1) := h1 t ht
  have hd1_ev : deriv softOddTraj =ᶠ[𝓝 t] fun s ↦ -(s - 1) :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) h1
  have hd2 : iteratedDeriv 2 softOddTraj t = -1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_ev.deriv_eq]
    exact (((hasDerivAt_id t).sub_const 1).neg.congr_deriv (by simp)).deriv
  have hval : softOddTraj t = 2 - (t - 1) ^ 2 / 2 := softOddTraj_eq_quad_of_mem ht.1.le ht.2.le
  have hne : softOddTraj t ≠ 0 := (softOddTraj_pos_of_pos (by linarith [ht.1])).ne'
  rw [ODE.regularizedInverseHillPotential_of_ne_zero hne, ODE.inverseHillPotential_def,
    hval, hd1, hd2]
  have hden : 2 - (t - 1) ^ 2 / 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  field_simp; ring

private theorem contDiff_regularizedInverseHillPotential_softOddTraj :
    ContDiff ℝ ∞ (ODE.regularizedInverseHillPotential softOddTraj) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hev : ODE.regularizedInverseHillPotential softOddTraj =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun s hs ↦
        regularizedInverseHillPotential_softOddTraj_zero_on_Ioo_small hs
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : softOddTraj t ≠ 0 := fun h0 ↦ ht ((softOddTraj_eq_zero_iff t).1 h0)
    have hev : ODE.regularizedInverseHillPotential softOddTraj =ᶠ[𝓝 t]
        ODE.inverseHillPotential softOddTraj :=
      (contDiff_softOddTraj.continuous.continuousAt.eventually_ne hne).mono fun _ hs ↦
        ODE.regularizedInverseHillPotential_of_ne_zero hs
    have hd1_c : ContDiff ℝ ∞ (deriv softOddTraj) := contDiff_softOddTraj.deriv'
    have hd2_c : ContDiff ℝ ∞ (iteratedDeriv 2 softOddTraj) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd1_c.deriv'
    have hinv_c : ContDiffAt ℝ ∞ (ODE.inverseHillPotential softOddTraj) t := by
      rw [funext (ODE.inverseHillPotential_def softOddTraj)]
      exact (hd2_c.contDiffAt.neg.div (contDiff_const.mul contDiff_softOddTraj).contDiffAt
        (mul_ne_zero two_ne_zero hne)).add
        ((((hd1_c.contDiffAt.div_const 2).pow 2).sub contDiffAt_const).div
          (contDiff_softOddTraj.contDiffAt.pow 2) (pow_ne_zero 2 hne))
    exact hinv_c.congr_of_eventuallyEq hev

/-- First compactly supported `C^∞` even squeezing pulse, equal to
`ODE.regularizedInverseHillPotential softOddTraj` on `[-1, 1]` and `0` outside `(-1/2, 1/2)`. -/
def softPulseOne (t : ℝ) : ℝ :=
  if |t| ≤ 1 then ODE.regularizedInverseHillPotential softOddTraj t else 0

/-- Definitional formula for `softPulseOne`. -/
theorem softPulseOne_def (t : ℝ) :
    softPulseOne t =
      if |t| ≤ 1 then ODE.regularizedInverseHillPotential softOddTraj t else 0 := by rfl

/-- Evaluation formula for `softPulseOne` inside `[-1, 1]`. -/
@[simp]
theorem softPulseOne_of_abs_le {t : ℝ} (ht : |t| ≤ 1) :
    softPulseOne t = ODE.regularizedInverseHillPotential softOddTraj t := by
  rw [softPulseOne_def, ite_eq_left_iff]; exact fun h ↦ absurd ht h

/-- Evaluation formula for `softPulseOne` outside `[-1, 1]`. -/
@[simp]
theorem softPulseOne_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) : softPulseOne t = 0 := by
  rw [softPulseOne_def, ite_eq_right_iff]; exact fun h ↦ absurd h (not_le.2 ht)

/-- Properties of `softPulseOne`: global `C^∞` smoothness, evenness, compact support in
`[-1/2, 1/2]`, and propagator `squeezedFourierMatrix 2` on `[-1, 1]`. -/
theorem softPulseOne_properties :
    ContDiff ℝ ∞ softPulseOne ∧
      (∀ t, softPulseOne (-t) = softPulseOne t) ∧
      (∀ t, 1 / 2 < |t| → softPulseOne t = 0) ∧
      HasCompactSupport softPulseOne ∧
      tsupport softPulseOne ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧
      EqOn softPulseOne (ODE.regularizedInverseHillPotential softOddTraj) (Icc (-1) 1) ∧
      linearPropagator (Matrix.hillCompanionMatrix softPulseOne) 1 (-1) =
        squeezedFourierMatrix 2 := by
  have heven_reg := ODE.regularizedInverseHillPotential_neg_of_odd softOddTraj_neg
  have heven : ∀ t, softPulseOne (-t) = softPulseOne t := fun t ↦ by
    rw [softPulseOne_def, softPulseOne_def, abs_neg, heven_reg t]
  have hvanish_pos : ∀ t, 1 / 2 < t → softPulseOne t = 0 := fun t ht ↦ by
    by_cases hle : t ≤ 1
    · rw [softPulseOne_of_abs_le (abs_le.2 ⟨by linarith, hle⟩)]
      exact regularizedInverseHillPotential_softOddTraj_zero_on_Ioo_mid ⟨ht, by linarith⟩
    · exact softPulseOne_of_one_lt_abs (lt_of_lt_of_le (not_le.1 hle) (le_abs_self t))
  have hvanish : ∀ t, 1 / 2 < |t| → softPulseOne t = 0 := fun t ht ↦ by
    rcases le_or_gt 0 t with h | h
    · exact hvanish_pos t (by simpa [abs_of_nonneg h] using ht)
    · rw [← heven t]; exact hvanish_pos (-t) (by simpa [abs_of_neg h] using ht)
  have hsmooth : ContDiff ℝ ∞ softPulseOne := by
    rw [contDiff_iff_contDiffAt]; intro t
    rcases lt_or_ge (1 / 2) |t| with h | h
    · have hmem : {s : ℝ | 1 / 2 < |s|} ∈ 𝓝 t :=
        (continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds h
      exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem hmem hvanish)
    · have hmem : Ioo (-1 : ℝ) 1 ∈ 𝓝 t :=
        Ioo_mem_nhds (by linarith [abs_le.1 h]) (by linarith [abs_le.1 h])
      have hev : softPulseOne =ᶠ[𝓝 t] ODE.regularizedInverseHillPotential softOddTraj :=
        Filter.eventually_of_mem hmem fun s hs ↦
          softPulseOne_of_abs_le (abs_le.2 ⟨hs.1.le, hs.2.le⟩)
      exact contDiff_regularizedInverseHillPotential_softOddTraj.contDiffAt.congr_of_eventuallyEq
        hev
  have hsupp_sub : Function.support softPulseOne ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro t ht; by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · exact ht (hvanish t (lt_abs.2 (Or.inr (by linarith))))
    · exact ht (hvanish t (lt_abs.2 (Or.inl h2)))
  have htsupp : tsupport softPulseOne ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    closure_minimal hsupp_sub isClosed_Icc
  have hcomp : HasCompactSupport softPulseOne :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub
  have heqOn : EqOn softPulseOne (ODE.regularizedInverseHillPotential softOddTraj) (Icc (-1) 1) :=
    fun t ht ↦ softPulseOne_of_abs_le (abs_le.2 ht)
  have hθ_c3 : ContDiff ℝ 3 softOddTraj := contDiff_softOddTraj.of_le (by norm_num)
  have hslope : ∀ t, softOddTraj t = 0 →
      deriv softOddTraj t = 2 ∨ deriv softOddTraj t = -2 := fun t ht ↦ by
    rw [softOddTraj_eq_zero_iff] at ht; subst ht; exact Or.inl softOddTraj_deriv_zero
  have h1_val : softOddTraj 1 = 2 := by
    rw [softOddTraj_eq_quad_of_mem (by norm_num) (by norm_num)]; norm_num
  have h1_deriv : deriv softOddTraj 1 = 0 := by
    have hev : softOddTraj =ᶠ[𝓝 (1 : ℝ)] fun s ↦ 2 - (s - 1) ^ 2 / 2 :=
      Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun s hs ↦
        softOddTraj_eq_quad_of_mem hs.1.le hs.2.le
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 - (s - 1) ^ 2 / 2) 0 1 :=
      ((hasDerivAt_const (1 : ℝ) 2).sub
        ((((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2).div_const 2)).congr_deriv (by simp)
    exact hd.deriv
  have hsf := (symmetricHill_squeezedFourier_at_critical_of_trajectory hθ_c3 softOddTraj_neg
    softOddTraj_deriv_zero hslope (by rw [h1_val]; norm_num) h1_deriv).2.2.2.2.1
  have hprop_eq : linearPropagator (Matrix.hillCompanionMatrix softPulseOne) 1 (-1) =
      ODE.symmetricHillPropagator (ODE.regularizedInverseHillPotential softOddTraj) 1 := by
    rw [ODE.symmetricHillPropagator_def]
    refine linearPropagator_eq_of_eqOn (Matrix.continuous_hillCompanionMatrix hsmooth.continuous)
      (Matrix.continuous_hillCompanionMatrix
        contDiff_regularizedInverseHillPotential_softOddTraj.continuous) ?_
      (by norm_num : (1 : ℝ) ∈ Icc (-1) 1) (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)
    intro t ht; ext i j; fin_cases i <;> fin_cases j <;> simp [heqOn ht]
  refine ⟨hsmooth, heven, hvanish, hcomp, htsupp, heqOn, ?_⟩
  rw [hprop_eq, hsf, h1_val]

/-- Affine-rescaling ODE invariance for Hill companion propagators: if
`βr(t) = (1 / s²) β((t - c) / s)`, then the propagator of `βr` from `c + s τ₀` to `c + s τ₁`
is conjugated from that of `β` from `τ₀` to `τ₁` by `diag(s, 1)`. -/
theorem linearPropagator_hillCompanion_affine_rescale {β : ℝ → ℝ} (hβ : Continuous β)
    {s : ℝ} (hs : s ≠ 0) (c τ₁ τ₀ : ℝ) :
    let βr : ℝ → ℝ := fun t ↦ (1 / s ^ 2) * β ((t - c) / s)
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![s, 1]
    let Sinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![s⁻¹, 1]
    linearPropagator (Matrix.hillCompanionMatrix βr) (c + s * τ₁) (c + s * τ₀) =
      S * linearPropagator (Matrix.hillCompanionMatrix β) τ₁ τ₀ * Sinv := by
  intro βr S Sinv
  have hβr : Continuous βr :=
    continuous_const.mul (hβ.comp ((continuous_id.sub continuous_const).div_const s))
  have hA := Matrix.continuous_hillCompanionMatrix hβ
  have hAr := Matrix.continuous_hillCompanionMatrix hβr
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ S * linearPropagator (Matrix.hillCompanionMatrix β) ((t - c) / s) τ₀ * Sinv
  have hderiv : ∀ t : ℝ, HasDerivAt Y (Matrix.hillCompanionMatrix βr t * Y t) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ (u - c) / s) s⁻¹ t := by
      simpa using ((hasDerivAt_id t).sub_const c).div_const s
    have hP0 := hasDerivAt_linearPropagator_left hA ((t - c) / s) τ₀
    have hP := hP0.scomp t hlin
    change HasDerivAt
      (fun u ↦ linearPropagator (Matrix.hillCompanionMatrix β) ((u - c) / s) τ₀)
      (s⁻¹ • (Matrix.hillCompanionMatrix β ((t - c) / s) *
        linearPropagator (Matrix.hillCompanionMatrix β) ((t - c) / s) τ₀)) t at hP
    refine ((hP.const_mul S).mul_const Sinv).congr_deriv ?_
    have hS_inv : Sinv * S = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Sinv, hs]
    have hconj : s⁻¹ • (S * Matrix.hillCompanionMatrix β ((t - c) / s) * Sinv) =
        Matrix.hillCompanionMatrix βr t := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [S, Sinv, βr, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    calc
      S * (s⁻¹ • (Matrix.hillCompanionMatrix β ((t - c) / s) *
            linearPropagator (Matrix.hillCompanionMatrix β) ((t - c) / s) τ₀)) * Sinv
          = (s⁻¹ • (S * Matrix.hillCompanionMatrix β ((t - c) / s) * Sinv)) *
              (S * linearPropagator (Matrix.hillCompanionMatrix β) ((t - c) / s) τ₀ * Sinv) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
            congr 1; rw [← Matrix.mul_assoc Sinv S, hS_inv, Matrix.one_mul]
      _ = Matrix.hillCompanionMatrix βr t * Y t := by rw [hconj]
  have heq := eq_linearPropagator_mul hAr hderiv (c + s * τ₁) (c + s * τ₀)
  have hY0 : Y (c + s * τ₀) = 1 := by
    have harg0 : (c + s * τ₀ - c) / s = τ₀ := by field_simp; ring
    have hS0 : S * Sinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Sinv, hs]
    simp only [Y, harg0, linearPropagator_self hA τ₀, mul_one, hS0]
  have harg1 : (c + s * τ₁ - c) / s = τ₁ := by field_simp; ring
  rw [hY0, mul_one] at heq
  dsimp only [Y] at heq
  rw [harg1] at heq
  exact heq.symm

/-- Second compactly supported `C^∞` squeezing pulse, centered at `c = 3` with scaling `s = 2`
and supported in `[2, 4]`. -/
def softPulseTwo (t : ℝ) : ℝ := (1 / 4 : ℝ) * softPulseOne ((t - 3) / 2)

/-- Definitional formula for `softPulseTwo`. -/
theorem softPulseTwo_def (t : ℝ) :
    softPulseTwo t = (1 / 4 : ℝ) * softPulseOne ((t - 3) / 2) := by rfl

/-- Evaluation formula for `softPulseTwo`. -/
@[simp, grind =]
theorem softPulseTwo_apply (t : ℝ) :
    softPulseTwo t = (1 / 4 : ℝ) * softPulseOne ((t - 3) / 2) := by rfl

/-- Properties of `softPulseTwo`: global `C^∞` smoothness, compact support in `[2, 4]`, and
propagator `squeezedFourierMatrix 4` on `[1, 5]`. -/
theorem softPulseTwo_properties :
    ContDiff ℝ ∞ softPulseTwo ∧
      (∀ t, t < 2 ∨ 4 < t → softPulseTwo t = 0) ∧
      HasCompactSupport softPulseTwo ∧
      tsupport softPulseTwo ⊆ Icc 2 4 ∧
      linearPropagator (Matrix.hillCompanionMatrix softPulseTwo) 5 1 =
        squeezedFourierMatrix 4 := by
  obtain ⟨h1_c, _, h1_van, _, _, _, h1_prop⟩ := softPulseOne_properties
  have hsmooth : ContDiff ℝ ∞ softPulseTwo :=
    contDiff_const.mul (h1_c.comp ((contDiff_id.sub contDiff_const).div_const 2))
  have hvan : ∀ t, t < 2 ∨ 4 < t → softPulseTwo t = 0 := fun t ht ↦ by
    have hgt : 1 / 2 < |(t - 3) / 2| := by
      rcases ht with hlt | hgt
      · exact lt_abs.2 (Or.inr (by linarith))
      · exact lt_abs.2 (Or.inl (by linarith))
    rw [softPulseTwo_apply, h1_van _ hgt, mul_zero]
  have hsupp_sub : Function.support softPulseTwo ⊆ Icc 2 4 := by
    intro t ht; by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    exact ht (hvan t hnot)
  have htsupp : tsupport softPulseTwo ⊆ Icc 2 4 := closure_minimal hsupp_sub isClosed_Icc
  have hcomp : HasCompactSupport softPulseTwo :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub
  have hres := linearPropagator_hillCompanion_affine_rescale h1_c.continuous
    (by norm_num : (2 : ℝ) ≠ 0) 3 1 (-1)
  have hfun : (fun t : ℝ ↦ (1 / (2 : ℝ) ^ 2) * softPulseOne ((t - 3) / 2)) = softPulseTwo := by
    ext t; rw [softPulseTwo_apply]; ring
  rw [hfun, h1_prop, show (3 : ℝ) + 2 * 1 = 5 by norm_num,
    show (3 : ℝ) + 2 * (-1) = 1 by norm_num] at hres
  have hmat : Matrix.diagonal ![(2 : ℝ), 1] * squeezedFourierMatrix 2 *
      Matrix.diagonal ![(2 : ℝ)⁻¹, 1] = squeezedFourierMatrix 4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  exact ⟨hsmooth, hvan, hcomp, htsupp, hres.trans hmat⟩

/-- Globally `C^∞`, compactly supported two-pulse soft pure-squeezing potential
`β_soft(t) = β₁(t) + β₂(t)`. -/
def softSqueezePotential (t : ℝ) : ℝ := softPulseOne t + softPulseTwo t

/-- Definitional formula for `softSqueezePotential`. -/
theorem softSqueezePotential_def (t : ℝ) :
    softSqueezePotential t = softPulseOne t + softPulseTwo t := by rfl

/-- Evaluation formula for `softSqueezePotential`. -/
@[simp, grind =]
theorem softSqueezePotential_apply (t : ℝ) :
    softSqueezePotential t = softPulseOne t + softPulseTwo t := by rfl

/-- Smoothness, compact support in `[-1/2, 4]`, and interval coincidence properties of
`softSqueezePotential`. -/
theorem softSqueezePotential_properties :
    ContDiff ℝ ∞ softSqueezePotential ∧
      HasCompactSupport softSqueezePotential ∧
      tsupport softSqueezePotential ⊆ Icc (-(1 / 2 : ℝ)) 4 ∧
      EqOn softSqueezePotential softPulseOne (Icc (-1) 1) ∧
      EqOn softSqueezePotential softPulseTwo (Icc 1 5) := by
  obtain ⟨h1_c, _, h1_van, _, _, _, _⟩ := softPulseOne_properties
  obtain ⟨h2_c, h2_van, _, _, _⟩ := softPulseTwo_properties
  have hsmooth : ContDiff ℝ ∞ softSqueezePotential := h1_c.add h2_c
  have hsupp_sub : Function.support softSqueezePotential ⊆ Icc (-(1 / 2 : ℝ)) 4 := by
    intro t ht; by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlt | hgt
    · have h1 : softPulseOne t = 0 := h1_van t (lt_abs.2 (Or.inr (by linarith)))
      have h2 : softPulseTwo t = 0 := h2_van t (Or.inl (by linarith))
      rw [Function.mem_support, ne_eq, softSqueezePotential_apply, h1, h2, add_zero] at ht
      exact ht rfl
    · have h1 : softPulseOne t = 0 := h1_van t (lt_abs.2 (Or.inl (by linarith)))
      have h2 : softPulseTwo t = 0 := h2_van t (Or.inr hgt)
      rw [Function.mem_support, ne_eq, softSqueezePotential_apply, h1, h2, add_zero] at ht
      exact ht rfl
  have htsupp : tsupport softSqueezePotential ⊆ Icc (-(1 / 2 : ℝ)) 4 :=
    closure_minimal hsupp_sub isClosed_Icc
  have hcomp : HasCompactSupport softSqueezePotential :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp_sub
  have heq1 : EqOn softSqueezePotential softPulseOne (Icc (-1) 1) := fun t ht ↦ by
    rw [softSqueezePotential_apply, h2_van t (Or.inl (by linarith [ht.2])), add_zero]
  have heq2 : EqOn softSqueezePotential softPulseTwo (Icc 1 5) := fun t ht ↦ by
    rw [softSqueezePotential_apply, h1_van t (lt_abs.2 (Or.inl (by linarith [ht.1]))), zero_add]
  exact ⟨hsmooth, hcomp, htsupp, heq1, heq2⟩

/-- Exact classical propagator of `softSqueezePotential` over `[-1, 5]`:
`linearPropagator (Matrix.hillCompanionMatrix softSqueezePotential) 5 (-1) =
Matrix.diagonal ![-2, -(1 / 2)]`. -/
theorem linearPropagator_softSqueezePotential :
    linearPropagator (Matrix.hillCompanionMatrix softSqueezePotential) 5 (-1) =
      Matrix.diagonal ![-2, -(1 / 2 : ℝ)] := by
  obtain ⟨h1_c, _, _, _, _, _, h1_prop⟩ := softPulseOne_properties
  obtain ⟨h2_c, _, _, _, h2_prop⟩ := softPulseTwo_properties
  obtain ⟨hs_c, _, _, heq1, heq2⟩ := softSqueezePotential_properties
  have hstep1 :
      linearPropagator (Matrix.hillCompanionMatrix softSqueezePotential) 1 (-1) =
        squeezedFourierMatrix 2 := by
    have heq := linearPropagator_eq_of_eqOn
      (Matrix.continuous_hillCompanionMatrix hs_c.continuous)
      (Matrix.continuous_hillCompanionMatrix h1_c.continuous)
      (fun t ht ↦ by
        ext i j
        rw [Matrix.hillCompanionMatrix_apply, Matrix.hillCompanionMatrix_apply, heq1 ht])
      (by norm_num : (1 : ℝ) ∈ Icc (-1) 1) (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)
    exact heq.trans h1_prop
  have hstep2 :
      linearPropagator (Matrix.hillCompanionMatrix softSqueezePotential) 5 1 =
        squeezedFourierMatrix 4 := by
    have heq := linearPropagator_eq_of_eqOn
      (Matrix.continuous_hillCompanionMatrix hs_c.continuous)
      (Matrix.continuous_hillCompanionMatrix h2_c.continuous)
      (fun t ht ↦ by
        ext i j
        rw [Matrix.hillCompanionMatrix_apply, Matrix.hillCompanionMatrix_apply, heq2 ht])
      (by norm_num : (5 : ℝ) ∈ Icc 1 5) (by norm_num : (1 : ℝ) ∈ Icc 1 5)
    exact heq.trans h2_prop
  have hglued := linearPropagator_twoStep_squeezed_of_continuous hs_c.continuous
    (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0) hstep1 hstep2
  simpa [show -((4 : ℝ) / 2) = -2 by norm_num] using hglued

/-- Constructive soft smooth quantum squeezing realization: `softSqueezePotential` is globally
`C^∞` and compactly supported in `[-1/2, 4]`, generates `diag(-2, -1/2)` in `SL(2, ℝ)` over
`[-1, 5]`, and via `MeasureTheory.lct1DLIE` induces exact canonical squeezing `q ↦ -2 q`,
`p ↦ -(1 / 2) p` on the Schwartz core of `L²(ℝ)`. -/
theorem softSqueezePotential_quantum_squeezing :
    ∃ A : SL(2, ℝ),
      (A : Matrix (Fin 2) (Fin 2) ℝ) =
        linearPropagator (Matrix.hillCompanionMatrix softSqueezePotential) 5 (-1) ∧
      (A : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![-2, -(1 / 2 : ℝ)] ∧
      (∀ f : 𝓢(ℝ, ℂ),
        (lct1DSchwartzEquiv A).symm (positionSchwartzCLM (lct1DSchwartzEquiv A f)) =
          (-2 : ℂ) • positionSchwartzCLM f ∧
        (lct1DSchwartzEquiv A).symm (momentumSchwartzCLM (lct1DSchwartzEquiv A f)) =
          (-(1 / 2 : ℝ) : ℂ) • momentumSchwartzCLM f) ∧
      (∀ f : 𝓢(ℝ, ℂ),
        (lct1DLIE A).symm (positionOp ⟨lct1DLIE A (f.toLp 2),
          lct1DLIE_toLp_mem_positionOp_domain A f⟩) =
          (-2 : ℂ) • positionOp ⟨f.toLp 2, toLp_mem_positionOp_domain f⟩ ∧
        (lct1DLIE A).symm (momentumOp ⟨lct1DLIE A (f.toLp 2),
          lct1DLIE_toLp_mem_momentumOp_domain A f⟩) =
          (-(1 / 2 : ℝ) : ℂ) • momentumOp ⟨f.toLp 2, toLp_mem_momentumOp_domain f⟩) := by
  let A : SL(2, ℝ) := diagSL2 (-2) (by norm_num)
  have hdiag : (A : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![-2, -(1 / 2 : ℝ)] := by
    rw [diagSL2_def]; norm_num
  refine ⟨A, hdiag.trans linearPropagator_softSqueezePotential.symm, hdiag, ?_, ?_⟩
  · intro f
    simpa [A, show ((-2 : ℝ)⁻¹ : ℂ) = (-(1 / 2 : ℝ) : ℂ) by norm_num] using
      lct1DSchwartzEquiv_diagSL2_heisenberg (lam := -2) (by norm_num) f
  · intro f
    simpa [A, show ((-2 : ℝ)⁻¹ : ℂ) = (-(1 / 2 : ℝ) : ℂ) by norm_num] using
      lct1DLIE_diagSL2_heisenberg (lam := -2) (by norm_num) f

end SoftSmoothSqueezing

end

end Papers.arxiv_2406_06529

end
