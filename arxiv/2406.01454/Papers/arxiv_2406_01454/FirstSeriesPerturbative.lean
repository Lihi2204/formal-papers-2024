module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01454.HarmonicKernel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First Perturbative Series for the Quartic Anharmonic Oscillator

This module formalizes Section 5 of Ariel Edery, *Two types of series expansions valid at strong
coupling* (`arXiv:2406.01454v1`), under standard Lean axioms:

1. Linear source kernel `G₁(τ)`, time-ordered Euclidean Green's function `G₂(τ, σ)` and diagonal
   `G₂(τ, τ)`, exact quadratic representation of `G[J]`, exact Gaussian iterated derivatives up to
   4th and 8th mixed order (Wick's formula), directional derivatives of `K_{FH_E}`, and definitions
   of `a₁`, `a₂(0, 0)`, `a₃(0, 0)`, and first-series partial sums.
2. Exact closed-form hyperbolic evaluation of `a₁` for arbitrary endpoints `(x_a, x_b)`, its
   zero-endpoint reduction, and all five physical symmetry and non-invariance properties.
3. Exact 8-term closed form of the true time-ordered second coefficient `a₂(0, 0)`, comparison with
   the non-time-ordered separable kernel (exact off-diagonal gap, closed-form evaluation of
   `separableCoeffTwoZero`, strict domination at orders 2 and 3), unit-parameter discrepancy
   counterexamples, and rigorous numerical sanity bounds for `a₁(0, 0)` and `K_{H_E}(0, 0)`.
-/

public section

namespace Papers.arxiv_2406_01454

open MeasureTheory Set
open scoped BigOperators

private lemma integral_add3 {f₁ f₂ f₃ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) (a b : ℝ) : (∫ x in a..b, (f₁ x + f₂ x + f₃ x)) =
      (∫ x in a..b, f₁ x) + (∫ x in a..b, f₂ x) + (∫ x in a..b, f₃ x) := by
  rw [intervalIntegral.integral_add ((h₁.fun_add h₂).intervalIntegrable a b)
    (h₃.intervalIntegrable a b), intervalIntegral.integral_add (h₁.intervalIntegrable a b)
    (h₂.intervalIntegrable a b)]

private lemma integral_add4 {f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) (h₄ : Continuous f₄) (a b : ℝ) :
    (∫ x in a..b, (f₁ x + f₂ x + f₃ x + f₄ x)) = (∫ x in a..b, f₁ x) + (∫ x in a..b, f₂ x) +
      (∫ x in a..b, f₃ x) + (∫ x in a..b, f₄ x) := by
  rw [intervalIntegral.integral_add (((h₁.fun_add h₂).fun_add h₃).intervalIntegrable a b)
    (h₄.intervalIntegrable a b), integral_add3 h₁ h₂ h₃ a b]

private lemma integral_add5 {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₃ : Continuous f₃) (h₄ : Continuous f₄) (h₅ : Continuous f₅) (a b : ℝ) :
    (∫ x in a..b, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x)) = (∫ x in a..b, f₁ x) +
      (∫ x in a..b, f₂ x) + (∫ x in a..b, f₃ x) + (∫ x in a..b, f₄ x) + (∫ x in a..b, f₅ x) := by
  rw [intervalIntegral.integral_add ((((h₁.fun_add h₂).fun_add h₃).fun_add h₄).intervalIntegrable
    a b) (h₅.intervalIntegrable a b), integral_add4 h₁ h₂ h₃ h₄ a b]

private lemma double_integral_affine_scale {ω τ_a τ_b : ℝ} (hω : ω ≠ 0) (F : ℝ → ℝ → ℝ) :
    (∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b, F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a))) =
      ω⁻¹ ^ 2 * ∫ y₁ in (0 : ℝ)..(ω * (τ_b - τ_a)),
        ∫ y₂ in (0 : ℝ)..(ω * (τ_b - τ_a)), F y₁ y₂ := by
  have hin (τ₁ : ℝ) : (∫ τ₂ in τ_a..τ_b, F (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a))) =
      ω⁻¹ * ∫ y₂ in (0 : ℝ)..(ω * (τ_b - τ_a)), F (ω * τ₁ + -ω * τ_a) y₂ := by
    simp_rw [mul_sub, sub_eq_add_neg, ← neg_mul]
    rw [intervalIntegral.integral_comp_mul_add (F (ω * τ₁ + -ω * τ_a)) hω (-ω * τ_a), smul_eq_mul,
      show ω * τ_a + -ω * τ_a = 0 by ring, show ω * τ_b + -ω * τ_a = ω * (τ_b - τ_a) by ring]
  simp_rw [hin]; rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_add
      (fun y₁ ↦ ∫ y₂ in (0 : ℝ)..(ω * (τ_b - τ_a)), F y₁ y₂) hω (-ω * τ_a), smul_eq_mul,
    show ω * τ_a + -ω * τ_a = 0 by ring, show ω * τ_b + -ω * τ_a = ω * (τ_b - τ_a) by ring]; ring

/-! ### Part 1: Green's Function Kernels, Quadratic Form of `G[J]`, and Wick Derivatives -/

/-- Linear source kernel `G₁(τ)` of the Euclidean forced harmonic oscillator exponent at `J = 0`. -/
noncomputable def euclideanSourceKernel1 (ω ħ τ_a τ_b x_a x_b τ : ℝ) : ℝ :=
  (x_a * Real.sinh (ω * (τ_b - τ)) + x_b * Real.sinh (ω * (τ - τ_a))) /
    (ħ * Real.sinh (ω * (τ_b - τ_a)))

/-- Definitional expansion of `euclideanSourceKernel1`. -/
theorem euclideanSourceKernel1_def (ω ħ τ_a τ_b x_a x_b τ : ℝ) :
    euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ =
      (x_a * Real.sinh (ω * (τ_b - τ)) + x_b * Real.sinh (ω * (τ - τ_a))) /
        (ħ * Real.sinh (ω * (τ_b - τ_a))) := by rfl

/-- At zero endpoints `x_a = x_b = 0`, the linear source kernel vanishes identically. -/
theorem euclideanSourceKernel1_zero_endpoints (ω ħ τ_a τ_b τ : ℝ) :
    euclideanSourceKernel1 ω ħ τ_a τ_b 0 0 τ = 0 := by simp [euclideanSourceKernel1_def]

/-- Time-ordered Euclidean Green's function kernel `G₂(τ, σ)` on `[τ_a, τ_b]`. -/
noncomputable def euclideanGreenKernel (m ω ħ τ_a τ_b τ σ : ℝ) : ℝ :=
  Real.sinh (ω * (min τ σ - τ_a)) * Real.sinh (ω * (τ_b - max τ σ)) /
    (m * ω * ħ * Real.sinh (ω * (τ_b - τ_a)))

/-- Definitional expansion of `euclideanGreenKernel`. -/
theorem euclideanGreenKernel_def (m ω ħ τ_a τ_b τ σ : ℝ) :
    euclideanGreenKernel m ω ħ τ_a τ_b τ σ =
      Real.sinh (ω * (min τ σ - τ_a)) * Real.sinh (ω * (τ_b - max τ σ)) /
        (m * ω * ħ * Real.sinh (ω * (τ_b - τ_a))) := by rfl

/-- Symmetry of the time-ordered Euclidean Green's function kernel `G₂(τ, σ) = G₂(σ, τ)`. -/
theorem euclideanGreenKernel_symm (m ω ħ τ_a τ_b τ σ : ℝ) :
    euclideanGreenKernel m ω ħ τ_a τ_b τ σ = euclideanGreenKernel m ω ħ τ_a τ_b σ τ := by
  simp only [euclideanGreenKernel_def, min_comm, max_comm]

/-- Time-ordered evaluation of `euclideanGreenKernel` when `σ ≤ τ`. -/
theorem euclideanGreenKernel_of_le (m ω ħ τ_a τ_b : ℝ) {τ σ : ℝ} (h : σ ≤ τ) :
    euclideanGreenKernel m ω ħ τ_a τ_b τ σ =
      Real.sinh (ω * (σ - τ_a)) * Real.sinh (ω * (τ_b - τ)) /
        (m * ω * ħ * Real.sinh (ω * (τ_b - τ_a))) := by
  simp only [euclideanGreenKernel_def, min_eq_right h, max_eq_left h]

/-- Time-ordered evaluation of `euclideanGreenKernel` when `τ ≤ σ`. -/
theorem euclideanGreenKernel_of_ge (m ω ħ τ_a τ_b : ℝ) {τ σ : ℝ} (h : τ ≤ σ) :
    euclideanGreenKernel m ω ħ τ_a τ_b τ σ =
      Real.sinh (ω * (τ - τ_a)) * Real.sinh (ω * (τ_b - σ)) /
        (m * ω * ħ * Real.sinh (ω * (τ_b - τ_a))) := by
  simp only [euclideanGreenKernel_def, min_eq_left h, max_eq_right h]

/-- Diagonal Euclidean Green's function `G₂(τ, τ)` on `[τ_a, τ_b]`. -/
noncomputable def euclideanGreenKernelDiag (m ω ħ τ_a τ_b τ : ℝ) : ℝ :=
  Real.sinh (ω * (τ - τ_a)) * Real.sinh (ω * (τ_b - τ)) /
    (m * ω * ħ * Real.sinh (ω * (τ_b - τ_a)))

/-- Definitional expansion of `euclideanGreenKernelDiag`. -/
theorem euclideanGreenKernelDiag_def (m ω ħ τ_a τ_b τ : ℝ) :
    euclideanGreenKernelDiag m ω ħ τ_a τ_b τ =
      Real.sinh (ω * (τ - τ_a)) * Real.sinh (ω * (τ_b - τ)) /
        (m * ω * ħ * Real.sinh (ω * (τ_b - τ_a))) := by rfl

/-- Evaluating `euclideanGreenKernel` on the diagonal `σ = τ` yields `euclideanGreenKernelDiag`. -/
theorem euclideanGreenKernel_diag (m ω ħ τ_a τ_b τ : ℝ) :
    euclideanGreenKernel m ω ħ τ_a τ_b τ τ = euclideanGreenKernelDiag m ω ħ τ_a τ_b τ := by
  simp only [euclideanGreenKernel_def, euclideanGreenKernelDiag_def, min_self, max_self]

private lemma double_integral_upper_eq_lower {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ τ in a..b, g τ * ∫ σ in τ..b, f σ) = ∫ τ in a..b, f τ * ∫ σ in a..τ, g σ := by
  let ext : (ℝ → ℝ) → ℝ → ℝ := fun h x ↦ h (Set.projIcc a b hab x)
  have hct : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc a b) → Continuous (ext h) := fun hh ↦
    hh.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (Set.projIcc a b hab x).2
  have heq : ∀ {h : ℝ → ℝ} {x : ℝ}, x ∈ Icc a b → ext h x = h x := fun hx ↦ by
    simp [ext, Set.projIcc_of_mem hab hx]
  have hprim : ∀ {h : ℝ → ℝ}, Continuous h →
      (∀ x, HasDerivAt (fun t ↦ ∫ σ in a..t, h σ) (h x) x) ∧
        Continuous (fun t ↦ ∫ σ in a..t, h σ) := fun {h} hh ↦
    ⟨fun x ↦ intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable a x)
      (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt,
     intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) σ ↦ h σ) (hh.comp continuous_snd) continuous_id⟩
  let f₀ := ext f; let g₀ := ext g; have hf₀ := hct hf; have hg₀ := hct hg
  let F : ℝ → ℝ := fun x ↦ ∫ σ in a..x, f₀ σ; let G : ℝ → ℝ := fun x ↦ ∫ σ in a..x, g₀ σ
  have ⟨hFd, hFc⟩ := hprim hf₀; have ⟨hGd, hGc⟩ := hprim hg₀
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ G τ * (F b - F τ))
    (fun x _ ↦ by
      convert (hGd x).fun_mul ((hasDerivAt_const x (F b)).fun_sub (hFd x)) using 1; ring)
    (((hg₀.fun_mul (continuous_const.fun_sub hFc)).fun_sub (hf₀.fun_mul hGc)).intervalIntegrable
      a b)
  rw [sub_self, mul_zero, show G a = 0 from intervalIntegral.integral_same, zero_mul,
    sub_zero] at hftc
  have heq₀ : (∫ τ in a..b, g₀ τ * (F b - F τ)) = ∫ τ in a..b, f₀ τ * G τ :=
    sub_eq_zero.mp ((intervalIntegral.integral_sub
      ((hg₀.fun_mul (continuous_const.fun_sub hFc)).intervalIntegrable a b)
      ((hf₀.fun_mul hGc).intervalIntegrable a b)).symm.trans hftc)
  refine (intervalIntegral.integral_congr (g := fun τ ↦ g₀ τ * (F b - F τ)) fun τ hτ ↦ by
      rw [Set.uIcc_of_le hab] at hτ; dsimp only [g₀]; rw [heq hτ]; congr 1
      rw [intervalIntegral.integral_congr (g := f₀) fun σ hσ ↦ by
        rw [Set.uIcc_of_le hτ.2] at hσ; exact (heq ⟨le_trans hτ.1 hσ.1, hσ.2⟩).symm]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf₀.intervalIntegrable (μ := volume) a τ) (hf₀.intervalIntegrable (μ := volume) τ b)
      dsimp only [F, f₀]; linarith).trans (heq₀.trans (intervalIntegral.integral_congr
      (g := fun τ ↦ f₀ τ * G τ) fun τ hτ ↦ by
        rw [Set.uIcc_of_le hab] at hτ; dsimp only [f₀]; rw [heq hτ]; congr 1
        exact intervalIntegral.integral_congr fun σ hσ ↦ by
          rw [Set.uIcc_of_le hτ.1] at hσ; dsimp only [g₀]
          exact (heq ⟨hσ.1, le_trans hσ.2 hτ.2⟩).symm).symm)

/-- Exact quadratic representation of `euclideanForcedExponent` in terms of `euclideanSourceKernel1`
and the symmetric time-ordered Green's function kernel `euclideanGreenKernel`. -/
theorem euclideanForcedExponent_eq_kernel_form {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : ω ≠ 0) (hħ : ħ ≠ 0) (hτ : τ_a ≤ τ_b)
    (hsinh : Real.sinh (ω * (τ_b - τ_a)) ≠ 0) (x_a x_b : ℝ) {J : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc τ_a τ_b)) :
    euclideanForcedExponent m ω ħ τ_a τ_b x_a x_b J =
      euclideanForcedExponent m ω ħ τ_a τ_b x_a x_b 0 +
        (∫ τ in τ_a..τ_b, euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ * J τ) +
        (1 / 2) * ∫ τ in τ_a..τ_b, ∫ σ in τ_a..τ_b,
          euclideanGreenKernel m ω ħ τ_a τ_b τ σ * J τ * J σ := by
  let 𝒯 : ℝ := τ_b - τ_a; let D : ℝ := m * ω * ħ * Real.sinh (ω * 𝒯)
  let f : ℝ → ℝ := fun τ ↦ J τ * Real.sinh (ω * (τ_b - τ))
  let g : ℝ → ℝ := fun τ ↦ J τ * Real.sinh (ω * (τ - τ_a))
  have hf : ContinuousOn f (Icc τ_a τ_b) := hJ.mul (by fun_prop)
  have hg : ContinuousOn g (Icc τ_a τ_b) := hJ.mul (by fun_prop)
  have mkInt : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc τ_a τ_b) →
      IntervalIntegrable h volume τ_a τ_b := fun hh ↦
    (show ContinuousOn _ (uIcc τ_a τ_b) by rwa [Set.uIcc_of_le hτ]).intervalIntegrable
  have hlin : (∫ τ in τ_a..τ_b, euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ * J τ) =
      (x_a / (ħ * Real.sinh (ω * 𝒯))) * (∫ τ in τ_a..τ_b, f τ) +
        (x_b / (ħ * Real.sinh (ω * 𝒯))) * (∫ τ in τ_a..τ_b, g τ) := by
    rw [show (fun τ ↦ euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ * J τ) =
        fun τ ↦ (x_a / (ħ * Real.sinh (ω * 𝒯))) * f τ + (x_b / (ħ * Real.sinh (ω * 𝒯))) * g τ by
          ext τ; simp only [euclideanSourceKernel1_def, f, g, 𝒯]; ring,
      intervalIntegral.integral_add ((mkInt hf).const_mul _) ((mkInt hg).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hquad_split : ∀ τ ∈ uIcc τ_a τ_b,
      (∫ σ in τ_a..τ_b, euclideanGreenKernel m ω ħ τ_a τ_b τ σ * J τ * J σ) =
        D⁻¹ * (f τ * ∫ σ in τ_a..τ, g σ) + D⁻¹ * (g τ * ∫ σ in τ..τ_b, f σ) := by
    intro τ hτm; rw [Set.uIcc_of_le hτ] at hτm
    have hKc : ContinuousOn (fun σ ↦ euclideanGreenKernel m ω ħ τ_a τ_b τ σ * J τ * J σ)
        (Icc τ_a τ_b) :=
      (((by simp only [euclideanGreenKernel_def]; fun_prop : Continuous fun σ ↦
        euclideanGreenKernel m ω ħ τ_a τ_b τ σ).continuousOn).mul continuousOn_const).mul hJ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hKc.mono (by rw [Set.uIcc_of_le hτm.1]; exact fun _ h ↦ ⟨h.1, le_trans h.2 hτm.2⟩)
        ).intervalIntegrable)
      ((hKc.mono (by rw [Set.uIcc_of_le hτm.2]; exact fun _ h ↦ ⟨le_trans hτm.1 h.1, h.2⟩)
        ).intervalIntegrable)]
    congr 1
    · rw [intervalIntegral.integral_congr (g := fun σ ↦ (D⁻¹ * f τ) * g σ) fun σ hσ ↦ by
          rw [Set.uIcc_of_le hτm.1] at hσ; rw [euclideanGreenKernel_of_le m ω ħ τ_a τ_b hσ.2]
          simp only [D, 𝒯, f, g]; ring, intervalIntegral.integral_const_mul]; ring
    · rw [intervalIntegral.integral_congr (g := fun σ ↦ (D⁻¹ * g τ) * f σ) fun σ hσ ↦ by
          rw [Set.uIcc_of_le hτm.2] at hσ; rw [euclideanGreenKernel_of_ge m ω ħ τ_a τ_b hσ.1]
          simp only [D, 𝒯, f, g]; ring, intervalIntegral.integral_const_mul]; ring
  have hGp : ContinuousOn (fun τ ↦ ∫ σ in τ_a..τ, g σ) (Icc τ_a τ_b) := by
    simpa [Set.uIcc_of_le hτ] using intervalIntegral.continuousOn_primitive_interval
      (by rw [Set.uIcc_of_le hτ]; exact hg.integrableOn_Icc : IntegrableOn g (uIcc τ_a τ_b) volume)
  have hFp : ContinuousOn (fun τ ↦ ∫ σ in τ..τ_b, f σ) (Icc τ_a τ_b) := by
    simpa [Set.uIcc_of_le hτ] using intervalIntegral.continuousOn_primitive_interval_left
      (by rw [Set.uIcc_of_le hτ]; exact hf.integrableOn_Icc : IntegrableOn f (uIcc τ_a τ_b) volume)
  have hquad : (1 / 2) * (∫ τ in τ_a..τ_b, ∫ σ in τ_a..τ_b,
      euclideanGreenKernel m ω ħ τ_a τ_b τ σ * J τ * J σ) =
      D⁻¹ * ∫ τ in τ_a..τ_b, f τ * ∫ σ in τ_a..τ, g σ := by
    rw [intervalIntegral.integral_congr hquad_split,
      intervalIntegral.integral_add ((mkInt (hf.fun_mul hGp)).const_mul D⁻¹)
        ((mkInt (hg.fun_mul hFp)).const_mul D⁻¹),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      double_integral_upper_eq_lower hτ hf hg]; ring
  rw [hlin, hquad]
  simp only [euclideanForcedExponent_def, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero,
    mul_zero, sub_zero]
  dsimp only [D, 𝒯, f, g]; field_simp [hm, hω, hħ, hsinh]; ring

private lemma deriv_poly_mul_quadExp (g₀ g₁ g₂ : ℝ) {P P' : ℝ → ℝ}
    (hP : ∀ s : ℝ, HasDerivAt P (P' s) s) :
    deriv (fun t ↦ P t * Real.exp (g₀ + g₁ * t + (1 / 2) * g₂ * t ^ 2)) =
      fun s ↦ (P' s + P s * (g₁ + g₂ * s)) * Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2) := by
  ext s
  have hq : HasDerivAt (fun t ↦ g₀ + g₁ * t + (1 / 2) * g₂ * t ^ 2) (g₁ + g₂ * s) s := by
    convert ((hasDerivAt_const s g₀).fun_add ((hasDerivAt_id' s).const_mul g₁)).fun_add
      ((hasDerivAt_pow 2 s).const_mul ((1 / 2) * g₂)) using 1; ring
  exact (by convert (hP s).fun_mul hq.exp using 1; ring :
    HasDerivAt (fun t ↦ P t * Real.exp (g₀ + g₁ * t + (1 / 2) * g₂ * t ^ 2))
      ((P' s + P s * (g₁ + g₂ * s)) * Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2)) s).deriv

private lemma deriv_quadExp_steps (C g₀ g₁ g₂ : ℝ) :
    let E : ℝ → ℝ := fun s ↦ Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2)
    let L : ℝ → ℝ := fun s ↦ g₁ + g₂ * s
    deriv (fun s ↦ C * E s) = (fun s ↦ C * L s * E s) ∧
    deriv (fun s ↦ C * L s * E s) = (fun s ↦ C * (L s ^ 2 + g₂) * E s) ∧
    deriv (fun s ↦ C * (L s ^ 2 + g₂) * E s) = (fun s ↦ C * (L s ^ 3 + 3 * L s * g₂) * E s) ∧
    deriv (fun s ↦ C * (L s ^ 3 + 3 * L s * g₂) * E s) =
      (fun s ↦ C * (L s ^ 4 + 6 * L s ^ 2 * g₂ + 3 * g₂ ^ 2) * E s) := by
  intro E L
  have hL : ∀ t : ℝ, HasDerivAt L g₂ t := fun t ↦ by
    convert (hasDerivAt_const t g₁).fun_add ((hasDerivAt_id' t).const_mul g₂) using 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (deriv_poly_mul_quadExp g₀ g₁ g₂ (fun t ↦ hasDerivAt_const t C)).trans (by
      ext s; dsimp [L]; ring)
  · exact (deriv_poly_mul_quadExp g₀ g₁ g₂ (fun t ↦ (hL t).const_mul C)).trans (by
      ext s; dsimp [L]; ring)
  · exact (deriv_poly_mul_quadExp g₀ g₁ g₂ (P := fun t ↦ C * (L t ^ 2 + g₂))
      (P' := fun t ↦ C * (2 * L t * g₂)) fun t ↦ by
        convert (((hL t).fun_pow 2).add_const g₂).const_mul C using 1; ring).trans (by
      ext s; dsimp [L]; ring)
  · exact (deriv_poly_mul_quadExp g₀ g₁ g₂ (P := fun t ↦ C * (L t ^ 3 + 3 * L t * g₂))
      (P' := fun t ↦ C * (3 * L t ^ 2 * g₂ + 3 * g₂ ^ 2)) fun t ↦ by
        convert (((hL t).fun_pow 3).fun_add (((hL t).const_mul 3).mul_const g₂)).const_mul C
          using 1; ring).trans (by ext s; dsimp [L]; ring)

/-- First derivative of a scalar quadratic exponential at `s = 0`. -/
theorem iteratedDeriv_one_quadExp_zero (C g₀ g₁ g₂ : ℝ) :
    iteratedDeriv 1 (fun s ↦ C * Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2)) 0 =
      C * Real.exp g₀ * g₁ := by
  rw [iteratedDeriv_one, (deriv_quadExp_steps C g₀ g₁ g₂).1]
  simp only [mul_zero, add_zero, zero_pow two_ne_zero]; ring

/-- Second derivative of a scalar quadratic exponential at `s = 0`. -/
theorem iteratedDeriv_two_quadExp_zero (C g₀ g₁ g₂ : ℝ) :
    iteratedDeriv 2 (fun s ↦ C * Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2)) 0 =
      C * Real.exp g₀ * (g₁ ^ 2 + g₂) := by
  obtain ⟨h1, h2, _, _⟩ := deriv_quadExp_steps C g₀ g₁ g₂
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
  simp only [mul_zero, add_zero, zero_pow two_ne_zero]; ring

/-- Third derivative of a scalar quadratic exponential at `s = 0`. -/
theorem iteratedDeriv_three_quadExp_zero (C g₀ g₁ g₂ : ℝ) :
    iteratedDeriv 3 (fun s ↦ C * Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2)) 0 =
      C * Real.exp g₀ * (g₁ ^ 3 + 3 * g₁ * g₂) := by
  obtain ⟨h1, h2, h3, _⟩ := deriv_quadExp_steps C g₀ g₁ g₂
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]
  simp only [mul_zero, add_zero, zero_pow two_ne_zero]; ring

/-- Fourth derivative of a scalar quadratic exponential at `s = 0` (`G₁⁴ + 6 G₁² G₂ + 3 G₂²`). -/
theorem iteratedDeriv_four_quadExp_zero (C g₀ g₁ g₂ : ℝ) :
    iteratedDeriv 4 (fun s ↦ C * Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2)) 0 =
      C * Real.exp g₀ * (g₁ ^ 4 + 6 * g₁ ^ 2 * g₂ + 3 * g₂ ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := deriv_quadExp_steps C g₀ g₁ g₂
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    h1, h2, h3, h4]
  simp only [mul_zero, add_zero, zero_pow two_ne_zero]; ring

/-- Scaling the source `J = s • η` turns `euclideanForcedHarmonicKernel` into a scalar quadratic
exponential in `s`. -/
theorem euclideanForcedHarmonicKernel_smul_eq {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : ω ≠ 0) (hħ : ħ ≠ 0) (hτ : τ_a ≤ τ_b)
    (hsinh : Real.sinh (ω * (τ_b - τ_a)) ≠ 0) (x_a x_b : ℝ) {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc τ_a τ_b)) (s : ℝ) :
    let g₀ := euclideanForcedExponent m ω ħ τ_a τ_b x_a x_b 0
    let g₁ := ∫ τ in τ_a..τ_b, euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ * η τ
    let g₂ := ∫ τ in τ_a..τ_b, ∫ σ in τ_a..τ_b,
      euclideanGreenKernel m ω ħ τ_a τ_b τ σ * η τ * η σ
    euclideanForcedHarmonicKernel m ω ħ τ_a τ_b x_a x_b (s • η) =
      Real.sqrt (m * ω / (2 * Real.pi * ħ * Real.sinh (ω * (τ_b - τ_a)))) *
        Real.exp (g₀ + g₁ * s + (1 / 2) * g₂ * s ^ 2) := by
  intro g₀ g₁ g₂
  rw [euclideanForcedHarmonicKernel_def,
    euclideanForcedExponent_eq_kernel_form hm hω hħ hτ hsinh x_a x_b (hη.const_smul s)]
  congr 2
  have h1 : (∫ τ in τ_a..τ_b, euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ * (s • η) τ) =
      g₁ * s := by
    rw [intervalIntegral.integral_congr (g := fun τ ↦ s * (euclideanSourceKernel1 ω ħ τ_a τ_b
      x_a x_b τ * η τ)) fun τ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring,
      intervalIntegral.integral_const_mul]; dsimp only [g₁]; ring
  have h2 : (∫ τ in τ_a..τ_b, ∫ σ in τ_a..τ_b,
      euclideanGreenKernel m ω ħ τ_a τ_b τ σ * (s • η) τ * (s • η) σ) = g₂ * s ^ 2 := by
    have hin (τ : ℝ) : (∫ σ in τ_a..τ_b, euclideanGreenKernel m ω ħ τ_a τ_b τ σ * (s • η) τ *
        (s • η) σ) = s ^ 2 * ∫ σ in τ_a..τ_b, euclideanGreenKernel m ω ħ τ_a τ_b τ σ * η τ * η σ :=
      (intervalIntegral.integral_congr fun σ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
        ).trans (intervalIntegral.integral_const_mul _ _)
    simp_rw [hin, intervalIntegral.integral_const_mul]; dsimp only [g₂]; ring
  rw [h1, h2]; ring

/-- Fourth directional derivative of `euclideanForcedHarmonicKernel` along any continuous source
direction `η` evaluated at `s = 0`. -/
theorem iteratedDeriv_four_euclideanForcedHarmonicKernel_smul {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : ω ≠ 0) (hħ : ħ ≠ 0) (hτ : τ_a ≤ τ_b)
    (hsinh : Real.sinh (ω * (τ_b - τ_a)) ≠ 0) (x_a x_b : ℝ) {η : ℝ → ℝ}
    (hη : ContinuousOn η (Icc τ_a τ_b)) :
    let g₁ := ∫ τ in τ_a..τ_b, euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ * η τ
    let g₂ := ∫ τ in τ_a..τ_b, ∫ σ in τ_a..τ_b,
      euclideanGreenKernel m ω ħ τ_a τ_b τ σ * η τ * η σ
    iteratedDeriv 4 (fun s : ℝ ↦ euclideanForcedHarmonicKernel m ω ħ τ_a τ_b x_a x_b (s • η)) 0 =
      euclideanHarmonicKernel m ω ħ (τ_b - τ_a) x_a x_b *
        (g₁ ^ 4 + 6 * g₁ ^ 2 * g₂ + 3 * g₂ ^ 2) := by
  intro g₁ g₂
  rw [funext (euclideanForcedHarmonicKernel_smul_eq hm hω hħ hτ hsinh x_a x_b hη),
    iteratedDeriv_four_quadExp_zero]
  congr 1; simpa [euclideanForcedHarmonicKernel_def] using
    euclideanForcedHarmonicKernel_zero_source m ω ħ τ_a τ_b x_a x_b

/-- Exact 8th mixed partial derivative `∂⁴_{s₁} ∂⁴_{s₂}` of the bivariate centered Gaussian
`exp((1/2) (a s₁² + 2 c s₁ s₂ + b s₂²))` at `(0, 0)`, yielding `9 a² b² + 72 a b c² + 24 c⁴`. -/
theorem iteratedDeriv_four_four_bivariateGaussian_zero (a b c : ℝ) :
    iteratedDeriv 4 (fun s₁ ↦ iteratedDeriv 4 (fun s₂ ↦
      Real.exp ((1 / 2) * (a * s₁ ^ 2 + 2 * c * s₁ * s₂ + b * s₂ ^ 2))) 0) 0 =
      9 * a ^ 2 * b ^ 2 + 72 * a * b * c ^ 2 + 24 * c ^ 4 := by
  let E : ℝ → ℝ := fun s ↦ Real.exp (0 + 0 * s + (1 / 2) * a * s ^ 2)
  have hinner : (fun s₁ ↦ iteratedDeriv 4 (fun s₂ ↦
      Real.exp ((1 / 2) * (a * s₁ ^ 2 + 2 * c * s₁ * s₂ + b * s₂ ^ 2))) 0) =
      fun s₁ ↦ (c ^ 4 * s₁ ^ 4 + 6 * b * c ^ 2 * s₁ ^ 2 + 3 * b ^ 2) * E s₁ := by
    ext s₁
    rw [show (fun s₂ ↦ Real.exp ((1 / 2) * (a * s₁ ^ 2 + 2 * c * s₁ * s₂ + b * s₂ ^ 2))) =
        fun s₂ ↦ 1 * Real.exp ((1 / 2) * a * s₁ ^ 2 + (c * s₁) * s₂ + (1 / 2) * b * s₂ ^ 2) by
          ext s₂; rw [one_mul]; congr 1; ring, iteratedDeriv_four_quadExp_zero]
    dsimp only [E]; rw [zero_add, zero_mul, zero_add]; ring
  have hd1 (α β γ : ℝ) : deriv (fun s ↦ (α * s ^ 4 + β * s ^ 2 + γ) * E s) =
      fun s ↦ (a * α * s ^ 5 + (4 * α + a * β) * s ^ 3 + (2 * β + a * γ) * s) * E s :=
    (deriv_poly_mul_quadExp 0 0 a (fun t ↦ (((hasDerivAt_pow 4 t).const_mul α).fun_add
      ((hasDerivAt_pow 2 t).const_mul β)).add_const γ)).trans (by ext s; ring)
  have hd2 (p₅ p₃ p₁ : ℝ) : deriv (fun s ↦ (p₅ * s ^ 5 + p₃ * s ^ 3 + p₁ * s) * E s) =
      fun s ↦ (a * p₅ * s ^ 6 + (5 * p₅ + a * p₃) * s ^ 4 + (3 * p₃ + a * p₁) * s ^ 2 + p₁) *
        E s := (deriv_poly_mul_quadExp 0 0 a (fun t ↦ (((hasDerivAt_pow 5 t).const_mul p₅).fun_add
      ((hasDerivAt_pow 3 t).const_mul p₃)).fun_add ((hasDerivAt_id' t).const_mul p₁))).trans
      (by ext s; ring)
  have hd3 (q₆ q₄ q₂ q₀ : ℝ) : deriv (fun s ↦ (q₆ * s ^ 6 + q₄ * s ^ 4 + q₂ * s ^ 2 + q₀) * E s) =
      fun s ↦ (a * q₆ * s ^ 7 + (6 * q₆ + a * q₄) * s ^ 5 + (4 * q₄ + a * q₂) * s ^ 3 +
        (2 * q₂ + a * q₀) * s) * E s := (deriv_poly_mul_quadExp 0 0 a (fun t ↦
      ((((hasDerivAt_pow 6 t).const_mul q₆).fun_add ((hasDerivAt_pow 4 t).const_mul q₄)).fun_add
      ((hasDerivAt_pow 2 t).const_mul q₂)).add_const q₀)).trans (by ext s; ring)
  have hd4 (r₇ r₅ r₃ r₁ : ℝ) :
      deriv (fun s ↦ (r₇ * s ^ 7 + r₅ * s ^ 5 + r₃ * s ^ 3 + r₁ * s) * E s) 0 = r₁ := by
    dsimp only [E]; rw [deriv_poly_mul_quadExp 0 0 a (fun t ↦ ((((hasDerivAt_pow 7 t).const_mul r₇
      ).fun_add ((hasDerivAt_pow 5 t).const_mul r₅)).fun_add
      ((hasDerivAt_pow 3 t).const_mul r₃)).fun_add ((hasDerivAt_id' t).const_mul r₁))]; norm_num
  rw [hinner, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    hd1, hd2, hd3, hd4]; ring

/-- Second-order zero-endpoint Wick contraction polynomial (105 pairings of 8 legs). -/
def wickTwoPoly (d₁ d₂ g₁₂ : ℝ) : ℝ :=
  9 * d₁ ^ 2 * d₂ ^ 2 + 72 * d₁ * d₂ * g₁₂ ^ 2 + 24 * g₁₂ ^ 4

/-- Definitional expansion of `wickTwoPoly`. -/
theorem wickTwoPoly_def (d₁ d₂ g₁₂ : ℝ) :
    wickTwoPoly d₁ d₂ g₁₂ = 9 * d₁ ^ 2 * d₂ ^ 2 + 72 * d₁ * d₂ * g₁₂ ^ 2 + 24 * g₁₂ ^ 4 := by rfl

/-- Third-order zero-endpoint Wick contraction polynomial (15 patterns, 10,395 pairings). -/
def wickThreePoly (d₁ d₂ d₃ g₁₂ g₁₃ g₂₃ : ℝ) : ℝ :=
  27 * d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2 +
    216 * (d₁ ^ 2 * d₂ * d₃ * g₂₃ ^ 2 + d₂ ^ 2 * d₁ * d₃ * g₁₃ ^ 2 +
      d₃ ^ 2 * d₁ * d₂ * g₁₂ ^ 2) +
    72 * (d₁ ^ 2 * g₂₃ ^ 4 + d₂ ^ 2 * g₁₃ ^ 4 + d₃ ^ 2 * g₁₂ ^ 4) +
    864 * (d₁ * d₂ * g₁₃ ^ 2 * g₂₃ ^ 2 + d₁ * d₃ * g₁₂ ^ 2 * g₂₃ ^ 2 +
      d₂ * d₃ * g₁₂ ^ 2 * g₁₃ ^ 2) +
    1728 * d₁ * d₂ * d₃ * g₁₂ * g₁₃ * g₂₃ +
    1152 * (d₁ * g₁₂ * g₁₃ * g₂₃ ^ 3 + d₂ * g₁₂ * g₂₃ * g₁₃ ^ 3 +
      d₃ * g₁₃ * g₂₃ * g₁₂ ^ 3) +
    1728 * g₁₂ ^ 2 * g₁₃ ^ 2 * g₂₃ ^ 2

/-- Definitional expansion of `wickThreePoly`. -/
theorem wickThreePoly_def (d₁ d₂ d₃ g₁₂ g₁₃ g₂₃ : ℝ) :
    wickThreePoly d₁ d₂ d₃ g₁₂ g₁₃ g₂₃ =
      27 * d₁ ^ 2 * d₂ ^ 2 * d₃ ^ 2 +
        216 * (d₁ ^ 2 * d₂ * d₃ * g₂₃ ^ 2 + d₂ ^ 2 * d₁ * d₃ * g₁₃ ^ 2 +
          d₃ ^ 2 * d₁ * d₂ * g₁₂ ^ 2) +
        72 * (d₁ ^ 2 * g₂₃ ^ 4 + d₂ ^ 2 * g₁₃ ^ 4 + d₃ ^ 2 * g₁₂ ^ 4) +
        864 * (d₁ * d₂ * g₁₃ ^ 2 * g₂₃ ^ 2 + d₁ * d₃ * g₁₂ ^ 2 * g₂₃ ^ 2 +
          d₂ * d₃ * g₁₂ ^ 2 * g₁₃ ^ 2) +
        1728 * d₁ * d₂ * d₃ * g₁₂ * g₁₃ * g₂₃ +
        1152 * (d₁ * g₁₂ * g₁₃ * g₂₃ ^ 3 + d₂ * g₁₂ * g₂₃ * g₁₃ ^ 3 +
          d₃ * g₁₃ * g₂₃ * g₁₂ ^ 3) +
        1728 * g₁₂ ^ 2 * g₁₃ ^ 2 * g₂₃ ^ 2 := by rfl

/-- First-order perturbative coefficient `a₁` for general endpoints `(x_a, x_b)`. -/
noncomputable def firstSeriesCoeffOne (m ω ħ τ_a τ_b x_a x_b : ℝ) : ℝ :=
  ∫ τ in τ_a..τ_b, ħ ^ 4 * (euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ ^ 4 +
    6 * euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ ^ 2 *
      euclideanGreenKernelDiag m ω ħ τ_a τ_b τ +
    3 * euclideanGreenKernelDiag m ω ħ τ_a τ_b τ ^ 2)

/-- Definitional expansion of `firstSeriesCoeffOne`. -/
theorem firstSeriesCoeffOne_def (m ω ħ τ_a τ_b x_a x_b : ℝ) :
    firstSeriesCoeffOne m ω ħ τ_a τ_b x_a x_b =
      ∫ τ in τ_a..τ_b, ħ ^ 4 * (euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ ^ 4 +
        6 * euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ ^ 2 *
          euclideanGreenKernelDiag m ω ħ τ_a τ_b τ +
        3 * euclideanGreenKernelDiag m ω ħ τ_a τ_b τ ^ 2) := by rfl

/-- Second-order zero-endpoint perturbative coefficient `a₂(0, 0)` with time-ordered kernel. -/
noncomputable def firstSeriesCoeffTwoZero (m ω ħ τ_a τ_b : ℝ) : ℝ :=
  ∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b,
    ħ ^ 8 * wickTwoPoly (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
      (euclideanGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₂)

/-- Definitional expansion of `firstSeriesCoeffTwoZero`. -/
theorem firstSeriesCoeffTwoZero_def (m ω ħ τ_a τ_b : ℝ) :
    firstSeriesCoeffTwoZero m ω ħ τ_a τ_b =
      ∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b,
        ħ ^ 8 * wickTwoPoly (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
          (euclideanGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₂) :=
  by rfl

/-- Third-order zero-endpoint perturbative coefficient `a₃(0, 0)` with time-ordered kernel. -/
noncomputable def firstSeriesCoeffThreeZero (m ω ħ τ_a τ_b : ℝ) : ℝ :=
  ∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b, ∫ τ₃ in τ_a..τ_b,
    ħ ^ 12 * wickThreePoly (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
      (euclideanGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (euclideanGreenKernel m ω ħ τ_a τ_b τ₃ τ₃)
      (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₂) (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₃)
      (euclideanGreenKernel m ω ħ τ_a τ_b τ₂ τ₃)

/-- Definitional expansion of `firstSeriesCoeffThreeZero`. -/
theorem firstSeriesCoeffThreeZero_def (m ω ħ τ_a τ_b : ℝ) :
    firstSeriesCoeffThreeZero m ω ħ τ_a τ_b =
      ∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b, ∫ τ₃ in τ_a..τ_b,
        ħ ^ 12 * wickThreePoly (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
          (euclideanGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (euclideanGreenKernel m ω ħ τ_a τ_b τ₃ τ₃)
          (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₂) (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₃)
          (euclideanGreenKernel m ω ħ τ_a τ_b τ₂ τ₃) := by rfl

/-- Partial sum of the first perturbative series in powers of `λ / ħ` up to order `N`. -/
noncomputable def firstSeriesPartial (m ω ħ 𝒯 x_a x_b lam : ℝ) (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  euclideanHarmonicKernel m ω ħ 𝒯 x_a x_b *
    (1 + ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (a n / (n.factorial : ℝ)) * (lam / ħ) ^ n)

/-- Definitional expansion of `firstSeriesPartial`. -/
theorem firstSeriesPartial_def (m ω ħ 𝒯 x_a x_b lam : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    firstSeriesPartial m ω ħ 𝒯 x_a x_b lam a N =
      euclideanHarmonicKernel m ω ħ 𝒯 x_a x_b *
        (1 + ∑ n ∈ Finset.Icc 1 N, (-1 : ℝ) ^ n * (a n / (n.factorial : ℝ)) * (lam / ħ) ^ n) :=
  by rfl

/-- Zeroth-order partial sum of the first series equals `K_{H_E}`. -/
theorem firstSeriesPartial_zero (m ω ħ 𝒯 x_a x_b lam : ℝ) (a : ℕ → ℝ) :
    firstSeriesPartial m ω ħ 𝒯 x_a x_b lam a 0 = euclideanHarmonicKernel m ω ħ 𝒯 x_a x_b := by
  simp [firstSeriesPartial_def]

/-- First-order partial sum of the first series equals `K_{H_E} (1 - a₁ λ / ħ)`. -/
theorem firstSeriesPartial_one (m ω ħ 𝒯 x_a x_b lam : ℝ) (a : ℕ → ℝ) :
    firstSeriesPartial m ω ħ 𝒯 x_a x_b lam a 1 =
      euclideanHarmonicKernel m ω ħ 𝒯 x_a x_b * (1 - a 1 * (lam / ħ)) := by
  rw [firstSeriesPartial_def, show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide,
    Finset.sum_singleton]
  congr 1; norm_num; ring

/-- Second-order partial sum of the first series equals
`K_{H_E} (1 - a₁ λ / ħ + (a₂ / 2) (λ / ħ)²)`. -/
theorem firstSeriesPartial_two (m ω ħ 𝒯 x_a x_b lam : ℝ) (a : ℕ → ℝ) :
    firstSeriesPartial m ω ħ 𝒯 x_a x_b lam a 2 =
      euclideanHarmonicKernel m ω ħ 𝒯 x_a x_b *
        (1 - a 1 * (lam / ħ) + a 2 / 2 * (lam / ħ) ^ 2) := by
  rw [firstSeriesPartial_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)]
  congr 1; norm_num; ring

/-! ### Part 2: Exact Closed-Form Evaluation of `a₁` and Physical Symmetries -/

private lemma integral_exp_mul {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    (∫ y in (0 : ℝ)..u, Real.exp (a * y)) = (Real.exp (a * u) - 1) / a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ Real.exp (a * t) / a)
    (fun y _ ↦ by
      convert (((hasDerivAt_id' y).const_mul a).exp).div_const a using 1; field_simp [ha])
    ((by fun_prop : Continuous fun t ↦ Real.exp (a * t)).intervalIntegrable 0 u)]
  simp only [mul_zero, Real.exp_zero]; ring

private lemma integral_affine_zero (c₀ c₁ u : ℝ) :
    (∫ y in (0 : ℝ)..u, (c₀ + c₁ * y)) = c₀ * u + c₁ * u ^ 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ c₀ * t + c₁ * t ^ 2 / 2)
    (fun y _ ↦ by
      convert ((hasDerivAt_id' y).const_mul c₀).fun_add
        (((hasDerivAt_pow 2 y).const_mul c₁).div_const 2) using 1; ring)
    ((by fun_prop : Continuous fun t ↦ c₀ + c₁ * t).intervalIntegrable 0 u)]
  simp only [mul_zero, zero_pow two_ne_zero, zero_div, add_zero, sub_zero]

private lemma integral_affine_mul_exp (c₀ c₁ : ℝ) {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    (∫ y in (0 : ℝ)..u, (c₀ + c₁ * y) * Real.exp (a * y)) =
      c₀ * ((Real.exp (a * u) - 1) / a) + c₁ * (((a * u - 1) * Real.exp (a * u) + 1) / a ^ 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ (c₀ / a + c₁ * (a * t - 1) / a ^ 2) * Real.exp (a * t)) (fun y _ ↦ by
      have h1 : HasDerivAt (fun t ↦ c₀ / a + c₁ * (a * t - 1) / a ^ 2) (c₁ / a) y := by
        convert (hasDerivAt_const y (c₀ / a)).fun_add
          (((((hasDerivAt_id' y).const_mul a).sub_const 1).const_mul c₁).div_const (a ^ 2)) using 1
        field_simp [ha]; ring
      convert h1.fun_mul (((hasDerivAt_id' y).const_mul a).exp) using 1; field_simp [ha]; ring)
    ((by fun_prop : Continuous fun t ↦ (c₀ + c₁ * t) * Real.exp (a * t)).intervalIntegrable 0 u)]
  simp only [mul_zero, zero_sub, Real.exp_zero, mul_one]; field_simp [ha]; ring

private lemma integral_sinh_pow_four_indef (y : ℝ) :
    (∫ t in (0 : ℝ)..y, Real.sinh t ^ 4) =
      (1 / 32) * (12 * y - 8 * Real.sinh (2 * y) + Real.sinh (4 * y)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ (1 / 32) * (12 * x - 8 * Real.sinh (2 * x) + Real.sinh (4 * x))) (fun t _ ↦ by
      let d := hasDerivAt_id' t
      convert (((d.const_mul 12).fun_sub ((d.const_mul 2).sinh.const_mul 8)).fun_add
        (d.const_mul 4).sinh).const_mul (1 / 32) using 1
      simp only [Real.sinh_eq, Real.cosh_eq, show (2 : ℝ) * t = t + t by ring,
        show (4 : ℝ) * t = (t + t) + (t + t) by ring, Real.exp_add, Real.exp_neg]
      field_simp [Real.exp_ne_zero t]; ring)
    ((by fun_prop : Continuous fun t ↦ Real.sinh t ^ 4).intervalIntegrable 0 y)]; simp

private lemma integral_sinh_cube_mul_sinh_sub_indef (u y : ℝ) :
    (∫ t in (0 : ℝ)..y, Real.sinh t ^ 3 * Real.sinh (u - t)) =
      -(1 / 32) * Real.sinh (4 * y - u) + (1 / 16) * Real.sinh (2 * y + u) +
        (3 / 16) * Real.sinh (2 * y - u) - (3 / 8) * y * Real.cosh u + (3 / 32) * Real.sinh u := by
  let F : ℝ → ℝ := fun x ↦ -(1 / 32) * Real.sinh (4 * x - u) + (1 / 16) * Real.sinh (2 * x + u) +
    (3 / 16) * Real.sinh (2 * x - u) - (3 / 8) * x * Real.cosh u + (3 / 32) * Real.sinh u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦ by
    let d := hasDerivAt_id' t
    convert (((((((d.const_mul 4).sub_const u).sinh.const_mul (-(1 / 32))).fun_add
      (((d.const_mul 2).add_const u).sinh.const_mul (1 / 16))).fun_add
      (((d.const_mul 2).sub_const u).sinh.const_mul (3 / 16))).fun_sub
      ((d.const_mul (3 / 8)).mul_const (Real.cosh u))).add_const ((3 / 32) * Real.sinh u)) using 1
    simp only [Real.sinh_eq, Real.cosh_eq, show (4 : ℝ) * t = (t + t) + (t + t) by ring,
      show (2 : ℝ) * t = t + t by ring, Real.exp_sub, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero t, Real.exp_ne_zero u]; ring)
    ((by fun_prop : Continuous fun t ↦ Real.sinh t ^ 3 * Real.sinh (u - t)).intervalIntegrable 0 y)]
  dsimp only [F]; simp only [mul_zero, zero_sub, zero_add, Real.sinh_neg, zero_mul, sub_zero]; ring

private lemma integral_sinh_cube_mul_sinh_sub (u : ℝ) :
    (∫ t in (0 : ℝ)..u, Real.sinh t ^ 3 * Real.sinh (u - t)) =
      (1 / 32) * (9 * Real.sinh u + Real.sinh (3 * u) - 12 * u * Real.cosh u) := by
  rw [integral_sinh_cube_mul_sinh_sub_indef, show 4 * u - u = 3 * u by ring,
    show 2 * u + u = 3 * u by ring, show 2 * u - u = u by ring]; ring

private lemma integral_sinh_sq_mul_sinh_sub_sq (u : ℝ) :
    (∫ t in (0 : ℝ)..u, Real.sinh t ^ 2 * Real.sinh (u - t) ^ 2) =
      (1 / 16) * (-3 * Real.sinh (2 * u) + 2 * u * Real.cosh (2 * u) + 4 * u) := by
  let F : ℝ → ℝ := fun x ↦ (1 / 32) * Real.sinh (4 * x - 2 * u) - (1 / 8) * Real.sinh (2 * x) -
    (1 / 8) * Real.sinh (2 * x - 2 * u) + (1 / 8) * x * Real.cosh (2 * u) + (1 / 4) * x -
    (3 / 32) * Real.sinh (2 * u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦ by
    let d := hasDerivAt_id' t
    convert ((((((((d.const_mul 4).sub_const (2 * u)).sinh.const_mul (1 / 32)).fun_sub
      ((d.const_mul 2).sinh.const_mul (1 / 8))).fun_sub
      (((d.const_mul 2).sub_const (2 * u)).sinh.const_mul (1 / 8))).fun_add
      ((d.const_mul (1 / 8)).mul_const (Real.cosh (2 * u)))).fun_add
      (d.const_mul (1 / 4 : ℝ))).sub_const ((3 / 32) * Real.sinh (2 * u))) using 1
    simp only [Real.sinh_eq, Real.cosh_eq, show (4 : ℝ) * t = (t + t) + (t + t) by ring,
      show (2 : ℝ) * t = t + t by ring, show (2 : ℝ) * u = u + u by ring,
      Real.exp_sub, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero t, Real.exp_ne_zero u]; ring)
    ((by fun_prop : Continuous fun t ↦ Real.sinh t ^ 2 * Real.sinh (u - t) ^ 2).intervalIntegrable
      0 u)]
  dsimp only [F]; rw [show 4 * u - 2 * u = 2 * u by ring, show 2 * u - 2 * u = 0 by ring]
  simp only [mul_zero, zero_sub, Real.sinh_neg, Real.sinh_zero, zero_mul, add_zero, sub_zero]; ring

private lemma integral_sinh_sub_pow_four (u : ℝ) :
    (∫ t in (0 : ℝ)..u, Real.sinh (u - t) ^ 4) =
      (1 / 32) * (12 * u - 8 * Real.sinh (2 * u) + Real.sinh (4 * u)) := by
  rw [← integral_sinh_pow_four_indef]
  simpa only [sub_self, sub_zero] using
    intervalIntegral.integral_comp_sub_left (fun t ↦ Real.sinh t ^ 4) u (a := (0 : ℝ)) (b := u)

private lemma integral_sinh_sub_cube_mul_sinh (u : ℝ) :
    (∫ t in (0 : ℝ)..u, Real.sinh (u - t) ^ 3 * Real.sinh t) =
      (1 / 32) * (9 * Real.sinh u + Real.sinh (3 * u) - 12 * u * Real.cosh u) := by
  rw [← integral_sinh_cube_mul_sinh_sub]
  simpa only [sub_self, sub_zero, sub_sub_cancel] using
    intervalIntegral.integral_comp_sub_left
      (fun t ↦ Real.sinh t ^ 3 * Real.sinh (u - t)) u (a := (0 : ℝ)) (b := u)

/-- Exact closed-form evaluation of the first perturbative coefficient `a₁` for arbitrary
endpoints `(x_a, x_b)` and time interval `𝒯 = τ_b - τ_a`. -/
theorem firstSeriesCoeffOne_eq {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : ω ≠ 0) (hħ : ħ ≠ 0)
    (hsinh : Real.sinh (ω * (τ_b - τ_a)) ≠ 0) (x_a x_b : ℝ) :
    let 𝒯 := τ_b - τ_a
    firstSeriesCoeffOne m ω ħ τ_a τ_b x_a x_b =
      1 / (16 * ω * Real.sinh (ω * 𝒯) ^ 4) *
        ((x_a ^ 4 + x_b ^ 4) *
            ((1 / 2) * Real.sinh (4 * ω * 𝒯) - 4 * Real.sinh (2 * ω * 𝒯) + 6 * ω * 𝒯) +
          (x_a ^ 3 * x_b + x_a * x_b ^ 3) *
            (-24 * ω * 𝒯 * Real.cosh (ω * 𝒯) + 18 * Real.sinh (ω * 𝒯) +
              2 * Real.sinh (3 * ω * 𝒯)) +
          x_a ^ 2 * x_b ^ 2 *
            (-18 * Real.sinh (2 * ω * 𝒯) + 12 * ω * 𝒯 * Real.cosh (2 * ω * 𝒯) + 24 * ω * 𝒯)) +
      3 * ħ / (8 * m * ω ^ 2 * Real.sinh (ω * 𝒯) ^ 3) *
        ((x_a ^ 2 + x_b ^ 2) *
            (-6 * ω * 𝒯 * Real.cosh (ω * 𝒯) + (9 / 2) * Real.sinh (ω * 𝒯) +
              (1 / 2) * Real.sinh (3 * ω * 𝒯)) +
          x_a * x_b *
            (4 * ω * 𝒯 * Real.cosh (2 * ω * 𝒯) - 6 * Real.sinh (2 * ω * 𝒯) + 8 * ω * 𝒯)) +
      3 * ħ ^ 2 / (16 * m ^ 2 * ω ^ 3 * Real.sinh (ω * 𝒯) ^ 2) *
        (-3 * Real.sinh (2 * ω * 𝒯) + 2 * ω * 𝒯 * Real.cosh (2 * ω * 𝒯) + 4 * ω * 𝒯) := by
  intro 𝒯; set u : ℝ := ω * 𝒯; set S : ℝ := Real.sinh u
  let A : ℝ := x_a ^ 4 / S ^ 4; let B : ℝ := x_b ^ 4 / S ^ 4
  let C : ℝ := 4 * x_a ^ 3 * x_b / S ^ 4 + 6 * ħ * x_a ^ 2 / (m * ω * S ^ 3)
  let D : ℝ := 4 * x_a * x_b ^ 3 / S ^ 4 + 6 * ħ * x_b ^ 2 / (m * ω * S ^ 3)
  let E : ℝ := 6 * x_a ^ 2 * x_b ^ 2 / S ^ 4 + 12 * ħ * x_a * x_b / (m * ω * S ^ 3) +
    3 * ħ ^ 2 / (m ^ 2 * ω ^ 2 * S ^ 2)
  let F : ℝ → ℝ := fun y ↦ A * Real.sinh (u - y) ^ 4 + B * Real.sinh y ^ 4 +
    C * (Real.sinh (u - y) ^ 3 * Real.sinh y) + D * (Real.sinh y ^ 3 * Real.sinh (u - y)) +
    E * (Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2)
  have hcomp : firstSeriesCoeffOne m ω ħ τ_a τ_b x_a x_b =
      ∫ τ in τ_a..τ_b, F (ω * τ + (-ω * τ_a)) := by
    rw [firstSeriesCoeffOne_def]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_; dsimp only [F, A, B, C, D, E]
    rw [show u - (ω * τ + -ω * τ_a) = ω * (τ_b - τ) by dsimp only [u, 𝒯]; ring,
      show ω * τ + -ω * τ_a = ω * (τ - τ_a) by ring, euclideanSourceKernel1_def,
      euclideanGreenKernelDiag_def, show Real.sinh (ω * (τ_b - τ_a)) = S from rfl]
    field_simp [hm, hω, hħ, hsinh]; ring
  rw [hcomp, intervalIntegral.integral_comp_mul_add F hω (-ω * τ_a), smul_eq_mul,
    show ω * τ_a + -ω * τ_a = 0 by ring, show ω * τ_b + -ω * τ_a = u by dsimp only [u, 𝒯]; ring]
  dsimp only [F]
  rw [integral_add5 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_sinh_sub_pow_four, integral_sinh_pow_four_indef, integral_sinh_sub_cube_mul_sinh,
    integral_sinh_cube_mul_sinh_sub, integral_sinh_sq_mul_sinh_sub_sq]
  dsimp only [A, B, C, D, E]
  rw [show 4 * ω * 𝒯 = 4 * u by dsimp only [u]; ring,
    show 3 * ω * 𝒯 = 3 * u by dsimp only [u]; ring, show 2 * ω * 𝒯 = 2 * u by dsimp only [u]; ring]
  have hS : S ≠ 0 := hsinh; field_simp [hm, hω, hS]; ring

/-- Zero-endpoint reduction `x_a = x_b = 0` of the first perturbative coefficient `a₁`. -/
theorem firstSeriesCoeffOne_zero_endpoints {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : ω ≠ 0) (hħ : ħ ≠ 0) (hsinh : Real.sinh (ω * (τ_b - τ_a)) ≠ 0) :
    let 𝒯 := τ_b - τ_a
    firstSeriesCoeffOne m ω ħ τ_a τ_b 0 0 =
      3 * ħ ^ 2 / (16 * m ^ 2 * ω ^ 3 * Real.sinh (ω * 𝒯) ^ 2) *
        (-3 * Real.sinh (2 * ω * 𝒯) + 2 * ω * 𝒯 * Real.cosh (2 * ω * 𝒯) + 4 * ω * 𝒯) := by
  intro 𝒯; rw [firstSeriesCoeffOne_eq hm hω hħ hsinh 0 0]; dsimp only [𝒯]; ring

/-- Endpoint-exchange invariance of `K_{H_E}`. -/
theorem euclideanHarmonicKernel_swap_endpoints (m ω ħ 𝒯 x_a x_b : ℝ) :
    euclideanHarmonicKernel m ω ħ 𝒯 x_b x_a = euclideanHarmonicKernel m ω ħ 𝒯 x_a x_b := by
  simp only [euclideanHarmonicKernel_def]; congr 3; ring

/-- Endpoint-exchange invariance of `a₁`. -/
theorem firstSeriesCoeffOne_swap_endpoints (m ω ħ τ_a τ_b x_a x_b : ℝ) :
    firstSeriesCoeffOne m ω ħ τ_a τ_b x_b x_a = firstSeriesCoeffOne m ω ħ τ_a τ_b x_a x_b := by
  rw [firstSeriesCoeffOne_def, firstSeriesCoeffOne_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ ↦ ħ ^ 4 * (euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ ^ 4 +
      6 * euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ ^ 2 *
        euclideanGreenKernelDiag m ω ħ τ_a τ_b τ +
      3 * euclideanGreenKernelDiag m ω ħ τ_a τ_b τ ^ 2)) (τ_a + τ_b) (a := τ_a) (b := τ_b)
  rw [show τ_a + τ_b - τ_b = τ_a by ring, show τ_a + τ_b - τ_a = τ_b by ring] at hsub
  rw [← hsub]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [euclideanSourceKernel1_def, euclideanGreenKernelDiag_def,
    show τ_b - (τ_a + τ_b - τ) = τ - τ_a by ring, show τ_a + τ_b - τ - τ_a = τ_b - τ by ring]
  ring

/-- Spatial-reflection invariance `(x_a, x_b) ↦ (-x_a, -x_b)` of `K_{H_E}`. -/
theorem euclideanHarmonicKernel_neg_endpoints (m ω ħ 𝒯 x_a x_b : ℝ) :
    euclideanHarmonicKernel m ω ħ 𝒯 (-x_a) (-x_b) =
      euclideanHarmonicKernel m ω ħ 𝒯 x_a x_b := by
  simp only [euclideanHarmonicKernel_def]; congr 3; ring

/-- Spatial-reflection invariance `(x_a, x_b) ↦ (-x_a, -x_b)` of `a₁`. -/
theorem firstSeriesCoeffOne_neg_endpoints (m ω ħ τ_a τ_b x_a x_b : ℝ) :
    firstSeriesCoeffOne m ω ħ τ_a τ_b (-x_a) (-x_b) =
      firstSeriesCoeffOne m ω ħ τ_a τ_b x_a x_b := by
  rw [firstSeriesCoeffOne_def, firstSeriesCoeffOne_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [show euclideanSourceKernel1 ω ħ τ_a τ_b (-x_a) (-x_b) τ =
      -euclideanSourceKernel1 ω ħ τ_a τ_b x_a x_b τ by simp only [euclideanSourceKernel1_def]; ring]
  ring

/-- Time-translation invariance `(τ_a, τ_b) ↦ (τ_a + c, τ_b + c)` of `a₁`. -/
theorem firstSeriesCoeffOne_time_translation (m ω ħ τ_a τ_b x_a x_b c : ℝ) :
    firstSeriesCoeffOne m ω ħ (τ_a + c) (τ_b + c) x_a x_b =
      firstSeriesCoeffOne m ω ħ τ_a τ_b x_a x_b := by
  rw [firstSeriesCoeffOne_def, firstSeriesCoeffOne_def,
    ← intervalIntegral.integral_comp_add_right _ c]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  simp only [euclideanSourceKernel1_def, euclideanGreenKernelDiag_def,
    show τ_b + c - (τ + c) = τ_b - τ by ring, show τ + c - (τ_a + c) = τ - τ_a by ring,
    show τ_b + c - (τ_a + c) = τ_b - τ_a by ring]

/-- Failure of spatial-translation invariance: shifting `(0, 0) ↦ (1, 1)` strictly changes both
`euclideanHarmonicKernel` and `firstSeriesCoeffOne` at unit parameters. -/
theorem not_spatial_translation_invariant :
    euclideanHarmonicKernel 1 1 1 1 1 1 ≠ euclideanHarmonicKernel 1 1 1 1 0 0 ∧
      firstSeriesCoeffOne 1 1 1 0 1 1 1 ≠ firstSeriesCoeffOne 1 1 1 0 1 0 0 := by
  have hsh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  constructor
  · rw [euclideanHarmonicKernel_def, euclideanHarmonicKernel_def]
    have hsqrt : 0 < Real.sqrt (1 * 1 / (2 * Real.pi * 1 * Real.sinh (1 * 1))) :=
      Real.sqrt_pos.mpr (by rw [one_mul, mul_one]; positivity)
    have hcosh : 1 < Real.cosh 1 := Real.one_lt_cosh.mpr one_ne_zero
    refine ne_of_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hsqrt)
    simp only [mul_one, one_pow, zero_pow two_ne_zero, add_zero, zero_mul, sub_zero, mul_zero]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (by linarith)
  · rw [firstSeriesCoeffOne_def, firstSeriesCoeffOne_def]
    simp_rw [euclideanSourceKernel1_zero_endpoints, one_pow, one_mul,
      zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul, zero_add]
    have hG1c : Continuous (fun τ ↦ euclideanSourceKernel1 1 1 0 1 1 1 τ) := by
      simp only [euclideanSourceKernel1_def]; fun_prop
    have hG2c : Continuous (fun τ ↦ euclideanGreenKernelDiag 1 1 1 0 1 τ) := by
      simp only [euclideanGreenKernelDiag_def]; fun_prop
    refine ne_of_gt (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      one_pos (by fun_prop) (by fun_prop) (fun τ hτ ↦ by
        have hG2nn : 0 ≤ euclideanGreenKernelDiag 1 1 1 0 1 τ := by
          rw [euclideanGreenKernelDiag_def]
          exact div_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr (by linarith [hτ.1]))
            (Real.sinh_nonneg_iff.mpr (by linarith [hτ.2]))) (by simp [hsh1.le])
        linarith [show 0 ≤ euclideanSourceKernel1 1 1 0 1 1 1 τ ^ 4 by positivity,
          show 0 ≤ 6 * euclideanSourceKernel1 1 1 0 1 1 1 τ ^ 2 *
            euclideanGreenKernelDiag 1 1 1 0 1 τ by positivity])
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by
        have hG1p : 0 < euclideanSourceKernel1 1 1 0 1 1 1 (1 / 2) := by
          rw [euclideanSourceKernel1_def]; norm_num
        have hG2p : 0 < euclideanGreenKernelDiag 1 1 1 0 1 (1 / 2) := by
          rw [euclideanGreenKernelDiag_def]; norm_num
        linarith [pow_pos hG1p 4, show 0 < 6 * euclideanSourceKernel1 1 1 0 1 1 1 (1 / 2) ^ 2 *
          euclideanGreenKernelDiag 1 1 1 0 1 (1 / 2) by positivity]⟩)

/-- Under time reversal `𝒯 ↦ -𝒯` with positive parameters, the prefactor radicand of
`euclideanHarmonicKernel` becomes strictly negative. -/
theorem euclideanHarmonicKernel_time_reversal_neg_radicand {m ω ħ 𝒯 : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (h𝒯 : 0 < 𝒯) :
    m * ω / (2 * Real.pi * ħ * Real.sinh (ω * (-𝒯))) < 0 := by
  have hsh : Real.sinh (ω * (-𝒯)) < 0 := by
    rw [mul_neg, Real.sinh_neg]; exact neg_lt_zero.mpr (Real.sinh_pos_iff.mpr (mul_pos hω h𝒯))
  exact div_neg_of_pos_of_neg (mul_pos hm hω) (mul_neg_of_pos_of_neg (by positivity) hsh)

/-! ### Part 3: Exact Time-Ordered vs. Separable `a₂(0, 0)` and Discrepancy Counterexamples -/

private lemma integral_timeOrdered_outer (u : ℝ) :
    (∫ y in (0 : ℝ)..u,
        144 * (Real.sinh y * Real.sinh (u - y) ^ 3) *
          (-(1 / 32) * Real.sinh (4 * y - u) + (1 / 16) * Real.sinh (2 * y + u) +
            (3 / 16) * Real.sinh (2 * y - u) - (3 / 8) * y * Real.cosh u +
            (3 / 32) * Real.sinh u) +
        48 * Real.sinh (u - y) ^ 4 *
          ((1 / 32) * (12 * y - 8 * Real.sinh (2 * y) + Real.sinh (4 * y)))) =
      (1 / 512) * (2403 - 1664 * Real.cosh (2 * u) - 739 * Real.cosh (4 * u) +
          384 * u * Real.sinh (2 * u) + 228 * u * Real.sinh (4 * u) +
          4644 * u ^ 2 + 2880 * u ^ 2 * Real.cosh (2 * u) + 36 * u ^ 2 * Real.cosh (4 * u)) -
        9 * ((1 / 16) * (-3 * Real.sinh (2 * u) + 2 * u * Real.cosh (2 * u) + 4 * u)) ^ 2 := by
  let Eu := Real.exp u
  let cm8 : ℝ := -(3 / 16) * Eu ^ 4; let cm6 : ℝ := (57 / 64) * Eu ^ 2 + (87 / 64) * Eu ^ 4
  let cm40 : ℝ := -(99 / 64) - (69 / 16) * Eu ^ 2 - (81 / 64) * Eu ^ 4
  let cm41 : ℝ := (27 / 16) * Eu ^ 2 + (45 / 16) * Eu ^ 4
  let cm20 : ℝ := (75 / 64) * Eu⁻¹ ^ 2 + (153 / 32) + (81 / 32) * Eu ^ 2 - (15 / 64) * Eu ^ 4
  let cm21 : ℝ := -(81 / 16) - (45 / 4) * Eu ^ 2 - (27 / 16) * Eu ^ 4
  let c00 : ℝ := -(21 / 64) * Eu⁻¹ ^ 4 - (33 / 16) * Eu⁻¹ ^ 2 +
    (33 / 16) * Eu ^ 2 + (21 / 64) * Eu ^ 4
  let c01 : ℝ := (81 / 16) * Eu⁻¹ ^ 2 + (135 / 8) + (81 / 16) * Eu ^ 2
  let cp20 : ℝ := (15 / 64) * Eu⁻¹ ^ 4 - (81 / 32) * Eu⁻¹ ^ 2 - (153 / 32) - (75 / 64) * Eu ^ 2
  let cp21 : ℝ := -(27 / 16) * Eu⁻¹ ^ 4 - (45 / 4) * Eu⁻¹ ^ 2 - (81 / 16)
  let cp40 : ℝ := (81 / 64) * Eu⁻¹ ^ 4 + (69 / 16) * Eu⁻¹ ^ 2 + (99 / 64)
  let cp41 : ℝ := (45 / 16) * Eu⁻¹ ^ 4 + (27 / 16) * Eu⁻¹ ^ 2
  let cp6 : ℝ := -(87 / 64) * Eu⁻¹ ^ 4 - (57 / 64) * Eu⁻¹ ^ 2; let cp8 : ℝ := (3 / 16) * Eu⁻¹ ^ 4
  let G1 : ℝ → ℝ := fun y ↦ cm8 * Real.exp (-8 * y) + cm6 * Real.exp (-6 * y) +
    (cm40 + cm41 * y) * Real.exp (-4 * y) + (cm20 + cm21 * y) * Real.exp (-2 * y) + (c00 + c01 * y)
  let G2 : ℝ → ℝ := fun y ↦ (cp20 + cp21 * y) * Real.exp (2 * y) +
    (cp40 + cp41 * y) * Real.exp (4 * y) + cp6 * Real.exp (6 * y) + cp8 * Real.exp (8 * y)
  have he2 (x : ℝ) : Real.exp (2 * x) = Real.exp x ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have he4 (x : ℝ) : Real.exp (4 * x) = Real.exp x ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  have he6 (x : ℝ) : Real.exp (6 * x) = Real.exp x ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have he8 (x : ℝ) : Real.exp (8 * x) = Real.exp x ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  have hpt : ∀ y : ℝ,
      144 * (Real.sinh y * Real.sinh (u - y) ^ 3) *
        (-(1 / 32) * Real.sinh (4 * y - u) + (1 / 16) * Real.sinh (2 * y + u) +
          (3 / 16) * Real.sinh (2 * y - u) - (3 / 8) * y * Real.cosh u + (3 / 32) * Real.sinh u) +
      48 * Real.sinh (u - y) ^ 4 *
        ((1 / 32) * (12 * y - 8 * Real.sinh (2 * y) + Real.sinh (4 * y))) =
      G1 y + G2 y := fun y ↦ by
    dsimp only [G1, G2, cm8, cm6, cm40, cm41, cm20, cm21, c00, c01,
      cp20, cp21, cp40, cp41, cp6, cp8, Eu]
    simp only [Real.sinh_eq, Real.cosh_eq, neg_mul, Real.exp_sub, Real.exp_add, Real.exp_neg,
      he2, he4, he6, he8]
    field_simp [Real.exp_ne_zero y, Real.exp_ne_zero u]; ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add
      ((by dsimp only [G1]; fun_prop : Continuous G1).intervalIntegrable 0 u)
      ((by dsimp only [G2]; fun_prop : Continuous G2).intervalIntegrable 0 u)]
  dsimp only [G1, G2]
  rw [integral_add5 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop),
    integral_add4 (f₄ := fun y ↦ cp8 * Real.exp (8 * y)) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_exp_mul (by norm_num : (-8 : ℝ) ≠ 0), integral_exp_mul (by norm_num : (-6 : ℝ) ≠ 0),
    integral_affine_mul_exp cm40 cm41 (by norm_num : (-4 : ℝ) ≠ 0),
    integral_affine_mul_exp cm20 cm21 (by norm_num : (-2 : ℝ) ≠ 0), integral_affine_zero c00 c01,
    integral_affine_mul_exp cp20 cp21 (by norm_num : (2 : ℝ) ≠ 0),
    integral_affine_mul_exp cp40 cp41 (by norm_num : (4 : ℝ) ≠ 0),
    integral_exp_mul (by norm_num : (6 : ℝ) ≠ 0), integral_exp_mul (by norm_num : (8 : ℝ) ≠ 0)]
  dsimp only [cm8, cm6, cm40, cm41, cm20, cm21, c00, c01, cp20, cp21, cp40, cp41, cp6, cp8, Eu]
  simp only [Real.sinh_eq, Real.cosh_eq, neg_mul, Real.exp_neg, he2, he4, he6, he8]
  field_simp [Real.exp_ne_zero u]; ring

/-- Exact 8-term hyperbolic closed form of the true time-ordered second perturbative coefficient
`firstSeriesCoeffTwoZero` at zero endpoints. -/
theorem firstSeriesCoeffTwoZero_eq {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : 0 < ω) (hħ : ħ ≠ 0) (hτ : τ_a < τ_b) :
    let u := ω * (τ_b - τ_a)
    firstSeriesCoeffTwoZero m ω ħ τ_a τ_b =
      ħ ^ 4 / (512 * m ^ 4 * ω ^ 6 * Real.sinh u ^ 4) *
        (2403 - 1664 * Real.cosh (2 * u) - 739 * Real.cosh (4 * u) +
          384 * u * Real.sinh (2 * u) + 228 * u * Real.sinh (4 * u) +
          4644 * u ^ 2 + 2880 * u ^ 2 * Real.cosh (2 * u) + 36 * u ^ 2 * Real.cosh (4 * u)) := by
  intro u; have hu : 0 < u := mul_pos hω (sub_pos.mpr hτ)
  have hsh : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
  let D : ℝ := m * ω * ħ * Real.sinh u
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hm hω.ne') hħ) hsh
  let W : ℝ → ℝ → ℝ := fun y₁ y₂ ↦
    wickTwoPoly (Real.sinh y₁ * Real.sinh (u - y₁)) (Real.sinh y₂ * Real.sinh (u - y₂))
      (Real.sinh (min y₁ y₂) * Real.sinh (u - max y₁ y₂))
  have hscale : firstSeriesCoeffTwoZero m ω ħ τ_a τ_b =
      (ħ ^ 8 / (D ^ 4 * ω ^ 2)) * ∫ y₁ in (0 : ℝ)..u, ∫ y₂ in (0 : ℝ)..u, W y₁ y₂ := by
    rw [firstSeriesCoeffTwoZero_def]
    have hpt : ∀ τ₁ τ₂ : ℝ, ħ ^ 8 * wickTwoPoly (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
        (euclideanGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (euclideanGreenKernel m ω ħ τ_a τ_b τ₁ τ₂) =
        (ħ ^ 8 / D ^ 4) * W (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) := fun τ₁ τ₂ ↦ by
      have hmin : min (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) = ω * (min τ₁ τ₂ - τ_a) := by
        rcases le_total τ₁ τ₂ with h | h <;> simp [h, mul_le_mul_of_nonneg_left, hω.le]
      have hmax : u - max (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) = ω * (τ_b - max τ₁ τ₂) := by
        rcases le_total τ₁ τ₂ with h | h
        · rw [max_eq_right h, max_eq_right (by nlinarith)]; dsimp only [u]; ring
        · rw [max_eq_left h, max_eq_left (by nlinarith)]; dsimp only [u]; ring
      dsimp only [W]; rw [hmin, hmax,
        show u - ω * (τ₁ - τ_a) = ω * (τ_b - τ₁) by dsimp only [u]; ring,
        show u - ω * (τ₂ - τ_a) = ω * (τ_b - τ₂) by dsimp only [u]; ring]
      simp only [wickTwoPoly_def, euclideanGreenKernel_def, min_self, max_self]
      rw [show m * ω * ħ * Real.sinh (ω * (τ_b - τ_a)) = D from rfl]; field_simp [hD]
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [double_integral_affine_scale hω.ne' W]; field_simp [hω.ne', hD]; ring
  let a1 : ℝ → ℝ := fun y ↦ Real.sinh y * Real.sinh (u - y)
  let p1 : ℝ → ℝ := fun y ↦ Real.sinh y * Real.sinh (u - y) ^ 3
  let q1 : ℝ → ℝ := fun y ↦ Real.sinh y ^ 3 * Real.sinh (u - y)
  let r1 : ℝ → ℝ := fun y ↦ Real.sinh (u - y) ^ 4; let s1 : ℝ → ℝ := fun y ↦ Real.sinh y ^ 4
  have hsplit : ∀ y₁ ∈ uIcc (0 : ℝ) u, (∫ y₂ in (0 : ℝ)..u, W y₁ y₂) =
      (9 * (a1 y₁ ^ 2 * ∫ y₂ in (0 : ℝ)..y₁, a1 y₂ ^ 2) +
        72 * (p1 y₁ * ∫ y₂ in (0 : ℝ)..y₁, q1 y₂) + 24 * (r1 y₁ * ∫ y₂ in (0 : ℝ)..y₁, s1 y₂)) +
      (9 * (a1 y₁ ^ 2 * ∫ y₂ in y₁..u, a1 y₂ ^ 2) +
        72 * (q1 y₁ * ∫ y₂ in y₁..u, p1 y₂) + 24 * (s1 y₁ * ∫ y₂ in y₁..u, r1 y₂)) := by
    intro y₁ hy₁; rw [Set.uIcc_of_le hu.le] at hy₁
    have hWc : Continuous (fun y₂ ↦ W y₁ y₂) := by
      dsimp only [W]; simp only [wickTwoPoly_def]; fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hWc.intervalIntegrable 0 y₁) (hWc.intervalIntegrable y₁ u)]
    congr 1
    · rw [intervalIntegral.integral_congr (g := fun y₂ ↦ (9 * a1 y₁ ^ 2) * a1 y₂ ^ 2 +
            (72 * p1 y₁) * q1 y₂ + (24 * r1 y₁) * s1 y₂) fun y₂ hy₂ ↦ by
          rw [Set.uIcc_of_le hy₁.1] at hy₂; dsimp only [W, a1, p1, q1, r1, s1]
          rw [wickTwoPoly_def, min_eq_right hy₂.2, max_eq_left hy₂.2]; ring,
        integral_add3 (by dsimp only [a1]; fun_prop) (by dsimp only [p1, q1]; fun_prop)
          (by dsimp only [r1, s1]; fun_prop)]
      simp_rw [intervalIntegral.integral_const_mul]; ring
    · rw [intervalIntegral.integral_congr (g := fun y₂ ↦ (9 * a1 y₁ ^ 2) * a1 y₂ ^ 2 +
            (72 * q1 y₁) * p1 y₂ + (24 * s1 y₁) * r1 y₂) fun y₂ hy₂ ↦ by
          rw [Set.uIcc_of_le hy₁.2] at hy₂; dsimp only [W, a1, p1, q1, r1, s1]
          rw [wickTwoPoly_def, min_eq_left hy₂.1, max_eq_right hy₂.1]; ring,
        integral_add3 (by dsimp only [a1]; fun_prop) (by dsimp only [p1, q1]; fun_prop)
          (by dsimp only [r1, s1]; fun_prop)]
      simp_rw [intervalIntegral.integral_const_mul]; ring
  have hpc : ∀ (f : ℝ → ℝ), Continuous f → Continuous (fun y₁ ↦ ∫ y₂ in (0 : ℝ)..y₁, f y₂) :=
    fun f hf ↦ intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (_ : ℝ) y₂ ↦ f y₂) (hf.comp continuous_snd) continuous_id
  have hpl : ∀ (f : ℝ → ℝ), Continuous f → Continuous (fun y₁ ↦ ∫ y₂ in y₁..u, f y₂) :=
    fun f hf ↦ (continuous_const.fun_sub (hpc f hf)).congr fun y₁ ↦ by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 y₁) (hf.intervalIntegrable (μ := volume) y₁ u)
      linarith
  have ha1c : Continuous (fun y ↦ a1 y ^ 2) := by dsimp only [a1]; fun_prop
  have hp1c : Continuous p1 := by dsimp only [p1]; fun_prop
  have hq1c : Continuous q1 := by dsimp only [q1]; fun_prop
  have hr1c : Continuous r1 := by dsimp only [r1]; fun_prop
  have hs1c : Continuous s1 := by dsimp only [s1]; fun_prop
  have hcal := ha1c.fun_mul (hpc _ ha1c); have hcpl := hp1c.fun_mul (hpc _ hq1c)
  have hcrl := hr1c.fun_mul (hpc _ hs1c)
  have hI22_sq : (∫ y₁ in (0 : ℝ)..u, a1 y₁ ^ 2 * ∫ y₂ in (0 : ℝ)..y₁, a1 y₂ ^ 2) =
      (1 / 2) * (∫ y in (0 : ℝ)..u, a1 y ^ 2) ^ 2 := by
    let P : ℝ → ℝ := fun y ↦ ∫ t in (0 : ℝ)..y, a1 t ^ 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ (1 / 2) * P t ^ 2)
      (fun y _ ↦ by
        convert ((intervalIntegral.integral_hasDerivAt_right (ha1c.intervalIntegrable 0 y)
          (ha1c.stronglyMeasurableAtFilter _ _) ha1c.continuousAt).pow 2).const_mul (1 / 2)
          using 1; ring) (hcal.intervalIntegrable 0 u)]
    simp only [P, intervalIntegral.integral_same, zero_pow two_ne_zero, mul_zero, sub_zero]
  have hW_int : (∫ y₁ in (0 : ℝ)..u, ∫ y₂ in (0 : ℝ)..u, W y₁ y₂) =
      9 * (∫ y in (0 : ℝ)..u, a1 y ^ 2) ^ 2 + ∫ y₁ in (0 : ℝ)..u,
        (144 * p1 y₁ * (∫ y₂ in (0 : ℝ)..y₁, q1 y₂) +
          48 * r1 y₁ * (∫ y₂ in (0 : ℝ)..y₁, s1 y₂)) := by
    rw [intervalIntegral.integral_congr hsplit, intervalIntegral.integral_add
        ((((hcal.const_mul 9).fun_add (hcpl.const_mul 72)).fun_add (hcrl.const_mul 24)
          ).intervalIntegrable 0 u)
        (((((ha1c.fun_mul (hpl _ ha1c)).const_mul 9).fun_add
          ((hq1c.fun_mul (hpl _ hp1c)).const_mul 72)).fun_add
          ((hs1c.fun_mul (hpl _ hr1c)).const_mul 24)).intervalIntegrable 0 u),
      integral_add3 (hcal.const_mul 9) (hcpl.const_mul 72) (hcrl.const_mul 24),
      integral_add3 ((ha1c.fun_mul (hpl _ ha1c)).const_mul 9)
        ((hq1c.fun_mul (hpl _ hp1c)).const_mul 72) ((hs1c.fun_mul (hpl _ hr1c)).const_mul 24)]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [double_integral_upper_eq_lower hu.le ha1c.continuousOn ha1c.continuousOn,
      double_integral_upper_eq_lower hu.le hp1c.continuousOn hq1c.continuousOn,
      double_integral_upper_eq_lower hu.le hr1c.continuousOn hs1c.continuousOn, hI22_sq,
      intervalIntegral.integral_add
        (by simpa [mul_assoc] using (hcpl.const_mul 144).intervalIntegrable 0 u)
        (by simpa [mul_assoc] using (hcrl.const_mul 48).intervalIntegrable 0 u)]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring
  have hO := (intervalIntegral.integral_congr (a := (0 : ℝ)) (b := u) fun y₁ _ ↦ by
    dsimp only [p1, q1, r1, s1]
    rw [integral_sinh_cube_mul_sinh_sub_indef u y₁, integral_sinh_pow_four_indef y₁] :
    (∫ y₁ in (0 : ℝ)..u, (144 * p1 y₁ * (∫ y₂ in (0 : ℝ)..y₁, q1 y₂) +
      48 * r1 y₁ * (∫ y₂ in (0 : ℝ)..y₁, s1 y₂))) = _).trans (integral_timeOrdered_outer u)
  rw [hscale, hW_int, hO, show (∫ y in (0 : ℝ)..u, a1 y ^ 2) =
      (1 / 16) * (-3 * Real.sinh (2 * u) + 2 * u * Real.cosh (2 * u) + 4 * u) by
      rw [show (fun y ↦ a1 y ^ 2) = fun y ↦ Real.sinh y ^ 2 * Real.sinh (u - y) ^ 2 by
        ext y; dsimp only [a1]; ring, integral_sinh_sq_mul_sinh_sub_sq]]
  dsimp only [D]; field_simp [hm, hω.ne', hħ, hsh]; ring

/-- Non-time-ordered separable Green's function kernel obtained by symmetrizing
`sinh(ω(τ_b - τ)) sinh(ω(σ - τ_a))` without time ordering. -/
noncomputable def separableGreenKernel (m ω ħ τ_a τ_b τ σ : ℝ) : ℝ :=
  (Real.sinh (ω * (τ_b - τ)) * Real.sinh (ω * (σ - τ_a)) +
    Real.sinh (ω * (τ_b - σ)) * Real.sinh (ω * (τ - τ_a))) /
    (2 * m * ω * ħ * Real.sinh (ω * (τ_b - τ_a)))

/-- Definitional expansion of `separableGreenKernel`. -/
theorem separableGreenKernel_def (m ω ħ τ_a τ_b τ σ : ℝ) :
    separableGreenKernel m ω ħ τ_a τ_b τ σ =
      (Real.sinh (ω * (τ_b - τ)) * Real.sinh (ω * (σ - τ_a)) +
        Real.sinh (ω * (τ_b - σ)) * Real.sinh (ω * (τ - τ_a))) /
        (2 * m * ω * ħ * Real.sinh (ω * (τ_b - τ_a))) := by rfl

/-- Symmetry of the separable kernel. -/
theorem separableGreenKernel_symm (m ω ħ τ_a τ_b τ σ : ℝ) :
    separableGreenKernel m ω ħ τ_a τ_b τ σ = separableGreenKernel m ω ħ τ_a τ_b σ τ := by
  simp only [separableGreenKernel_def]; ring

/-- On the diagonal `σ = τ`, `separableGreenKernel` agrees with `euclideanGreenKernel`. -/
theorem separableGreenKernel_diag (m ω ħ τ_a τ_b τ : ℝ) :
    separableGreenKernel m ω ħ τ_a τ_b τ τ = euclideanGreenKernel m ω ħ τ_a τ_b τ τ := by
  simp only [separableGreenKernel_def, euclideanGreenKernel_def, min_self, max_self]; ring

/-- Exact off-diagonal excess of the non-time-ordered separable kernel over the true time-ordered
Green's function: `G_sep(τ, σ) - G₂(τ, σ) = sinh(ω |τ - σ|) / (2 m ω ħ)`. -/
theorem separableGreenKernel_sub_euclideanGreenKernel {m ω ħ τ_a τ_b : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (hτ : τ_a ≤ τ_b) {τ σ : ℝ}
    (hτ_mem : τ ∈ Icc τ_a τ_b) (hσ_mem : σ ∈ Icc τ_a τ_b) :
    separableGreenKernel m ω ħ τ_a τ_b τ σ - euclideanGreenKernel m ω ħ τ_a τ_b τ σ =
      Real.sinh (ω * |τ - σ|) / (2 * m * ω * ħ) := by
  rcases hτ.eq_or_lt with rfl | hlt
  · have h1 : τ = τ_a := le_antisymm hτ_mem.2 hτ_mem.1
    have h2 : σ = τ_a := le_antisymm hσ_mem.2 hσ_mem.1
    subst h1; subst h2; simp [separableGreenKernel_def, euclideanGreenKernel_def]
  · have hsh : Real.sinh (ω * (τ_b - τ_a)) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (mul_pos hω (sub_pos.mpr hlt))).ne'
    have hid : ∀ x y : ℝ, Real.sinh (ω * (τ_b - y)) * Real.sinh (ω * (x - τ_a)) -
        Real.sinh (ω * (τ_b - x)) * Real.sinh (ω * (y - τ_a)) =
        Real.sinh (ω * (τ_b - τ_a)) * Real.sinh (ω * (x - y)) := fun x y ↦ by
      simp only [Real.sinh_eq, mul_sub, Real.exp_sub, Real.exp_neg]
      field_simp [Real.exp_ne_zero (ω * τ_a), Real.exp_ne_zero (ω * τ_b),
        Real.exp_ne_zero (ω * x), Real.exp_ne_zero (ω * y)]; ring
    rcases le_total σ τ with hle | hle
    · rw [euclideanGreenKernel_of_le m ω ħ τ_a τ_b hle, separableGreenKernel_def,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      have h := hid τ σ; field_simp [hm.ne', hω.ne', hħ.ne', hsh]; linarith
    · rw [euclideanGreenKernel_of_ge m ω ħ τ_a τ_b hle, separableGreenKernel_def,
        abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have h := hid σ τ; field_simp [hm.ne', hω.ne', hħ.ne', hsh]; linarith

/-- Second-order zero-endpoint Wick integral evaluated with `separableGreenKernel`. -/
noncomputable def separableCoeffTwoZero (m ω ħ τ_a τ_b : ℝ) : ℝ :=
  ∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b,
    ħ ^ 8 * wickTwoPoly (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
      (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₂)

/-- Definitional expansion of `separableCoeffTwoZero`. -/
theorem separableCoeffTwoZero_def (m ω ħ τ_a τ_b : ℝ) :
    separableCoeffTwoZero m ω ħ τ_a τ_b =
      ∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b,
        ħ ^ 8 * wickTwoPoly (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
          (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₂) :=
  by rfl

/-- Third-order zero-endpoint Wick integral evaluated with `separableGreenKernel`. -/
noncomputable def separableCoeffThreeZero (m ω ħ τ_a τ_b : ℝ) : ℝ :=
  ∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b, ∫ τ₃ in τ_a..τ_b,
    ħ ^ 12 * wickThreePoly (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
      (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (separableGreenKernel m ω ħ τ_a τ_b τ₃ τ₃)
      (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₂) (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₃)
      (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₃)

/-- Definitional expansion of `separableCoeffThreeZero`. -/
theorem separableCoeffThreeZero_def (m ω ħ τ_a τ_b : ℝ) :
    separableCoeffThreeZero m ω ħ τ_a τ_b =
      ∫ τ₁ in τ_a..τ_b, ∫ τ₂ in τ_a..τ_b, ∫ τ₃ in τ_a..τ_b,
        ħ ^ 12 * wickThreePoly (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
          (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (separableGreenKernel m ω ħ τ_a τ_b τ₃ τ₃)
          (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₂) (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₃)
          (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₃) := by rfl

/-- Exact closed-form evaluation of `separableCoeffTwoZero` with the corrected middle-term
factor `72`. -/
theorem separableCoeffTwoZero_eq {m ω ħ τ_a τ_b : ℝ}
    (hm : m ≠ 0) (hω : ω ≠ 0) (hħ : ħ ≠ 0) (hsinh : Real.sinh (ω * (τ_b - τ_a)) ≠ 0) :
    let u := ω * (τ_b - τ_a)
    separableCoeffTwoZero m ω ħ τ_a τ_b =
      3 * ħ ^ 4 / (1024 * m ^ 4 * ω ^ 6 * Real.sinh u ^ 4) *
        ((12 * u - 8 * Real.sinh (2 * u) + Real.sinh (4 * u)) ^ 2 +
          72 * (4 * u - 3 * Real.sinh (2 * u) + 2 * u * Real.cosh (2 * u)) ^ 2 +
          16 * (9 * Real.sinh u + Real.sinh (3 * u) - 12 * u * Real.cosh u) ^ 2) := by
  intro u; let D : ℝ := m * ω * ħ * Real.sinh u
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hm hω) hħ) hsinh
  let S : ℝ → ℝ := fun y ↦ Real.sinh y; let T : ℝ → ℝ := fun y ↦ Real.sinh (u - y)
  let I40 : ℝ := ∫ y in (0 : ℝ)..u, S y ^ 4; let I31 : ℝ := ∫ y in (0 : ℝ)..u, S y ^ 3 * T y
  let I22 : ℝ := ∫ y in (0 : ℝ)..u, S y ^ 2 * T y ^ 2
  have hI40s : (∫ y in (0 : ℝ)..u, T y ^ 4) = I40 := by
    dsimp only [T, I40, S]; rw [integral_sinh_sub_pow_four, integral_sinh_pow_four_indef]
  have hI31s : (∫ y in (0 : ℝ)..u, T y ^ 3 * S y) = I31 := by
    dsimp only [T, I31, S]; rw [integral_sinh_sub_cube_mul_sinh, integral_sinh_cube_mul_sinh_sub]
  have hSc : Continuous S := by dsimp only [S]; fun_prop
  have hTc : Continuous T := by dsimp only [T]; fun_prop
  let W : ℝ → ℝ → ℝ := fun y₁ y₂ ↦
    wickTwoPoly (S y₁ * T y₁) (S y₂ * T y₂) ((T y₁ * S y₂ + T y₂ * S y₁) / 2)
  have hscale : separableCoeffTwoZero m ω ħ τ_a τ_b =
      (ħ ^ 8 / (D ^ 4 * ω ^ 2)) * ∫ y₁ in (0 : ℝ)..u, ∫ y₂ in (0 : ℝ)..u, W y₁ y₂ := by
    rw [separableCoeffTwoZero_def]
    have hpt : ∀ τ₁ τ₂ : ℝ, ħ ^ 8 * wickTwoPoly (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₁)
        (separableGreenKernel m ω ħ τ_a τ_b τ₂ τ₂) (separableGreenKernel m ω ħ τ_a τ_b τ₁ τ₂) =
        (ħ ^ 8 / D ^ 4) * W (ω * (τ₁ - τ_a)) (ω * (τ₂ - τ_a)) := fun τ₁ τ₂ ↦ by
      dsimp only [W, S, T]; rw [show u - ω * (τ₁ - τ_a) = ω * (τ_b - τ₁) by dsimp only [u]; ring,
        show u - ω * (τ₂ - τ_a) = ω * (τ_b - τ₂) by dsimp only [u]; ring]
      simp only [wickTwoPoly_def, separableGreenKernel_def]
      rw [show 2 * m * ω * ħ * Real.sinh (ω * (τ_b - τ_a)) = 2 * D by dsimp only [D, u]; ring]
      field_simp [hD]; ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
    rw [double_integral_affine_scale hω W]; field_simp [hω, hD]; ring
  have hinner_W (y₁ : ℝ) : (∫ y₂ in (0 : ℝ)..u, W y₁ y₂) =
      ((3 / 2) * I40) * T y₁ ^ 4 + ((3 / 2) * I40) * S y₁ ^ 4 + (24 * I31) * (T y₁ ^ 3 * S y₁) +
        (24 * I31) * (S y₁ ^ 3 * T y₁) + (54 * I22) * (S y₁ ^ 2 * T y₁ ^ 2) := by
    rw [show (fun y₂ ↦ W y₁ y₂) = fun y₂ ↦ ((3 / 2) * T y₁ ^ 4) * S y₂ ^ 4 +
          ((3 / 2) * S y₁ ^ 4) * T y₂ ^ 4 + (24 * (S y₁ * T y₁ ^ 3)) * (S y₂ ^ 3 * T y₂) +
          (24 * (S y₁ ^ 3 * T y₁)) * (T y₂ ^ 3 * S y₂) +
          (54 * (S y₁ ^ 2 * T y₁ ^ 2)) * (S y₂ ^ 2 * T y₂ ^ 2) by
        ext y₂; dsimp only [W]; rw [wickTwoPoly_def]; ring,
      integral_add5 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
    simp_rw [intervalIntegral.integral_const_mul, hI40s, hI31s]; dsimp only [I40, I31, I22]; ring
  have hdouble_W : (∫ y₁ in (0 : ℝ)..u, ∫ y₂ in (0 : ℝ)..u, W y₁ y₂) =
      3 * I40 ^ 2 + 48 * I31 ^ 2 + 54 * I22 ^ 2 := by
    simp_rw [hinner_W]
    rw [integral_add5 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)]
    simp_rw [intervalIntegral.integral_const_mul, hI40s, hI31s]; dsimp only [I40, I31, I22]; ring
  rw [hscale, hdouble_W]; dsimp only [I40, I31, I22, S, T, D]
  rw [integral_sinh_pow_four_indef u, integral_sinh_cube_mul_sinh_sub u,
    integral_sinh_sq_mul_sinh_sub_sq u]; field_simp [hm, hω, hħ, hsinh]; ring

private lemma euclideanGreenKernel_pos_bounds {m ω ħ τ_a τ_b : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (hτ : τ_a < τ_b) :
    (∀ τ ∈ Icc τ_a τ_b, ∀ σ ∈ Icc τ_a τ_b, 0 ≤ euclideanGreenKernel m ω ħ τ_a τ_b τ σ ∧
      euclideanGreenKernel m ω ħ τ_a τ_b τ σ ≤ separableGreenKernel m ω ħ τ_a τ_b τ σ) ∧
    (∀ τ ∈ Ioo τ_a τ_b, ∀ σ ∈ Ioo τ_a τ_b, 0 < euclideanGreenKernel m ω ħ τ_a τ_b τ σ) ∧
    (∀ τ ∈ Icc τ_a τ_b, ∀ σ ∈ Icc τ_a τ_b, τ ≠ σ →
      euclideanGreenKernel m ω ħ τ_a τ_b τ σ < separableGreenKernel m ω ħ τ_a τ_b τ σ) := by
  have hsh : 0 < Real.sinh (ω * (τ_b - τ_a)) := Real.sinh_pos_iff.mpr (mul_pos hω (sub_pos.mpr hτ))
  refine ⟨fun τ hτm σ hσm ↦ ⟨by
      rw [euclideanGreenKernel_def]
      exact div_nonneg (mul_nonneg
        (Real.sinh_nonneg_iff.mpr (mul_nonneg hω.le (sub_nonneg.mpr (le_min hτm.1 hσm.1))))
        (Real.sinh_nonneg_iff.mpr (mul_nonneg hω.le (sub_nonneg.mpr (max_le hτm.2 hσm.2)))))
        (by positivity), by
      have hd := separableGreenKernel_sub_euclideanGreenKernel hm hω hħ hτ.le hτm hσm
      have hnn : 0 ≤ Real.sinh (ω * |τ - σ|) / (2 * m * ω * ħ) :=
        div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hω.le (abs_nonneg _))) (by positivity)
      linarith⟩,
    fun τ hτm σ hσm ↦ by
      rw [euclideanGreenKernel_def]
      exact div_pos (mul_pos (Real.sinh_pos_iff.mpr (mul_pos hω (sub_pos.mpr (lt_min hτm.1 hσm.1))))
        (Real.sinh_pos_iff.mpr (mul_pos hω (sub_pos.mpr (max_lt hτm.2 hσm.2))))) (by positivity),
    fun τ hτm σ hσm hne ↦ by
      have hd := separableGreenKernel_sub_euclideanGreenKernel hm hω hħ hτ.le hτm hσm
      have hp : 0 < Real.sinh (ω * |τ - σ|) / (2 * m * ω * ħ) :=
        div_pos (Real.sinh_pos_iff.mpr (mul_pos hω (abs_pos.mpr (sub_ne_zero.mpr hne))))
          (by positivity)
      linarith⟩

private lemma wickTwoPoly_mono {d₁ d₂ a b : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (ha : 0 ≤ a)
    (hab : a ≤ b) : wickTwoPoly d₁ d₂ a ≤ wickTwoPoly d₁ d₂ b := by
  rw [wickTwoPoly_def, wickTwoPoly_def]; have hb : 0 ≤ b := le_trans ha hab; gcongr

private lemma wickTwoPoly_lt {d₁ d₂ a b : ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (ha : 0 < a)
    (hab : a < b) : wickTwoPoly d₁ d₂ a < wickTwoPoly d₁ d₂ b := by
  rw [wickTwoPoly_def, wickTwoPoly_def]
  linarith [show 72 * d₁ * d₂ * a ^ 2 ≤ 72 * d₁ * d₂ * b ^ 2 by gcongr,
    show 24 * a ^ 4 < 24 * b ^ 4 by gcongr]

private lemma wickThreePoly_mono {d₁ d₂ d₃ a₁₂ a₁₃ a₂₃ b₁₂ b₁₃ b₂₃ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) (ha₁₂ : 0 ≤ a₁₂) (ha₁₃ : 0 ≤ a₁₃)
    (ha₂₃ : 0 ≤ a₂₃) (h₁₂ : a₁₂ ≤ b₁₂) (h₁₃ : a₁₃ ≤ b₁₃) (h₂₃ : a₂₃ ≤ b₂₃) :
    wickThreePoly d₁ d₂ d₃ a₁₂ a₁₃ a₂₃ ≤ wickThreePoly d₁ d₂ d₃ b₁₂ b₁₃ b₂₃ := by
  rw [wickThreePoly_def, wickThreePoly_def]
  have hb₁₂ := le_trans ha₁₂ h₁₂; have hb₁₃ := le_trans ha₁₃ h₁₃; have hb₂₃ := le_trans ha₂₃ h₂₃
  gcongr

private lemma wickThreePoly_lt {d₁ d₂ d₃ a₁₂ a₁₃ a₂₃ b₁₂ b₁₃ b₂₃ : ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃)
    (ha₂₃ : 0 < a₂₃) (h₁₂ : a₁₂ < b₁₂) (h₁₃ : a₁₃ < b₁₃) (h₂₃ : a₂₃ < b₂₃) :
    wickThreePoly d₁ d₂ d₃ a₁₂ a₁₃ a₂₃ < wickThreePoly d₁ d₂ d₃ b₁₂ b₁₃ b₂₃ := by
  have hb₁₂ := (lt_trans ha₁₂ h₁₂).le; have hb₁₃ := (lt_trans ha₁₃ h₁₃).le
  have hb₂₃ := (lt_trans ha₂₃ h₂₃).le
  have hm : wickThreePoly d₁ d₂ d₃ a₁₂ a₁₃ a₂₃ - 1728 * a₁₂ ^ 2 * a₁₃ ^ 2 * a₂₃ ^ 2 ≤
      wickThreePoly d₁ d₂ d₃ b₁₂ b₁₃ b₂₃ - 1728 * b₁₂ ^ 2 * b₁₃ ^ 2 * b₂₃ ^ 2 := by
    simp only [wickThreePoly_def, add_sub_cancel_right]; gcongr
  linarith [show 1728 * a₁₂ ^ 2 * a₁₃ ^ 2 * a₂₃ ^ 2 < 1728 * b₁₂ ^ 2 * b₁₃ ^ 2 * b₂₃ ^ 2 by gcongr]

private lemma intervalIntegral_lt_of_continuous_uncurry {τ_a τ_b : ℝ} (hτ : τ_a < τ_b)
    {f g : ℝ → ℝ → ℝ} (hf_c : Continuous f.uncurry) (hg_c : Continuous g.uncurry)
    (hle : ∀ x ∈ Icc τ_a τ_b, ∀ y ∈ Icc τ_a τ_b, f x y ≤ g x y)
    (hlt : ∃ x ∈ Icc τ_a τ_b, ∃ y ∈ Icc τ_a τ_b, f x y < g x y) :
    (∫ x in τ_a..τ_b, ∫ y in τ_a..τ_b, f x y) < ∫ x in τ_a..τ_b, ∫ y in τ_a..τ_b, g x y := by
  rcases hlt with ⟨x₀, hx₀, y₀, hy₀, hxy⟩
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hτ
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_c τ_a τ_b
      ).continuousOn
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_c τ_a τ_b
      ).continuousOn
    (fun x hx ↦ intervalIntegral.integral_mono_on hτ.le
      ((hf_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable τ_a τ_b)
      ((hg_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable τ_a τ_b)
      fun y hy ↦ hle x ⟨hx.1.le, hx.2⟩ y hy)
    ⟨x₀, hx₀, intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hτ
      (hf_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hg_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun y hy ↦ hle x₀ hx₀ y ⟨hy.1.le, hy.2⟩) ⟨y₀, hy₀, hxy⟩⟩

/-- Strict domination of the true time-ordered second coefficient by the separable coefficient for
all positive parameters and `τ_a < τ_b`. -/
theorem firstSeriesCoeffTwoZero_lt_separableCoeffTwoZero {m ω ħ τ_a τ_b : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (hτ : τ_a < τ_b) :
    firstSeriesCoeffTwoZero m ω ħ τ_a τ_b < separableCoeffTwoZero m ω ħ τ_a τ_b := by
  rw [firstSeriesCoeffTwoZero_def, separableCoeffTwoZero_def]
  obtain ⟨hnn_le, hpos, hlt_ne⟩ := euclideanGreenKernel_pos_bounds hm hω hħ hτ
  let c₁ : ℝ := (2 * τ_a + τ_b) / 3; let c₂ : ℝ := (τ_a + 2 * τ_b) / 3
  have hc₁ : c₁ ∈ Ioo τ_a τ_b := ⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩
  have hc₂ : c₂ ∈ Ioo τ_a τ_b := ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
  have h1c : c₁ ∈ Icc τ_a τ_b := ⟨hc₁.1.le, hc₁.2.le⟩
  have h2c : c₂ ∈ Icc τ_a τ_b := ⟨hc₂.1.le, hc₂.2.le⟩
  refine intervalIntegral_lt_of_continuous_uncurry hτ
    (by simp only [wickTwoPoly_def, euclideanGreenKernel_def]; fun_prop)
    (by simp only [wickTwoPoly_def, separableGreenKernel_def]; fun_prop)
    (fun τ₁ h₁ τ₂ h₂ ↦ by
      rw [separableGreenKernel_diag, separableGreenKernel_diag]
      exact mul_le_mul_of_nonneg_left (wickTwoPoly_mono (hnn_le τ₁ h₁ τ₁ h₁).1
        (hnn_le τ₂ h₂ τ₂ h₂).1 (hnn_le τ₁ h₁ τ₂ h₂).1 (hnn_le τ₁ h₁ τ₂ h₂).2) (by positivity))
    ⟨c₁, h1c, c₂, h2c, by
      rw [separableGreenKernel_diag, separableGreenKernel_diag]
      exact mul_lt_mul_of_pos_left (wickTwoPoly_lt (hnn_le c₁ h1c c₁ h1c).1 (hnn_le c₂ h2c c₂ h2c).1
        (hpos c₁ hc₁ c₂ hc₂) (hlt_ne c₁ h1c c₂ h2c (by dsimp [c₁, c₂]; linarith))) (pow_pos hħ 8)⟩

/-- Strict domination of the true time-ordered third coefficient by the separable coefficient for
all positive parameters and `τ_a < τ_b`. -/
theorem firstSeriesCoeffThreeZero_lt_separableCoeffThreeZero {m ω ħ τ_a τ_b : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) (hτ : τ_a < τ_b) :
    firstSeriesCoeffThreeZero m ω ħ τ_a τ_b < separableCoeffThreeZero m ω ħ τ_a τ_b := by
  rw [firstSeriesCoeffThreeZero_def, separableCoeffThreeZero_def]
  obtain ⟨hnn_le, hpos, hlt_ne⟩ := euclideanGreenKernel_pos_bounds hm hω hħ hτ
  let G := euclideanGreenKernel m ω ħ τ_a τ_b; let S := separableGreenKernel m ω ħ τ_a τ_b
  let f : ℝ × ℝ → ℝ → ℝ := fun p τ₃ ↦
    ħ ^ 12 * wickThreePoly (G p.1 p.1) (G p.2 p.2) (G τ₃ τ₃) (G p.1 p.2) (G p.1 τ₃) (G p.2 τ₃)
  let g : ℝ × ℝ → ℝ → ℝ := fun p τ₃ ↦
    ħ ^ 12 * wickThreePoly (S p.1 p.1) (S p.2 p.2) (S τ₃ τ₃) (S p.1 p.2) (S p.1 τ₃) (S p.2 τ₃)
  have hf_c : Continuous f.uncurry := by
    simp only [f, wickThreePoly_def, G, euclideanGreenKernel_def]; fun_prop
  have hg_c : Continuous g.uncurry := by
    simp only [g, wickThreePoly_def, S, separableGreenKernel_def]; fun_prop
  have hle_pt : ∀ τ₁ ∈ Icc τ_a τ_b, ∀ τ₂ ∈ Icc τ_a τ_b, ∀ τ₃ ∈ Icc τ_a τ_b,
      f (τ₁, τ₂) τ₃ ≤ g (τ₁, τ₂) τ₃ := fun τ₁ h₁ τ₂ h₂ τ₃ h₃ ↦ by
    dsimp only [f, g, S, G]
    rw [separableGreenKernel_diag, separableGreenKernel_diag, separableGreenKernel_diag]
    exact mul_le_mul_of_nonneg_left (wickThreePoly_mono (hnn_le τ₁ h₁ τ₁ h₁).1
      (hnn_le τ₂ h₂ τ₂ h₂).1 (hnn_le τ₃ h₃ τ₃ h₃).1 (hnn_le τ₁ h₁ τ₂ h₂).1
      (hnn_le τ₁ h₁ τ₃ h₃).1 (hnn_le τ₂ h₂ τ₃ h₃).1 (hnn_le τ₁ h₁ τ₂ h₂).2
      (hnn_le τ₁ h₁ τ₃ h₃).2 (hnn_le τ₂ h₂ τ₃ h₃).2) (by positivity)
  let c₁ : ℝ := (3 * τ_a + τ_b) / 4; let c₂ : ℝ := (τ_a + τ_b) / 2
  let c₃ : ℝ := (τ_a + 3 * τ_b) / 4
  have hc₁ : c₁ ∈ Ioo τ_a τ_b := ⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩
  have hc₂ : c₂ ∈ Ioo τ_a τ_b := ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
  have hc₃ : c₃ ∈ Ioo τ_a τ_b := ⟨by dsimp [c₃]; linarith, by dsimp [c₃]; linarith⟩
  have h1c : c₁ ∈ Icc τ_a τ_b := Ioo_subset_Icc_self hc₁
  have h2c : c₂ ∈ Icc τ_a τ_b := Ioo_subset_Icc_self hc₂
  have h3c : c₃ ∈ Icc τ_a τ_b := Ioo_subset_Icc_self hc₃
  refine intervalIntegral_lt_of_continuous_uncurry
    (f := fun τ₁ τ₂ ↦ ∫ τ₃ in τ_a..τ_b, f (τ₁, τ₂) τ₃)
    (g := fun τ₁ τ₂ ↦ ∫ τ₃ in τ_a..τ_b, g (τ₁, τ₂) τ₃) hτ
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf_c τ_a τ_b).congr
      fun ⟨_, _⟩ ↦ rfl)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_c τ_a τ_b).congr
      fun ⟨_, _⟩ ↦ rfl)
    (fun τ₁ h₁ τ₂ h₂ ↦ intervalIntegral.integral_mono_on hτ.le
      ((hf_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable τ_a τ_b)
      ((hg_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable τ_a τ_b)
      fun τ₃ h₃ ↦ hle_pt τ₁ h₁ τ₂ h₂ τ₃ h₃)
    ⟨c₁, h1c, c₂, h2c, intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hτ
      (hf_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hg_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun τ₃ h₃ ↦ hle_pt c₁ h1c c₂ h2c τ₃ ⟨h₃.1.le, h₃.2⟩) ⟨c₃, h3c, by
        dsimp only [f, g, S, G]
        rw [separableGreenKernel_diag, separableGreenKernel_diag, separableGreenKernel_diag]
        exact mul_lt_mul_of_pos_left (wickThreePoly_lt (hnn_le c₁ h1c c₁ h1c).1
          (hnn_le c₂ h2c c₂ h2c).1 (hnn_le c₃ h3c c₃ h3c).1 (hpos c₁ hc₁ c₂ hc₂)
          (hpos c₁ hc₁ c₃ hc₃) (hpos c₂ hc₂ c₃ hc₃)
          (hlt_ne c₁ h1c c₂ h2c (by dsimp [c₁, c₂]; linarith))
          (hlt_ne c₁ h1c c₃ h3c (by dsimp [c₁, c₃]; linarith))
          (hlt_ne c₂ h2c c₃ h3c (by dsimp [c₂, c₃]; linarith))) (pow_pos hħ 12)⟩⟩

/-- Printed second-order zero-endpoint expression with the unfactored middle-term transcription
slip `(288 u - 3 sinh(2 u) + 144 u cosh(2 u))²`. -/
noncomputable def printedCoeffTwoZero (m ω ħ τ_a τ_b : ℝ) : ℝ :=
  let u := ω * (τ_b - τ_a)
  3 * ħ ^ 4 / (1024 * m ^ 4 * ω ^ 6 * Real.sinh u ^ 4) *
    ((12 * u - 8 * Real.sinh (2 * u) + Real.sinh (4 * u)) ^ 2 +
      (288 * u - 3 * Real.sinh (2 * u) + 144 * u * Real.cosh (2 * u)) ^ 2 +
      16 * (9 * Real.sinh u + Real.sinh (3 * u) - 12 * u * Real.cosh u) ^ 2)

/-- Definitional expansion of `printedCoeffTwoZero`. -/
theorem printedCoeffTwoZero_def (m ω ħ τ_a τ_b : ℝ) :
    printedCoeffTwoZero m ω ħ τ_a τ_b =
      let u := ω * (τ_b - τ_a)
      3 * ħ ^ 4 / (1024 * m ^ 4 * ω ^ 6 * Real.sinh u ^ 4) *
        ((12 * u - 8 * Real.sinh (2 * u) + Real.sinh (4 * u)) ^ 2 +
          (288 * u - 3 * Real.sinh (2 * u) + 144 * u * Real.cosh (2 * u)) ^ 2 +
          16 * (9 * Real.sinh u + Real.sinh (3 * u) - 12 * u * Real.cosh u) ^ 2) := by rfl

private lemma exp_one_pow_bounds :
    let e := Real.exp 1
    ((2718 / 1000 : ℝ) < e ∧ e < 2719 / 1000) ∧ ((1000 / 2719 : ℝ) < e⁻¹ ∧ e⁻¹ < 1000 / 2718) ∧
      ((7387 / 1000 : ℝ) < e ^ 2 ∧ e ^ 2 < 7393 / 1000) ∧
      ((135 / 1000 : ℝ) < e⁻¹ ^ 2 ∧ e⁻¹ ^ 2 < 136 / 1000) ∧
      ((20079 / 1000 : ℝ) < e ^ 3 ∧ e ^ 3 < 20102 / 1000) ∧
      ((49 / 1000 : ℝ) < e⁻¹ ^ 3 ∧ e⁻¹ ^ 3 < 50 / 1000) ∧
      ((54567 / 1000 : ℝ) < e ^ 4 ∧ e ^ 4 < 54657 / 1000) ∧
      ((18 / 1000 : ℝ) < e⁻¹ ^ 4 ∧ e⁻¹ ^ 4 < 19 / 1000) := by
  intro e
  have hlo : (2718 / 1000 : ℝ) < e := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hhi : e < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hilo : (1000 / 2719 : ℝ) < e⁻¹ := by
    simpa only [show (1000 / 2719 : ℝ) = (2719 / 1000 : ℝ)⁻¹ by norm_num] using
      inv_strictAnti₀ (by positivity) hhi
  have hihi : e⁻¹ < 1000 / 2718 := by
    simpa only [show (1000 / 2718 : ℝ) = (2718 / 1000 : ℝ)⁻¹ by norm_num] using
      inv_strictAnti₀ (by norm_num) hlo
  have he2 : (7387 / 1000 : ℝ) < e ^ 2 ∧ e ^ 2 < 7393 / 1000 :=
    ⟨by nlinarith only [hlo], by nlinarith only [hlo, hhi]⟩
  have hi2 : (135 / 1000 : ℝ) < e⁻¹ ^ 2 ∧ e⁻¹ ^ 2 < 136 / 1000 :=
    ⟨by nlinarith only [hilo], by nlinarith only [hilo, hihi]⟩
  refine ⟨⟨hlo, hhi⟩, ⟨hilo, hihi⟩, he2, hi2,
    ⟨by nlinarith only [show e ^ 3 = e ^ 2 * e by ring, he2.1, hlo],
      by nlinarith only [show e ^ 3 = e ^ 2 * e by ring, he2.1, he2.2, hlo, hhi]⟩,
    ⟨by nlinarith only [show e⁻¹ ^ 3 = e⁻¹ ^ 2 * e⁻¹ by ring, hi2.1, hilo],
      by nlinarith only [show e⁻¹ ^ 3 = e⁻¹ ^ 2 * e⁻¹ by ring, hi2.1, hi2.2, hilo, hihi]⟩,
    ⟨by nlinarith only [show e ^ 4 = (e ^ 2) ^ 2 by ring, he2.1],
      by nlinarith only [show e ^ 4 = (e ^ 2) ^ 2 by ring, he2.1, he2.2]⟩,
    ⟨by nlinarith only [show e⁻¹ ^ 4 = (e⁻¹ ^ 2) ^ 2 by ring, hi2.1],
      by nlinarith only [show e⁻¹ ^ 4 = (e⁻¹ ^ 2) ^ 2 by ring, hi2.1, hi2.2]⟩⟩

private lemma sinh1_bounds :
    (1175 / 1000 : ℝ) < Real.sinh 1 ∧ Real.sinh 1 < 1176 / 1000 ∧
      (138 / 100 : ℝ) < Real.sinh 1 ^ 2 ∧ Real.sinh 1 ^ 2 < 139 / 100 ∧
      (19 / 10 : ℝ) < Real.sinh 1 ^ 4 ∧ Real.sinh 1 ^ 4 < 192 / 100 := by
  obtain ⟨⟨hlo, hhi⟩, ⟨hilo, hihi⟩, _⟩ := exp_one_pow_bounds
  have hse : Real.sinh 1 = (Real.exp 1 - (Real.exp 1)⁻¹) / 2 := by rw [Real.sinh_eq, Real.exp_neg]
  have hsl : (1175 / 1000 : ℝ) < Real.sinh 1 := by linarith only [hse, hlo, hihi]
  have hsh : Real.sinh 1 < 1176 / 1000 := by linarith only [hse, hhi, hilo]
  have hs2l : (138 / 100 : ℝ) < Real.sinh 1 ^ 2 := by nlinarith only [hsl]
  have hs2h : Real.sinh 1 ^ 2 < 1384 / 1000 := by nlinarith only [hsl, hsh]
  exact ⟨hsl, hsh, hs2l, by linarith only [hs2h],
    by nlinarith only [show Real.sinh 1 ^ 4 = (Real.sinh 1 ^ 2) ^ 2 by ring, hs2l],
    by nlinarith only [show Real.sinh 1 ^ 4 = (Real.sinh 1 ^ 2) ^ 2 by ring, hs2h,
      sq_nonneg (Real.sinh 1)]⟩

private lemma exp_one_nat_rw :
    Real.exp 2 = Real.exp 1 ^ 2 ∧ Real.exp 3 = Real.exp 1 ^ 3 ∧ Real.exp 4 = Real.exp 1 ^ 4 :=
  ⟨by rw [← Real.exp_nat_mul]; norm_num, by rw [← Real.exp_nat_mul]; norm_num,
   by rw [← Real.exp_nat_mul]; norm_num⟩

private lemma separableCoeffTwoZero_unit_bounds :
    1 / 5 < separableCoeffTwoZero 1 1 1 0 1 ∧ separableCoeffTwoZero 1 1 1 0 1 < 1 := by
  rw [separableCoeffTwoZero_eq one_ne_zero one_ne_zero one_ne_zero
    (by simp [(Real.sinh_pos_iff.mpr one_pos).ne'])]
  simp only [sub_zero, one_pow, mul_one]
  obtain ⟨⟨hlo, hhi⟩, ⟨hilo, hihi⟩, ⟨he2l, he2h⟩, ⟨hi2l, hi2h⟩, ⟨he3l, he3h⟩, ⟨hi3l, hi3h⟩,
    ⟨he4l, he4h⟩, ⟨hi4l, hi4h⟩⟩ := exp_one_pow_bounds
  obtain ⟨_, _, _, _, hsh4l, hsh4h⟩ := sinh1_bounds
  obtain ⟨hr2, hr3, hr4⟩ := exp_one_nat_rw
  let A := 12 - 8 * Real.sinh 2 + Real.sinh 4; let B := 4 - 3 * Real.sinh 2 + 2 * Real.cosh 2
  let C := 9 * Real.sinh 1 + Real.sinh 3 - 12 * Real.cosh 1
  have hA : 10 < A ∧ A < 11 := by
    have h : A = 12 - 4 * Real.exp 1 ^ 2 + 4 * (Real.exp 1)⁻¹ ^ 2 + (1 / 2) * Real.exp 1 ^ 4 -
        (1 / 2) * (Real.exp 1)⁻¹ ^ 4 := by
      simp only [A, Real.sinh_eq, Real.exp_neg, hr2, hr4, ← inv_pow]; ring
    exact ⟨by linarith only [h, he2h, hi2l, he4l, hi4h],
      by linarith only [h, he2l, hi2h, he4h, hi4l]⟩
  have hB : 6 / 10 < B ∧ B < 7 / 10 := by
    have h : B = 4 - (1 / 2) * Real.exp 1 ^ 2 + (5 / 2) * (Real.exp 1)⁻¹ ^ 2 := by
      simp only [B, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hr2, ← inv_pow]; ring
    exact ⟨by linarith only [h, he2h, hi2l], by linarith only [h, he2l, hi2h]⟩
  have hC : 2 < C ∧ C < 22 / 10 := by
    have h : C = -(3 / 2) * Real.exp 1 - (21 / 2) * (Real.exp 1)⁻¹ + (1 / 2) * Real.exp 1 ^ 3 -
        (1 / 2) * (Real.exp 1)⁻¹ ^ 3 := by
      simp only [C, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hr3, ← inv_pow]; ring
    exact ⟨by linarith only [h, hhi, hihi, he3l, hi3h], by linarith only [h, hlo, hilo, he3h, hi3l]⟩
  have hden : 0 < 1024 * Real.sinh 1 ^ 4 := by linarith only [hsh4l]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by nlinarith only [hA.1, hB.1, hC.1, hsh4h],
    by nlinarith only [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, hsh4l]⟩

/-- Concrete discrepancy counterexample at unit parameters (`m = ω = ħ = 1`, `τ_a = 0`, `τ_b = 1`):
the printed `a₂(0, 0)` formula with the transcription slip exceeds `100`, whereas both
`separableCoeffTwoZero` and the true time-ordered `firstSeriesCoeffTwoZero` are strictly less
than `1`. -/
theorem a2_printed_transcription_counterexample :
    100 < printedCoeffTwoZero 1 1 1 0 1 ∧
      separableCoeffTwoZero 1 1 1 0 1 < 1 ∧
      firstSeriesCoeffTwoZero 1 1 1 0 1 < 1 := by
  have hsep := separableCoeffTwoZero_unit_bounds
  refine ⟨?_, hsep.2, lt_trans
    (firstSeriesCoeffTwoZero_lt_separableCoeffTwoZero one_pos one_pos one_pos one_pos) hsep.2⟩
  rw [printedCoeffTwoZero_def]; simp only [sub_zero, one_pow, mul_one]
  obtain ⟨_, _, ⟨he2l, _⟩, ⟨hi2l, _⟩, _⟩ := exp_one_pow_bounds
  obtain ⟨_, _, _, _, hsh4l, hsh4h⟩ := sinh1_bounds; obtain ⟨hr2, _⟩ := exp_one_nat_rw
  have hMl : 800 < 288 - 3 * Real.sinh 2 + 144 * Real.cosh 2 := by
    have h : 288 - 3 * Real.sinh 2 + 144 * Real.cosh 2 =
        288 + (141 / 2) * Real.exp 1 ^ 2 + (147 / 2) * (Real.exp 1)⁻¹ ^ 2 := by
      simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hr2, ← inv_pow]; ring
    linarith only [h, he2l, hi2l]
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith only [hsh4l] : 0 < 1024 * Real.sinh 1 ^ 4)]
  nlinarith only [hMl, hsh4h, sq_nonneg (12 - 8 * Real.sinh 2 + Real.sinh 4),
    sq_nonneg (9 * Real.sinh 1 + Real.sinh 3 - 12 * Real.cosh 1)]

/-- Concrete kernel-discrepancy counterexample at unit parameters (`m = ω = ħ = 1`, `τ_a = 0`,
`τ_b = 1`): the true time-ordered coefficient satisfies `a₂(0, 0) < 1 / 10`, whereas the
separable-kernel coefficient satisfies `1 / 5 < a₂_sep(0, 0)`. -/
theorem a2_timeOrdered_vs_separable_counterexample :
    firstSeriesCoeffTwoZero 1 1 1 0 1 < 1 / 10 ∧ 1 / 5 < separableCoeffTwoZero 1 1 1 0 1 := by
  refine ⟨?_, separableCoeffTwoZero_unit_bounds.1⟩
  rw [firstSeriesCoeffTwoZero_eq one_ne_zero one_pos one_ne_zero one_pos]
  simp only [sub_zero, one_pow, mul_one]
  obtain ⟨_, _, ⟨_, he2h⟩, ⟨_, hi2h⟩, _, _, ⟨he4l, _⟩, ⟨hi4l, _⟩⟩ := exp_one_pow_bounds
  obtain ⟨_, _, _, _, hsh4l, _⟩ := sinh1_bounds; obtain ⟨hr2, _, hr4⟩ := exp_one_nat_rw
  have h : 2403 - 1664 * Real.cosh 2 - 739 * Real.cosh 4 + 384 * Real.sinh 2 +
      228 * Real.sinh 4 + 4644 + 2880 * Real.cosh 2 + 36 * Real.cosh 4 =
      7047 + 800 * Real.exp 1 ^ 2 + 416 * (Real.exp 1)⁻¹ ^ 2 - (475 / 2) * Real.exp 1 ^ 4 -
        (931 / 2) * (Real.exp 1)⁻¹ ^ 4 := by
    simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hr2, hr4, ← inv_pow]; ring
  rw [one_div_mul_eq_div, div_lt_iff₀ (by linarith only [hsh4l] : 0 < 512 * Real.sinh 1 ^ 4)]
  linarith only [h, he2h, hi2h, he4l, hi4l, hsh4l]

/-- Rigorous numerical sanity bounds for the first perturbative coefficient `a₁(0, 0)` at unit
parameters (`m = ω = ħ = 1`, `τ_a = 0`, `τ_b = 1`). -/
theorem firstSeriesCoeffOne_unit_bounds :
    8 / 100 < firstSeriesCoeffOne 1 1 1 0 1 0 0 ∧
      firstSeriesCoeffOne 1 1 1 0 1 0 0 < 9 / 100 := by
  rw [firstSeriesCoeffOne_zero_endpoints one_ne_zero one_ne_zero one_ne_zero
    (by simp [(Real.sinh_pos_iff.mpr one_pos).ne'])]
  simp only [sub_zero, one_pow, mul_one]
  obtain ⟨_, _, ⟨he2l, he2h⟩, ⟨hi2l, hi2h⟩, _⟩ := exp_one_pow_bounds
  obtain ⟨_, _, hsh2l, hsh2h, _⟩ := sinh1_bounds; obtain ⟨hr2, _⟩ := exp_one_nat_rw
  have hnum : -3 * Real.sinh 2 + 2 * Real.cosh 2 + 4 =
      4 - (1 / 2) * Real.exp 1 ^ 2 + (5 / 2) * (Real.exp 1)⁻¹ ^ 2 := by
    simp only [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hr2, ← inv_pow]; ring
  have hden : 0 < 16 * Real.sinh 1 ^ 2 := by linarith only [hsh2l]
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden, div_lt_iff₀ hden]
  exact ⟨by linarith only [hnum, he2h, hi2l, hsh2h], by linarith only [hnum, he2l, hi2h, hsh2l]⟩

/-- Rigorous numerical sanity bounds for the unperturbed Euclidean harmonic kernel `K_{H_E}(0, 0)`
at unit parameters (`m = ω = ħ = 𝒯 = 1`). -/
theorem euclideanHarmonicKernel_unit_bounds :
    36 / 100 < euclideanHarmonicKernel 1 1 1 1 0 0 ∧
      euclideanHarmonicKernel 1 1 1 1 0 0 < 38 / 100 := by
  rw [euclideanHarmonicKernel_def]
  simp only [mul_one, zero_pow two_ne_zero, add_zero, zero_mul, sub_zero, mul_zero, Real.exp_zero]
  obtain ⟨hshl, hshh, _⟩ := sinh1_bounds
  have hpi_lo : (314 / 100 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d4
  have hpi_hi : Real.pi < 315 / 100 := lt_trans Real.pi_lt_d4 (by norm_num)
  have hden : 0 < 2 * Real.pi * Real.sinh 1 := by nlinarith only [hpi_lo, hshl]
  exact ⟨by rw [Real.lt_sqrt (by norm_num), lt_div_iff₀ hden]
            nlinarith only [hpi_lo, hpi_hi, hshl, hshh],
    by rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ hden]; nlinarith only [hpi_lo, hshl]⟩

end Papers.arxiv_2406_01454
