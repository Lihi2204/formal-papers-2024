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
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Regularity, Floquet, and Scaling Discrepancy Counterexamples for `arXiv:2406.06529v1`

This module formalizes concrete counterexamples on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers for the regularity, Floquet-classification, and physical-period scaling
discrepancies in `manuscript.tex` (`arXiv:2406.06529v1`), together
with their sharp repaired statements, verified under standard Lean axioms.

## Main declarations

* **Section 6, Lemma 2 (`manuscript.tex:240–245`)**:
  * `Papers.arxiv_2406_06529.erratum1a_smooth_even_one`,
    `Papers.arxiv_2406_06529.erratum1b_smooth_even_sqrt_two`,
    `Papers.arxiv_2406_06529.lemma2_part_ii_false_even_smooth`,
    `Papers.arxiv_2406_06529.erratum1c_zero_point_nonOdd`,
    `Papers.arxiv_2406_06529.odd_c4_deriv_regularizedInverseHillPotential_zero`,
    `Papers.arxiv_2406_06529.erratum1d_c3_continuous_not_differentiable`,
    `Papers.arxiv_2406_06529.lemma2_c4_differentiable_and_repaired_ii`.
* **Section 3 Floquet Classification (`manuscript.tex:123, 127`)**:
  * `Papers.arxiv_2406_06529.erratum2a_classI_pi_div_two`,
    `Papers.arxiv_2406_06529.erratum2a_classI_three_pi_div_four`,
    `Papers.arxiv_2406_06529.classIII_pos_const_neg_one`,
    `Papers.arxiv_2406_06529.negClassIIIPotential`,
    `Papers.arxiv_2406_06529.erratum2b_classIII_negative_eigenvalues`.
* **Section 4 Physical Period Scaling (`manuscript.tex:163` vs `\eqref{eq:10}`)**:
  * `Papers.arxiv_2406_06529.erratum3a_physical_scaling_period_mismatch`.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06529v1`), Section 3
  (`\label{sec:optics}`, lines 123, 127), Section 4 (`\label{sec:mathieu}`, line 163 and
  `\eqref{eq:10}`), and Section 6 (`\label{sec:soft}`, Lemma 2, lines 240–245).

## Formalization Notes

* Formalizes counterexamples and sharp repairs documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_06529

noncomputable section

open Filter Matrix MeasureTheory Set TauCeti
open scoped ContDiff Matrix.Norms.Operator Topology

/-! ### 1. Inverse Hill Regularity and Conservation Counterexamples -/

section InverseHillRegularityErrata

private theorem polyWitnessB_odd (τ : ℝ) :
    ODE.inverseHillPolyWitnessB (-τ) = -ODE.inverseHillPolyWitnessB τ := by
  simp only [ODE.inverseHillPolyWitnessB_apply]; ring

private theorem polyWitnessB_zero_only (τ : ℝ) :
    ODE.inverseHillPolyWitnessB τ = 0 → τ = 0 := by
  intro hτ
  have hfac : ODE.inverseHillPolyWitnessB τ = τ * (2 - τ ^ 2 / 6 + τ ^ 4 / 60) := by
    simp only [ODE.inverseHillPolyWitnessB_apply]; ring
  rw [hfac, mul_eq_zero] at hτ
  rcases hτ with rfl | hpos
  · rfl
  · have hsq : 0 ≤ (1 / 60 : ℝ) * (τ ^ 2 - 5) ^ 2 := by positivity
    linarith

private theorem polyWitnessB_deriv_zero :
    deriv ODE.inverseHillPolyWitnessB 0 = 2 := by
  have hd : HasDerivAt ODE.inverseHillPolyWitnessB 2 0 := by
    have hfun : ODE.inverseHillPolyWitnessB = fun t : ℝ ↦ 2 * t - t ^ 3 / 6 + t ^ 5 / 60 :=
      funext ODE.inverseHillPolyWitnessB_apply
    rw [hfun]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).sub
      (((hasDerivAt_id (0 : ℝ)).pow 3).div_const 6)).add
      (((hasDerivAt_id (0 : ℝ)).pow 5).div_const 60)).congr_deriv (by norm_num)
  exact hd.deriv

private theorem polyWitnessA_zero_only (τ : ℝ) :
    ODE.inverseHillPolyWitnessA τ = 0 → τ = 0 := by
  intro hτ
  have hfac : ODE.inverseHillPolyWitnessA τ = τ * (2 - τ ^ 2 / 6 + τ ^ 4 / 120) := by
    simp only [ODE.inverseHillPolyWitnessA_apply]; ring
  rw [hfac, mul_eq_zero] at hτ
  rcases hτ with rfl | hpos
  · rfl
  · have hsq : 0 ≤ (1 / 120 : ℝ) * (τ ^ 2 - 10) ^ 2 := by positivity
    linarith

private theorem polyWitnessA_deriv_zero :
    deriv ODE.inverseHillPolyWitnessA 0 = 2 := by
  have hd : HasDerivAt ODE.inverseHillPolyWitnessA 2 0 := by
    have hfun : ODE.inverseHillPolyWitnessA = fun t : ℝ ↦ 2 * t - t ^ 3 / 6 + t ^ 5 / 120 :=
      funext ODE.inverseHillPolyWitnessA_apply
    rw [hfun]
    exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).sub
      (((hasDerivAt_id (0 : ℝ)).pow 3).div_const 6)).add
      (((hasDerivAt_id (0 : ℝ)).pow 5).div_const 120)).congr_deriv (by norm_num)
  exact hd.deriv

/-- For `θ(τ) = 2 τ - τ³ / 6 + τ⁵ / 60` (`ODE.inverseHillPolyWitnessB`), `θ` is globally `C^∞` and
odd with `θ'(τ) = 2` at its unique zero `τ = 0`, induces a globally `C^∞` even regularized inverse
Hill potential `β` reconstructing `θ` via `ODE.symmetricHillPropagator β`, and satisfies
`θ(1) ≠ 0` and `θ'''(1) = 0`, yet `deriv β 1 ≠ 0` and `deriv (ODE.inverseHillPotential θ) 1 ≠ 0`. -/
theorem erratum1a_smooth_even_one :
    let θ := ODE.inverseHillPolyWitnessB
    let β := ODE.regularizedInverseHillPotential θ
    ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ β ∧ (∀ τ, θ (-τ) = -θ τ) ∧ (∀ τ, β (-τ) = β τ) ∧
      (∀ τ, (ODE.symmetricHillPropagator β τ) 0 1 = θ τ) ∧
      (∀ τ, θ τ = 0 → τ = 0 ∧ deriv θ τ = 2) ∧
      θ 1 ≠ 0 ∧ iteratedDeriv 3 θ 1 = 0 ∧
      deriv β 1 ≠ 0 ∧ deriv (ODE.inverseHillPotential θ) 1 ≠ 0 := by
  intro θ β
  obtain ⟨hβ_cd, hβ_even, hrec, hd3, hdb1⟩ := ODE.exists_smooth_even_inverseHillPotential_one
  have hθ_cd : ContDiff ℝ ∞ θ := by
    have hfun : θ = fun t : ℝ ↦ 2 * t - t ^ 3 / 6 + t ^ 5 / 60 :=
      funext ODE.inverseHillPolyWitnessB_apply
    rw [hfun]; fun_prop
  have h1_ne : θ 1 ≠ 0 := by simp [θ]; norm_num
  have hev : β =ᶠ[𝓝 (1 : ℝ)] ODE.inverseHillPotential θ :=
    (hθ_cd.continuous.continuousAt.eventually_ne h1_ne).mono fun _ hs ↦
      ODE.regularizedInverseHillPotential_of_ne_zero hs
  have hinv_ne : deriv (ODE.inverseHillPotential θ) 1 ≠ 0 := by
    rw [← hev.deriv_eq]; exact hdb1
  refine ⟨hθ_cd, hβ_cd, polyWitnessB_odd, hβ_even, hrec, fun τ hτ ↦ ?_, h1_ne, hd3, hdb1,
    hinv_ne⟩
  obtain rfl := polyWitnessB_zero_only τ hτ
  exact ⟨rfl, polyWitnessB_deriv_zero⟩

/-- For `θ(τ) = 2 τ - τ³ / 6 + τ⁵ / 120` (`ODE.inverseHillPolyWitnessA`), `θ` is globally `C^∞` and
odd with `θ'(τ) = 2` at its unique zero `τ = 0`, induces a globally `C^∞` even `β` reconstructing
`θ`, and satisfies `θ'''(√2) = 0`, yet `deriv β (√2) ≠ 0` and `deriv β 1 ≠ 0`. -/
theorem erratum1b_smooth_even_sqrt_two :
    let θ := ODE.inverseHillPolyWitnessA
    let β := ODE.regularizedInverseHillPotential θ
    ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ β ∧ (∀ τ, θ (-τ) = -θ τ) ∧ (∀ τ, β (-τ) = β τ) ∧
      (∀ τ, (ODE.symmetricHillPropagator β τ) 0 1 = θ τ) ∧
      (∀ τ, θ τ = 0 → τ = 0 ∧ deriv θ τ = 2) ∧
      θ (Real.sqrt 2) ≠ 0 ∧ iteratedDeriv 3 θ (Real.sqrt 2) = 0 ∧
      deriv β (Real.sqrt 2) ≠ 0 ∧ deriv β 1 ≠ 0 := by
  intro θ β
  obtain ⟨hβ_cd, hβ_even, hrec, hd3, hdb_r, hdb_1⟩ :=
    ODE.exists_smooth_even_inverseHillPotential_sqrt_two
  have hθ_cd : ContDiff ℝ ∞ θ := by
    have hfun : θ = fun t : ℝ ↦ 2 * t - t ^ 3 / 6 + t ^ 5 / 120 :=
      funext ODE.inverseHillPolyWitnessA_apply
    rw [hfun]; fun_prop
  have hr_ne : θ (Real.sqrt 2) ≠ 0 := fun h ↦ by
    have hr0 := polyWitnessA_zero_only (Real.sqrt 2) h
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    linarith
  refine ⟨hθ_cd, hβ_cd, fun τ ↦ by simp [θ]; ring, hβ_even, hrec, fun τ hτ ↦ ?_,
    hr_ne, hd3, hdb_r, hdb_1⟩
  obtain rfl := polyWitnessA_zero_only τ hτ
  exact ⟨rfl, polyWitnessA_deriv_zero⟩

/-- Explicit refutation of the universal implication `θ'''(τ) = 0 → β'(τ) = 0`, even under global
`C^∞` smoothness, oddness of `θ`, and the zero-slope condition `θ(τ) = 0 → θ'(τ) = ±2`. -/
theorem lemma2_part_ii_false_even_smooth :
    ¬ (∀ (θ : ℝ → ℝ) (T : ℝ), 0 ≤ T → ContDiff ℝ ∞ θ → (∀ τ, θ (-τ) = -θ τ) →
        (∀ τ, θ τ = 0 → deriv θ τ = 2 ∨ deriv θ τ = -2) →
        ∀ τ ∈ Set.Icc (-T) T, iteratedDeriv 3 θ τ = 0 →
          deriv (ODE.regularizedInverseHillPotential θ) τ = 0) := by
  intro hclaim
  obtain ⟨hθ_cd, _, hodd, _, _, hzero, _, hd3, hdb1, _⟩ := erratum1a_smooth_even_one
  have hslope : ∀ τ, ODE.inverseHillPolyWitnessB τ = 0 →
      deriv ODE.inverseHillPolyWitnessB τ = 2 ∨ deriv ODE.inverseHillPolyWitnessB τ = -2 :=
    fun τ hτ ↦ Or.inl (hzero τ hτ).2
  exact hdb1 (hclaim ODE.inverseHillPolyWitnessB 1 zero_le_one hθ_cd hodd hslope 1
    ⟨by norm_num, by norm_num⟩ hd3)

/-- Without oddness of `θ`, the globally `C^∞` trajectory `θ(τ) = 2 τ + τ⁴` has `0` as its unique
zero on `[-1, 1]` with `θ'(0) = 2`, induces a regularized potential `β` differentiable everywhere on
`[-1, 1]`, and satisfies `θ(0) = 0` and `θ'''(0) = 0`, yet `deriv β 0 = -2 ≠ 0`. -/
theorem erratum1c_zero_point_nonOdd :
    let θ : ℝ → ℝ := fun τ ↦ 2 * τ + τ ^ 4
    let β := ODE.regularizedInverseHillPotential θ
    ContDiff ℝ ∞ θ ∧ (∀ τ ∈ Set.Icc (-1 : ℝ) 1, θ τ = 0 ↔ τ = 0) ∧
      (∀ τ ∈ Set.Icc (-1 : ℝ) 1, θ τ = 0 → deriv θ τ = 2) ∧
      (∀ τ ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ β τ) ∧
      θ 0 = 0 ∧ iteratedDeriv 3 θ 0 = 0 ∧ deriv β 0 = -2 ∧ deriv β 0 ≠ 0 := by
  intro θ β
  have hθ_cd : ContDiff ℝ ∞ θ := by dsimp only [θ]; fun_prop
  have h4le : (4 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hd1 : deriv θ = fun t : ℝ ↦ 2 + 4 * t ^ 3 := funext fun t ↦
    ((((hasDerivAt_id t).const_mul 2).add ((hasDerivAt_id t).pow 4)).congr_deriv
      (by simp)).deriv
  have hd2 : iteratedDeriv 2 θ = fun t : ℝ ↦ 12 * t ^ 2 := funext fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (((hasDerivAt_const t 2).add
      (((hasDerivAt_id t).pow 3).const_mul 4)).congr_deriv (by simp; ring)).deriv
  have hd3 : iteratedDeriv 3 θ = fun t : ℝ ↦ 24 * t := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd2]
    exact (((hasDerivAt_id t).pow 2).const_mul 12).congr_deriv (by simp; ring) |>.deriv
  have hd4 : iteratedDeriv 4 θ = fun _ : ℝ ↦ 24 := funext fun t ↦ by
    rw [iteratedDeriv_succ, hd3]
    exact ((hasDerivAt_id t).const_mul 24).congr_deriv (by simp) |>.deriv
  have hzero_iff : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, θ τ = 0 ↔ τ = 0 := fun τ hτ ↦ by
    constructor
    · intro h0
      have hfac : θ τ = τ * (2 + τ ^ 3) := by dsimp only [θ]; ring
      rw [hfac, mul_eq_zero] at h0
      rcases h0 with rfl | h2
      · rfl
      · have hsq : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
        have hcube : -1 ≤ τ ^ 3 := by nlinarith [hτ.1, hsq, sq_nonneg τ]
        linarith
    · rintro rfl; simp [θ]
  have hslope : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, θ τ = 0 → deriv θ τ = 2 := fun τ hτ h0 ↦ by
    rw [(hzero_iff τ hτ).1 h0, hd1]; norm_num
  have hdiff : ∀ τ ∈ Set.Icc (-1 : ℝ) 1, DifferentiableAt ℝ β τ := fun τ hτ ↦
    ODE.differentiableAt_regularizedInverseHillPotential (hθ_cd.contDiffAt.of_le h4le)
      (fun h0 ↦ Or.inl (hslope τ hτ h0))
  have hd_at_0 : HasDerivAt β (-2) 0 := by
    have h0 : θ 0 = 0 := by simp [θ]
    have hsl : deriv θ 0 = 2 := by rw [hd1]; norm_num
    refine (ODE.hasDerivAt_regularizedInverseHillPotential_of_eq_zero
      (hθ_cd.contDiffAt.of_le h4le) h0 (Or.inl hsl)).congr_deriv ?_
    rw [hd1, hd2, hd3, hd4]; norm_num
  exact ⟨hθ_cd, hzero_iff, hslope, hdiff, by simp [θ],
    by rw [hd3]; norm_num, hd_at_0.deriv, by rw [hd_at_0.deriv]; norm_num⟩

/-- Positive complement at `τ = 0` for `C⁴` odd trajectories: oddness forces `θ''(0) = 0` and
`θ^(4)(0) = 0`, so `deriv (ODE.regularizedInverseHillPotential θ) 0 = 0` whenever
`deriv θ 0 = ±2`. -/
theorem odd_c4_deriv_regularizedInverseHillPotential_zero {θ : ℝ → ℝ}
    (hθ : ContDiffAt ℝ 4 θ 0) (hodd : ∀ τ, θ (-τ) = -θ τ)
    (hslope : deriv θ 0 = 2 ∨ deriv θ 0 = -2) :
    iteratedDeriv 2 θ 0 = 0 ∧ iteratedDeriv 4 θ 0 = 0 ∧
      deriv (ODE.regularizedInverseHillPotential θ) 0 = 0 := by
  have hneg (n : ℕ) : iteratedDeriv n θ (-0) = (-1 : ℝ) ^ (n + 1) * iteratedDeriv n θ 0 := by
    have h1 := congrFun
      (congrArg (iteratedDeriv n) (funext hodd : (fun x ↦ θ (-x)) = fun x ↦ -θ x)) 0
    rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg, smul_eq_mul] at h1
    have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc iteratedDeriv n θ (-0)
        = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * iteratedDeriv n θ (-0)) := by
            rw [← mul_assoc, hpow, one_mul]
      _ = (-1 : ℝ) ^ n * (-iteratedDeriv n θ 0) := by rw [h1]
      _ = (-1 : ℝ) ^ (n + 1) * iteratedDeriv n θ 0 := by rw [pow_succ]; ring
  have hd2 : iteratedDeriv 2 θ 0 = 0 := by
    have h := hneg 2; rw [neg_zero] at h; norm_num at h; linarith
  have hd4 : iteratedDeriv 4 θ 0 = 0 := by
    have h := hneg 4; rw [neg_zero] at h; norm_num at h; linarith
  have h0 : θ 0 = 0 := by have h := hodd 0; rw [neg_zero] at h; linarith
  have hder := ODE.hasDerivAt_regularizedInverseHillPotential_of_eq_zero hθ h0 hslope
  refine ⟨hd2, hd4, ?_⟩
  rw [hder.deriv, hd2, hd4]; ring

/-- `C³` continuity versus `C⁴` differentiability across simple zeros:
1. The global odd `C³` witness `ODE.inverseHillC3SharpGlobalWitness` produces a globally continuous
   even `β` reconstructing the trajectory, yet `¬ DifferentiableAt ℝ β 0`.
2. The non-odd `C³` witness `ODE.inverseHillC3SharpWitness` produces `β` continuous on `(-1, 1)` yet
   not differentiable at `0`, and discontinuous at the secondary zero `-(2 : ℝ) ^ (2 / 5 : ℝ)`. -/
theorem erratum1d_c3_continuous_not_differentiable :
    (ContDiff ℝ 3 ODE.inverseHillC3SharpGlobalWitness ∧
      Continuous (ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpGlobalWitness) ∧
      (∀ τ, ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpGlobalWitness (-τ) =
        ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpGlobalWitness τ) ∧
      (∀ τ, (ODE.symmetricHillPropagator
        (ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpGlobalWitness) τ) 0 1 =
        ODE.inverseHillC3SharpGlobalWitness τ) ∧
      ¬ DifferentiableAt ℝ
        (ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpGlobalWitness) 0) ∧
    (ContDiff ℝ 3 ODE.inverseHillC3SharpWitness ∧
      ContinuousAt (ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpWitness) 0 ∧
      ContinuousOn (ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpWitness)
        (Ioo (-1) 1) ∧
      ¬ DifferentiableAt ℝ (ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpWitness) 0 ∧
      ¬ ContinuousAt (ODE.regularizedInverseHillPotential ODE.inverseHillC3SharpWitness)
        (-(2 : ℝ) ^ (2 / 5 : ℝ))) := by
  obtain ⟨hA, hB⟩ := ODE.exists_c3_continuous_not_differentiableAt_zero_inverseHillPotential
  exact ⟨hB, hA⟩

/-- `C⁴` regularity with `θ'(τ₀) = ±2` at zeros ensures differentiability of
`β = ODE.regularizedInverseHillPotential θ`, with exact vanishing characterization
`β'(τ₀) = 0 ↔ θ'(τ₀) = 0 ∨ β(τ₀) = 0` when `θ(τ₀) ≠ 0` and `θ'''(τ₀) = 0`, and exact derivative
`(-(θ' θ^(4)) + θ'' θ''') / 24` at simple zeros. -/
theorem lemma2_c4_differentiable_and_repaired_ii {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : ContDiffAt ℝ 4 θ τ₀)
    (hslope : θ τ₀ = 0 → deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2) :
    let β := ODE.regularizedInverseHillPotential θ
    DifferentiableAt ℝ β τ₀ ∧
      (θ τ₀ ≠ 0 → iteratedDeriv 3 θ τ₀ = 0 →
        (deriv β τ₀ = 0 ↔ deriv θ τ₀ = 0 ∨ β τ₀ = 0)) ∧
      (θ τ₀ = 0 →
        deriv β τ₀ =
          (-(deriv θ τ₀ * iteratedDeriv 4 θ τ₀) +
            iteratedDeriv 2 θ τ₀ * iteratedDeriv 3 θ τ₀) / 24) := by
  intro β
  refine ⟨ODE.differentiableAt_regularizedInverseHillPotential hθ hslope,
    fun hne hd3 ↦ ?_, fun h0 ↦ ?_⟩
  · have hlaw := ODE.mul_deriv_inverseHillPotential_add (hθ.of_le (by norm_num)) hne
    have hev : β =ᶠ[𝓝 τ₀] ODE.inverseHillPotential θ :=
      (hθ.continuousAt.eventually_ne hne).mono fun _ hs ↦
        ODE.regularizedInverseHillPotential_of_ne_zero hs
    rw [← hev.deriv_eq, ← ODE.regularizedInverseHillPotential_of_ne_zero hne,
      hd3, mul_zero] at hlaw
    have hmul : θ τ₀ * deriv β τ₀ = -2 * deriv θ τ₀ * β τ₀ := by linarith
    have h1 : deriv β τ₀ = 0 ↔ θ τ₀ * deriv β τ₀ = 0 :=
      ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.1 h).resolve_left hne⟩
    rw [h1, hmul, mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (-2 : ℝ) ≠ 0), mul_eq_zero]
  · exact (ODE.hasDerivAt_regularizedInverseHillPotential_of_eq_zero hθ h0 (hslope h0)).deriv

end InverseHillRegularityErrata

/-! ### 2. Floquet Class I Angle Range Counterexamples (`manuscript.tex:123`) -/

section ClassIAngleErrata

private def unitHarmonicFund (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos t else Real.sin t)
    else (if j = 0 then -Real.sin t else Real.cos t)

private theorem dysonSeriesLeft_hillCompanionMatrix_one (t : ℝ) :
    dysonSeriesLeft (Matrix.hillCompanionMatrix (fun _ : ℝ ↦ (1 : ℝ))) t =
      unitHarmonicFund t := by
  have hderiv : ∀ s : ℝ, HasDerivAt unitHarmonicFund
      (Matrix.hillCompanionMatrix (fun _ : ℝ ↦ (1 : ℝ)) s * unitHarmonicFund s) s :=
    fun s ↦ by
      let e : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun a b ↦
        Matrix.of fun i j ↦ if i = a ∧ j = b then (1 : ℝ) else 0
      have hsum := ((((Real.hasDerivAt_cos s).smul_const (e 0 0)).add
        ((Real.hasDerivAt_sin s).smul_const (e 0 1))).add
        ((Real.hasDerivAt_sin s).neg.smul_const (e 1 0))).add
        ((Real.hasDerivAt_cos s).smul_const (e 1 1))
      refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · ext i j; fin_cases i <;> fin_cases j <;> simp [unitHarmonicFund, e]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [unitHarmonicFund, e, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : unitHarmonicFund 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unitHarmonicFund]
  have heq := eq_dysonSeriesLeft_mul (Matrix.continuous_hillCompanionMatrix continuous_const)
    hderiv t
  rw [h0, mul_one] at heq
  exact heq.symm

private theorem exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- The constant unit Hill potential `β ≡ 1` is continuous and `(π / 2)`-periodic with
`hillDiscriminant = 0` (`|Γ| < 2`, elliptic Floquet regime), yet its monodromy eigenvalues are
`± i = exp (± i π / 2)` with angle `π / 2 ∉ (0, π / 2)`, and no `σ ∈ (0, π / 2)` yields an
eigenvalue `exp (i σ)`. -/
theorem erratum2a_classI_pi_div_two :
    let β : ℝ → ℝ := fun _ ↦ 1
    let A := Matrix.hillCompanionMatrix β
    let T := Real.pi / 2
    let M : Matrix (Fin 2) (Fin 2) ℂ := (dysonSeriesLeft A T).map Complex.ofReal
    Continuous β ∧ Function.Periodic β T ∧ hillDiscriminant A T = 0 ∧
      |hillDiscriminant A T| < 2 ∧ (∀ τ₀ : ℝ, (monodromyOp A T τ₀).trace = 0) ∧
      M *ᵥ ![1, Complex.I] = Complex.exp (Complex.I * T) • ![1, Complex.I] ∧
      M *ᵥ ![1, -Complex.I] = Complex.exp (-Complex.I * T) • ![1, -Complex.I] ∧
      (∀ σ ∈ Set.Ioo 0 (Real.pi / 2), ∀ v : Fin 2 → ℂ,
        M *ᵥ v = Complex.exp (Complex.I * σ) • v → v = 0) := by
  intro β A T M
  have hA : Continuous A := Matrix.continuous_hillCompanionMatrix continuous_const
  have hper : Function.Periodic A T := Matrix.periodic_hillCompanionMatrix (fun _ ↦ rfl)
  have hM : dysonSeriesLeft A T = unitHarmonicFund T :=
    dysonSeriesLeft_hillCompanionMatrix_one T
  have hΓ : hillDiscriminant A T = 0 := by
    rw [hillDiscriminant_def, hM, Matrix.trace_fin_two]
    simp [unitHarmonicFund, T]
  have heig_p : M *ᵥ ![1, Complex.I] = Complex.exp (Complex.I * T) • ![1, Complex.I] := by
    have hexp : Complex.exp (Complex.I * (T : ℂ)) = Complex.I := by
      rw [exp_I_mul_ofReal]; simp [T]
    rw [hexp]
    ext i; fin_cases i <;>
      simp [M, hM, unitHarmonicFund, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig_m : M *ᵥ ![1, -Complex.I] = Complex.exp (-Complex.I * T) • ![1, -Complex.I] := by
    have hexp : Complex.exp (-Complex.I * (T : ℂ)) = -Complex.I := by
      rw [show -Complex.I * (T : ℂ) = Complex.I * ((-T : ℝ) : ℂ) by push_cast; ring,
        exp_I_mul_ofReal]
      simp [T]
    rw [hexp]
    ext i; fin_cases i <;>
      simp [M, hM, unitHarmonicFund, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨continuous_const, fun _ ↦ rfl, hΓ, by rw [hΓ]; norm_num, fun τ₀ ↦ ?_,
    heig_p, heig_m, fun σ hσ v hv ↦ ?_⟩
  · rw [trace_monodromyOp_eq hA hper τ₀, ← hillDiscriminant_def, hΓ]
  · have h0 : v 1 = Complex.exp (Complex.I * σ) * v 0 := by
      simpa [M, hM, unitHarmonicFund, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hv 0
    have h1 : -v 0 = Complex.exp (Complex.I * σ) * v 1 := by
      simpa [M, hM, unitHarmonicFund, T, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congrFun hv 1
    have hsq : (Complex.exp (Complex.I * σ) ^ 2 + 1) * v 0 = 0 := by
      linear_combination -(Complex.exp (Complex.I * σ) * h0) - h1
    have hne : Complex.exp (Complex.I * σ) ^ 2 + 1 ≠ 0 := by
      intro hz
      have him := congrArg Complex.im hz
      rw [← Complex.exp_nat_mul] at him
      have hexp2 : Complex.exp ((2 : ℕ) * (Complex.I * σ)) =
          (Real.cos (2 * σ) : ℂ) + (Real.sin (2 * σ) : ℂ) * Complex.I := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using exp_I_mul_ofReal (2 * σ)
      rw [hexp2] at him
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, Complex.one_im, zero_add,
        Complex.zero_im] at him
      have hsin_pos : 0 < Real.sin (2 * σ) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hσ.1])
        (by linarith [hσ.2])
      linarith
    have hv0 : v 0 = 0 := (mul_eq_zero.1 hsq).resolve_left hne
    have hv1 : v 1 = 0 := by rw [h0, hv0, mul_zero]
    ext i; fin_cases i <;> assumption

/-- The constant unit Hill potential `β ≡ 1` at period `3π / 4` has `hillDiscriminant = -√2`
(`|Γ| < 2`, elliptic Floquet regime with `Γ < 0`) and complex monodromy eigenvalues
`exp (± i 3π / 4)` with angle `3π / 4 > π / 2`, admitting no eigenvector for any
`exp (i σ)` with `σ ∈ (0, π / 2)`. -/
theorem erratum2a_classI_three_pi_div_four :
    let β : ℝ → ℝ := fun _ ↦ 1
    let A := Matrix.hillCompanionMatrix β
    let T := 3 * Real.pi / 4
    let M : Matrix (Fin 2) (Fin 2) ℂ := (dysonSeriesLeft A T).map Complex.ofReal
    Continuous β ∧ Function.Periodic β T ∧ hillDiscriminant A T = -Real.sqrt 2 ∧
      |hillDiscriminant A T| < 2 ∧
      M *ᵥ ![1, Complex.I] = Complex.exp (Complex.I * T) • ![1, Complex.I] ∧
      M *ᵥ ![1, -Complex.I] = Complex.exp (-Complex.I * T) • ![1, -Complex.I] ∧
      (∀ σ ∈ Set.Ioo 0 (Real.pi / 2), ∀ v : Fin 2 → ℂ,
        M *ᵥ v = Complex.exp (Complex.I * σ) • v → v = 0) := by
  intro β A T M
  have hM : dysonSeriesLeft A T = unitHarmonicFund T :=
    dysonSeriesLeft_hillCompanionMatrix_one T
  have hcos : Real.cos T = -(Real.sqrt 2 / 2) := by
    rw [show T = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin : Real.sin T = Real.sqrt 2 / 2 := by
    rw [show T = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hΓ : hillDiscriminant A T = -Real.sqrt 2 := by
    rw [hillDiscriminant_def, hM, Matrix.trace_fin_two]
    simp only [unitHarmonicFund, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hcos]; ring
  have hlt2 : |hillDiscriminant A T| < 2 := by
    rw [hΓ, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have heig_p : M *ᵥ ![1, Complex.I] = Complex.exp (Complex.I * T) • ![1, Complex.I] := by
    rw [exp_I_mul_ofReal]
    ext i; fin_cases i <;>
      simp [M, hM, unitHarmonicFund, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Complex.ofReal_sin, Complex.ofReal_cos]
    linear_combination -(Complex.sin T) * Complex.I_sq
  have heig_m : M *ᵥ ![1, -Complex.I] = Complex.exp (-Complex.I * T) • ![1, -Complex.I] := by
    rw [show -Complex.I * (T : ℂ) = Complex.I * ((-T : ℝ) : ℂ) by push_cast; ring,
      exp_I_mul_ofReal]
    ext i; fin_cases i <;>
      simp [M, hM, unitHarmonicFund, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Complex.ofReal_sin, Complex.ofReal_cos]
    linear_combination -(Complex.sin T) * Complex.I_sq
  refine ⟨continuous_const, fun _ ↦ rfl, hΓ, hlt2, heig_p, heig_m, fun σ hσ v hv ↦ ?_⟩
  have h0 : (Real.cos T : ℂ) * v 0 + (Real.sin T : ℂ) * v 1 =
      Complex.exp (Complex.I * σ) * v 0 := by
    simpa [M, hM, unitHarmonicFund, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun hv 0
  have h1 : -(Real.sin T : ℂ) * v 0 + (Real.cos T : ℂ) * v 1 =
      Complex.exp (Complex.I * σ) * v 1 := by
    simpa [M, hM, unitHarmonicFund, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun hv 1
  have hpoly : (Complex.exp (Complex.I * σ) ^ 2 - (2 * Real.cos T : ℂ) *
      Complex.exp (Complex.I * σ) + 1) * v 0 = 0 := by
    have hsc : (Real.cos T : ℂ) ^ 2 + (Real.sin T : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq T
    linear_combination (-(Complex.exp (Complex.I * σ) - (Real.cos T : ℂ))) * h0 -
      (Real.sin T : ℂ) * h1 - v 0 * hsc
  have hne : Complex.exp (Complex.I * σ) ^ 2 - (2 * Real.cos T : ℂ) *
      Complex.exp (Complex.I * σ) + 1 ≠ 0 := by
    intro hz
    have hmul : Complex.exp (Complex.I * σ) * Complex.exp (-Complex.I * σ) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (σ : ℂ) + -Complex.I * (σ : ℂ) = 0 by ring,
        Complex.exp_zero]
    have hsum : Complex.exp (Complex.I * σ) + Complex.exp (-Complex.I * σ) =
        (2 * Real.cos T : ℂ) := by
      linear_combination hz * Complex.exp (-Complex.I * σ) -
        (Complex.exp (Complex.I * σ) - (2 * Real.cos T : ℂ)) * hmul
    have hre := congrArg Complex.re hsum
    rw [exp_I_mul_ofReal,
      show -Complex.I * (σ : ℂ) = Complex.I * ((-σ : ℝ) : ℂ) by push_cast; ring,
      exp_I_mul_ofReal] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one,
      sub_zero, add_zero, Real.cos_neg] at hre
    have hcos_pos : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, hσ.1], by linarith [hσ.2]⟩
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
    rw [hcos] at hre
    linarith
  have hv0 : v 0 = 0 := (mul_eq_zero.1 hpoly).resolve_left hne
  have hsin_ne : (Real.sin T : ℂ) ≠ 0 := by
    rw [hsin]; exact Complex.ofReal_ne_zero.2 (by positivity)
  have hv1 : v 1 = 0 := by
    rw [hv0, mul_zero, mul_zero, zero_add] at h0
    exact (mul_eq_zero.1 h0).resolve_left hsin_ne
  ext i; fin_cases i <;> assumption

end ClassIAngleErrata

/-! ### 3. Floquet Class III Eigenvalue Sign Counterexample (`manuscript.tex:127`) -/

section ClassIIISignErrata

private def unitHypFund (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cosh t else Real.sinh t)
    else (if j = 0 then Real.sinh t else Real.cosh t)

private theorem dysonSeriesLeft_hillCompanionMatrix_neg_one (t : ℝ) :
    dysonSeriesLeft (Matrix.hillCompanionMatrix (fun _ : ℝ ↦ (-1 : ℝ))) t =
      unitHypFund t := by
  have hderiv : ∀ s : ℝ, HasDerivAt unitHypFund
      (Matrix.hillCompanionMatrix (fun _ : ℝ ↦ (-1 : ℝ)) s * unitHypFund s) s :=
    fun s ↦ by
      let e : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun a b ↦
        Matrix.of fun i j ↦ if i = a ∧ j = b then (1 : ℝ) else 0
      have hsum := ((((Real.hasDerivAt_cosh s).smul_const (e 0 0)).add
        ((Real.hasDerivAt_sinh s).smul_const (e 0 1))).add
        ((Real.hasDerivAt_sinh s).smul_const (e 1 0))).add
        ((Real.hasDerivAt_cosh s).smul_const (e 1 1))
      refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
      · ext i j; fin_cases i <;> fin_cases j <;> simp [unitHypFund, e]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [unitHypFund, e, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : unitHypFund 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unitHypFund]
  have heq := eq_dysonSeriesLeft_mul (Matrix.continuous_hillCompanionMatrix continuous_const)
    hderiv t
  rw [h0, mul_one] at heq
  exact heq.symm

/-- For the inverted constant Hill potential `β ≡ -1` at period `T = 1`, `hillDiscriminant =
2 cosh 1 > 2` (positive hyperbolic branch), and the monodromy matrix has positive eigenvalues
`exp 1 > 0` and `exp (-1) > 0`. -/
theorem classIII_pos_const_neg_one :
    let β : ℝ → ℝ := fun _ ↦ -1
    let A := Matrix.hillCompanionMatrix β
    let M := dysonSeriesLeft A 1
    Continuous β ∧ Function.Periodic β 1 ∧ hillDiscriminant A 1 = 2 * Real.cosh 1 ∧
      2 < hillDiscriminant A 1 ∧
      M *ᵥ ![1, 1] = Real.exp 1 • ![1, 1] ∧
      M *ᵥ ![1, -1] = Real.exp (-1) • ![1, -1] ∧
      0 < Real.exp (1 : ℝ) ∧ 0 < Real.exp (-1 : ℝ) := by
  intro β A M
  have hM : dysonSeriesLeft A 1 = unitHypFund 1 := dysonSeriesLeft_hillCompanionMatrix_neg_one 1
  have hΓ : hillDiscriminant A 1 = 2 * Real.cosh 1 := by
    rw [hillDiscriminant_def, hM, Matrix.trace_fin_two]
    simp [unitHypFund]; ring
  have hgt2 : 2 < hillDiscriminant A 1 := by
    rw [hΓ]; linarith [Real.one_lt_cosh.2 one_ne_zero]
  have hp : M *ᵥ ![1, 1] = Real.exp 1 • ![1, 1] := by
    have hcs : Real.cosh 1 + Real.sinh 1 = Real.exp 1 := Real.cosh_add_sinh 1
    ext i; fin_cases i <;>
      simp [M, hM, unitHypFund, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcs]
  have hm : M *ᵥ ![1, -1] = Real.exp (-1) • ![1, -1] := by
    have hcs : Real.cosh 1 - Real.sinh 1 = Real.exp (-1) := Real.cosh_sub_sinh 1
    ext i; fin_cases i <;>
      simp [M, hM, unitHypFund, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith
  exact ⟨continuous_const, fun _ ↦ rfl, hΓ, hgt2, hp, hm, Real.exp_pos 1, Real.exp_pos (-1)⟩

/-- Smooth `π`-periodic Hill potential whose exact Floquet solution
`q(t) = exp t * sin t * (1 - sin t * cos t)` satisfies `q(t + π) = -exp π * q(t)`, realizing the
negative hyperbolic Floquet branch with discriminant `Γ = -2 cosh π < -2` and negative eigenvalues
`-exp π, -exp (-π) < 0`. -/
def negClassIIIPotential (t : ℝ) : ℝ :=
  -(8 * Real.sin t * Real.cos t - 4 * Real.cos t ^ 2 + 2 * Real.sin t ^ 2) /
    (1 - Real.sin t * Real.cos t)

private theorem negClassIIIPotential_denom_pos (t : ℝ) : 0 < 1 - Real.sin t * Real.cos t := by
  have hsq : 0 ≤ (Real.sin t - Real.cos t) ^ 2 := sq_nonneg _
  have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  nlinarith

/-- Continuity of `negClassIIIPotential` on `ℝ`. -/
theorem continuous_negClassIIIPotential : Continuous negClassIIIPotential := by
  unfold negClassIIIPotential
  exact Continuous.div (by fun_prop) (by fun_prop) fun t ↦
    (negClassIIIPotential_denom_pos t).ne'

/-- `π`-periodicity of `negClassIIIPotential`. -/
theorem periodic_negClassIIIPotential : Function.Periodic negClassIIIPotential Real.pi := by
  intro t
  simp only [negClassIIIPotential, Real.sin_add_pi, Real.cos_add_pi]
  ring

/-- For the smooth `π`-periodic Hill potential `negClassIIIPotential`, the monodromy matrix
`M = dysonSeriesLeft A π` has Floquet eigenvalue `-exp π < 0` on `![0, 1]`, discriminant
`Δ = -(exp π + exp (-π)) < -2` (`2 < |Δ|`), and both eigenvalues strictly negative
(`μplus = -exp (-π) < 0`, `μminus = -exp π < 0`), so no nonzero vector satisfies
`M *ᵥ v = exp (±σ) • v` for any `σ : ℝ`. -/
theorem erratum2b_classIII_negative_eigenvalues :
    let T := Real.pi
    let A := Matrix.hillCompanionMatrix negClassIIIPotential
    let M := dysonSeriesLeft A T
    let Δ := hillDiscriminant A T
    let μplus := (Δ + Real.sqrt (Δ ^ 2 - 4)) / 2
    let μminus := (Δ - Real.sqrt (Δ ^ 2 - 4)) / 2
    Continuous negClassIIIPotential ∧ Function.Periodic negClassIIIPotential T ∧
      Δ = -(Real.exp Real.pi + Real.exp (-Real.pi)) ∧ Δ < -2 ∧ 2 < |Δ| ∧
      μplus = -Real.exp (-Real.pi) ∧ μminus = -Real.exp Real.pi ∧ μplus ≠ μminus ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ M *ᵥ v = μplus • v) ∧
      (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ M *ᵥ w = μminus • w) ∧
      μplus < 0 ∧ μminus < 0 ∧
      (∀ σ : ℝ, ∀ v : Fin 2 → ℝ, v ≠ 0 →
        M *ᵥ v ≠ Real.exp σ • v ∧ M *ᵥ v ≠ Real.exp (-σ) • v) := by
  intro T A M Δ μplus μminus
  have hβ_cont := continuous_negClassIIIPotential
  have hβ_per := periodic_negClassIIIPotential
  have hA : Continuous A := Matrix.continuous_hillCompanionMatrix hβ_cont
  let q : ℝ → ℝ := fun t ↦ Real.exp t * (Real.sin t - Real.sin t ^ 2 * Real.cos t)
  let p : ℝ → ℝ := fun t ↦ Real.exp t *
    (Real.sin t + Real.cos t - Real.sin t ^ 2 * Real.cos t -
      2 * Real.sin t * Real.cos t ^ 2 + Real.sin t ^ 3)
  have hqd : ∀ t, HasDerivAt q (p t) t := fun t ↦ by
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have he := Real.hasDerivAt_exp t
    have h1 := hs.sub ((hs.pow 2).mul hc)
    refine (he.mul h1).congr_deriv ?_
    simp only [p, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one]
    ring
  have hpd : ∀ t, HasDerivAt p (-negClassIIIPotential t * q t) t := fun t ↦ by
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have he := Real.hasDerivAt_exp t
    have hg := (((hs.add hc).sub ((hs.pow 2).mul hc)).sub
      ((hs.const_mul 2).mul (hc.pow 2))).add (hs.pow 3)
    refine (he.mul hg).congr_deriv ?_
    have hcancel : -negClassIIIPotential t * q t =
        Real.exp t * Real.sin t *
          (8 * Real.sin t * Real.cos t - 4 * Real.cos t ^ 2 + 2 * Real.sin t ^ 2) := by
      simp only [negClassIIIPotential, q]
      have hden : 1 - Real.sin t * Real.cos t ≠ 0 := (negClassIIIPotential_denom_pos t).ne'
      have hfac : Real.sin t - Real.sin t ^ 2 * Real.cos t =
          Real.sin t * (1 - Real.sin t * Real.cos t) := by ring
      rw [hfac]
      field_simp
    rw [hcancel]
    have hsc : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    linear_combination -(2 * Real.exp t * Real.cos t) * hsc
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![q t, p t]
  have hxd : ∀ t, HasDerivAt x (A t *ᵥ x t) t := fun t ↦ by
    have hpair := ((hqd t).smul_const (![1, 0] : Fin 2 → ℝ)).add
      ((hpd t).smul_const (![0, 1] : Fin 2 → ℝ))
    refine (hpair.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
    · ext i; fin_cases i <;> simp [x]
    · ext i; fin_cases i <;>
        simp [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.hillCompanionMatrix_apply]
  have hx0 : x 0 = ![0, 1] := by
    ext i; fin_cases i <;> simp [x, q, p]
  have hxT : x T = (-Real.exp Real.pi) • ![0, 1] := by
    ext i; fin_cases i <;> simp [x, q, p, T]
  have heig_neg : M *ᵥ ![0, 1] = (-Real.exp Real.pi) • ![0, 1] := by
    have hsol := TauCeti.eq_dysonSeriesLeft_mulVec hA hxd T
    rw [hx0, hxT] at hsol
    exact hsol.symm
  have hch_lam : (-Real.exp Real.pi) ^ 2 - Δ * (-Real.exp Real.pi) + 1 = 0 := by
    have hsqM : M ^ 2 - Δ • M + 1 = 0 :=
      TauCeti.sq_dysonSeriesLeft_sub_hillDiscriminant_smul_add_one hA (T := T) (by simp [A])
    have hmv : (M ^ 2 - Δ • M + 1) *ᵥ ![0, 1] = 0 := by rw [hsqM, Matrix.zero_mulVec]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, sq, ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec, heig_neg, Matrix.mulVec_smul, heig_neg, smul_smul, smul_smul] at hmv
    have hcomb : ((-Real.exp Real.pi) ^ 2 - Δ * (-Real.exp Real.pi) + 1) •
        (![0, 1] : Fin 2 → ℝ) = 0 := by
      simpa only [sub_smul, add_smul, one_smul, sq] using hmv
    have hvne : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have := congrFun h 1; simp at this
    exact (smul_eq_zero.1 hcomb).resolve_right hvne
  have hΔ_eq : Δ = -(Real.exp Real.pi + Real.exp (-Real.pi)) := by
    have hpos : Real.exp Real.pi ≠ 0 := (Real.exp_pos Real.pi).ne'
    have hinv : Real.exp (-Real.pi) = (Real.exp Real.pi)⁻¹ := Real.exp_neg Real.pi
    rw [hinv]
    field_simp
    linear_combination hch_lam
  have he_gt : 1 < Real.exp Real.pi := Real.one_lt_exp_iff.2 Real.pi_pos
  have hΔ_lt : Δ < -2 := by
    have hprod : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsq : 0 < (Real.exp Real.pi - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hsum : 2 < Real.exp Real.pi + Real.exp (-Real.pi) := by
      have hpos : 0 < Real.exp Real.pi := Real.exp_pos Real.pi
      nlinarith
    linarith
  have hΔ_abs : 2 < |Δ| := lt_abs.2 (Or.inr (by linarith))
  have hrad : Real.sqrt (Δ ^ 2 - 4) = Real.exp Real.pi - Real.exp (-Real.pi) := by
    have hprod : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hnonneg : 0 ≤ Real.exp Real.pi - Real.exp (-Real.pi) := by
      have : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
      linarith
    have hsq : Δ ^ 2 - 4 = (Real.exp Real.pi - Real.exp (-Real.pi)) ^ 2 := by
      rw [hΔ_eq]; nlinarith
    rw [hsq, Real.sqrt_sq hnonneg]
  have hμp_eq : μplus = -Real.exp (-Real.pi) := by
    change (Δ + Real.sqrt (Δ ^ 2 - 4)) / 2 = -Real.exp (-Real.pi)
    rw [hrad, hΔ_eq]; ring
  have hμm_eq : μminus = -Real.exp Real.pi := by
    change (Δ - Real.sqrt (Δ ^ 2 - 4)) / 2 = -Real.exp Real.pi
    rw [hrad, hΔ_eq]; ring
  have hμp_neg : μplus < 0 := by rw [hμp_eq]; linarith [Real.exp_pos (-Real.pi)]
  have hμm_neg : μminus < 0 := by rw [hμm_eq]; linarith [Real.exp_pos Real.pi]
  have hsplit := TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant hA (T := T)
    (by simp [A]) hΔ_abs
  refine ⟨hβ_cont, hβ_per, hΔ_eq, hΔ_lt, hΔ_abs, hμp_eq, hμm_eq, hsplit.1, hsplit.2.1,
    hsplit.2.2.1, hμp_neg, hμm_neg, fun σ v hv ↦ ?_⟩
  have hch (lam : ℝ) (hlam : M *ᵥ v = lam • v) : lam ^ 2 - Δ * lam + 1 = 0 := by
    have hsqM : M ^ 2 - Δ • M + 1 = 0 :=
      TauCeti.sq_dysonSeriesLeft_sub_hillDiscriminant_smul_add_one hA (T := T) (by simp [A])
    have hmv : (M ^ 2 - Δ • M + 1) *ᵥ v = 0 := by rw [hsqM, Matrix.zero_mulVec]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, sq, ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec, hlam, Matrix.mulVec_smul, hlam, smul_smul, smul_smul] at hmv
    have hcomb : (lam ^ 2 - Δ * lam + 1) • v = 0 := by
      simpa only [sub_smul, add_smul, one_smul, sq] using hmv
    exact (smul_eq_zero.1 hcomb).resolve_right hv
  have hfac (lam : ℝ) (hquad : lam ^ 2 - Δ * lam + 1 = 0) : lam = μplus ∨ lam = μminus := by
    have hprod : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hzero : (lam - μplus) * (lam - μminus) = 0 := by
      rw [hμp_eq, hμm_eq]
      rw [hΔ_eq] at hquad
      linear_combination hquad + hprod
    rcases mul_eq_zero.1 hzero with h | h <;> [left; right] <;> linarith
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rcases hfac (Real.exp σ) (hch _ h1) with hp | hm <;> linarith [Real.exp_pos σ]
  · rcases hfac (Real.exp (-σ)) (hch _ h2) with hp | hm <;> linarith [Real.exp_pos (-σ)]

end ClassIIISignErrata

/-! ### 4. Physical Period Scaling Discrepancy (`manuscript.tex:163` vs `\eqref{eq:10}`) -/

section PhysicalScalingErrata

/-- When `T = 2π / ω` is the physical oscillation period and `β₀ = e Φ₀ / (ω² r₀² m)`,
`β₁ = e Φ₁ / (2 ω² r₀² m)`, the quantity `e (Φ₀ + Φ₁ cos (ω t)) T² / (r₀² m)` at `t = τ / ω`
equals `(2π)² (β₀ + 2 β₁ cos τ)`, whereas replacing `T²` by `(T / (2π))²` recovers
`β₀ + 2 β₁ cos τ`; in particular the two expressions are unequal at `e = Φ₀ = r₀ = m = ω = 1`
and `Φ₁ = 0`. -/
theorem erratum3a_physical_scaling_period_mismatch :
    (∀ (e Φ₀ Φ₁ r₀ m ω_freq τ : ℝ), ω_freq ≠ 0 → r₀ ≠ 0 → m ≠ 0 →
      let T := 2 * Real.pi / ω_freq
      let t := τ / ω_freq
      let β₀ := e * Φ₀ / (ω_freq ^ 2 * r₀ ^ 2 * m)
      let β₁ := e * Φ₁ / (2 * ω_freq ^ 2 * r₀ ^ 2 * m)
      e * (Φ₀ + Φ₁ * Real.cos (ω_freq * t)) * T ^ 2 / (r₀ ^ 2 * m) =
        (2 * Real.pi) ^ 2 * (β₀ + 2 * β₁ * Real.cos τ) ∧
      e * (Φ₀ + Φ₁ * Real.cos (ω_freq * t)) * (T / (2 * Real.pi)) ^ 2 / (r₀ ^ 2 * m) =
        β₀ + 2 * β₁ * Real.cos τ) ∧
    (let e : ℝ := 1; let Φ₀ : ℝ := 1; let Φ₁ : ℝ := 0
     let r₀ : ℝ := 1; let m : ℝ := 1; let ω_freq : ℝ := 1
     let T := 2 * Real.pi / ω_freq
     let β₀ := e * Φ₀ / (ω_freq ^ 2 * r₀ ^ 2 * m)
     let β₁ := e * Φ₁ / (2 * ω_freq ^ 2 * r₀ ^ 2 * m)
     e * (Φ₀ + Φ₁ * Real.cos (ω_freq * 0)) * T ^ 2 / (r₀ ^ 2 * m) ≠
       β₀ + 2 * β₁ * Real.cos 0) := by
  refine ⟨fun e Φ₀ Φ₁ r₀ m ω_freq τ hω hr₀ hm ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [mul_div_cancel₀ _ hω]; field_simp
  · rw [mul_div_cancel₀ _ hω]; field_simp
  · intro e Φ₀ Φ₁ r₀ m ω_freq T β₀ β₁ h
    dsimp [e, Φ₀, Φ₁, r₀, m, ω_freq, T, β₀, β₁] at h
    have h' : (2 * Real.pi) ^ 2 = 1 := by simpa using h
    nlinarith [Real.pi_gt_d2]

end PhysicalScalingErrata

end

end Papers.arxiv_2406_06529

end
