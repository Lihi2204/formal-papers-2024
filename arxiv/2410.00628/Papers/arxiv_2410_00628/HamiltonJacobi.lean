/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Issa, "Weak-strong uniqueness
   principle for Hamilton-Jacobi equations", arXiv:2410.00628v1, https://arxiv.org/abs/2410.00628v1,
   DOI: https://doi.org/10.1090/proc/17426. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import TauCeti.Analysis.ODE.Caratheodory
public import Papers.arxiv_2410_00628.SemiConcaveGrad

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Viscosity Solutions and Weak Solutions for Hamilton–Jacobi Equations

Formalization of the Cauchy viscosity and semi-concave/semi-convex weak solution predicates and the
regular-viscosity-to-weak-solution bridge from Sections 1 and 5 of Victor Issa,
*Weak-Strong Uniqueness Principle for Hamilton-Jacobi Equations* (`arXiv:2410.00628`), on canonical
finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin D)`.

1. **Cauchy viscosity and semi-concave/semi-convex weak solution predicates**:
   `IsHJCauchyViscositySol`, `IsSemiConcaveWeakSolOn`, and `IsSemiConvexWeakSolOn` with
   definitional unfolding lemmas (`*_def`) and `@[simp, grind =]` characterizations (`*_iff`).
2. **Viscosity-to-weak-solution bridge**: constructive proof under standard Lean axioms via $C^1$
   radial majorants touching from above and below that an evolutionary Hamilton–Jacobi viscosity
   solution satisfies `∂_t g(t, x) - H(∇ g(t, x)) = 0` at every differentiability point `(t, x)`
   with `t > 0` (`deriv_sub_hamiltonian_eq_zero_of_differentiableAt`), together with the deduction
   that any differentiable viscosity solution on `(0, T) × ℝ^D` with uniformly Lipschitz spatial
   gradient on `[0, T)` is both a semi-concave and a semi-convex weak solution
   (`isSemiConcaveWeakSolOn_of_isHJCauchyViscositySol`,
   `isSemiConvexWeakSolOn_of_isHJCauchyViscositySol`).

## Main declarations

* `Papers.«arxiv-2410.00628».IsHJCauchyViscositySol`,
  `Papers.«arxiv-2410.00628».isHJCauchyViscositySol_def`,
  `Papers.«arxiv-2410.00628».isHJCauchyViscositySol_iff`: Cauchy viscosity solution predicate on
  `[0, T] × ℝ^D`.
* `Papers.«arxiv-2410.00628».IsSemiConcaveWeakSolOn`,
  `Papers.«arxiv-2410.00628».isSemiConcaveWeakSolOn_def`,
  `Papers.«arxiv-2410.00628».isSemiConcaveWeakSolOn_iff`: semi-concave weak solution predicate on
  `[0, T] × ℝ^D`.
* `Papers.«arxiv-2410.00628».IsSemiConvexWeakSolOn`,
  `Papers.«arxiv-2410.00628».isSemiConvexWeakSolOn_def`,
  `Papers.«arxiv-2410.00628».isSemiConvexWeakSolOn_iff`: semi-convex weak solution predicate on
  `[0, T] × ℝ^D`.
* `Papers.«arxiv-2410.00628».deriv_sub_hamiltonian_eq_zero_of_differentiableAt`: pointwise PDE
  satisfaction at differentiability points of evolutionary viscosity solutions.
* `Papers.«arxiv-2410.00628».isSemiConcaveWeakSolOn_of_isHJCauchyViscositySol`,
  `Papers.«arxiv-2410.00628».isSemiConvexWeakSolOn_of_isHJCauchyViscositySol`: regular viscosity
  solutions are semi-concave and semi-convex weak solutions.

## Source correspondence

* `main.tex`, Section 1: Cauchy problem `\label{e.HJ}`
  (`IsHJCauchyViscositySol`), Theorem 1.1 `\label{t.mainresult}` conditions `(1)`–`(3)`
  (`IsSemiConcaveWeakSolOn`), and semi-convex remark (`IsSemiConvexWeakSolOn`).
* `main.tex`, Section 5 (`\label{s.proof}`): passage from regular
  viscosity solutions to semi-concave/semi-convex weak solutions
  (`deriv_sub_hamiltonian_eq_zero_of_differentiableAt`,
  `isSemiConcaveWeakSolOn_of_isHJCauchyViscositySol`,
  `isSemiConvexWeakSolOn_of_isHJCauchyViscositySol`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_00628

/-! ### Solution definitions and definitional API -/

/-- A function `g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ` is a **Cauchy viscosity solution** of
$\partial_t g - H(\nabla g) = 0$ on `[0, T] × ℝ^D` with initial condition `ψ` if `g` is jointly
Lipschitz on `Set.Icc 0 T ×ˢ Set.univ`, satisfies `g 0 x = ψ x` for all `x`, and is an
evolutionary viscosity solution of $\partial_t g + (-H(\nabla g)) = 0$ on `(0, ∞) × ℝ^D`. -/
def IsHJCauchyViscositySol {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (T : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  (∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ)) ∧
    (∀ x, g 0 x = ψ x) ∧
    TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ -H p) (Set.Ioi 0) Set.univ g

/-- Definitional unfolding of `IsHJCauchyViscositySol`. -/
theorem isHJCauchyViscositySol_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (T : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) :
    IsHJCauchyViscositySol H ψ T g =
      ((∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ x, g 0 x = ψ x) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ -H p) (Set.Ioi 0) Set.univ g) := by
  rw [IsHJCauchyViscositySol]

@[simp, grind =]
theorem isHJCauchyViscositySol_iff {D : ℕ} {H : EuclideanSpace ℝ (Fin D) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → ℝ} {T : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} :
    IsHJCauchyViscositySol H ψ T g ↔
      (∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ x, g 0 x = ψ x) ∧
        TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ -H p) (Set.Ioi 0) Set.univ g := by
  rw [isHJCauchyViscositySol_def]

/-- A function `f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ` is a **semi-concave weak solution** on
`[0, T] × ℝ^D` of $\partial_t f - H(\nabla f) = 0$ with initial datum `ψ` if `f` is jointly
Lipschitz on `Set.Icc 0 T ×ˢ Set.univ`, satisfies `f 0 x = ψ x`, satisfies
`∂_t f - H(∇ f) = 0` almost everywhere on `Set.Ioo 0 T ×ˢ Set.univ`, and admits `c > 0` such that
`x ↦ (c / 2) * ‖x‖ ^ 2 - f t x` is convex on `Set.univ` for every `t ∈ Set.Ico 0 T`. -/
def IsSemiConcaveWeakSolOn {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  (∃ Kf : ℝ≥0, LipschitzOnWith Kf (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ)) ∧
    (∀ x, f 0 x = ψ x) ∧
    (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin D)
      ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
      DifferentiableAt ℝ (Function.uncurry f) p ∧
        deriv (fun t ↦ f t p.2) p.1 - H (∇ (f p.1) p.2) = 0) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ t ∈ Set.Ico 0 T, ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 - f t x))

/-- Definitional unfolding of `IsSemiConcaveWeakSolOn`. -/
theorem isSemiConcaveWeakSolOn_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) :
    IsSemiConcaveWeakSolOn H ψ T f =
      ((∃ Kf : ℝ≥0, LipschitzOnWith Kf (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ x, f 0 x = ψ x) ∧
        (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin D)
          ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
          DifferentiableAt ℝ (Function.uncurry f) p ∧
            deriv (fun t ↦ f t p.2) p.1 - H (∇ (f p.1) p.2) = 0) ∧
        (∃ c : ℝ, 0 < c ∧
          ∀ t ∈ Set.Ico 0 T, ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 - f t x))) := by
  rw [IsSemiConcaveWeakSolOn]

@[simp, grind =]
theorem isSemiConcaveWeakSolOn_iff {D : ℕ} {H : EuclideanSpace ℝ (Fin D) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → ℝ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} :
    IsSemiConcaveWeakSolOn H ψ T f ↔
      (∃ Kf : ℝ≥0, LipschitzOnWith Kf (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ x, f 0 x = ψ x) ∧
        (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin D)
          ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
          DifferentiableAt ℝ (Function.uncurry f) p ∧
            deriv (fun t ↦ f t p.2) p.1 - H (∇ (f p.1) p.2) = 0) ∧
        (∃ c : ℝ, 0 < c ∧
          ∀ t ∈ Set.Ico 0 T, ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 - f t x)) := by
  rw [isSemiConcaveWeakSolOn_def]

/-- A function `f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ` is a **semi-convex weak solution** on
`[0, T] × ℝ^D` of $\partial_t f - H(\nabla f) = 0$ with initial datum `ψ` if `f` is jointly
Lipschitz on `Set.Icc 0 T ×ˢ Set.univ`, satisfies `f 0 x = ψ x`, satisfies
`∂_t f - H(∇ f) = 0` almost everywhere on `Set.Ioo 0 T ×ˢ Set.univ`, and admits `c > 0` such that
`x ↦ (c / 2) * ‖x‖ ^ 2 + f t x` is convex on `Set.univ` for every `t ∈ Set.Ico 0 T`. -/
def IsSemiConvexWeakSolOn {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  (∃ Kf : ℝ≥0, LipschitzOnWith Kf (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ)) ∧
    (∀ x, f 0 x = ψ x) ∧
    (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin D)
      ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
      DifferentiableAt ℝ (Function.uncurry f) p ∧
        deriv (fun t ↦ f t p.2) p.1 - H (∇ (f p.1) p.2) = 0) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ t ∈ Set.Ico 0 T, ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 + f t x))

/-- Definitional unfolding of `IsSemiConvexWeakSolOn`. -/
theorem isSemiConvexWeakSolOn_def {D : ℕ} (H : EuclideanSpace ℝ (Fin D) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin D) → ℝ) (T : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ) :
    IsSemiConvexWeakSolOn H ψ T f =
      ((∃ Kf : ℝ≥0, LipschitzOnWith Kf (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ x, f 0 x = ψ x) ∧
        (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin D)
          ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
          DifferentiableAt ℝ (Function.uncurry f) p ∧
            deriv (fun t ↦ f t p.2) p.1 - H (∇ (f p.1) p.2) = 0) ∧
        (∃ c : ℝ, 0 < c ∧
          ∀ t ∈ Set.Ico 0 T, ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 + f t x))) := by
  rw [IsSemiConvexWeakSolOn]

@[simp, grind =]
theorem isSemiConvexWeakSolOn_iff {D : ℕ} {H : EuclideanSpace ℝ (Fin D) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin D) → ℝ} {T : ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} :
    IsSemiConvexWeakSolOn H ψ T f ↔
      (∃ Kf : ℝ≥0, LipschitzOnWith Kf (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ)) ∧
        (∀ x, f 0 x = ψ x) ∧
        (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin D)
          ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
          DifferentiableAt ℝ (Function.uncurry f) p ∧
            deriv (fun t ↦ f t p.2) p.1 - H (∇ (f p.1) p.2) = 0) ∧
        (∃ c : ℝ, 0 < c ∧
          ∀ t ∈ Set.Ico 0 T, ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 + f t x)) := by
  rw [isSemiConvexWeakSolOn_def]

/-! ### $C^1$ radial majorants and pointwise PDE at differentiability points -/

section RadialMajorant

private lemma exists_radius_of_isLittleO {F : Type*} [NormedAddCommGroup F]
    {r : F → ℝ} {z₀ : F} (hr : r =o[𝓝 z₀] fun z ↦ z - z₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ z, ‖z - z₀‖ < d → |r z| ≤ (ε / 2) * ‖z - z₀‖ := by
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hr.bound (half_pos hε))
  refine ⟨d, hd, fun z hz ↦ ?_⟩
  have hle := hball z (mem_ball_iff_norm.2 hz)
  rwa [Real.norm_eq_abs] at hle

private noncomputable def radialRateRadius {F : Type*} [NormedAddCommGroup F]
    {r : F → ℝ} {z₀ : F} (hr : r =o[𝓝 z₀] fun z ↦ z - z₀) (ε : ℝ) (hε : 0 < ε) : ℝ :=
  Classical.choose (exists_radius_of_isLittleO hr hε)

private lemma radialRateRadius_spec {F : Type*} [NormedAddCommGroup F]
    {r : F → ℝ} {z₀ : F} (hr : r =o[𝓝 z₀] fun z ↦ z - z₀) {ε : ℝ} (hε : 0 < ε) :
    0 < radialRateRadius hr ε hε ∧
      ∀ z, ‖z - z₀‖ < radialRateRadius hr ε hε → |r z| ≤ (ε / 2) * ‖z - z₀‖ :=
  Classical.choose_spec (exists_radius_of_isLittleO hr hε)

private noncomputable def radialRateSeq {F : Type*} [NormedAddCommGroup F]
    {r : F → ℝ} {z₀ : F} (hr : r =o[𝓝 z₀] fun z ↦ z - z₀) : ℕ → ℝ
  | 0 => min (radialRateRadius hr (1 / 2) (by norm_num)) 1
  | n + 1 =>
      min (radialRateRadius hr ((1 / 2) ^ (n + 2)) (by positivity)) (radialRateSeq hr n / 2)

private lemma radialRateSeq_pos {F : Type*} [NormedAddCommGroup F]
    {r : F → ℝ} {z₀ : F} (hr : r =o[𝓝 z₀] fun z ↦ z - z₀) (n : ℕ) :
    0 < radialRateSeq hr n := by
  induction n with
  | zero => exact lt_min (radialRateRadius_spec hr (by norm_num)).1 zero_lt_one
  | succ n ih => exact lt_min (radialRateRadius_spec hr (by positivity)).1 (half_pos ih)

private lemma radialRateSeq_le_pow {F : Type*} [NormedAddCommGroup F]
    {r : F → ℝ} {z₀ : F} (hr : r =o[𝓝 z₀] fun z ↦ z - z₀) (n : ℕ) :
    radialRateSeq hr n ≤ (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [radialRateSeq]
  | succ n ih =>
      calc radialRateSeq hr (n + 1) ≤ radialRateSeq hr n / 2 := min_le_right _ _
        _ ≤ (1 / 2 : ℝ) ^ n / 2 := by gcongr
        _ = (1 / 2 : ℝ) ^ (n + 1) := by ring

private lemma radialRateSeq_bound {F : Type*} [NormedAddCommGroup F]
    {r : F → ℝ} {z₀ : F} (hr : r =o[𝓝 z₀] fun z ↦ z - z₀) (n : ℕ) {z : F}
    (hz : ‖z - z₀‖ < radialRateSeq hr n) :
    |r z| ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖z - z₀‖ := by
  cases n with
  | zero =>
      have hle := (radialRateRadius_spec hr (by norm_num)).2 z
        (hz.trans_le (min_le_left _ _))
      calc |r z| ≤ ((1 / 2 : ℝ) / 2) * ‖z - z₀‖ := hle
        _ ≤ (1 / 2 : ℝ) ^ 1 * ‖z - z₀‖ := by gcongr; norm_num
  | succ n =>
      have hle := (radialRateRadius_spec hr (by positivity)).2 z
        (hz.trans_le (min_le_left _ _))
      calc |r z| ≤ ((1 / 2 : ℝ) ^ (n + 2) / 2) * ‖z - z₀‖ := hle
        _ ≤ (1 / 2 : ℝ) ^ (n + 2) * ‖z - z₀‖ := by
            gcongr
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 2)]

private noncomputable def radialSlopeTerm (δ : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) ^ n * (min (max u 0) (δ (n + 1) / 2) / (δ (n + 1) / 2))

private lemma radialSlopeTerm_nonneg {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (n : ℕ) (u : ℝ) :
    0 ≤ radialSlopeTerm δ n u := by
  have ha : 0 < δ (n + 1) / 2 := half_pos (hδ (n + 1))
  have hnum : 0 ≤ min (max u 0) (δ (n + 1) / 2) := le_min (le_max_right u 0) ha.le
  unfold radialSlopeTerm
  positivity

private lemma radialSlopeTerm_le {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (n : ℕ) (u : ℝ) :
    radialSlopeTerm δ n u ≤ (1 / 2 : ℝ) ^ n := by
  have ha : 0 < δ (n + 1) / 2 := half_pos (hδ (n + 1))
  have hdiv : min (max u 0) (δ (n + 1) / 2) / (δ (n + 1) / 2) ≤ 1 :=
    (div_le_one ha).2 (min_le_right _ _)
  unfold radialSlopeTerm
  calc (1 / 2 : ℝ) ^ n * (min (max u 0) (δ (n + 1) / 2) / (δ (n + 1) / 2))
    _ ≤ (1 / 2 : ℝ) ^ n * 1 := by gcongr
    _ = (1 / 2 : ℝ) ^ n := mul_one _

private noncomputable def radialSlopeProfile (δ : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑' n : ℕ, radialSlopeTerm δ n u

private lemma continuous_radialSlopeProfile {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    Continuous (radialSlopeProfile δ) := by
  refine continuous_tsum (fun n ↦ ?_) summable_geometric_two fun n u ↦ ?_
  · unfold radialSlopeTerm; fun_prop
  · rw [Real.norm_eq_abs, abs_of_nonneg (radialSlopeTerm_nonneg hδ n u)]
    exact radialSlopeTerm_le hδ n u

private lemma radialSlopeProfile_zero {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    radialSlopeProfile δ 0 = 0 := by
  simp [radialSlopeProfile, radialSlopeTerm, min_eq_left (half_pos (hδ _)).le]

private lemma radialSlopeProfile_nonneg {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (u : ℝ) :
    0 ≤ radialSlopeProfile δ u :=
  tsum_nonneg fun n ↦ radialSlopeTerm_nonneg hδ n u

private lemma radialSlopeProfile_ge {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (n : ℕ) {u : ℝ}
    (hu : δ (n + 1) / 2 ≤ u) :
    2 * (1 / 2 : ℝ) ^ (n + 1) ≤ radialSlopeProfile δ u := by
  have ha : 0 < δ (n + 1) / 2 := half_pos (hδ (n + 1))
  have hsum : Summable (fun k ↦ radialSlopeTerm δ k u) :=
    Summable.of_nonneg_of_le (radialSlopeTerm_nonneg hδ · u) (radialSlopeTerm_le hδ · u)
      summable_geometric_two
  have hterm : radialSlopeTerm δ n u = 2 * (1 / 2 : ℝ) ^ (n + 1) := by
    simp only [radialSlopeTerm, max_eq_left (ha.le.trans hu), min_eq_right hu, div_self ha.ne',
      mul_one]
    ring
  calc 2 * (1 / 2 : ℝ) ^ (n + 1) = radialSlopeTerm δ n u := hterm.symm
    _ ≤ ∑' k : ℕ, radialSlopeTerm δ k u := hsum.le_tsum n fun k _ ↦ radialSlopeTerm_nonneg hδ k u

private noncomputable def radialAntideriv (δ : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, radialSlopeProfile δ u

private lemma hasDerivAt_radialAntideriv {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (r : ℝ) :
    HasDerivAt (radialAntideriv δ) (radialSlopeProfile δ r) r :=
  ((continuous_radialSlopeProfile hδ).integral_hasStrictDerivAt 0 r).hasDerivAt

private lemma radialAntideriv_ge {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (n : ℕ) {r : ℝ}
    (hr : δ (n + 1) ≤ r) :
    (1 / 2 : ℝ) ^ (n + 1) * r ≤ radialAntideriv δ r := by
  have hr_pos : 0 < r := (hδ (n + 1)).trans_le hr
  have hcont := continuous_radialSlopeProfile hδ
  have hsplit : radialAntideriv δ r =
      (∫ u in (0 : ℝ)..(r / 2), radialSlopeProfile δ u) +
        (∫ u in (r / 2)..r, radialSlopeProfile δ u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (r / 2)) (hcont.intervalIntegrable (r / 2) r)).symm
  have hfirst : 0 ≤ ∫ u in (0 : ℝ)..(r / 2), radialSlopeProfile δ u :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ radialSlopeProfile_nonneg hδ _
  have hsecond : (1 / 2 : ℝ) ^ (n + 1) * r ≤ ∫ u in (r / 2)..r, radialSlopeProfile δ u := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : r / 2 ≤ r)
      (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable (r / 2) r)
      fun u hu ↦ radialSlopeProfile_ge hδ n (by linarith [hu.1])
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
    calc (1 / 2 : ℝ) ^ (n + 1) * r = (r - r / 2) * (2 * (1 / 2 : ℝ) ^ (n + 1)) := by ring
      _ ≤ ∫ u in (r / 2)..r, radialSlopeProfile δ u := hmono
  linarith

private def spaceTimeQuadSq {E : Type*} [NormedAddCommGroup E] (z₀ q : ℝ × E) : ℝ :=
  (q.1 - z₀.1) ^ 2 + ‖q.2 - z₀.2‖ ^ 2

private noncomputable def spaceTimeEuclid {E : Type*} [NormedAddCommGroup E] (z₀ q : ℝ × E) : ℝ :=
  Real.sqrt (spaceTimeQuadSq z₀ q)

private lemma norm_sub_le_spaceTimeEuclid {E : Type*} [NormedAddCommGroup E] (z₀ q : ℝ × E) :
    ‖q - z₀‖ ≤ spaceTimeEuclid z₀ q := by
  refine Real.le_sqrt_of_sq_le ?_
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have h1 : ‖q.1 - z₀.1‖ ^ 2 ≤ spaceTimeQuadSq z₀ q := by
    rw [Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h2 : ‖q.2 - z₀.2‖ ^ 2 ≤ spaceTimeQuadSq z₀ q :=
    le_add_of_nonneg_left (sq_nonneg _)
  rcases le_total ‖q.1 - z₀.1‖ ‖q.2 - z₀.2‖ with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

private lemma spaceTimeEuclid_le_two_mul_norm_sub {E : Type*} [NormedAddCommGroup E]
    (z₀ q : ℝ × E) :
    spaceTimeEuclid z₀ q ≤ 2 * ‖q - z₀‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : |q.1 - z₀.1| ≤ ‖q - z₀‖ := by
    simpa [Real.norm_eq_abs] using norm_fst_le (q - z₀)
  have h2 : ‖q.2 - z₀.2‖ ≤ ‖q - z₀‖ := norm_snd_le (q - z₀)
  have h1sq : (q.1 - z₀.1) ^ 2 ≤ ‖q - z₀‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2sq : ‖q.2 - z₀.2‖ ^ 2 ≤ ‖q - z₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  unfold spaceTimeQuadSq
  nlinarith [sq_nonneg ‖q - z₀‖]

private lemma spaceTimeQuadSq_eq_zero_iff {E : Type*} [NormedAddCommGroup E] (z₀ q : ℝ × E) :
    spaceTimeQuadSq z₀ q = 0 ↔ q = z₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, spaceTimeQuadSq]⟩
  have h1 : (q.1 - z₀.1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (q.1 - z₀.1), sq_nonneg ‖q.2 - z₀.2‖,
      show (q.1 - z₀.1) ^ 2 + ‖q.2 - z₀.2‖ ^ 2 = 0 from h]
  have h2 : ‖q.2 - z₀.2‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg (q.1 - z₀.1), sq_nonneg ‖q.2 - z₀.2‖,
      show (q.1 - z₀.1) ^ 2 + ‖q.2 - z₀.2‖ ^ 2 = 0 from h]
  exact Prod.ext (sub_eq_zero.1 (sq_eq_zero_iff.1 h1))
    (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h2)))

private lemma hasFDerivAt_spaceTimeQuadSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z₀ q : ℝ × E) :
    HasFDerivAt (spaceTimeQuadSq z₀)
      ((2 * (q.1 - z₀.1)) • ContinuousLinearMap.fst ℝ ℝ E +
        (2 : ℝ) • ((innerSL ℝ (q.2 - z₀.2)).comp (ContinuousLinearMap.snd ℝ ℝ E))) q := by
  have h1 : HasFDerivAt (fun p : ℝ × E ↦ (p.1 - z₀.1) ^ 2)
      ((2 * (q.1 - z₀.1)) • ContinuousLinearMap.fst ℝ ℝ E) q := by
    have hf : HasDerivAt (fun s : ℝ ↦ (s - z₀.1) ^ 2) (2 * (q.1 - z₀.1)) q.1 := by
      simpa using ((hasDerivAt_id q.1).sub_const z₀.1).fun_pow 2
    exact hf.comp_hasFDerivAt q (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 : HasFDerivAt (fun p : ℝ × E ↦ ‖p.2 - z₀.2‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (q.2 - z₀.2)).comp (ContinuousLinearMap.snd ℝ ℝ E))) q := by
    have hsub : HasFDerivAt (fun p : ℝ × E ↦ p.2 - z₀.2)
        (ContinuousLinearMap.snd ℝ ℝ E) q :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const z₀.2
    simpa [two_smul] using HasFDerivAt.norm_sq hsub
  exact h1.add h2

private lemma hasFDerivAt_spaceTimeEuclid_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z₀ q : ℝ × E} (hq : q ≠ z₀) :
    HasFDerivAt (spaceTimeEuclid z₀)
      ((1 / (2 * spaceTimeEuclid z₀ q)) •
        ((2 * (q.1 - z₀.1)) • ContinuousLinearMap.fst ℝ ℝ E +
          (2 : ℝ) • ((innerSL ℝ (q.2 - z₀.2)).comp (ContinuousLinearMap.snd ℝ ℝ E)))) q := by
  have hpos : spaceTimeQuadSq z₀ q ≠ 0 := by rwa [ne_eq, spaceTimeQuadSq_eq_zero_iff]
  exact (Real.hasDerivAt_sqrt hpos).comp_hasFDerivAt q (hasFDerivAt_spaceTimeQuadSq z₀ q)

private lemma opNorm_fderiv_spaceTimeEuclid_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {z₀ q : ℝ × E} (hq : q ≠ z₀) :
    ‖fderiv ℝ (spaceTimeEuclid z₀) q‖ ≤ 2 := by
  rw [(hasFDerivAt_spaceTimeEuclid_of_ne hq).fderiv]
  have hpos : 0 < spaceTimeEuclid z₀ q := by
    rw [spaceTimeEuclid, Real.sqrt_pos]
    exact lt_of_le_of_ne (by unfold spaceTimeQuadSq; positivity)
      (Ne.symm ((spaceTimeQuadSq_eq_zero_iff z₀ q).not.2 hq))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun v ↦ ?_
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    smul_eq_mul]
  have h1 : |q.1 - z₀.1| ≤ spaceTimeEuclid z₀ q := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (q - z₀)).trans (norm_sub_le_spaceTimeEuclid z₀ q)
  have h2 : ‖q.2 - z₀.2‖ ≤ spaceTimeEuclid z₀ q :=
    (norm_snd_le (q - z₀)).trans (norm_sub_le_spaceTimeEuclid z₀ q)
  have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hnum : |2 * (q.1 - z₀.1) * v.1 + 2 * ⟪q.2 - z₀.2, v.2⟫| ≤
      4 * spaceTimeEuclid z₀ q * ‖v‖ := by
    calc |2 * (q.1 - z₀.1) * v.1 + 2 * ⟪q.2 - z₀.2, v.2⟫|
      _ ≤ |2 * (q.1 - z₀.1) * v.1| + |2 * ⟪q.2 - z₀.2, v.2⟫| := abs_add_le _ _
      _ = 2 * |q.1 - z₀.1| * |v.1| + 2 * |⟪q.2 - z₀.2, v.2⟫| := by simp [abs_mul]
      _ ≤ 2 * spaceTimeEuclid z₀ q * ‖v‖ + 2 * (‖q.2 - z₀.2‖ * ‖v.2‖) := by
          gcongr
          exact abs_real_inner_le_norm _ _
      _ ≤ 2 * spaceTimeEuclid z₀ q * ‖v‖ + 2 * (spaceTimeEuclid z₀ q * ‖v‖) := by gcongr
      _ = 4 * spaceTimeEuclid z₀ q * ‖v‖ := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.2 (mul_pos zero_lt_two hpos))]
  calc (1 / (2 * spaceTimeEuclid z₀ q)) *
        |2 * (q.1 - z₀.1) * v.1 + 2 * ⟪q.2 - z₀.2, v.2⟫|
    _ ≤ (1 / (2 * spaceTimeEuclid z₀ q)) * (4 * spaceTimeEuclid z₀ q * ‖v‖) := by gcongr
    _ = 2 * ‖v‖ := by
        have : 2 * spaceTimeEuclid z₀ q ≠ 0 := by positivity
        field_simp
        ring

private lemma hasFDerivAt_radialMajorant_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (z₀ : ℝ × E) :
    HasFDerivAt (fun q : ℝ × E ↦ radialAntideriv δ (spaceTimeEuclid z₀ q))
      (0 : ℝ × E →L[ℝ] ℝ) z₀ := by
  have hη_zero : radialAntideriv δ (spaceTimeEuclid z₀ z₀) = 0 := by
    simp [spaceTimeEuclid, spaceTimeQuadSq, radialAntideriv]
  rw [hasFDerivAt_iff_isLittleO]
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  have hcont0 : ContinuousAt (radialSlopeProfile δ) 0 :=
    (continuous_radialSlopeProfile hδ).continuousAt
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨r₀, hr₀, hball⟩ := hcont0 (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hr₀)] with q hq
  have hq_norm : ‖q - z₀‖ < r₀ / 2 := mem_ball_iff_norm.1 hq
  have hρ_nonneg : 0 ≤ spaceTimeEuclid z₀ q := Real.sqrt_nonneg _
  have hρ_lt : spaceTimeEuclid z₀ q < r₀ := by
    linarith [spaceTimeEuclid_le_two_mul_norm_sub z₀ q]
  have hη_nonneg : 0 ≤ radialAntideriv δ (spaceTimeEuclid z₀ q) :=
    intervalIntegral.integral_nonneg hρ_nonneg fun _ _ ↦ radialSlopeProfile_nonneg hδ _
  have hη_le : radialAntideriv δ (spaceTimeEuclid z₀ q) ≤ (ε / 2) * spaceTimeEuclid z₀ q := by
    have hmono := intervalIntegral.integral_mono_on hρ_nonneg
      ((continuous_radialSlopeProfile hδ).intervalIntegrable 0 (spaceTimeEuclid z₀ q))
      (intervalIntegrable_const (μ := volume)) fun u hu ↦ by
        have hu_dist : dist u 0 < r₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
          exact hu.2.trans_lt hρ_lt
        have hbu := hball hu_dist
        rw [radialSlopeProfile_zero hδ, Real.dist_eq, sub_zero, abs_of_nonneg
          (radialSlopeProfile_nonneg hδ u)] at hbu
        exact hbu.le
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans_eq (mul_comm _ _)
  simp only [hη_zero, sub_zero, zero_apply, Real.norm_eq_abs, abs_of_nonneg hη_nonneg]
  calc radialAntideriv δ (spaceTimeEuclid z₀ q)
    _ ≤ (ε / 2) * spaceTimeEuclid z₀ q := hη_le
    _ ≤ (ε / 2) * (2 * ‖q - z₀‖) := by
        gcongr
        exact spaceTimeEuclid_le_two_mul_norm_sub z₀ q
    _ = ε * ‖q - z₀‖ := by ring

private lemma contDiff_radialMajorant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (z₀ : ℝ × E) :
    ContDiff ℝ 1 (fun q : ℝ × E ↦ radialAntideriv δ (spaceTimeEuclid z₀ q)) := by
  set η : ℝ × E → ℝ := fun q ↦ radialAntideriv δ (spaceTimeEuclid z₀ q)
  have hhas_z₀ : HasFDerivAt η (0 : ℝ × E →L[ℝ] ℝ) z₀ := hasFDerivAt_radialMajorant_zero hδ z₀
  have hcd_ne : ∀ q : ℝ × E, q ≠ z₀ → ContDiffAt ℝ 1 η q := fun q hq ↦ by
    have hpos : spaceTimeQuadSq z₀ q ≠ 0 := by rwa [ne_eq, spaceTimeQuadSq_eq_zero_iff]
    have hq_cd : ContDiff ℝ ⊤ (spaceTimeQuadSq z₀) :=
      ((contDiff_fst.sub contDiff_const).pow 2).add
        ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))
    have hρ_cd : ContDiffAt ℝ 1 (spaceTimeEuclid z₀) q :=
      (hq_cd.contDiffAt.of_le (by simp)).sqrt hpos
    have hG_cd : ContDiff ℝ 1 (radialAntideriv δ) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun r ↦ (hasDerivAt_radialAntideriv hδ r).differentiableAt, ?_⟩
      have heq : deriv (radialAntideriv δ) = radialSlopeProfile δ :=
        funext fun r ↦ (hasDerivAt_radialAntideriv hδ r).deriv
      rw [heq]
      exact continuous_radialSlopeProfile hδ
    exact hG_cd.contDiffAt.comp q hρ_cd
  have hdiff_all : Differentiable ℝ η := fun q ↦ by
    rcases eq_or_ne q z₀ with hq0 | hq
    · rw [hq0]; exact hhas_z₀.differentiableAt
    · exact (hcd_ne q hq).differentiableAt one_ne_zero
  have hnorm_fderiv : ∀ q : ℝ × E,
      ‖fderiv ℝ η q‖ ≤ 2 * radialSlopeProfile δ (spaceTimeEuclid z₀ q) :=
    fun q ↦ by
      rcases eq_or_ne q z₀ with hq0 | hq
      · rw [hq0, hhas_z₀.fderiv, norm_zero]
        have : 0 ≤ radialSlopeProfile δ (spaceTimeEuclid z₀ z₀) := radialSlopeProfile_nonneg hδ _
        positivity
      · have hρ_diff : DifferentiableAt ℝ (spaceTimeEuclid z₀) q :=
          (hasFDerivAt_spaceTimeEuclid_of_ne hq).differentiableAt
        have hcomp : HasFDerivAt η
            (radialSlopeProfile δ (spaceTimeEuclid z₀ q) • fderiv ℝ (spaceTimeEuclid z₀) q) q :=
          (hasDerivAt_radialAntideriv hδ (spaceTimeEuclid z₀ q)).comp_hasFDerivAt q
            hρ_diff.hasFDerivAt
        rw [hcomp.fderiv, norm_smul, Real.norm_of_nonneg (radialSlopeProfile_nonneg hδ _)]
        calc radialSlopeProfile δ (spaceTimeEuclid z₀ q) * ‖fderiv ℝ (spaceTimeEuclid z₀) q‖
          _ ≤ radialSlopeProfile δ (spaceTimeEuclid z₀ q) * 2 :=
              mul_le_mul_of_nonneg_left (opNorm_fderiv_spaceTimeEuclid_le hq)
                (radialSlopeProfile_nonneg hδ _)
          _ = 2 * radialSlopeProfile δ (spaceTimeEuclid z₀ q) := mul_comm _ _
  have hcont_fderiv : Continuous (fderiv ℝ η) := by
    rw [continuous_iff_continuousAt]
    intro q
    rcases eq_or_ne q z₀ with hq0 | hq
    · rw [hq0, ContinuousAt, hhas_z₀.fderiv, tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Continuous
          (fun p : ℝ × E ↦ 2 * radialSlopeProfile δ (spaceTimeEuclid z₀ p)) := by
        have hρ_cont : Continuous (spaceTimeEuclid z₀) := by
          unfold spaceTimeEuclid spaceTimeQuadSq
          fun_prop
        exact continuous_const.mul ((continuous_radialSlopeProfile hδ).comp hρ_cont)
      have hbound0 : 2 * radialSlopeProfile δ (spaceTimeEuclid z₀ z₀) = 0 := by
        simp [spaceTimeEuclid, spaceTimeQuadSq, radialSlopeProfile_zero hδ]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_fderiv
        (hbound0 ▸ hbound.tendsto z₀)
    · exact (hcd_ne q hq).continuousAt_fderiv one_ne_zero
  exact (contDiff_one_iff_fderiv (𝕜 := ℝ)).2 ⟨hdiff_all, hcont_fderiv⟩

private lemma exists_contDiff_radialMajorant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {r : ℝ × E → ℝ} {z₀ : ℝ × E}
    (hr : r =o[𝓝 z₀] fun z ↦ z - z₀) :
    ∃ η : ℝ × E → ℝ, ContDiff ℝ 1 η ∧ η z₀ = 0 ∧ HasFDerivAt η (0 : ℝ × E →L[ℝ] ℝ) z₀ ∧
      ∀ᶠ q in 𝓝 z₀, r q ≤ η q := by
  classical
  set δ := radialRateSeq hr
  have hδ : ∀ n, 0 < δ n := radialRateSeq_pos hr
  set η : ℝ × E → ℝ := fun q ↦ radialAntideriv δ (spaceTimeEuclid z₀ q)
  have hη0 : η z₀ = 0 := by simp [η, spaceTimeEuclid, spaceTimeQuadSq, radialAntideriv]
  refine ⟨η, contDiff_radialMajorant hδ z₀, hη0, hasFDerivAt_radialMajorant_zero hδ z₀, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z₀ (hδ 0)] with q hq
  rcases eq_or_ne q z₀ with hq0 | hne
  · have hr0 : r z₀ = 0 := by
      have hb := (hr.bound zero_lt_one).self_of_nhds
      simpa using hb
    simp [hq0, hr0, hη0]
  have hnorm_pos : 0 < ‖q - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hnorm_lt0 : ‖q - z₀‖ < δ 0 := mem_ball_iff_norm.1 hq
  have hex : ∃ k : ℕ, δ (k + 1) ≤ ‖q - z₀‖ := by
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds hnorm_pos)).exists
    exact ⟨k, (radialRateSeq_le_pow hr (k + 1)).trans hk.le⟩
  set n := Nat.find hex
  have hn_ge : δ (n + 1) ≤ ‖q - z₀‖ := Nat.find_spec hex
  have hn_lt : ‖q - z₀‖ < δ n := by
    cases hn : n with
    | zero => exact hnorm_lt0
    | succ m =>
        have hlt_find : m < Nat.find hex := by omega
        exact lt_of_not_ge (Nat.find_min hex hlt_find)
  calc r q ≤ |r q| := le_abs_self _
    _ ≤ (1 / 2 : ℝ) ^ (n + 1) * ‖q - z₀‖ := radialRateSeq_bound hr n hn_lt
    _ ≤ (1 / 2 : ℝ) ^ (n + 1) * spaceTimeEuclid z₀ q := by
        gcongr
        exact norm_sub_le_spaceTimeEuclid z₀ q
    _ ≤ η q := radialAntideriv_ge hδ n (hn_ge.trans (norm_sub_le_spaceTimeEuclid z₀ q))

/-- Time derivative of a jointly differentiable space-time function `w` equals its Fréchet
derivative evaluated on `(1, 0)`. -/
theorem deriv_eq_fderiv_apply_one_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (t, x)) :
    deriv (fun s ↦ w s x) t = fderiv ℝ (Function.uncurry w) (t, x) (1, 0) := by
  have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact (hw.hasFDerivAt.comp_hasDerivAt t hline).deriv

/-- Spatial gradient of a jointly differentiable space-time function `w` equals the Riesz dual of
the spatial component of its space-time Fréchet derivative. -/
theorem gradient_eq_toDual_symm_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {w : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hw : DifferentiableAt ℝ (Function.uncurry w) (t, x)) :
    ∇ (w t) x =
      (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (Function.uncurry w) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
  have hinr : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hslice : HasFDerivAt (w t)
      ((fderiv ℝ (Function.uncurry w) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
    hw.hasFDerivAt.comp x hinr
  rw [gradient, hslice.fderiv]

private lemma deriv_sub_hamiltonian_le_zero_of_subsolution {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsub : TauCeti.PDE.IsEvolutiveHJSubsolutionOn (fun _ p ↦ -H p) (Set.Ioi 0) Set.univ g)
    (ht : t ∈ Set.Ioi 0)
    (hdiff : DifferentiableAt ℝ (Function.uncurry g) (t, x)) :
    deriv (fun s ↦ g s x) t - H (∇ (g t) x) ≤ 0 := by
  set u := Function.uncurry g
  set z₀ : ℝ × EuclideanSpace ℝ (Fin D) := (t, x)
  set L := fderiv ℝ u z₀
  have hr : (fun q ↦ u q - u z₀ - L (q - z₀)) =o[𝓝 z₀] fun q ↦ q - z₀ :=
    hasFDerivAt_iff_isLittleO.1 hdiff.hasFDerivAt
  obtain ⟨η, hη_cd, hη0, hη_fderiv0, hη_maj⟩ := exists_contDiff_radialMajorant hr
  set φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ :=
    fun s y ↦ u z₀ + L (s - t, y - x) + η (s, y)
  have hφ_cd : ContDiffAt ℝ 1 (Function.uncurry φ) (t, x) := by
    have hlin : ContDiff ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin D) ↦ u z₀ + L (q - z₀)) :=
      contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
    exact (hlin.add hη_cd).contDiffAt
  have htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ g φ t x := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    have hL0 : L (0, 0) = 0 := map_zero L
    refine ⟨ht, trivial, by simp [φ, u, z₀, hη0, hL0], ?_⟩
    filter_upwards [nhdsWithin_le_nhds hη_maj] with q hq
    have hq_sub : q - z₀ = (q.1 - t, q.2 - x) := rfl
    change u q ≤ u z₀ + L (q.1 - t, q.2 - x) + η q
    rw [← hq_sub]
    linarith
  have hφ_fderiv : HasFDerivAt (Function.uncurry φ) L z₀ := by
    have hsub_id : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin D) ↦ q - z₀)
        (ContinuousLinearMap.id ℝ _) z₀ :=
      (hasFDerivAt_id z₀).sub_const z₀
    have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin D) ↦ u z₀ + L (q - z₀)) L z₀ := by
      simpa using (L.hasFDerivAt.comp z₀ hsub_id).const_add (u z₀)
    have heq : Function.uncurry φ =
        fun q : ℝ × EuclideanSpace ℝ (Fin D) ↦ (u z₀ + L (q - z₀)) + η q := rfl
    rw [heq]
    simpa using h1.fun_add hη_fderiv0
  have hd_eq : deriv (fun s ↦ φ s x) t = deriv (fun s ↦ g s x) t := by
    rw [deriv_eq_fderiv_apply_one_zero hφ_fderiv.differentiableAt,
      deriv_eq_fderiv_apply_one_zero hdiff, hφ_fderiv.fderiv]
  have hg_eq : ∇ (φ t) x = ∇ (g t) x := by
    rw [gradient_eq_toDual_symm_fderiv hφ_fderiv.differentiableAt,
      gradient_eq_toDual_symm_fderiv hdiff, hφ_fderiv.fderiv]
  have hres := (TauCeti.PDE.isEvolutiveHJSubsolutionOn_iff.1 hsub) t x φ hφ_cd htouch
  rw [hd_eq, hg_eq] at hres
  linarith

end RadialMajorant

/-- **Pointwise PDE at differentiability points of evolutionary viscosity solutions.** If `g` is
an evolutionary Hamilton–Jacobi viscosity solution of $\partial_t g - H(\nabla g) = 0$ on
`Set.Ioi 0 ×ˢ Set.univ` and `Function.uncurry g` is differentiable at `(t, x)` with `t > 0`,
then `deriv (fun s ↦ g s x) t - H (∇ (g t) x) = 0`. -/
theorem deriv_sub_hamiltonian_eq_zero_of_differentiableAt {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hsol : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ -H p) (Set.Ioi 0) Set.univ g)
    (ht : t ∈ Set.Ioi 0)
    (hdiff : DifferentiableAt ℝ (Function.uncurry g) (t, x)) :
    deriv (fun s ↦ g s x) t - H (∇ (g t) x) = 0 := by
  obtain ⟨hsub, hsup⟩ := TauCeti.PDE.isEvolutiveHJSolutionOn_iff.1 hsol
  have hle1 := deriv_sub_hamiltonian_le_zero_of_subsolution hsub ht hdiff
  have hsub_neg : TauCeti.PDE.IsEvolutiveHJSubsolutionOn
      (fun _ p ↦ -(-H (-p))) (Set.Ioi 0) Set.univ (fun s y ↦ -g s y) :=
    TauCeti.PDE.isEvolutiveHJSupersolutionOn_iff_neg.mp hsup
  have hle2 := deriv_sub_hamiltonian_le_zero_of_subsolution hsub_neg ht hdiff.neg
  have hd_neg : deriv (fun s ↦ -g s x) t = -deriv (fun s ↦ g s x) t := deriv.neg
  have hg_neg : ∇ (fun y ↦ -g t y) x = -∇ (g t) x := TauCeti.gradient_neg
  rw [hd_neg, hg_neg, neg_neg] at hle2
  linarith

/-! ### Regular viscosity solutions are semi-concave and semi-convex weak solutions -/

section RegularViscosity

/-- Spatial slice differentiability from joint space-time differentiability. -/
theorem differentiableAt_slice_of_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → ℝ} {t : ℝ} {x : E}
    (hdiff : DifferentiableAt ℝ (Function.uncurry g) (t, x)) :
    DifferentiableAt ℝ (g t) x := by
  have hinr : DifferentiableAt ℝ (fun y : E ↦ (t, y)) x :=
    (differentiableAt_const t).prodMk differentiableAt_id
  simpa [Function.comp_def] using hdiff.comp x hinr

private lemma convexOn_limit_at_zero {D : ℕ} {T : ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin D) → ℝ} (hT : 0 < T)
    (hφ_cont : ∀ x, ContinuousWithinAt (fun t ↦ φ t x) (Set.Icc 0 T) 0)
    (hconv_pos : ∀ t ∈ Set.Ioo 0 T, ConvexOn ℝ Set.univ (φ t)) :
    ConvexOn ℝ Set.univ (φ 0) := by
  set s : ℕ → ℝ := fun n ↦ min (T / 2) (1 / ((n : ℝ) + 1))
  have hs_mem : ∀ n : ℕ, s n ∈ Set.Ioo 0 T := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨lt_min (half_pos hT) (one_div_pos.2 hn_pos), ?_⟩
    exact (min_le_left _ _).trans_lt (half_lt_self hT)
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmin := (tendsto_const_nhds (x := T / 2)).min hinv
    simpa [s, min_eq_right (half_pos hT).le] using hmin
  have hs_within : Tendsto s atTop (𝓝[Set.Icc 0 T] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
      (.of_forall fun n ↦ Ioo_subset_Icc_self (hs_mem n))
  have hφ_lim : ∀ x, Tendsto (fun n ↦ φ (s n) x) atTop (𝓝 (φ 0 x)) := fun x ↦
    (hφ_cont x).tendsto.comp hs_within
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hseq : ∀ n : ℕ, φ (s n) (a • x + b • y) ≤ a * φ (s n) x + b * φ (s n) y := fun n ↦ by
    simpa only [smul_eq_mul] using
      (hconv_pos (s n) (hs_mem n)).2 (mem_univ x) (mem_univ y) ha hb hab
  have hrhs : Tendsto (fun n : ℕ ↦ a * φ (s n) x + b * φ (s n) y) atTop
      (𝓝 (a * φ 0 x + b * φ 0 y)) :=
    ((hφ_lim x).const_mul a).add ((hφ_lim y).const_mul b)
  simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto' (hφ_lim _) hrhs hseq

private lemma continuousOn_slice_time_of_lipschitzOnWith {D : ℕ} {T : ℝ} {Kg : ℝ≥0}
    {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hlip : LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (x : EuclideanSpace ℝ (Fin D)) :
    ContinuousOn (fun t ↦ g t x) (Set.Icc 0 T) :=
  hlip.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ ht ↦ ⟨ht, trivial⟩

private lemma regularViscosity_semiConcave_and_semiConvex {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {T : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T)
    (hlip : ∃ Kg : ℝ≥0, LipschitzOnWith Kg (Function.uncurry g) (Set.Icc 0 T ×ˢ Set.univ))
    (hvisc : TauCeti.PDE.IsEvolutiveHJSolutionOn (fun _ p ↦ -H p) (Set.Ioi 0) Set.univ g)
    (hdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hL : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    (∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin D)
      ∂(MeasureTheory.volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)),
      DifferentiableAt ℝ (Function.uncurry g) p ∧
        deriv (fun t ↦ g t p.2) p.1 - H (∇ (g p.1) p.2) = 0) ∧
    (∃ c : ℝ, 0 < c ∧
      (∀ t ∈ Set.Ico 0 T, ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 - g t x)) ∧
      (∀ t ∈ Set.Ico 0 T, ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 + g t x))) := by
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)]
    refine Filter.Eventually.of_forall fun p hp ↦ ?_
    exact ⟨hdiff p.1 hp.1 p.2,
      deriv_sub_hamiltonian_eq_zero_of_differentiableAt hvisc hp.1.1 (hdiff p.1 hp.1 p.2)⟩
  · obtain ⟨L, hL0, hL_lip⟩ := hL
    set c : ℝ := L + 1
    have hc : 0 < c := by positivity
    set cNN : ℝ≥0 := ⟨c, hc.le⟩
    have hcNN : (cNN : ℝ) = L + 1 := rfl
    have hboth : ∀ t ∈ Set.Ioo 0 T,
        ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 - g t x) ∧
          ConvexOn ℝ Set.univ (fun x ↦ (c / 2) * ‖x‖ ^ 2 + g t x) := fun t ht ↦ by
      have hdiff_t : Differentiable ℝ (g t) := fun x ↦
        differentiableAt_slice_of_uncurry (hdiff t ht x)
      have hgrad_lip : LipschitzWith cNN (∇ (g t)) := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        rw [dist_eq_norm, dist_eq_norm, hcNN]
        calc ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖ := hL_lip t (Ioo_subset_Ico_self ht) x y
          _ ≤ (L + 1) * ‖x - y‖ := by gcongr; linarith
      obtain ⟨hsc, hsx⟩ :=
        isSemiConcaveOn_and_isSemiConvexOn_of_lipschitzWith_gradient hdiff_t hgrad_lip
      exact ⟨(TauCeti.isSemiConcaveOn_iff_convexOn isOpen_univ convex_univ).1 hsc,
        ((TauCeti.isSemiConvexOn_iff_convexOn isOpen_univ convex_univ).1 hsx).congr
          fun x _ ↦ add_comm _ _⟩
    obtain ⟨Kg, hKg⟩ := hlip
    refine ⟨c, hc, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · refine convexOn_limit_at_zero hT (fun x ↦ ?_) (fun s hs ↦ (hboth s hs).1)
        exact continuousOn_const.sub (continuousOn_slice_time_of_lipschitzOnWith hKg x) 0
          (left_mem_Icc.2 hT.le)
      · exact (hboth t ⟨ht_pos, ht.2⟩).1
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · refine convexOn_limit_at_zero hT (fun x ↦ ?_) (fun s hs ↦ (hboth s hs).2)
        exact continuousOn_const.add (continuousOn_slice_time_of_lipschitzOnWith hKg x) 0
          (left_mem_Icc.2 hT.le)
      · exact (hboth t ⟨ht_pos, ht.2⟩).2

/-- **Regular viscosity solutions are semi-concave weak solutions.** If `g` is a Cauchy
viscosity solution of $\partial_t g - H(\nabla g) = 0$ on `[0, T] × ℝ^D` (`T > 0`) that is
differentiable on `(0, T) × ℝ^D` and whose spatial gradient `∇ (g t)` is uniformly `L`-Lipschitz
for `t ∈ [0, T)`, then `g` is a semi-concave weak solution on `[0, T] × ℝ^D`. -/
theorem isSemiConcaveWeakSolOn_of_isHJCauchyViscositySol {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {ψ : EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hg : IsHJCauchyViscositySol H ψ T g)
    (hdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hL : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    IsSemiConcaveWeakSolOn H ψ T g := by
  rw [isHJCauchyViscositySol_iff] at hg
  rcases hg with ⟨hlip, hinit, hvisc⟩
  obtain ⟨hae, c, hc, hsc, _⟩ := regularViscosity_semiConcave_and_semiConvex hT hlip hvisc hdiff hL
  rw [isSemiConcaveWeakSolOn_iff]
  exact ⟨hlip, hinit, hae, ⟨c, hc, hsc⟩⟩

/-- **Regular viscosity solutions are semi-convex weak solutions.** Under the same regularity
hypotheses as `isSemiConcaveWeakSolOn_of_isHJCauchyViscositySol`, `g` is also a semi-convex weak
solution on `[0, T] × ℝ^D`. -/
theorem isSemiConvexWeakSolOn_of_isHJCauchyViscositySol {D : ℕ}
    {H : EuclideanSpace ℝ (Fin D) → ℝ} {ψ : EuclideanSpace ℝ (Fin D) → ℝ}
    {T : ℝ} {g : ℝ → EuclideanSpace ℝ (Fin D) → ℝ}
    (hT : 0 < T) (hg : IsHJCauchyViscositySol H ψ T g)
    (hdiff : ∀ t ∈ Set.Ioo 0 T, ∀ x, DifferentiableAt ℝ (Function.uncurry g) (t, x))
    (hL : ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Set.Ico 0 T, ∀ x y, ‖∇ (g t) x - ∇ (g t) y‖ ≤ L * ‖x - y‖) :
    IsSemiConvexWeakSolOn H ψ T g := by
  rw [isHJCauchyViscositySol_iff] at hg
  rcases hg with ⟨hlip, hinit, hvisc⟩
  obtain ⟨hae, c, hc, _, hsx⟩ := regularViscosity_semiConcave_and_semiConvex hT hlip hvisc hdiff hL
  rw [isSemiConvexWeakSolOn_iff]
  exact ⟨hlip, hinit, hae, ⟨c, hc, hsx⟩⟩

end RegularViscosity

end Papers.arxiv_2410_00628
