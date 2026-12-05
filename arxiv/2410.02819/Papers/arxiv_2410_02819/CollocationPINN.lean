

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formalisation contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marien Chenaud, Frédéric Magoulès, José
   Alves, "Physics-Informed Graph-Mesh Networks for PDEs: A hybrid approach for complex
   problems", arXiv:2410.02819v1, https://arxiv.org/abs/2410.02819v1, DOI:
   https://doi.org/10.1016/j.advengsoft.2024.103758. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# Steady-State Collocation Physics-Informed Neural Networks

This module formalizes the steady-state PDE boundary-value framework and pointwise collocation
physics-informed neural network (PINN) losses in Section 1.1 of Marien Chenaud, Frédéric Magoulès,
and José Alves, *Physics-Informed Graph-Mesh Networks for PDEs: A hybrid approach for complex
problems* (`arXiv:2410.02819v1`): steady-state BVPs (`IsSteadyPDESolution`), Hadamard
well-posedness (`IsWellPosedSteadyBVP`, `wellPosedSolutionOp`), collocation losses
(`interiorResidualLoss`, `boundaryCollocationLoss`, `relaxedPINNLoss`), sharp zero-loss
characterizations, Hilbert-space Fréchet derivatives, Hadamard well-posedness of the Euclidean ball
Dirichlet Laplace problem, and concrete harmonic witnesses.

## Main declarations

* `Papers.arxiv_2410_02819.IsSteadyPDESolution`, `Papers.arxiv_2410_02819.dirichletBoundaryOp`,
  `IsWellPosedSteadyBVP`, `wellPosedSolutionOp`: steady-state BVPs and
  Hadamard well-posedness.
* `Papers.arxiv_2410_02819.interiorResidualLoss`, `Papers.arxiv_2410_02819.boundaryCollocationLoss`,
  `relaxedPINNLoss`: mean-squared interior, boundary, and weighted PINN losses.
* `Papers.arxiv_2410_02819.interiorResidualLoss_eq_zero_iff`,
  `Papers.arxiv_2410_02819.boundaryCollocationLoss_eq_zero_iff`,
  `Papers.arxiv_2410_02819.relaxedPINNLoss_eq_zero_iff`,
  `relaxedPINNLoss_eq_zero_of_isSteadyPDESolution`: sharp zero-loss theorems.
* `hasFDerivAt_norm_sq`, `hasFDerivAt_interiorResidualLoss`,
  `hasFDerivAt_boundaryCollocationLoss`, `hasFDerivAt_relaxedPINNLoss`:
  Fréchet differentiability of collocation losses on real inner product spaces.
* `Papers.arxiv_2410_02819.isWellPosedSteadyBVP_ballDirichlet`,
  `Papers.arxiv_2410_02819.planarDiskAffineWitness_zero_loss`,
  `exists_zero_interiorLoss_pos_boundaryLoss`: ball Dirichlet Laplace well-posedness,
  planar zero-loss witness, and infinite shifted harmonic family with positive boundary loss.

## Source correspondence

* Steady-state PDE and BC (`\label{eq:steadyPDE}`, `\label{eq:BCsteady}`, Section 1.1, L119–133):
  `Papers.arxiv_2410_02819.IsSteadyPDESolution`, `Papers.arxiv_2410_02819.dirichletBoundaryOp`,
  `Papers.arxiv_2410_02819.isSteadyPDESolution_dirichlet_iff`.
* Well-posedness (Section 1.1, L133): `Papers.arxiv_2410_02819.IsWellPosedSteadyBVP`,
  `Papers.arxiv_2410_02819.wellPosedSolutionOp`, `Papers.arxiv_2410_02819.wellPosedSolutionOp_spec`,
  `wellPosedSolutionOp_unique`, `continuous_wellPosedSolutionOp`,
  `Papers.arxiv_2410_02819.isWellPosedSteadyBVP_ballDirichlet`.
* Interior collocation loss (Eq. (2), L144–146) and differentiability (L148):
  `interiorResidualLoss`, `interiorResidualLoss_eq_zero_iff`,
  `hasFDerivAt_relaxedPINNLoss`, `hasFDerivAt_affinePotential_loss`.
* Relaxed-BC and boundary losses (`\label{eq:loss-relaxedBC}`, L150–153; `\label{eq:loss-BC}`,
  L157–160): `boundaryCollocationLoss`, `relaxedPINNLoss`,
  `Papers.arxiv_2410_02819.relaxedPINNLoss_eq_zero_iff`,
  `Papers.arxiv_2410_02819.exists_zero_interiorLoss_pos_boundaryLoss`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_02819

open InnerProductSpace Laplacian
open scoped Topology

/-! ### 1. Steady-state boundary-value problems and Hadamard well-posedness -/

section SteadyBVP
variable {E F G₁ G₂ : Type*} [TopologicalSpace E] [Zero G₁] [Zero G₂]

/-- A field `u : E → F` solves the steady-state boundary-value problem on `Ω ⊆ E` with interior
operator `ℰ` and boundary operator `ℬ` if `ℰ u = 0` on `Ω` and `ℬ u = 0` on `frontier Ω`. -/
def IsSteadyPDESolution (Ω : Set E) (ℰ : (E → F) → E → G₁) (ℬ : (E → F) → E → G₂) (u : E → F) :
    Prop := (∀ x ∈ Ω, ℰ u x = 0) ∧ (∀ x ∈ frontier Ω, ℬ u x = 0)

theorem isSteadyPDESolution_def (Ω : Set E) (ℰ : (E → F) → E → G₁) (ℬ : (E → F) → E → G₂)
    (u : E → F) :
    IsSteadyPDESolution Ω ℰ ℬ u = ((∀ x ∈ Ω, ℰ u x = 0) ∧ (∀ x ∈ frontier Ω, ℬ u x = 0)) := rfl

@[simp, grind =] theorem isSteadyPDESolution_iff {Ω : Set E} {ℰ : (E → F) → E → G₁}
    {ℬ : (E → F) → E → G₂} {u : E → F} :
    IsSteadyPDESolution Ω ℰ ℬ u ↔ (∀ x ∈ Ω, ℰ u x = 0) ∧ (∀ x ∈ frontier Ω, ℬ u x = 0) := Iff.rfl

/-- Interior PDE residual vanishing for a steady-state boundary-value solution. -/
theorem IsSteadyPDESolution.interior_eq_zero {Ω : Set E} {ℰ : (E → F) → E → G₁}
    {ℬ : (E → F) → E → G₂} {u : E → F} (hu : IsSteadyPDESolution Ω ℰ ℬ u) {x : E} (hx : x ∈ Ω) :
    ℰ u x = 0 := hu.1 x hx

/-- Boundary operator vanishing on `frontier Ω` for a steady-state boundary-value solution. -/
theorem IsSteadyPDESolution.boundary_eq_zero {Ω : Set E} {ℰ : (E → F) → E → G₁}
    {ℬ : (E → F) → E → G₂} {u : E → F} (hu : IsSteadyPDESolution Ω ℰ ℬ u) {x : E}
    (hx : x ∈ frontier Ω) : ℬ u x = 0 := hu.2 x hx
end SteadyBVP

section DirichletOp

variable {E F G₁ : Type*}

/-- Inhomogeneous Dirichlet boundary operator `(ℬ u)(x) = u(x) - u_b(x)` for target `u_b`. -/
def dirichletBoundaryOp [Sub F] (u_b : E → F) (u : E → F) (x : E) : F := u x - u_b x

theorem dirichletBoundaryOp_def [Sub F] (u_b u : E → F) (x : E) :
    dirichletBoundaryOp u_b u x = u x - u_b x := rfl

@[simp, grind =]
theorem dirichletBoundaryOp_apply [Sub F] (u_b u : E → F) (x : E) :
    dirichletBoundaryOp u_b u x = u x - u_b x := rfl

/-- Pointwise vanishing of `dirichletBoundaryOp u_b u` at `x` is equivalent to `u x = u_b x`. -/
theorem dirichletBoundaryOp_eq_zero_iff [AddGroup F] {u_b u : E → F} {x : E} :
    dirichletBoundaryOp u_b u x = 0 ↔ u x = u_b x := sub_eq_zero

/-- With `dirichletBoundaryOp u_b`, solving the steady-state BVP on `Ω` means `ℰ u x = 0` on `Ω`
and `u x = u_b x` on `frontier Ω`. -/
theorem isSteadyPDESolution_dirichlet_iff [TopologicalSpace E] [AddGroup F] [Zero G₁]
    {Ω : Set E} {ℰ : (E → F) → E → G₁} {u_b u : E → F} :
    IsSteadyPDESolution Ω ℰ (dirichletBoundaryOp u_b) u ↔
      (∀ x ∈ Ω, ℰ u x = 0) ∧ (∀ x ∈ frontier Ω, u x = u_b x) := by simp [sub_eq_zero]

end DirichletOp

section WellPosedness
variable {P U E F G₁ G₂ : Type*}
  [TopologicalSpace P] [TopologicalSpace U] [TopologicalSpace E] [Zero G₁] [Zero G₂]

/-- Hadamard well-posedness of a parameterized steady-state BVP on `Ω ⊆ E` in a trial space `U`
with evaluation map `coeU : U → E → F`: existence, uniqueness, and continuity of `S : P → U`. -/
def IsWellPosedSteadyBVP (Ω : Set E) (coeU : U → E → F)
    (ℰ : P → (E → F) → E → G₁) (ℬ : P → (E → F) → E → G₂) : Prop :=
  ∃ S : P → U, Continuous S ∧ ∀ p : P, IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU (S p)) ∧
    ∀ u : U, IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU u) → u = S p

theorem isWellPosedSteadyBVP_def (Ω : Set E) (coeU : U → E → F)
    (ℰ : P → (E → F) → E → G₁) (ℬ : P → (E → F) → E → G₂) :
    IsWellPosedSteadyBVP Ω coeU ℰ ℬ =
      (∃ S : P → U, Continuous S ∧ ∀ p : P, IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU (S p)) ∧
        ∀ u : U, IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU u) → u = S p) := rfl

variable {Ω : Set E} {coeU : U → E → F} {ℰ : P → (E → F) → E → G₁} {ℬ : P → (E → F) → E → G₂}

/-- Characterization of `IsWellPosedSteadyBVP` via pointwise `∃!` and selector continuity. -/
theorem isWellPosedSteadyBVP_iff_existsUnique :
    IsWellPosedSteadyBVP Ω coeU ℰ ℬ ↔
      ∃ h : ∀ p : P, ∃! u : U, IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU u),
        Continuous (fun p ↦ (h p).choose) := by
  constructor
  · rintro ⟨S, hcont, hS⟩
    have hex : ∀ p : P, ∃! u : U, IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU u) :=
      fun p ↦ ⟨S p, (hS p).1, (hS p).2⟩
    have heq : (fun p ↦ (hex p).choose) = S := funext fun p ↦ (hS p).2 _ (hex p).choose_spec.1
    exact ⟨hex, heq.symm ▸ hcont⟩
  · exact fun ⟨h, hcont⟩ ↦ ⟨fun p ↦ (h p).choose, hcont, fun p ↦ (h p).choose_spec⟩

/-- Pointwise unique existence (`∃!`) of the steady-state BVP solution for each `p : P`. -/
theorem IsWellPosedSteadyBVP.existsUnique (hwp : IsWellPosedSteadyBVP Ω coeU ℰ ℬ) (p : P) :
    ∃! u : U, IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU u) := by
  rcases hwp with ⟨S, _, hS⟩; exact ⟨S p, (hS p).1, (hS p).2⟩

/-- Canonical parameter-to-solution operator `P → U` of a well-posed steady-state BVP. -/
def wellPosedSolutionOp (hwp : IsWellPosedSteadyBVP Ω coeU ℰ ℬ) : P → U := hwp.choose

/-- For every parameter `p : P`, `wellPosedSolutionOp hwp p` solves the steady-state BVP. -/
theorem wellPosedSolutionOp_spec (hwp : IsWellPosedSteadyBVP Ω coeU ℰ ℬ) (p : P) :
    IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU (wellPosedSolutionOp hwp p)) := (hwp.choose_spec.2 p).1

/-- Uniqueness of `wellPosedSolutionOp hwp p` among trial solutions in `U`. -/
theorem wellPosedSolutionOp_unique (hwp : IsWellPosedSteadyBVP Ω coeU ℰ ℬ) {p : P} {u : U}
    (hu : IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU u)) : u = wellPosedSolutionOp hwp p :=
  (hwp.choose_spec.2 p).2 u hu

/-- Continuity of the parameter-to-solution operator `wellPosedSolutionOp hwp : P → U`. -/
theorem continuous_wellPosedSolutionOp (hwp : IsWellPosedSteadyBVP Ω coeU ℰ ℬ) :
    Continuous (wellPosedSolutionOp hwp) := hwp.choose_spec.1

/-- An element `u : U` equals `wellPosedSolutionOp hwp p` iff it solves the BVP at `p`. -/
theorem eq_wellPosedSolutionOp_iff (hwp : IsWellPosedSteadyBVP Ω coeU ℰ ℬ) {p : P} {u : U} :
    u = wellPosedSolutionOp hwp p ↔ IsSteadyPDESolution Ω (ℰ p) (ℬ p) (coeU u) :=
  ⟨fun h ↦ h ▸ wellPosedSolutionOp_spec hwp p, wellPosedSolutionOp_unique hwp⟩
end WellPosedness

/-! ### 2. Collocation residual losses and algebraic perturbation API -/

private lemma norm_add_sq_le_two_mul_add_sq {V : Type*} [SeminormedAddCommGroup V] (a b : V) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma abs_norm_sq_sub_norm_sq_le {V : Type*} [SeminormedAddCommGroup V] (a b : V) :
    |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have hfac : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b)
    (add_nonneg (norm_nonneg a) (norm_nonneg b))

section InteriorLoss
variable {E F G₁ : Type*} [SeminormedAddCommGroup G₁]

/-- Mean-squared interior PDE residual loss `(N : ℝ)⁻¹ * ∑ i, ‖ℰ uHat (x i)‖ ^ 2`. -/
def interiorResidualLoss {N : ℕ} (ℰ : (E → F) → E → G₁) (x : Fin N → E) (uHat : E → F) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ‖ℰ uHat (x i)‖ ^ 2

theorem interiorResidualLoss_def {N : ℕ} (ℰ : (E → F) → E → G₁) (x : Fin N → E) (uHat : E → F) :
    interiorResidualLoss ℰ x uHat = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖ℰ uHat (x i)‖ ^ 2 := rfl

@[simp] theorem interiorResidualLoss_zero (ℰ : (E → F) → E → G₁) (x : Fin 0 → E) (uHat : E → F) :
    interiorResidualLoss ℰ x uHat = 0 := by simp [interiorResidualLoss]

@[simp] theorem interiorResidualLoss_one (ℰ : (E → F) → E → G₁) (x : Fin 1 → E) (uHat : E → F) :
    interiorResidualLoss ℰ x uHat = ‖ℰ uHat (x 0)‖ ^ 2 := by simp [interiorResidualLoss]

/-- The interior residual loss is always nonnegative. -/
theorem interiorResidualLoss_nonneg {N : ℕ} (ℰ : (E → F) → E → G₁) (x : Fin N → E) (uHat : E → F) :
    0 ≤ interiorResidualLoss ℰ x uHat := by rw [interiorResidualLoss_def]; positivity

/-- Each squared collocation residual is bounded by `N` times `interiorResidualLoss`. -/
theorem norm_sq_le_mul_interiorResidualLoss {N : ℕ} (ℰ : (E → F) → E → G₁) (x : Fin N → E)
    (uHat : E → F) (i : Fin N) :
    ‖ℰ uHat (x i)‖ ^ 2 ≤ (N : ℝ) * interiorResidualLoss ℰ x uHat := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [interiorResidualLoss_def, ← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ℰ uHat (x j)‖) (Finset.mem_univ i)

/-- Uniform pointwise residual bound implies a quadratic bound on `interiorResidualLoss`. -/
theorem interiorResidualLoss_le_of_forall_norm_le {N : ℕ} {ℰ : (E → F) → E → G₁} {x : Fin N → E}
    {uHat : E → F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i : Fin N, ‖ℰ uHat (x i)‖ ≤ B) :
    interiorResidualLoss ℰ x uHat ≤ B ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using sq_nonneg B
  · rw [interiorResidualLoss_def]
    have hsum : ∑ i : Fin N, ‖ℰ uHat (x i)‖ ^ 2 ≤ (N : ℝ) * B ^ 2 := by
      calc ∑ i : Fin N, ‖ℰ uHat (x i)‖ ^ 2
          ≤ ∑ _i : Fin N, B ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr (by rw [abs_norm, abs_of_nonneg hB]; exact h i)
        _ = (N : ℝ) * B ^ 2 := by simp
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖ℰ uHat (x i)‖ ^ 2
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = B ^ 2 := inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne') (B ^ 2)

/-- Quadratic triangle perturbation inequality for `interiorResidualLoss`. -/
theorem interiorResidualLoss_le_two_mul_add {N : ℕ} (ℰ : (E → F) → E → G₁) (x : Fin N → E)
    (uHat vHat : E → F) : interiorResidualLoss ℰ x uHat ≤ 2 * interiorResidualLoss ℰ x vHat +
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖ℰ uHat (x i) - ℰ vHat (x i)‖ ^ 2) := by
  rw [interiorResidualLoss_def, interiorResidualLoss_def]
  have hpt : ∀ i : Fin N,
      ‖ℰ uHat (x i)‖ ^ 2 ≤ 2 * ‖ℰ vHat (x i)‖ ^ 2 + 2 * ‖ℰ uHat (x i) - ℰ vHat (x i)‖ ^ 2 :=
    fun i ↦ by simpa [add_sub_cancel] using
      norm_add_sq_le_two_mul_add_sq (ℰ vHat (x i)) (ℰ uHat (x i) - ℰ vHat (x i))
  have hsum : ∑ i : Fin N, ‖ℰ uHat (x i)‖ ^ 2 ≤ 2 * ∑ i : Fin N, ‖ℰ vHat (x i)‖ ^ 2 +
      2 * ∑ i : Fin N, ‖ℰ uHat (x i) - ℰ vHat (x i)‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq
      (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  linarith [mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))]

/-- Local Lipschitz perturbation bound for `interiorResidualLoss` on bounded-residual balls. -/
theorem abs_interiorResidualLoss_sub_le {N : ℕ} {ℰ : (E → F) → E → G₁} {x : Fin N → E}
    {uHat vHat : E → F} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hu : ∀ i : Fin N, ‖ℰ uHat (x i)‖ ≤ R) (hv : ∀ i : Fin N, ‖ℰ vHat (x i)‖ ≤ R)
    (hdiff : ∀ i : Fin N, ‖ℰ uHat (x i) - ℰ vHat (x i)‖ ≤ δ) :
    |interiorResidualLoss ℰ x uHat - interiorResidualLoss ℰ x vHat| ≤ 2 * R * δ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa only [interiorResidualLoss_zero, sub_self, abs_zero] using
      mul_nonneg (mul_nonneg zero_le_two hR) hδ
  · rw [interiorResidualLoss_def, interiorResidualLoss_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    have hpt : ∀ i : Fin N, |‖ℰ uHat (x i)‖ ^ 2 - ‖ℰ vHat (x i)‖ ^ 2| ≤ 2 * R * δ := fun i ↦
      (abs_norm_sq_sub_norm_sq_le _ _).trans <|
        (mul_le_mul (add_le_add (hu i) (hv i)) (hdiff i) (norm_nonneg _) (by linarith)).trans_eq
          (by ring)
    have hsum : |∑ i : Fin N, (‖ℰ uHat (x i)‖ ^ 2 - ‖ℰ vHat (x i)‖ ^ 2)| ≤
        (N : ℝ) * (2 * R * δ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))).trans_eq
      (inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hN.ne') _)
end InteriorLoss

section BoundaryLoss
variable {E F : Type*} [SeminormedAddCommGroup F]

/-- Mean-squared Dirichlet boundary loss `(M : ℝ)⁻¹ * ∑ i, ‖uHat (x_b i) - u_b (x_b i)‖ ^ 2`. -/
def boundaryCollocationLoss {M : ℕ} (x_b : Fin M → E) (u_b uHat : E → F) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, ‖uHat (x_b i) - u_b (x_b i)‖ ^ 2

theorem boundaryCollocationLoss_def {M : ℕ} (x_b : Fin M → E) (u_b uHat : E → F) :
    boundaryCollocationLoss x_b u_b uHat =
      (M : ℝ)⁻¹ * ∑ i : Fin M, ‖uHat (x_b i) - u_b (x_b i)‖ ^ 2 := rfl

/-- `boundaryCollocationLoss` equals `interiorResidualLoss` of `dirichletBoundaryOp u_b`. -/
theorem boundaryCollocationLoss_eq_interiorResidualLoss_dirichlet {M : ℕ}
    (x_b : Fin M → E) (u_b uHat : E → F) :
    boundaryCollocationLoss x_b u_b uHat =
      interiorResidualLoss (dirichletBoundaryOp u_b) x_b uHat := rfl

@[simp] theorem boundaryCollocationLoss_zero (x_b : Fin 0 → E) (u_b uHat : E → F) :
    boundaryCollocationLoss x_b u_b uHat = 0 := by simp [boundaryCollocationLoss]

@[simp] theorem boundaryCollocationLoss_one (x_b : Fin 1 → E) (u_b uHat : E → F) :
    boundaryCollocationLoss x_b u_b uHat = ‖uHat (x_b 0) - u_b (x_b 0)‖ ^ 2 := by
  simp [boundaryCollocationLoss]

@[simp] theorem boundaryCollocationLoss_self {M : ℕ} (x_b : Fin M → E) (u : E → F) :
    boundaryCollocationLoss x_b u u = 0 := by simp [boundaryCollocationLoss]

/-- The Dirichlet boundary collocation loss is always nonnegative. -/
theorem boundaryCollocationLoss_nonneg {M : ℕ} (x_b : Fin M → E) (u_b uHat : E → F) :
    0 ≤ boundaryCollocationLoss x_b u_b uHat := by rw [boundaryCollocationLoss_def]; positivity

/-- Symmetry of `boundaryCollocationLoss` in target and predicted boundary fields. -/
theorem boundaryCollocationLoss_comm {M : ℕ} (x_b : Fin M → E) (u_b uHat : E → F) :
    boundaryCollocationLoss x_b u_b uHat = boundaryCollocationLoss x_b uHat u_b := by
  simp only [boundaryCollocationLoss_def, norm_sub_rev]

/-- Each squared boundary discrepancy is bounded by `M` times `boundaryCollocationLoss`. -/
theorem norm_sub_sq_le_mul_boundaryCollocationLoss {M : ℕ} (x_b : Fin M → E) (u_b uHat : E → F)
    (j : Fin M) :
    ‖uHat (x_b j) - u_b (x_b j)‖ ^ 2 ≤ (M : ℝ) * boundaryCollocationLoss x_b u_b uHat := by
  rw [boundaryCollocationLoss_eq_interiorResidualLoss_dirichlet]
  exact norm_sq_le_mul_interiorResidualLoss (dirichletBoundaryOp u_b) x_b uHat j

/-- Uniform pointwise boundary bound implies a quadratic bound on `boundaryCollocationLoss`. -/
theorem boundaryCollocationLoss_le_of_forall_norm_sub_le {M : ℕ} {x_b : Fin M → E}
    {u_b uHat : E → F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ j : Fin M, ‖uHat (x_b j) - u_b (x_b j)‖ ≤ B) :
    boundaryCollocationLoss x_b u_b uHat ≤ B ^ 2 := by
  rw [boundaryCollocationLoss_eq_interiorResidualLoss_dirichlet]
  exact interiorResidualLoss_le_of_forall_norm_le (ℰ := dirichletBoundaryOp u_b) hB h

/-- Quadratic triangle inequality for `boundaryCollocationLoss` across an intermediate field. -/
theorem boundaryCollocationLoss_le_two_mul_add {M : ℕ} (x_b : Fin M → E) (u_b uHat vHat : E → F) :
    boundaryCollocationLoss x_b u_b uHat ≤
      2 * boundaryCollocationLoss x_b u_b vHat + 2 * boundaryCollocationLoss x_b vHat uHat := by
  have h := interiorResidualLoss_le_two_mul_add (dirichletBoundaryOp u_b) x_b uHat vHat
  simpa only [boundaryCollocationLoss_def, interiorResidualLoss_def, dirichletBoundaryOp_apply,
    sub_sub_sub_cancel_right] using h

/-- Local Lipschitz perturbation bound for `boundaryCollocationLoss`. -/
theorem abs_boundaryCollocationLoss_sub_le {M : ℕ} {x_b : Fin M → E} {u_b uHat vHat : E → F}
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hu : ∀ j : Fin M, ‖uHat (x_b j) - u_b (x_b j)‖ ≤ R)
    (hv : ∀ j : Fin M, ‖vHat (x_b j) - u_b (x_b j)‖ ≤ R)
    (hdiff : ∀ j : Fin M, ‖uHat (x_b j) - vHat (x_b j)‖ ≤ δ) :
    |boundaryCollocationLoss x_b u_b uHat - boundaryCollocationLoss x_b u_b vHat| ≤ 2 * R * δ := by
  rw [boundaryCollocationLoss_eq_interiorResidualLoss_dirichlet,
    boundaryCollocationLoss_eq_interiorResidualLoss_dirichlet]
  refine abs_interiorResidualLoss_sub_le (ℰ := dirichletBoundaryOp u_b) hR hδ hu hv fun j ↦ ?_
  simpa only [dirichletBoundaryOp_apply, sub_sub_sub_cancel_right] using hdiff j
end BoundaryLoss

section CombinedLoss
variable {E F G₁ : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G₁] {N M : ℕ}
  (ℰ : (E → F) → E → G₁) (x : Fin N → E) (x_b : Fin M → E) (u_b : E → F)

/-- Combined relaxed-BC PINN loss `lam_r * ℒ_r(û) + lam_ub * ℒ_{u_b}(û)`. -/
def relaxedPINNLoss (lam_r lam_ub : ℝ) (uHat : E → F) : ℝ :=
  lam_r * interiorResidualLoss ℰ x uHat + lam_ub * boundaryCollocationLoss x_b u_b uHat

theorem relaxedPINNLoss_def (lam_r lam_ub : ℝ) (uHat : E → F) :
    relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub uHat =
      lam_r * interiorResidualLoss ℰ x uHat + lam_ub * boundaryCollocationLoss x_b u_b uHat := rfl

@[simp] theorem relaxedPINNLoss_zero_left (lam_ub : ℝ) (uHat : E → F) :
    relaxedPINNLoss ℰ x x_b u_b 0 lam_ub uHat = lam_ub * boundaryCollocationLoss x_b u_b uHat := by
  simp [relaxedPINNLoss]

@[simp] theorem relaxedPINNLoss_zero_right (lam_r : ℝ) (uHat : E → F) :
    relaxedPINNLoss ℰ x x_b u_b lam_r 0 uHat = lam_r * interiorResidualLoss ℰ x uHat := by
  simp [relaxedPINNLoss]

/-- Setting `(lam_r, lam_ub) = (1, 0)` recovers the pure interior collocation loss. -/
theorem relaxedPINNLoss_one_zero (uHat : E → F) :
    relaxedPINNLoss ℰ x x_b u_b 1 0 uHat = interiorResidualLoss ℰ x uHat := by simp

/-- The combined relaxed PINN loss is nonnegative whenever both weights are nonnegative. -/
theorem relaxedPINNLoss_nonneg {lam_r lam_ub : ℝ} (hr : 0 ≤ lam_r) (hb : 0 ≤ lam_ub)
    (uHat : E → F) : 0 ≤ relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub uHat :=
  add_nonneg (mul_nonneg hr (interiorResidualLoss_nonneg ℰ x uHat))
    (mul_nonneg hb (boundaryCollocationLoss_nonneg x_b u_b uHat))

/-- Simultaneous scaling of both hyperparameters `(lam_r, lam_ub)` scales `relaxedPINNLoss`. -/
theorem relaxedPINNLoss_smul_weights (c lam_r lam_ub : ℝ) (uHat : E → F) :
    relaxedPINNLoss ℰ x x_b u_b (c * lam_r) (c * lam_ub) uHat =
      c * relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub uHat := by simp only [relaxedPINNLoss_def]; ring

/-- Additivity of `relaxedPINNLoss` in the hyperparameter pair `(lam_r, lam_ub)`. -/
theorem relaxedPINNLoss_add_weights (lam_r₁ lam_r₂ lam_ub₁ lam_ub₂ : ℝ) (uHat : E → F) :
    relaxedPINNLoss ℰ x x_b u_b (lam_r₁ + lam_r₂) (lam_ub₁ + lam_ub₂) uHat =
      relaxedPINNLoss ℰ x x_b u_b lam_r₁ lam_ub₁ uHat +
        relaxedPINNLoss ℰ x x_b u_b lam_r₂ lam_ub₂ uHat := by simp only [relaxedPINNLoss_def]; ring

/-- Monotonicity of `relaxedPINNLoss` with respect to both hyperparameters `lam_r` and `lam_ub`. -/
theorem relaxedPINNLoss_mono_weights {lam_r₁ lam_r₂ lam_ub₁ lam_ub₂ : ℝ}
    (hr : lam_r₁ ≤ lam_r₂) (hb : lam_ub₁ ≤ lam_ub₂) (uHat : E → F) :
    relaxedPINNLoss ℰ x x_b u_b lam_r₁ lam_ub₁ uHat ≤
      relaxedPINNLoss ℰ x x_b u_b lam_r₂ lam_ub₂ uHat :=
  add_le_add (mul_le_mul_of_nonneg_right hr (interiorResidualLoss_nonneg ℰ x uHat))
    (mul_le_mul_of_nonneg_right hb (boundaryCollocationLoss_nonneg x_b u_b uHat))
end CombinedLoss

/-! ### 3. Sharp zero-loss characterizations -/

section ZeroLoss

variable {E F G₁ G₂ : Type*}

/-- For `0 < N` collocation points and normed residuals, `interiorResidualLoss` vanishes iff every
sampled residual `ℰ uHat (x i)` vanishes. -/
theorem interiorResidualLoss_eq_zero_iff [NormedAddCommGroup G₁] {N : ℕ} (hN : 0 < N)
    {ℰ : (E → F) → E → G₁} {x : Fin N → E} {uHat : E → F} :
    interiorResidualLoss ℰ x uHat = 0 ↔ ∀ i : Fin N, ℰ uHat (x i) = 0 := by
  have hN_inv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')
  rw [interiorResidualLoss_def, mul_eq_zero, or_iff_right hN_inv,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖ℰ uHat (x i)‖]; simp

/-- For `0 < M` boundary points and normed values, `boundaryCollocationLoss` vanishes iff `uHat`
matches `u_b` at every sampled boundary point. -/
theorem boundaryCollocationLoss_eq_zero_iff [NormedAddCommGroup F] {M : ℕ} (hM : 0 < M)
    {x_b : Fin M → E} {u_b uHat : E → F} :
    boundaryCollocationLoss x_b u_b uHat = 0 ↔ ∀ i : Fin M, uHat (x_b i) = u_b (x_b i) := by
  rw [boundaryCollocationLoss_eq_interiorResidualLoss_dirichlet,
    interiorResidualLoss_eq_zero_iff hM]; simp [sub_eq_zero]

/-- When `0 < N`, `0 < M`, `0 < lam_r`, and `0 < lam_ub`, `relaxedPINNLoss` vanishes iff all
sampled interior residuals vanish and all sampled boundary values match `u_b`. -/
theorem relaxedPINNLoss_eq_zero_iff [NormedAddCommGroup F] [NormedAddCommGroup G₁] {N M : ℕ}
    (hN : 0 < N) (hM : 0 < M) {ℰ : (E → F) → E → G₁} {x : Fin N → E} {x_b : Fin M → E}
    {u_b : E → F} {lam_r lam_ub : ℝ} (hr : 0 < lam_r) (hb : 0 < lam_ub) {uHat : E → F} :
    relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub uHat = 0 ↔
      (∀ i : Fin N, ℰ uHat (x i) = 0) ∧ (∀ j : Fin M, uHat (x_b j) = u_b (x_b j)) := by
  have h1 := mul_nonneg hr.le (interiorResidualLoss_nonneg ℰ x uHat)
  have h2 := mul_nonneg hb.le (boundaryCollocationLoss_nonneg x_b u_b uHat)
  rw [relaxedPINNLoss_def, add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, or_iff_right hr.ne',
    mul_eq_zero, or_iff_right hb.ne', interiorResidualLoss_eq_zero_iff hN,
    boundaryCollocationLoss_eq_zero_iff hM]

/-- Any steady-state BVP solution `u` on `Ω` has zero interior residual loss on points in `Ω`. -/
theorem interiorResidualLoss_eq_zero_of_isSteadyPDESolution [TopologicalSpace E]
    [SeminormedAddCommGroup G₁] [Zero G₂] {N : ℕ} {Ω : Set E} {ℰ : (E → F) → E → G₁}
    {ℬ : (E → F) → E → G₂} {x : Fin N → E} {u : E → F} (hu : IsSteadyPDESolution Ω ℰ ℬ u)
    (hx : ∀ i : Fin N, x i ∈ Ω) : interiorResidualLoss ℰ x u = 0 := by
  simp [interiorResidualLoss_def, fun i ↦ hu.interior_eq_zero (hx i)]

/-- Any steady-state Dirichlet BVP solution `u` on `Ω` has zero boundary collocation loss on
points sampled on `frontier Ω`. -/
theorem boundaryCollocationLoss_eq_zero_of_isSteadyPDESolution [TopologicalSpace E]
    [SeminormedAddCommGroup F] [Zero G₁] {M : ℕ} {Ω : Set E} {ℰ : (E → F) → E → G₁}
    {x_b : Fin M → E} {u_b u : E → F} (hu : IsSteadyPDESolution Ω ℰ (dirichletBoundaryOp u_b) u)
    (hxb : ∀ j : Fin M, x_b j ∈ frontier Ω) : boundaryCollocationLoss x_b u_b u = 0 := by
  have hb : ∀ j : Fin M, u (x_b j) - u_b (x_b j) = 0 := fun j ↦ hu.boundary_eq_zero (hxb j)
  simp [boundaryCollocationLoss_def, hb]

/-- An exact steady-state Dirichlet BVP solution `u` on `Ω` achieves zero interior, boundary, and
combined `relaxedPINNLoss` for any weights when interior points lie in `Ω` and boundary points lie
on `frontier Ω`. -/
theorem relaxedPINNLoss_eq_zero_of_isSteadyPDESolution [TopologicalSpace E]
    [SeminormedAddCommGroup F] [SeminormedAddCommGroup G₁] {N M : ℕ} {Ω : Set E}
    {ℰ : (E → F) → E → G₁} {x : Fin N → E} {x_b : Fin M → E} {u_b u : E → F}
    (hu : IsSteadyPDESolution Ω ℰ (dirichletBoundaryOp u_b) u) (hx : ∀ i : Fin N, x i ∈ Ω)
    (hxb : ∀ j : Fin M, x_b j ∈ frontier Ω) (lam_r lam_ub : ℝ) :
    interiorResidualLoss ℰ x u = 0 ∧ boundaryCollocationLoss x_b u_b u = 0 ∧
      relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub u = 0 := by
  have hr0 := interiorResidualLoss_eq_zero_of_isSteadyPDESolution hu hx
  have hb0 := boundaryCollocationLoss_eq_zero_of_isSteadyPDESolution hu hxb
  exact ⟨hr0, hb0, by simp [relaxedPINNLoss_def, hr0, hb0]⟩
end ZeroLoss

/-! ### 4. Fréchet differentiability of collocation losses on real inner product spaces -/

/-- On a real inner product space `G₁`, the squared-norm map `y ↦ ‖y‖ ^ 2` is Fréchet
differentiable at every `y₀ : G₁` with derivative `2 • innerSL ℝ y₀`. -/
theorem hasFDerivAt_norm_sq {G₁ : Type*} [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
    (y₀ : G₁) : HasFDerivAt (fun y : G₁ ↦ ‖y‖ ^ 2) (2 • innerSL ℝ y₀) y₀ := by
  simp only [sq, ← real_inner_self_eq_norm_mul_norm]
  convert! (hasFDerivAt_id y₀).inner ℝ (hasFDerivAt_id y₀)
  ext v
  simp [two_nsmul, real_inner_comm]

section InteriorCalculus
variable {Θ E F G₁ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁] {N : ℕ}
  (ℰ : (E → F) → E → G₁) (x : Fin N → E) (uParam : Θ → E → F) (dℰ : Fin N → Θ →L[ℝ] G₁)

/-- Continuous linear Fréchet derivative of `θ ↦ interiorResidualLoss ℰ x (uParam θ)` at `θ₀`. -/
def interiorResidualLossFDeriv (θ₀ : Θ) : Θ →L[ℝ] ℝ :=
  (N : ℝ)⁻¹ • ∑ i : Fin N, 2 • (innerSL ℝ (ℰ (uParam θ₀) (x i))).comp (dℰ i)

theorem interiorResidualLossFDeriv_def (θ₀ : Θ) : interiorResidualLossFDeriv ℰ x uParam dℰ θ₀ =
    (N : ℝ)⁻¹ • ∑ i : Fin N, 2 • (innerSL ℝ (ℰ (uParam θ₀) (x i))).comp (dℰ i) := rfl

@[simp, grind =] theorem interiorResidualLossFDeriv_apply (θ₀ δθ : Θ) :
    interiorResidualLossFDeriv ℰ x uParam dℰ θ₀ δθ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * ⟪ℰ (uParam θ₀) (x i), dℰ i δθ⟫_ℝ := by
  simp [interiorResidualLossFDeriv]

/-- Fréchet differentiability of `θ ↦ interiorResidualLoss ℰ x (uParam θ)` at `θ₀`. -/
theorem hasFDerivAt_interiorResidualLoss {ℰ : (E → F) → E → G₁} {x : Fin N → E} {uParam : Θ → E → F}
    {dℰ : Fin N → Θ →L[ℝ] G₁} {θ₀ : Θ}
    (hℰ : ∀ i : Fin N, HasFDerivAt (fun θ ↦ ℰ (uParam θ) (x i)) (dℰ i) θ₀) :
    HasFDerivAt (fun θ ↦ interiorResidualLoss ℰ x (uParam θ))
      (interiorResidualLossFDeriv ℰ x uParam dℰ θ₀) θ₀ :=
  (HasFDerivAt.fun_sum fun i _ ↦ (hℰ i).norm_sq).const_mul (N : ℝ)⁻¹
end InteriorCalculus

section BoundaryCalculus
variable {Θ E F : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {M : ℕ}
  (x_b : Fin M → E) (u_b : E → F) (uParam : Θ → E → F) (du_b : Fin M → Θ →L[ℝ] F)

/-- Continuous linear Fréchet derivative of `θ ↦ boundaryCollocationLoss x_b u_b (uParam θ)`. -/
def boundaryCollocationLossFDeriv (θ₀ : Θ) : Θ →L[ℝ] ℝ :=
  (M : ℝ)⁻¹ • ∑ j : Fin M, 2 • (innerSL ℝ (uParam θ₀ (x_b j) - u_b (x_b j))).comp (du_b j)

theorem boundaryCollocationLossFDeriv_def (θ₀ : Θ) :
    boundaryCollocationLossFDeriv x_b u_b uParam du_b θ₀ =
      (M : ℝ)⁻¹ • ∑ j : Fin M,
        2 • (innerSL ℝ (uParam θ₀ (x_b j) - u_b (x_b j))).comp (du_b j) := rfl

@[simp, grind =] theorem boundaryCollocationLossFDeriv_apply (θ₀ δθ : Θ) :
    boundaryCollocationLossFDeriv x_b u_b uParam du_b θ₀ δθ =
      (M : ℝ)⁻¹ * ∑ j : Fin M, 2 * ⟪uParam θ₀ (x_b j) - u_b (x_b j), du_b j δθ⟫_ℝ := by
  simp only [boundaryCollocationLossFDeriv, two_nsmul, add_apply, smul_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
    smul_eq_mul, ← two_mul]

/-- Fréchet differentiability of `θ ↦ boundaryCollocationLoss x_b u_b (uParam θ)` at `θ₀`. -/
theorem hasFDerivAt_boundaryCollocationLoss {x_b : Fin M → E} {u_b : E → F} {uParam : Θ → E → F}
    {du_b : Fin M → Θ →L[ℝ] F} {θ₀ : Θ}
    (hu_b : ∀ j : Fin M, HasFDerivAt (fun θ ↦ uParam θ (x_b j)) (du_b j) θ₀) :
    HasFDerivAt (fun θ ↦ boundaryCollocationLoss x_b u_b (uParam θ))
      (boundaryCollocationLossFDeriv x_b u_b uParam du_b θ₀) θ₀ := by
  rw [funext fun θ ↦ boundaryCollocationLoss_eq_interiorResidualLoss_dirichlet x_b u_b (uParam θ)]
  exact hasFDerivAt_interiorResidualLoss (ℰ := dirichletBoundaryOp u_b)
    fun j ↦ (hu_b j).sub_const (u_b (x_b j))
end BoundaryCalculus

section CombinedCalculus
variable {Θ E F G₁ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]
  {N M : ℕ}

/-- Continuous linear Fréchet derivative of
`θ ↦ relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub (uParam θ)`. -/
def relaxedPINNLossFDeriv (ℰ : (E → F) → E → G₁) (x : Fin N → E) (x_b : Fin M → E) (u_b : E → F)
    (lam_r lam_ub : ℝ) (uParam : Θ → E → F) (dℰ : Fin N → Θ →L[ℝ] G₁) (du_b : Fin M → Θ →L[ℝ] F)
    (θ₀ : Θ) : Θ →L[ℝ] ℝ :=
  lam_r • interiorResidualLossFDeriv ℰ x uParam dℰ θ₀ +
    lam_ub • boundaryCollocationLossFDeriv x_b u_b uParam du_b θ₀

theorem relaxedPINNLossFDeriv_def (ℰ : (E → F) → E → G₁) (x : Fin N → E) (x_b : Fin M → E)
    (u_b : E → F) (lam_r lam_ub : ℝ) (uParam : Θ → E → F) (dℰ : Fin N → Θ →L[ℝ] G₁)
    (du_b : Fin M → Θ →L[ℝ] F) (θ₀ : Θ) :
    relaxedPINNLossFDeriv ℰ x x_b u_b lam_r lam_ub uParam dℰ du_b θ₀ =
      lam_r • interiorResidualLossFDeriv ℰ x uParam dℰ θ₀ +
        lam_ub • boundaryCollocationLossFDeriv x_b u_b uParam du_b θ₀ := rfl

@[simp, grind =] theorem relaxedPINNLossFDeriv_apply (ℰ : (E → F) → E → G₁) (x : Fin N → E)
    (x_b : Fin M → E) (u_b : E → F) (lam_r lam_ub : ℝ) (uParam : Θ → E → F)
    (dℰ : Fin N → Θ →L[ℝ] G₁) (du_b : Fin M → Θ →L[ℝ] F) (θ₀ δθ : Θ) :
    relaxedPINNLossFDeriv ℰ x x_b u_b lam_r lam_ub uParam dℰ du_b θ₀ δθ =
      lam_r * ((N : ℝ)⁻¹ * ∑ i : Fin N, 2 * ⟪ℰ (uParam θ₀) (x i), dℰ i δθ⟫_ℝ) +
        lam_ub *
          ((M : ℝ)⁻¹ * ∑ j : Fin M, 2 * ⟪uParam θ₀ (x_b j) - u_b (x_b j), du_b j δθ⟫_ℝ) := by
  simp [relaxedPINNLossFDeriv]

/-- Fréchet differentiability of `θ ↦ relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub (uParam θ)`. -/
theorem hasFDerivAt_relaxedPINNLoss {ℰ : (E → F) → E → G₁} {x : Fin N → E} {x_b : Fin M → E}
    {u_b : E → F} (lam_r lam_ub : ℝ) {uParam : Θ → E → F} {dℰ : Fin N → Θ →L[ℝ] G₁}
    {du_b : Fin M → Θ →L[ℝ] F} {θ₀ : Θ}
    (hℰ : ∀ i : Fin N, HasFDerivAt (fun θ ↦ ℰ (uParam θ) (x i)) (dℰ i) θ₀)
    (hu_b : ∀ j : Fin M, HasFDerivAt (fun θ ↦ uParam θ (x_b j)) (du_b j) θ₀) :
    HasFDerivAt (fun θ ↦ relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub (uParam θ))
      (relaxedPINNLossFDeriv ℰ x x_b u_b lam_r lam_ub uParam dℰ du_b θ₀) θ₀ :=
  ((hasFDerivAt_interiorResidualLoss hℰ).const_mul lam_r).add
    ((hasFDerivAt_boundaryCollocationLoss hu_b).const_mul lam_ub)

/-- Differentiability corollary for the parameterized relaxed PINN loss at `θ₀`. -/
theorem differentiableAt_relaxedPINNLoss {ℰ : (E → F) → E → G₁} {x : Fin N → E} {x_b : Fin M → E}
    {u_b : E → F} (lam_r lam_ub : ℝ) {uParam : Θ → E → F} {θ₀ : Θ}
    (hℰ : ∀ i : Fin N, DifferentiableAt ℝ (fun θ ↦ ℰ (uParam θ) (x i)) θ₀)
    (hu_b : ∀ j : Fin M, DifferentiableAt ℝ (fun θ ↦ uParam θ (x_b j)) θ₀) :
    DifferentiableAt ℝ (fun θ ↦ relaxedPINNLoss ℰ x x_b u_b lam_r lam_ub (uParam θ)) θ₀ :=
  (hasFDerivAt_relaxedPINNLoss lam_r lam_ub
    (fun i ↦ (hℰ i).hasFDerivAt) (fun j ↦ (hu_b j).hasFDerivAt)).differentiableAt
end CombinedCalculus

/-! ### 5. Euclidean Laplace BVP, Hadamard well-posedness, and harmonic collocation witnesses -/

section AffineHarmonic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Affine scalar potential `u(x) = ⟪w, x⟫_ℝ + c` with gradient `w : E` and offset `c : ℝ`. -/
def affinePotential (w : E) (c : ℝ) (x : E) : ℝ := ⟪w, x⟫_ℝ + c

theorem affinePotential_def (w : E) (c : ℝ) (x : E) : affinePotential w c x = ⟪w, x⟫_ℝ + c := rfl

@[simp, grind =] theorem affinePotential_apply (w : E) (c : ℝ) (x : E) :
    affinePotential w c x = ⟪w, x⟫_ℝ + c := rfl

/-- Affine scalar potentials are smooth of every order `n`. -/
theorem contDiff_affinePotential {n : WithTop ℕ∞} (w : E) (c : ℝ) :
    ContDiff ℝ n (affinePotential w c) := (innerSL ℝ w).contDiff.add contDiff_const

/-- The Laplacian of any affine potential vanishes identically on finite-dimensional spaces. -/
@[simp] theorem laplacian_affinePotential [FiniteDimensional ℝ E] (w : E) (c : ℝ) :
    Δ (affinePotential w c) = 0 := by
  have hf1 : fderiv ℝ (affinePotential w c) = fun _ : E ↦ innerSL ℝ w :=
    funext fun _ ↦ ((innerSL ℝ w).hasFDerivAt.add_const c).fderiv
  ext x; rw [TauCeti.laplacian_eq_traceL, hf1, fderiv_const_apply, map_zero, Pi.zero_apply]

/-- Every affine potential is harmonic on a neighborhood of any set `s ⊆ E`. -/
theorem harmonicOnNhd_affinePotential [FiniteDimensional ℝ E] (w : E) (c : ℝ) (s : Set E) :
    HarmonicOnNhd (affinePotential w c) s :=
  fun _ _ ↦ ⟨(contDiff_affinePotential w c).contDiffAt, by simp⟩

/-- Every affine potential solves the steady-state Dirichlet Laplace problem for its own trace. -/
theorem isSteadyPDESolution_laplacian_affinePotential [FiniteDimensional ℝ E] (Ω : Set E) (w : E)
    (c : ℝ) : IsSteadyPDESolution Ω Laplacian.laplacian
      (dirichletBoundaryOp (affinePotential w c)) (affinePotential w c) := by
  rw [isSteadyPDESolution_dirichlet_iff, laplacian_affinePotential]; simp
end AffineHarmonic

section BallDirichletWellPosed
/-- Radial retraction onto `Metric.closedBall 0 1`, fixing every point of the closed ball. -/
def unitBallRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Metric.closedBall (0 : E) 1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have hmax : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le one_pos (le_max_left 1 ‖x‖)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hmax]
    exact inv_mul_le_one_of_le₀ (le_max_right 1 ‖x‖) hmax.le⟩

@[simp, grind =] theorem unitBallRetract_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) : unitBallRetract x = ⟨x, hx⟩ := by
  ext; have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hx
  dsimp [unitBallRetract]; rw [max_eq_left hx', inv_one, one_smul]

/-- Continuity of the radial retraction onto `Metric.closedBall 0 1`. -/
theorem continuous_unitBallRetract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (unitBallRetract (E := E)) := by
  refine Continuous.subtype_mk ((Continuous.inv₀ ?_ ?_).smul continuous_id) _
  · exact continuous_const.max continuous_norm
  · exact fun x ↦ (lt_of_lt_of_le one_pos (le_max_left 1 ‖x‖)).ne'

/-- Continuous radial extension of `u : C(Metric.closedBall 0 1, ℝ)` to `ℝ^d`. -/
def closedBallExtend {d : ℕ} (u : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := u (unitBallRetract x)

theorem closedBallExtend_def {d : ℕ} (u : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : closedBallExtend u x = u (unitBallRetract x) := rfl

@[simp, grind =] theorem closedBallExtend_of_mem {d : ℕ}
    (u : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall 0 1) :
    closedBallExtend u x = u ⟨x, hx⟩ := by rw [closedBallExtend, unitBallRetract_of_mem hx]

/-- Every radial extension `closedBallExtend u` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_closedBallExtend {d : ℕ}
    (u : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    Continuous (closedBallExtend u) := u.continuous.comp continuous_unitBallRetract

/-- Normed `ℝ`-submodule `C(closedBall 0 1, ℝ) ∩ C²(ball 0 1)` of classical trial functions on the
unit ball of `EuclideanSpace ℝ (Fin d)` equipped with the uniform norm. -/
def classicalBallSubmodule (d : ℕ) :
    Submodule ℝ C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) where
  carrier := { u | ContDiffOn ℝ 2 (closedBallExtend u) (Metric.ball 0 1) }
  zero_mem' := by
    have h0 : closedBallExtend (0 : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) =
        fun _ ↦ 0 := rfl
    rw [Set.mem_ofPred_eq, h0]; exact contDiffOn_const
  add_mem' {u v} hu hv := hu.add hv
  smul_mem' c {u} hu := hu.const_smul c

@[simp, grind =] theorem mem_classicalBallSubmodule_iff {d : ℕ}
    {u : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)} :
    u ∈ classicalBallSubmodule d ↔ ContDiffOn ℝ 2 (closedBallExtend u) (Metric.ball 0 1) := Iff.rfl

private lemma harmonicOnNhd_closedBallExtend_of_solution {d : ℕ} {u : classicalBallSubmodule d}
    {ℬ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsSteadyPDESolution (Metric.ball 0 1) Laplacian.laplacian ℬ (closedBallExtend u.1)) :
    HarmonicOnNhd (closedBallExtend u.1) (Metric.ball 0 1) := fun x hx ↦ by
  refine ⟨u.2.contDiffAt (Metric.isOpen_ball.mem_nhds hx), ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy; exact hsol.interior_eq_zero hy

/-- **Hadamard well-posedness of the classical Dirichlet Laplace problem on the Euclidean unit
ball.** For `0 < d`, with parameter space `BoundedContinuousFunction (ℝ^d) ℝ` and trial space
`classicalBallSubmodule d` under the uniform norm, the Dirichlet Laplace BVP on `Metric.ball 0 1`
satisfies `IsWellPosedSteadyBVP`. -/
theorem isWellPosedSteadyBVP_ballDirichlet {d : ℕ} (hd : 0 < d) :
    IsWellPosedSteadyBVP (P := BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
      (U := classicalBallSubmodule d) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      (fun u ↦ closedBallExtend u.1) (fun _ ↦ Laplacian.laplacian)
      (fun u_b ↦ dirichletBoundaryOp u_b) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; infer_instance
  have hfr_ball : frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = Metric.sphere 0 1 :=
    frontier_ball 0 one_ne_zero
  have hfr_cb : frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = Metric.sphere 0 1 :=
    frontier_closedBall 0 one_ne_zero
  have hint_cb : interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = Metric.ball 0 1 :=
    interior_closedBall 0 one_ne_zero
  have hex : ∀ u_b : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      ∃ u : classicalBallSubmodule d, HarmonicOnNhd (closedBallExtend u.1) (Metric.ball 0 1) ∧
        IsSteadyPDESolution (Metric.ball 0 1) Laplacian.laplacian (dirichletBoundaryOp u_b)
          (closedBallExtend u.1) := fun u_b ↦ by
    obtain ⟨w, hw_harm, hw_cont, hw_sph, -⟩ :=
      TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq
        (u_b.continuous.comp continuous_subtype_val)
    let u₀ : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
      ⟨(Metric.closedBall 0 1).domRestrict w, continuousOn_iff_continuous_domRestrict.mp hw_cont⟩
    have hnhd : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        closedBallExtend u₀ =ᶠ[𝓝 x] w := fun x hx ↦ by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
      exact closedBallExtend_of_mem u₀ (Metric.ball_subset_closedBall hy)
    have hu₀_harm : HarmonicOnNhd (closedBallExtend u₀) (Metric.ball 0 1) :=
      fun x hx ↦ (harmonicAt_congr_nhds (hnhd x hx)).mpr (hw_harm x hx)
    refine ⟨⟨u₀, hu₀_harm.contDiffOn⟩, hu₀_harm, ?_⟩
    rw [isSteadyPDESolution_dirichlet_iff, hfr_ball]
    refine ⟨fun x hx ↦ (hu₀_harm x hx).2.self_of_nhds, fun x hx ↦ ?_⟩
    rw [closedBallExtend_of_mem u₀ (Metric.sphere_subset_closedBall hx)]; exact hw_sph ⟨x, hx⟩
  let S : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ → classicalBallSubmodule d :=
    fun u_b ↦ (hex u_b).choose
  have hS_harm : ∀ u_b : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      HarmonicOnNhd (closedBallExtend (S u_b).1) (Metric.ball 0 1) :=
    fun u_b ↦ (hex u_b).choose_spec.1
  have hS_sol : ∀ u_b : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      IsSteadyPDESolution (Metric.ball 0 1) Laplacian.laplacian (dirichletBoundaryOp u_b)
        (closedBallExtend (S u_b).1) := fun u_b ↦ (hex u_b).choose_spec.2
  refine ⟨S, ?_, fun u_b ↦ ⟨hS_sol u_b, fun u hu ↦ ?_⟩⟩
  · refine (LipschitzWith.of_dist_le_mul (K := 1) fun p₁ p₂ ↦ ?_).continuous
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq]
    refine (ContinuousMap.dist_le dist_nonneg).mpr fun z ↦ ?_
    have hdiff_harm : HarmonicOnNhd (closedBallExtend (S p₁).1 - closedBallExtend (S p₂).1)
        (interior (Metric.closedBall 0 1)) := by rw [hint_cb]; exact (hS_harm p₁).sub (hS_harm p₂)
    have hdiff_cont : ContinuousOn (closedBallExtend (S p₁).1 - closedBallExtend (S p₂).1)
        (Metric.closedBall 0 1) :=
      ((continuous_closedBallExtend (S p₁).1).sub
        (continuous_closedBallExtend (S p₂).1)).continuousOn
    have hbdry : ∀ ⦃y⦄, y ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) →
        |(closedBallExtend (S p₁).1 - closedBallExtend (S p₂).1) y| ≤ dist p₁ p₂ := fun y hy ↦ by
      have hy_fr : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rwa [hfr_ball, ← hfr_cb]
      rw [Pi.sub_apply, sub_eq_zero.mp ((hS_sol p₁).boundary_eq_zero hy_fr),
        sub_eq_zero.mp ((hS_sol p₂).boundary_eq_zero hy_fr), ← Real.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist y
    have habs := TauCeti.abs_le_of_harmonicOnNhd_of_abs_le_frontier
      (isCompact_closedBall 0 1) hdiff_cont hdiff_harm hbdry z.2
    simpa [Real.dist_eq, Pi.sub_apply, closedBallExtend_of_mem _ z.2] using habs
  · ext z
    have hu_harm := harmonicOnNhd_closedBallExtend_of_solution hu
    have heq := TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall 0 1)
      (continuous_closedBallExtend u.1).continuousOn
      (continuous_closedBallExtend (S u_b).1).continuousOn
      (by rwa [hint_cb]) (by rw [hint_cb]; exact hS_harm u_b)
      (fun y hy ↦ by
        have hy_fr : y ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rwa [hfr_ball, ← hfr_cb]
        exact (sub_eq_zero.mp (hu.boundary_eq_zero hy_fr)).trans
          (sub_eq_zero.mp ((hS_sol u_b).boundary_eq_zero hy_fr)).symm) z.2
    simpa [closedBallExtend_of_mem _ z.2] using heq
end BallDirichletWellPosed

section EuclideanCollocationWitnesses
/-- Fréchet differentiability of the relaxed PINN loss for parameterized affine fields `(w, c)`. -/
theorem hasFDerivAt_affinePotential_loss {d N M : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (x_b : Fin M → EuclideanSpace ℝ (Fin d)) (u_b : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam_r lam_ub : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d) × ℝ) :
    HasFDerivAt
      (fun θ : EuclideanSpace ℝ (Fin d) × ℝ ↦
        relaxedPINNLoss (G₁ := ℝ) Laplacian.laplacian x x_b u_b lam_r lam_ub
          (affinePotential θ.1 θ.2))
      (relaxedPINNLossFDeriv (G₁ := ℝ) Laplacian.laplacian x x_b u_b lam_r lam_ub
        (fun θ ↦ affinePotential θ.1 θ.2) (fun _ ↦ 0)
        (fun j ↦ (innerSL ℝ (x_b j)).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ) +
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ) θ₀) θ₀ := by
  refine hasFDerivAt_relaxedPINNLoss lam_r lam_ub (fun i ↦ ?_) (fun j ↦ ?_)
  · have hzero : (fun θ : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Δ (affinePotential θ.1 θ.2) (x i)) = fun _ ↦ 0 :=
      funext fun θ ↦ by rw [laplacian_affinePotential, Pi.zero_apply]
    rw [hzero]; exact hasFDerivAt_const (0 : ℝ) θ₀
  · let L : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] ℝ :=
      (innerSL ℝ (x_b j)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d)) ℝ) +
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d)) ℝ
    have hfn : (fun θ : EuclideanSpace ℝ (Fin d) × ℝ ↦ affinePotential θ.1 θ.2 (x_b j)) = L :=
      funext fun θ ↦ by simp [L, affinePotential_apply, real_inner_comm]
    rw [hfn]; exact L.hasFDerivAt

/-- Non-constant planar affine harmonic potential `u(x₁, x₂) = x₁ + 1` on `ℝ²`. -/
def planarAffinePotential : EuclideanSpace ℝ (Fin 2) → ℝ :=
  affinePotential (EuclideanSpace.single 0 1) 1

theorem planarAffinePotential_def :
    planarAffinePotential = affinePotential (EuclideanSpace.single 0 1) 1 := rfl

/-- Two distinct interior collocation points `(0, 0)` and `(1/2, 0)` in `Metric.ball 0 1`. -/
def planarInteriorPts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![0, (1 / 2 : ℝ) • EuclideanSpace.single 0 1]

/-- Two distinct boundary collocation points `(1, 0)` and `(0, 1)` on the unit circle. -/
def planarBoundaryPts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]

/-- Non-degenerate planar Laplace witness: `planarAffinePotential` is non-constant on the unit
circle, solves the steady-state Dirichlet Laplace BVP on `Metric.ball 0 1`, and achieves zero
relaxed PINN loss at `planarInteriorPts` and `planarBoundaryPts`. -/
theorem planarDiskAffineWitness_zero_loss :
    (∀ i : Fin 2, planarInteriorPts i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    (∀ j : Fin 2, planarBoundaryPts j ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
    planarAffinePotential (planarBoundaryPts 0) ≠ planarAffinePotential (planarBoundaryPts 1) ∧
    IsSteadyPDESolution (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) Laplacian.laplacian
      (dirichletBoundaryOp planarAffinePotential) planarAffinePotential ∧
    ∀ lam_r lam_ub : ℝ, relaxedPINNLoss Laplacian.laplacian planarInteriorPts planarBoundaryPts
      planarAffinePotential lam_r lam_ub planarAffinePotential = 0 := by
  have he0 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have hint : ∀ i : Fin 2,
      planarInteriorPts i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun i ↦ by
    fin_cases i
    · simp [planarInteriorPts]
    · have hp1 : planarInteriorPts 1 = (1 / 2 : ℝ) • EuclideanSpace.single 0 1 := rfl
      rw [Fin.mk_one, hp1, Metric.mem_ball, dist_zero_right, norm_smul, he0]; norm_num
  have hbdry : ∀ j : Fin 2,
      planarBoundaryPts j ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]; intro j; fin_cases j
    · have hb0 : planarBoundaryPts 0 = EuclideanSpace.single 0 1 := rfl
      rw [Fin.zero_eta, hb0, Metric.mem_sphere, dist_zero_right, he0]
    · have hb1 : planarBoundaryPts 1 = EuclideanSpace.single 1 1 := rfl
      rw [Fin.mk_one, hb1, Metric.mem_sphere, dist_zero_right, he1]
  have hnonconst : planarAffinePotential (planarBoundaryPts 0) ≠
      planarAffinePotential (planarBoundaryPts 1) := by
    simp [planarAffinePotential, planarBoundaryPts, affinePotential,
      EuclideanSpace.inner_single_left]
  have hsol := isSteadyPDESolution_laplacian_affinePotential
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (EuclideanSpace.single 0 1) 1
  exact ⟨hint, hbdry, hnonconst, hsol, fun lam_r lam_ub ↦
    (relaxedPINNLoss_eq_zero_of_isSteadyPDESolution hsol hint hbdry lam_r lam_ub).2.2⟩

/-- When `lam_ub = 0`, an infinite injective family of shifted affine harmonic functions satisfies
`HarmonicOnNhd` on `Metric.ball 0 1` and achieves `interiorResidualLoss = 0` and
`relaxedPINNLoss ... lam_r 0 = 0`, while strictly violating `0 < boundaryCollocationLoss`. -/
theorem exists_zero_interiorLoss_pos_boundaryLoss {d N M : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (x_b : Fin M → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (c lam_r : ℝ) :
    ∃ s : ℕ → EuclideanSpace ℝ (Fin d) → ℝ, Function.Injective s ∧ ∀ k : ℕ,
      HarmonicOnNhd (s k) (Metric.ball 0 1) ∧ interiorResidualLoss Laplacian.laplacian x (s k) = 0 ∧
      relaxedPINNLoss Laplacian.laplacian x x_b (affinePotential w c) lam_r 0 (s k) = 0 ∧
      0 < boundaryCollocationLoss x_b (affinePotential w c) (s k) := by
  refine ⟨fun k ↦ affinePotential w (c + ((k : ℝ) + 1)), fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩
  · have h0 := congrFun hk 0
    simp only [affinePotential_apply, inner_zero_right, zero_add] at h0
    exact Nat.cast_injective (add_right_cancel (add_left_cancel h0))
  · have hharm := harmonicOnNhd_affinePotential w (c + ((k : ℝ) + 1)) (Metric.ball 0 1)
    have hint0 : interiorResidualLoss Laplacian.laplacian x
        (affinePotential w (c + ((k : ℝ) + 1))) = 0 := by
      rw [interiorResidualLoss_def, laplacian_affinePotential]; simp
    have hbdry_eq : boundaryCollocationLoss x_b (affinePotential w c)
        (affinePotential w (c + ((k : ℝ) + 1))) = ((k : ℝ) + 1) ^ 2 := by
      have hdiff : ∀ j : Fin M,
          ‖affinePotential w (c + ((k : ℝ) + 1)) (x_b j) - affinePotential w c (x_b j)‖ ^ 2 =
            ((k : ℝ) + 1) ^ 2 := fun j ↦ by
        have hsub : affinePotential w (c + ((k : ℝ) + 1)) (x_b j) - affinePotential w c (x_b j) =
            (k : ℝ) + 1 := by simp only [affinePotential_apply]; ring
        rw [hsub, Real.norm_eq_abs, sq_abs]
      have hsum : ∑ j : Fin M,
          ‖affinePotential w (c + ((k : ℝ) + 1)) (x_b j) - affinePotential w c (x_b j)‖ ^ 2 =
            (M : ℝ) * ((k : ℝ) + 1) ^ 2 :=
        (Finset.sum_congr rfl fun j _ ↦ hdiff j).trans (by simp)
      rw [boundaryCollocationLoss_def, hsum]
      exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hM.ne') (((k : ℝ) + 1) ^ 2)
    refine ⟨hharm, hint0, by simp [hint0], ?_⟩; rw [hbdry_eq]; positivity

/-- On `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`, the set of harmonic fields achieving zero
interior-only PINN loss (`lam_ub = 0`) while having positive Dirichlet boundary loss (`0 < M`) is
infinite. -/
theorem infinite_harmonic_zero_interiorLoss_pos_boundaryLoss {N M : ℕ} (hM : 0 < M)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (x_b : Fin M → EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 2)) (c lam_r : ℝ) :
    { uHat : EuclideanSpace ℝ (Fin 2) → ℝ | HarmonicOnNhd uHat (Metric.ball 0 1) ∧
        interiorResidualLoss Laplacian.laplacian x uHat = 0 ∧
        relaxedPINNLoss Laplacian.laplacian x x_b (affinePotential w c) lam_r 0 uHat = 0 ∧
        0 < boundaryCollocationLoss x_b (affinePotential w c) uHat }.Infinite := by
  obtain ⟨s, hinj, hs⟩ := exists_zero_interiorLoss_pos_boundaryLoss hM x x_b w c lam_r
  exact Set.infinite_of_injective_forall_mem hinj hs
end EuclideanCollocationWitnesses

end Papers.arxiv_2410_02819

end
