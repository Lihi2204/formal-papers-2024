module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v1), https://arxiv.org/abs/2408.11171v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_11171.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Neutral Subdomain Predicates, WR Trajectories, and Contraction Helpers (`arXiv:2408.11171v1`)

Defines the classical Dirichlet and Neumann subdomain solution predicates for the neutral delay PDE,
together with the DNWR and NNWR iterative trace-update maps and full-trajectory solution predicates
for the parabolic, hyperbolic, and neutral delay PDE models, the literal unoriented-sign and typo
variants from the source paper, and the scalar geometric contraction bounds in Lean with standard
axioms.

## Main declarations

* `IsNeutralDirichletLeftSol`, `IsNeutralDirichletRightSol`, `IsNeutralNeumannLeftSol`,
  `IsNeutralNeumannRightSol`: classical subdomain solution predicates for the neutral delay PDE
  with zero, scalar-multiple, and reflection transfer theorems.
* `dnwrUpdate`, `nnwrUpdate`: Dirichlet-Neumann and Neumann-Neumann interface trace relaxation maps.
* `IsParabolicDNWRSeq`, `IsParabolicNNWRSeq`, `IsParabolicNNWRLiteralSeq`: parabolic DNWR/NNWR
  trajectory predicates.
* `IsHyperbolicDNWRSeq`, `IsHyperbolicNNWRSeq`, `IsHyperbolicNNWRLiteralSeq`: hyperbolic DNWR/NNWR
  trajectory predicates.
* `IsNeutralDNWRSeq`, `IsNeutralNNWRSeq`, `IsNeutralNNWRLiteralEq24Seq`,
  `IsNeutralNNWRUnorientedSeq`: neutral DNWR/NNWR trajectory predicates.
* `dnwrUpdate_of_neg`, `nnwrUpdate_of_two_add_two`, `nnwrUpdate_of_neg_cancel`,
  `iter_eq_pow_mul`, `abs_one_sub_two_mul_lt_one`, `abs_one_sub_two_mul_pos`,
  `one_sub_two_mul_half`, `abs_one_sub_four_mul_lt_one`, `abs_one_sub_four_mul_pos`,
  `one_sub_four_mul_quarter`, `tendsto_geometric_of_iter`, `abs_succ_of_geometric_iter`:
  relaxation factor bounds and linear convergence lemmas.

## Source correspondence

* `templateArxiv.tex`:
  * Parabolic DNWR/NNWR iterations: `\label{eq_2}`, Section 2.2.
  * Hyperbolic DNWR/NNWR iterations: `\label{eq_10}`,
    `\label{eq_14}`.
  * Neutral DNWR/NNWR iterations: `\label{eq_20}`,
    `\label{eq_24}`.

## Formalization notes

* In Section 2.2, Section 3.2, and Section 4.2, the printed
  display equations write `∂_x φ_i^k = ∂_x e_1^k - ∂_x e_2^k` (and `∂_x e_1^k - ∂_x e_1^k` in
  `\label{eq_24}`) for both `i = 1, 2`, whereas the Laplace-domain derivations in the proofs use
  the outward-normal transmission condition `-∂_x φ_2^k = ∂_x e_1^k - ∂_x e_2^k` on `Ω_2`. Both
  the outward-normal predicates (`IsParabolicNNWRSeq`, `IsHyperbolicNNWRSeq`, `IsNeutralNNWRSeq`)
  and the literal printed variants (`IsParabolicNNWRLiteralSeq`, `IsHyperbolicNNWRLiteralSeq`,
  `IsNeutralNNWRLiteralEq24Seq`, `IsNeutralNNWRUnorientedSeq`) are formalized here.
-/

public section

namespace Papers.arxiv_2408_11171

open Set Filter Topology

/-! ### 1. Classical Neutral Subdomain Dirichlet and Neumann IBVP Predicates -/

/-- Classical Dirichlet subdomain solution predicate on `[-a, 0]` for the homogeneous neutral delay
PDE with zero outer value at `-a` and interface data `h_int` at `0`. -/
def IsNeutralDirichletLeftSol (a μ c r d τ T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₁ x s) t) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₁ y t) (Ioo (-a) 0)) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₁ y t)) x) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₁ y t) (Icc (-a) 0) 0) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₁ x t = 0) ∧
  (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
  (∀ t ∈ Ioo 0 T, e₁ (-a) t = 0) ∧ (∀ t ∈ Ioo 0 T, e₁ 0 t = h_int t)

theorem isNeutralDirichletLeftSol_def (a μ c r d τ T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) :
    IsNeutralDirichletLeftSol a μ c r d τ T h_int e₁ =
      (ContinuousOn (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₁ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₁ y t) (Ioo (-a) 0)) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₁ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₁ y t) (Icc (-a) 0) 0) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₁ (-a) t = 0) ∧ (∀ t ∈ Ioo 0 T, e₁ 0 t = h_int t)) := by rfl

@[simp, grind =]
theorem isNeutralDirichletLeftSol_iff (a μ c r d τ T : ℝ) (h_int : ℝ → ℝ) (e₁ : ℝ → ℝ → ℝ) :
    IsNeutralDirichletLeftSol a μ c r d τ T h_int e₁ ↔
      ContinuousOn (Function.uncurry e₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₁ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₁ y t) (Ioo (-a) 0)) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₁ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₁ y t) (Icc (-a) 0) 0) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, e₁ x t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₁ (-a) t = 0) ∧ (∀ t ∈ Ioo 0 T, e₁ 0 t = h_int t) := by rfl

/-- Classical Dirichlet subdomain solution predicate on `[0, b]` for the homogeneous neutral delay
PDE with zero outer value at `b` and interface data `h_int` at `0`. -/
def IsNeutralDirichletRightSol (b μ c r d τ T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
  (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioo 0 b)) ∧
  (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Icc 0 b) 0) ∧
  (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₂ x t = 0) ∧
  (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
  (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧ (∀ t ∈ Ioo 0 T, e₂ 0 t = h_int t)

theorem isNeutralDirichletRightSol_def (b μ c r d τ T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsNeutralDirichletRightSol b μ c r d τ T h_int e₂ =
      (ContinuousOn (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioo 0 b)) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Icc 0 b) 0) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧ (∀ t ∈ Ioo 0 T, e₂ 0 t = h_int t)) := by rfl

@[simp, grind =]
theorem isNeutralDirichletRightSol_iff (b μ c r d τ T : ℝ) (h_int : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsNeutralDirichletRightSol b μ c r d τ T h_int e₂ ↔
      ContinuousOn (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioo 0 b)) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Icc 0 b) 0) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧ (∀ t ∈ Ioo 0 T, e₂ 0 t = h_int t) := by rfl

/-- Classical Neumann subdomain solution predicate on `[-a, 0]` for the homogeneous neutral delay
PDE with zero outer value at `-a` and interface spatial derivative `flux` at `0`. -/
def IsNeutralNeumannLeftSol (a μ c r d τ T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ φ₁ x s) t) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ φ₁ y t) (Ioo (-a) 0)) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ φ₁ y t)) x) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ φ₁ y t) (Icc (-a) 0) 0) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ φ₁ x t = 0) ∧
  (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
  (∀ t ∈ Ioo 0 T, φ₁ (-a) t = 0) ∧
  (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Icc (-a) 0) 0 t = flux t)

theorem isNeutralNeumannLeftSol_def (a μ c r d τ T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) :
    IsNeutralNeumannLeftSol a μ c r d τ T flux φ₁ =
      (ContinuousOn (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ φ₁ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ φ₁ y t) (Ioo (-a) 0)) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ φ₁ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ φ₁ y t) (Icc (-a) 0) 0) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ φ₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
      (∀ t ∈ Ioo 0 T, φ₁ (-a) t = 0) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Icc (-a) 0) 0 t = flux t)) := by rfl

@[simp, grind =]
theorem isNeutralNeumannLeftSol_iff (a μ c r d τ T : ℝ) (flux : ℝ → ℝ) (φ₁ : ℝ → ℝ → ℝ) :
    IsNeutralNeumannLeftSol a μ c r d τ T flux φ₁ ↔
      ContinuousOn (Function.uncurry φ₁) (Icc (-a) 0 ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ φ₁ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ φ₁ y t) (Ioo (-a) 0)) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ φ₁ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ φ₁ y t) (Icc (-a) 0) 0) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ φ₁ x t = 0) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t ∈ Icc (-τ) 0, φ₁ x t = 0) ∧
      (∀ t ∈ Ioo 0 T, φ₁ (-a) t = 0) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv φ₁ (Icc (-a) 0) 0 t = flux t) := by rfl

/-- Classical Neumann subdomain solution predicate on `[0, b]` for the homogeneous neutral delay
PDE with zero outer value at `b` and interface spatial derivative `flux` at `0`. -/
def IsNeutralNeumannRightSol (b μ c r d τ T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
  (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioo 0 b)) ∧
  (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
  (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Icc 0 b) 0) ∧
  (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₂ x t = 0) ∧
  (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
  (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧
  (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Icc 0 b) 0 t = flux t)

theorem isNeutralNeumannRightSol_def (b μ c r d τ T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsNeutralNeumannRightSol b μ c r d τ T flux e₂ =
      (ContinuousOn (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioo 0 b)) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Icc 0 b) 0) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Icc 0 b) 0 t = flux t)) := by rfl

@[simp, grind =]
theorem isNeutralNeumannRightSol_iff (b μ c r d τ T : ℝ) (flux : ℝ → ℝ) (e₂ : ℝ → ℝ → ℝ) :
    IsNeutralNeumannRightSol b μ c r d τ T flux e₂ ↔
      ContinuousOn (Function.uncurry e₂) (Icc 0 b ×ˢ Ico (-τ) T) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (fun s ↦ e₂ x s) t) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableOn ℝ (fun y ↦ e₂ y t) (Ioo 0 b)) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ (deriv (fun y ↦ e₂ y t)) x) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableWithinAt ℝ (fun y ↦ e₂ y t) (Icc 0 b) 0) ∧
      (∀ x ∈ Ioo 0 b, ∀ t ∈ Ioo 0 T, neutralDelayOp μ c r d τ e₂ x t = 0) ∧
      (∀ x ∈ Icc 0 b, ∀ t ∈ Icc (-τ) 0, e₂ x t = 0) ∧
      (∀ t ∈ Ioo 0 T, e₂ b t = 0) ∧
      (∀ t ∈ Ioo 0 T, boundarySpatialDeriv e₂ (Icc 0 b) 0 t = flux t) := by rfl

theorem isNeutralDirichletLeftSol_zero (a μ c r d τ T : ℝ) :
    IsNeutralDirichletLeftSol a μ c r d τ T 0 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ ↦ by simp,
    fun _ _ ↦ differentiableWithinAt_const 0, fun _ _ _ _ ↦ neutralDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem isNeutralDirichletRightSol_zero (b μ c r d τ T : ℝ) :
    IsNeutralDirichletRightSol b μ c r d τ T 0 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ ↦ by simp,
    fun _ _ ↦ differentiableWithinAt_const 0, fun _ _ _ _ ↦ neutralDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem isNeutralNeumannLeftSol_zero (a μ c r d τ T : ℝ) :
    IsNeutralNeumannLeftSol a μ c r d τ T 0 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ ↦ by simp,
    fun _ _ ↦ differentiableWithinAt_const 0, fun _ _ _ _ ↦ neutralDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ boundarySpatialDeriv_zero ..⟩

theorem isNeutralNeumannRightSol_zero (b μ c r d τ T : ℝ) :
    IsNeutralNeumannRightSol b μ c r d τ T 0 0 :=
  ⟨continuousOn_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ ↦ by simp,
    fun _ _ ↦ differentiableWithinAt_const 0, fun _ _ _ _ ↦ neutralDelayOp_zero ..,
    fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ boundarySpatialDeriv_zero ..⟩

theorem isNeutralDirichletLeftSol_const_mul {a μ c r d τ T : ℝ} {h_int : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsNeutralDirichletLeftSol a μ c r d τ T h_int e₁) :
    IsNeutralDirichletLeftSol a μ c r d τ T (fun t ↦ α * h_int t) (fun x t ↦ α * e₁ x t) := by
  rcases he with ⟨hc, ht, hx, hxx, hbd, hpde, hhist, hout, hint⟩
  refine ⟨continuousOn_const.mul hc, fun x hx' t ht' ↦ (ht x hx' t ht').const_mul α,
    fun t ht' ↦ (hx t ht').const_mul α,
    fun x hx' t ht' ↦ by
      change DifferentiableAt ℝ (deriv fun y ↦ α * e₁ y t) x
      rw [deriv_const_mul_field']; exact (hxx x hx' t ht').const_mul α,
    fun t ht' ↦ (hbd t ht').const_mul α,
    fun x hx' t ht' ↦ by rw [neutralDelayOp_const_mul, hpde x hx' t ht', mul_zero],
    fun x hx' t ht' ↦ by simp [hhist x hx' t ht'],
    fun t ht' ↦ by simp [hout t ht'], fun t ht' ↦ by simp [hint t ht']⟩

theorem isNeutralDirichletRightSol_const_mul {b μ c r d τ T : ℝ} {h_int : ℝ → ℝ}
    {e₂ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsNeutralDirichletRightSol b μ c r d τ T h_int e₂) :
    IsNeutralDirichletRightSol b μ c r d τ T (fun t ↦ α * h_int t) (fun x t ↦ α * e₂ x t) := by
  rcases he with ⟨hc, ht, hx, hxx, hbd, hpde, hhist, hout, hint⟩
  refine ⟨continuousOn_const.mul hc, fun x hx' t ht' ↦ (ht x hx' t ht').const_mul α,
    fun t ht' ↦ (hx t ht').const_mul α,
    fun x hx' t ht' ↦ by
      change DifferentiableAt ℝ (deriv fun y ↦ α * e₂ y t) x
      rw [deriv_const_mul_field']; exact (hxx x hx' t ht').const_mul α,
    fun t ht' ↦ (hbd t ht').const_mul α,
    fun x hx' t ht' ↦ by rw [neutralDelayOp_const_mul, hpde x hx' t ht', mul_zero],
    fun x hx' t ht' ↦ by simp [hhist x hx' t ht'],
    fun t ht' ↦ by simp [hout t ht'], fun t ht' ↦ by simp [hint t ht']⟩

theorem isNeutralNeumannLeftSol_const_mul {a μ c r d τ T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (α : ℝ) (hφ : IsNeutralNeumannLeftSol a μ c r d τ T flux φ₁) :
    IsNeutralNeumannLeftSol a μ c r d τ T (fun t ↦ α * flux t) (fun x t ↦ α * φ₁ x t) := by
  have hd := isNeutralDirichletLeftSol_const_mul α
    ⟨hφ.1, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, hφ.2.2.2.2.1, hφ.2.2.2.2.2.1,
      hφ.2.2.2.2.2.2.1, hφ.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_const_mul, hφ.2.2.2.2.2.2.2.2 t ht]⟩

theorem isNeutralNeumannRightSol_const_mul {b μ c r d τ T : ℝ} {flux : ℝ → ℝ}
    {e₂ : ℝ → ℝ → ℝ} (α : ℝ) (he : IsNeutralNeumannRightSol b μ c r d τ T flux e₂) :
    IsNeutralNeumannRightSol b μ c r d τ T (fun t ↦ α * flux t) (fun x t ↦ α * e₂ x t) := by
  have hd := isNeutralDirichletRightSol_const_mul α
    ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2.1,
      he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_const_mul, he.2.2.2.2.2.2.2.2 t ht]⟩

/-- Spatial reflection across `0` maps a left neutral Dirichlet solution on `[-a, 0]` to a right
neutral Dirichlet solution on `[0, a]` sharing interface trace `h_int`. -/
theorem isNeutralDirichletRightSol_reflectOrigin {a μ c r d τ T : ℝ} {h_int : ℝ → ℝ}
    {e₁ : ℝ → ℝ → ℝ} (he₁ : IsNeutralDirichletLeftSol a μ c r d τ T h_int e₁) :
    IsNeutralDirichletRightSol a μ c r d τ T h_int (reflectOrigin e₁) := by
  rcases he₁ with ⟨hc, ht, hx, hxx, hbd, hpde, hhist, hout, hint⟩
  have hcomp : Function.uncurry (reflectOrigin e₁) =
      Function.uncurry e₁ ∘ (fun p : ℝ × ℝ ↦ (-p.1, p.2)) := by
    ext p; exact reflectOrigin_apply e₁ p.1 p.2
  refine ⟨?_, fun x hx' t ht' ↦ by
      simp only [reflectOrigin_apply]
      exact ht (-x) ⟨by linarith [hx'.2], by linarith [hx'.1]⟩ t ht',
    fun t ht' ↦ by
      have hfun : (fun y ↦ reflectOrigin e₁ y t) = (fun y ↦ e₁ y t) ∘ Neg.neg := by
        ext y; exact reflectOrigin_apply e₁ y t
      rw [hfun]
      exact (hx t ht').comp differentiable_id.neg.differentiableOn
        (fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩),
    ?_, fun t ht' ↦ differentiableWithinAt_Icc_right_reflectOrigin (hbd t ht'),
    fun x hx' t ht' ↦ by
      rw [neutralDelayOp_reflectOrigin]
      exact hpde (-x) ⟨by linarith [hx'.2], by linarith [hx'.1]⟩ t ht',
    fun x hx' t ht' ↦ by
      simp only [reflectOrigin_apply]
      exact hhist (-x) ⟨by linarith [hx'.2], by linarith [hx'.1]⟩ t ht',
    fun t ht' ↦ by simp only [reflectOrigin_apply]; exact hout t ht',
    fun t ht' ↦ by simpa [reflectOrigin_apply] using hint t ht'⟩
  · rw [hcomp]
    exact hc.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
      (fun p hp ↦ ⟨⟨by change -a ≤ -p.1; linarith [hp.1.2],
        by change -p.1 ≤ 0; linarith [hp.1.1]⟩, hp.2⟩)
  · intro x hx' t ht'
    have heq : deriv (fun y ↦ reflectOrigin e₁ y t) =
        fun y ↦ -deriv (fun z ↦ e₁ z t) (-y) := by
      ext y; simp only [reflectOrigin_apply]; exact deriv_comp_neg (fun z ↦ e₁ z t) y
    rw [heq]
    exact ((hxx (-x) ⟨by linarith [hx'.2], by linarith [hx'.1]⟩ t ht').comp x
      differentiableAt_id.neg).neg

/-- Spatial reflection across `0` maps a left neutral Neumann solution on `[-a, 0]` with flux
`flux` to a right neutral Neumann solution on `[0, a]` with negated flux `-flux`. -/
theorem isNeutralNeumannRightSol_reflectOrigin {a μ c r d τ T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (hφ₁ : IsNeutralNeumannLeftSol a μ c r d τ T flux φ₁) :
    IsNeutralNeumannRightSol a μ c r d τ T (fun t ↦ -flux t) (reflectOrigin φ₁) := by
  have hd := isNeutralDirichletRightSol_reflectOrigin
    ⟨hφ₁.1, hφ₁.2.1, hφ₁.2.2.1, hφ₁.2.2.2.1, hφ₁.2.2.2.2.1, hφ₁.2.2.2.2.2.1,
      hφ₁.2.2.2.2.2.2.1, hφ₁.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.1,
    fun t ht ↦ by rw [boundarySpatialDeriv_Icc_right_reflectOrigin, hφ₁.2.2.2.2.2.2.2.2 t ht]⟩

/-- Odd reflection `-reflectOrigin φ₁` maps a left neutral Neumann solution on `[-a, 0]` to a
right neutral Neumann solution on `[0, a]` preserving `flux`. -/
theorem isNeutralNeumannRightSol_neg_reflectOrigin {a μ c r d τ T : ℝ} {flux : ℝ → ℝ}
    {φ₁ : ℝ → ℝ → ℝ} (hφ₁ : IsNeutralNeumannLeftSol a μ c r d τ T flux φ₁) :
    IsNeutralNeumannRightSol a μ c r d τ T flux (fun x t ↦ -reflectOrigin φ₁ x t) := by
  simpa using isNeutralNeumannRightSol_const_mul (-1)
    (isNeutralNeumannRightSol_reflectOrigin hφ₁)

/-- Odd reflection `-reflectOrigin e₁` of a left neutral Dirichlet solution on `[-a, 0]` solves the
right Neumann problem on `[0, a]` with matching flux and negated interface trace `-h_int`. -/
theorem isNeutralNeumannRightSol_neg_reflectOrigin_of_dirichletLeft {a μ c r d τ T : ℝ}
    {h_int : ℝ → ℝ} {e₁ : ℝ → ℝ → ℝ}
    (he₁ : IsNeutralDirichletLeftSol a μ c r d τ T h_int e₁) :
    IsNeutralNeumannRightSol a μ c r d τ T (fun t ↦ boundarySpatialDeriv e₁ (Icc (-a) 0) 0 t)
      (fun x t ↦ -reflectOrigin e₁ x t) ∧
      (∀ t ∈ Ioo 0 T, -reflectOrigin e₁ 0 t = -h_int t) :=
  ⟨isNeutralNeumannRightSol_neg_reflectOrigin
    ⟨he₁.1, he₁.2.1, he₁.2.2.1, he₁.2.2.2.1, he₁.2.2.2.2.1, he₁.2.2.2.2.2.1,
      he₁.2.2.2.2.2.2.1, he₁.2.2.2.2.2.2.2.1, fun _ _ ↦ rfl⟩,
    fun t ht ↦ by simp [reflectOrigin_apply, he₁.2.2.2.2.2.2.2.2 t ht]⟩

/-! ### 2. DNWR and NNWR Waveform Relaxation Iteration Predicates -/

/-- DNWR interface trace relaxation update `(1 - θ) h t + θ e₂_trace t`. -/
def dnwrUpdate (θ : ℝ) (h e₂_trace : ℝ → ℝ) (t : ℝ) : ℝ := (1 - θ) * h t + θ * e₂_trace t

theorem dnwrUpdate_def (θ : ℝ) (h e₂_trace : ℝ → ℝ) :
    dnwrUpdate θ h e₂_trace = fun t ↦ (1 - θ) * h t + θ * e₂_trace t := by rfl

@[simp, grind =]
theorem dnwrUpdate_apply (θ : ℝ) (h e₂_trace : ℝ → ℝ) (t : ℝ) :
    dnwrUpdate θ h e₂_trace t = (1 - θ) * h t + θ * e₂_trace t := by rfl

/-- NNWR interface trace relaxation update `h t - θ (φ₁_trace t + φ₂_trace t)`. -/
def nnwrUpdate (θ : ℝ) (h φ₁_trace φ₂_trace : ℝ → ℝ) (t : ℝ) : ℝ :=
  h t - θ * (φ₁_trace t + φ₂_trace t)

theorem nnwrUpdate_def (θ : ℝ) (h φ₁_trace φ₂_trace : ℝ → ℝ) :
    nnwrUpdate θ h φ₁_trace φ₂_trace = fun t ↦ h t - θ * (φ₁_trace t + φ₂_trace t) := by rfl

@[simp, grind =]
theorem nnwrUpdate_apply (θ : ℝ) (h φ₁_trace φ₂_trace : ℝ → ℝ) (t : ℝ) :
    nnwrUpdate θ h φ₁_trace φ₂_trace t = h t - θ * (φ₁_trace t + φ₂_trace t) := by rfl

/-- DNWR trajectory predicate for the homogeneous parabolic delay error equations across `x = L`. -/
def IsParabolicDNWRSeq (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t) (e₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) L s) t

theorem isParabolicDNWRSeq_def (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) :
    IsParabolicDNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ = ∀ k : ℕ,
      IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
      IsParabolicNeumannRightSol υ a₁ a₂ τ L T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t) (e₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) L s) t := by rfl

@[simp, grind =]
theorem isParabolicDNWRSeq_iff (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) :
    IsParabolicDNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ ↔ ∀ k : ℕ,
      IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
      IsParabolicNeumannRightSol υ a₁ a₂ τ L T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t) (e₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) L s) t := by rfl

/-- NNWR trajectory predicate for the homogeneous parabolic delay error equations across `x = L`
with outward-normal Neumann correction `-∂_x φ₂^k(L, t) = ∂_x e₁^k(L, t) - ∂_x e₂^k(L, t)`. -/
def IsParabolicNNWRSeq (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
    IsParabolicDirichletRightSol υ a₁ a₂ τ L T (h k) (e₂ (k + 1)) ∧
    IsParabolicNeumannLeftSol υ a₁ a₂ τ L T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
        boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₁ (k + 1)) ∧
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T
      (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
        boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t)) (φ₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t =
      nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) L s) (fun s ↦ φ₂ (k + 1) L s) t

theorem isParabolicNNWRSeq_def (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsParabolicNNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂ = ∀ k : ℕ,
      IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
      IsParabolicDirichletRightSol υ a₁ a₂ τ L T (h k) (e₂ (k + 1)) ∧
      IsParabolicNeumannLeftSol υ a₁ a₂ τ L T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₁ (k + 1)) ∧
      IsParabolicNeumannRightSol υ a₁ a₂ τ L T
        (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t)) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) L s) (fun s ↦ φ₂ (k + 1) L s) t := by rfl

@[simp, grind =]
theorem isParabolicNNWRSeq_iff (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsParabolicNNWRSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂ ↔ ∀ k : ℕ,
      IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
      IsParabolicDirichletRightSol υ a₁ a₂ τ L T (h k) (e₂ (k + 1)) ∧
      IsParabolicNeumannLeftSol υ a₁ a₂ τ L T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₁ (k + 1)) ∧
      IsParabolicNeumannRightSol υ a₁ a₂ τ L T
        (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t)) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) L s) (fun s ↦ φ₂ (k + 1) L s) t := by rfl

/-- Unoriented parabolic NNWR trajectory predicate with positive sign on `∂_x φ₂^k` at `x = L`. -/
def IsParabolicNNWRLiteralSeq (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
    IsParabolicDirichletRightSol υ a₁ a₂ τ L T (h k) (e₂ (k + 1)) ∧
    IsParabolicNeumannLeftSol υ a₁ a₂ τ L T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
        boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₁ (k + 1)) ∧
    IsParabolicNeumannRightSol υ a₁ a₂ τ L T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
        boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t =
      nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) L s) (fun s ↦ φ₂ (k + 1) L s) t

theorem isParabolicNNWRLiteralSeq_def (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsParabolicNNWRLiteralSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂ = ∀ k : ℕ,
      IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
      IsParabolicDirichletRightSol υ a₁ a₂ τ L T (h k) (e₂ (k + 1)) ∧
      IsParabolicNeumannLeftSol υ a₁ a₂ τ L T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₁ (k + 1)) ∧
      IsParabolicNeumannRightSol υ a₁ a₂ τ L T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) L s) (fun s ↦ φ₂ (k + 1) L s) t := by rfl

@[simp, grind =]
theorem isParabolicNNWRLiteralSeq_iff (υ a₁ a₂ τ L T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsParabolicNNWRLiteralSeq υ a₁ a₂ τ L T θ h e₁ e₂ φ₁ φ₂ ↔ ∀ k : ℕ,
      IsParabolicDirichletLeftSol υ a₁ a₂ τ L T (h k) (e₁ (k + 1)) ∧
      IsParabolicDirichletRightSol υ a₁ a₂ τ L T (h k) (e₂ (k + 1)) ∧
      IsParabolicNeumannLeftSol υ a₁ a₂ τ L T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₁ (k + 1)) ∧
      IsParabolicNeumannRightSol υ a₁ a₂ τ L T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) L s) (fun s ↦ φ₂ (k + 1) L s) t := by rfl

/-- DNWR trajectory predicate for the homogeneous hyperbolic delay error equations on `[-a, b]`. -/
def IsHyperbolicDNWRSeq (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
    IsHyperbolicNeumannRightSol b c lam τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (e₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) 0 s) t

theorem isHyperbolicDNWRSeq_def (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) :
    IsHyperbolicDNWRSeq a b c lam τ T θ h e₁ e₂ = ∀ k : ℕ,
      IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
      IsHyperbolicNeumannRightSol b c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (e₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) 0 s) t := by rfl

@[simp, grind =]
theorem isHyperbolicDNWRSeq_iff (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) :
    IsHyperbolicDNWRSeq a b c lam τ T θ h e₁ e₂ ↔ ∀ k : ℕ,
      IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
      IsHyperbolicNeumannRightSol b c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (e₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) 0 s) t := by rfl

/-- NNWR trajectory predicate for the homogeneous hyperbolic delay error equations on `[-a, b]`
with outward-normal Neumann correction `-∂_x φ₂^k(0, t) = ∂_x e₁^k(0, t) - ∂_x e₂^k(0, t)`. -/
def IsHyperbolicNNWRSeq (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
    IsHyperbolicDirichletRightSol b c lam τ T (h k) (e₂ (k + 1)) ∧
    IsHyperbolicNeumannLeftSol a c lam τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
    IsHyperbolicNeumannRightSol b c lam τ T
      (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) (φ₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t =
      nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t

theorem isHyperbolicNNWRSeq_def (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsHyperbolicNNWRSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂ = ∀ k : ℕ,
      IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
      IsHyperbolicDirichletRightSol b c lam τ T (h k) (e₂ (k + 1)) ∧
      IsHyperbolicNeumannLeftSol a c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
      IsHyperbolicNeumannRightSol b c lam τ T
        (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

@[simp, grind =]
theorem isHyperbolicNNWRSeq_iff (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsHyperbolicNNWRSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂ ↔ ∀ k : ℕ,
      IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
      IsHyperbolicDirichletRightSol b c lam τ T (h k) (e₂ (k + 1)) ∧
      IsHyperbolicNeumannLeftSol a c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
      IsHyperbolicNeumannRightSol b c lam τ T
        (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

/-- Unoriented hyperbolic NNWR trajectory predicate with positive sign on `∂_x φ₂^k` at `x = 0`. -/
def IsHyperbolicNNWRLiteralSeq (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
    IsHyperbolicDirichletRightSol b c lam τ T (h k) (e₂ (k + 1)) ∧
    IsHyperbolicNeumannLeftSol a c lam τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
    IsHyperbolicNeumannRightSol b c lam τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t =
      nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t

theorem isHyperbolicNNWRLiteralSeq_def (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsHyperbolicNNWRLiteralSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂ = ∀ k : ℕ,
      IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
      IsHyperbolicDirichletRightSol b c lam τ T (h k) (e₂ (k + 1)) ∧
      IsHyperbolicNeumannLeftSol a c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
      IsHyperbolicNeumannRightSol b c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

@[simp, grind =]
theorem isHyperbolicNNWRLiteralSeq_iff (a b c lam τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsHyperbolicNNWRLiteralSeq a b c lam τ T θ h e₁ e₂ φ₁ φ₂ ↔ ∀ k : ℕ,
      IsHyperbolicDirichletLeftSol a c lam τ T (h k) (e₁ (k + 1)) ∧
      IsHyperbolicDirichletRightSol b c lam τ T (h k) (e₂ (k + 1)) ∧
      IsHyperbolicNeumannLeftSol a c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
      IsHyperbolicNeumannRightSol b c lam τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

/-- DNWR trajectory predicate for the homogeneous neutral delay error equations on `[-a, b]`. -/
def IsNeutralDNWRSeq (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
    IsNeutralNeumannRightSol b μ c r d τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (e₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) 0 s) t

theorem isNeutralDNWRSeq_def (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) :
    IsNeutralDNWRSeq a b μ c r d τ T θ h e₁ e₂ = ∀ k : ℕ,
      IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
      IsNeutralNeumannRightSol b μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (e₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) 0 s) t := by rfl

@[simp, grind =]
theorem isNeutralDNWRSeq_iff (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ : ℕ → ℝ → ℝ → ℝ) :
    IsNeutralDNWRSeq a b μ c r d τ T θ h e₁ e₂ ↔ ∀ k : ℕ,
      IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
      IsNeutralNeumannRightSol b μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (e₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t = dnwrUpdate θ (h k) (fun s ↦ e₂ (k + 1) 0 s) t := by rfl

/-- NNWR trajectory predicate for the homogeneous neutral delay error equations on `[-a, b]`
with outward-normal Neumann correction `-∂_x φ₂^k(0, t) = ∂_x e₁^k(0, t) - ∂_x e₂^k(0, t)`. -/
def IsNeutralNNWRSeq (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
    IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
    IsNeutralNeumannLeftSol a μ c r d τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
    IsNeutralNeumannRightSol b μ c r d τ T
      (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) (φ₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t =
      nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t

theorem isNeutralNNWRSeq_def (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsNeutralNNWRSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂ = ∀ k : ℕ,
      IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
      IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
      IsNeutralNeumannLeftSol a μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
      IsNeutralNeumannRightSol b μ c r d τ T
        (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

@[simp, grind =]
theorem isNeutralNNWRSeq_iff (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsNeutralNNWRSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂ ↔ ∀ k : ℕ,
      IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
      IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
      IsNeutralNeumannLeftSol a μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
      IsNeutralNeumannRightSol b μ c r d τ T
        (fun t ↦ -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

/-- Duplicate-flux neutral NNWR trajectory predicate with `∂_x e₁^k - ∂_x e₁^k` along `x = 0`. -/
def IsNeutralNNWRLiteralEq24Seq (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
    IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
    IsNeutralNeumannLeftSol a μ c r d τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₁ (k + 1)) ∧
    IsNeutralNeumannRightSol b μ c r d τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t =
      nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t

theorem isNeutralNNWRLiteralEq24Seq_def (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsNeutralNNWRLiteralEq24Seq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂ = ∀ k : ℕ,
      IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
      IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
      IsNeutralNeumannLeftSol a μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₁ (k + 1)) ∧
      IsNeutralNeumannRightSol b μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

@[simp, grind =]
theorem isNeutralNNWRLiteralEq24Seq_iff (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsNeutralNNWRLiteralEq24Seq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂ ↔ ∀ k : ℕ,
      IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
      IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
      IsNeutralNeumannLeftSol a μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₁ (k + 1)) ∧
      IsNeutralNeumannRightSol b μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

/-- Neutral NNWR predicate with `∂_x e₁^k - ∂_x e₂^k` flux but unoriented `∂_x φ₂^k` sign. -/
def IsNeutralNNWRUnorientedSeq (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
    IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
    IsNeutralNeumannLeftSol a μ c r d τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
    IsNeutralNeumannRightSol b μ c r d τ T
      (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₂ (k + 1)) ∧
    ∀ t ∈ Ioo 0 T, h (k + 1) t =
      nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t

theorem isNeutralNNWRUnorientedSeq_def (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsNeutralNNWRUnorientedSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂ = ∀ k : ℕ,
      IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
      IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
      IsNeutralNeumannLeftSol a μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
      IsNeutralNeumannRightSol b μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

@[simp, grind =]
theorem isNeutralNNWRUnorientedSeq_iff (a b μ c r d τ T θ : ℝ)
    (h : ℕ → ℝ → ℝ) (e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ) :
    IsNeutralNNWRUnorientedSeq a b μ c r d τ T θ h e₁ e₂ φ₁ φ₂ ↔ ∀ k : ℕ,
      IsNeutralDirichletLeftSol a μ c r d τ T (h k) (e₁ (k + 1)) ∧
      IsNeutralDirichletRightSol b μ c r d τ T (h k) (e₂ (k + 1)) ∧
      IsNeutralNeumannLeftSol a μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₁ (k + 1)) ∧
      IsNeutralNeumannRightSol b μ c r d τ T
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
          boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (φ₂ (k + 1)) ∧
      ∀ t ∈ Ioo 0 T, h (k + 1) t =
        nnwrUpdate θ (h k) (fun s ↦ φ₁ (k + 1) 0 s) (fun s ↦ φ₂ (k + 1) 0 s) t := by rfl

/-! ### 5. Symmetric Interface Relaxation Recurrence and Scalar Contraction Bounds -/

/-- Symmetric DNWR interface recurrence: when `e₂(L, t) = -h_k(t)`, the updated trace equals
`(1 - 2θ) h_k(t)`. -/
theorem dnwrUpdate_of_neg (θ : ℝ) (h e₂_trace : ℝ → ℝ) {t : ℝ} (he : e₂_trace t = -h t) :
    dnwrUpdate θ h e₂_trace t = (1 - 2 * θ) * h t := by
  simp only [dnwrUpdate_apply, he]; ring

/-- Symmetric NNWR interface recurrence: when `φ₁(L, t) = 2 h_k(t)` and `φ₂(L, t) = 2 h_k(t)`,
the updated trace equals `(1 - 4θ) h_k(t)`. -/
theorem nnwrUpdate_of_two_add_two (θ : ℝ) (h φ₁_trace φ₂_trace : ℝ → ℝ) {t : ℝ}
    (h₁ : φ₁_trace t = 2 * h t) (h₂ : φ₂_trace t = 2 * h t) :
    nnwrUpdate θ h φ₁_trace φ₂_trace t = (1 - 4 * θ) * h t := by
  simp only [nnwrUpdate_apply, h₁, h₂]; ring

/-- Unoriented NNWR cancellation: when `φ₂_trace t = -φ₁_trace t`, `nnwrUpdate` leaves `h t`
unchanged regardless of `θ`. -/
theorem nnwrUpdate_of_neg_cancel (θ : ℝ) (h φ₁_trace φ₂_trace : ℝ → ℝ) {t : ℝ}
    (hcancel : φ₂_trace t = -φ₁_trace t) :
    nnwrUpdate θ h φ₁_trace φ₂_trace t = h t := by
  simp [nnwrUpdate_apply, hcancel]

/-- Closed-form geometric formula `h k t = ρ^k * h 0 t` for a pointwise scalar iteration. -/
theorem iter_eq_pow_mul {ρ : ℝ} {h : ℕ → ℝ → ℝ} {T : ℝ}
    (hstep : ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h (k + 1) t = ρ * h k t) :
    ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h k t = ρ ^ k * h 0 t
  | 0, _, _ => by simp
  | k + 1, t, ht => by rw [hstep k t ht, iter_eq_pow_mul hstep k t ht]; ring

/-- For `θ ∈ (0, 1)`, the symmetric DNWR contraction factor satisfies `|1 - 2θ| < 1`. -/
theorem abs_one_sub_two_mul_lt_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    |1 - 2 * θ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For `θ ≠ 1/2`, the symmetric DNWR factor `|1 - 2θ|` is strictly positive. -/
theorem abs_one_sub_two_mul_pos {θ : ℝ} (hθ : θ ≠ 1 / 2) : 0 < |1 - 2 * θ| :=
  abs_pos.mpr fun h ↦ hθ (by linarith)

/-- At optimal DNWR parameter `θ = 1/2`, the contraction factor `1 - 2θ` vanishes. -/
theorem one_sub_two_mul_half : 1 - 2 * (1 / 2 : ℝ) = 0 := by norm_num

/-- For `θ ∈ (0, 1/2)`, the symmetric NNWR contraction factor satisfies `|1 - 4θ| < 1`. -/
theorem abs_one_sub_four_mul_lt_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) :
    |1 - 4 * θ| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩

/-- For `θ ≠ 1/4`, the symmetric NNWR factor `|1 - 4θ|` is strictly positive. -/
theorem abs_one_sub_four_mul_pos {θ : ℝ} (hθ : θ ≠ 1 / 4) : 0 < |1 - 4 * θ| :=
  abs_pos.mpr fun h ↦ hθ (by linarith)

/-- At optimal NNWR parameter `θ = 1/4`, the contraction factor `1 - 4θ` vanishes. -/
theorem one_sub_four_mul_quarter : 1 - 4 * (1 / 4 : ℝ) = 0 := by norm_num

/-- Pointwise linear convergence `h k t → 0` for a geometric interface recurrence with `|ρ| < 1`. -/
theorem tendsto_geometric_of_iter {ρ : ℝ} {h : ℕ → ℝ → ℝ} {T : ℝ} (hρ : |ρ| < 1)
    (hstep : ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h (k + 1) t = ρ * h k t) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Tendsto (fun k ↦ h k t) atTop (𝓝 0) := by
  have heq : (fun k ↦ h k t) = fun k ↦ ρ ^ k * h 0 t := funext fun k ↦ iter_eq_pow_mul hstep k t ht
  rw [heq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ).mul_const (h 0 t)

/-- Exact first-step norm identity `|h 1 t| = |ρ| * |h 0 t|` witnessing linear (not one-step)
convergence whenever `ρ ≠ 0` and `h 0 t ≠ 0`. -/
theorem abs_succ_of_geometric_iter {ρ : ℝ} {h : ℕ → ℝ → ℝ} {T : ℝ}
    (hstep : ∀ k : ℕ, ∀ t ∈ Ioo 0 T, h (k + 1) t = ρ * h k t)
    (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    |h k t| = |ρ| ^ k * |h 0 t| := by
  rw [iter_eq_pow_mul hstep k t ht, abs_mul, abs_pow]

end Papers.arxiv_2408_11171
