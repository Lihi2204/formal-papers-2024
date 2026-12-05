module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import PaperLib.Analysis.PDE.SturmLiouville.LiouvilleGauge

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Parameter, Operator, and Distinguishability Framework for Parabolic PDEs

This module formalizes the parameter space, constant-coefficient elliptic differential operators,
homogeneous boundary conditions, classical parabolic solution predicate, and parameter
distinguishability / identifiability hierarchy for linear-in-parameter parabolic partial
differential equations under standard Lean axioms:

1. **Parameter space and domains**: canonical $(n + 2)$-dimensional parameter points
   $A = (d, b, c) \in \mathbb{R} \times \mathbb{R}^n \times \mathbb{R}$ together with the
   continuous linear equivalence `linearParamEquivEuclidean` onto
   `EuclideanSpace ℝ (Fin (n + 2))`, the nonnegative-diffusivity domain `nonnegDiffDomain`, the
   uniformly elliptic domain `posDiffDomain`, and the general parameter-linearity predicate
   `IsLinearInParam` (verified for logistic growth `isLinearInParam_logistic`).
2. **Genuine $n$-dimensional elliptic operators and 1D bridge**: `ellipticOp`
   ($L[A] = d\Delta + b \cdot \nabla + c$), its degenerate zero-diffusion counterpart
   `degenerateEllipticOp` ($L_0[A] = b \cdot \nabla + c$), its principal part
   `principalEllipticOp` ($L_1[A] = d\Delta + b \cdot \nabla$), parameter linearity, spatial
   $C^2$ linearity, neighborhood congruence, and the exact one-dimensional bridge
   `ellipticOp_oneDim_eq_advDiffOp1D` via `euclideanFin1EquivReal`.
3. **Homogeneous boundary conditions and classical parabolic initial-boundary-value problem**:
   `dirichletBC`, boundary-differentiability-guarded `neumannBC` and `robinBC`, `periodicBC`,
   classical solution predicate `IsLinearParabolicSol` with space-time continuity up to
   $\overline{\Omega} \times [0, T)$, and closure-continuous elliptic kernel membership
   `MemEllipticKer`.
4. **Distinguishability, identifiability hierarchy, and pair-set correspondence**:
   `AreIndistinguishableOn`, `AreDistinguishableOn`, `AreUnconditionallyDistinguishableOn`,
   `IsNonIdentifiableSolOn`, `IsIdentifiableSomeICOn`, `IsIdentifiableFromICOn`,
   `IsUnconditionallyIdentifiableOn`, pair-set counterparts `IsPairIdentifiableFromICOn`,
   `IsPairUnconditionallyIdentifiableOn`, `IsPairIdentifiableForICSetOn`, and `distinguishablePairs`
   together with equivalence theorems and sharpness counterexamples for non-transitivity and the
   zero initial condition.

## Main declarations

* `Papers.«arxiv-2411.17553».linearParamEquivEuclidean`,
  `Papers.«arxiv-2411.17553».nonnegDiffDomain`, `Papers.«arxiv-2411.17553».posDiffDomain`,
  `Papers.«arxiv-2411.17553».IsLinearInParam`, `Papers.«arxiv-2411.17553».euclideanFin1EquivReal`.
* `Papers.«arxiv-2411.17553».ellipticOp`, `Papers.«arxiv-2411.17553».degenerateEllipticOp`,
  `Papers.«arxiv-2411.17553».principalEllipticOp`,
  `Papers.«arxiv-2411.17553».ellipticOp_oneDim_eq_advDiffOp1D`.
* `Papers.«arxiv-2411.17553».dirichletBC`, `Papers.«arxiv-2411.17553».neumannBC`,
  `Papers.«arxiv-2411.17553».robinBC`, `Papers.«arxiv-2411.17553».periodicBC`,
  `Papers.«arxiv-2411.17553».IsLinearParabolicSol`, `Papers.«arxiv-2411.17553».MemEllipticKer`.
* `Papers.«arxiv-2411.17553».AreIndistinguishableOn`,
  `Papers.«arxiv-2411.17553».AreDistinguishableOn`,
  `Papers.«arxiv-2411.17553».AreUnconditionallyDistinguishableOn`,
  `Papers.«arxiv-2411.17553».IsNonIdentifiableSolOn`,
  `Papers.«arxiv-2411.17553».IsIdentifiableSomeICOn`,
  `Papers.«arxiv-2411.17553».IsIdentifiableFromICOn`,
  `Papers.«arxiv-2411.17553».IsUnconditionallyIdentifiableOn`,
  `Papers.«arxiv-2411.17553».distinguishablePairs`,
  `Papers.«arxiv-2411.17553».prop_distinguish_identifiable_someIC`,
  `Papers.«arxiv-2411.17553».prop_distinguish_identifiable_fromIC_pair`,
  `Papers.«arxiv-2411.17553».prop_distinguish_identifiable_fromIC_iff`,
  `Papers.«arxiv-2411.17553».prop_distinguish_identifiable_unconditional_pair`,
  `Papers.«arxiv-2411.17553».prop_distinguish_identifiable_unconditional_iff`.

## Source correspondence

Formalizes `arXiv:2411.17553` (version in `main.tex`), Section 1
(`\label{eq:pde_general}`) and Sections 3.1--3.2 (`\label{sec:general_framework}`,
`\label{sec:homogeneous_pde}`):
* `\label{eq:pde_general}` — `IsLinearInParam`, `isLinearInParam_logistic`.
* `\label{def:parameters}` — `linearParamEquivEuclidean`, `nonnegDiffDomain`, `posDiffDomain`.
* `\label{elliptic_operator}`, `\label{eq:degenerate_L}`, `\label{eq:pde_general2}`,
  `\label{eq:mainPDE}`, `\label{list:boundary_conditions}` — `ellipticOp`, `degenerateEllipticOp`,
  `principalEllipticOp`, `ellipticOp_oneDim_eq_advDiffOp1D`, `dirichletBC`, `neumannBC`,
  `robinBC`, `periodicBC`, `IsLinearParabolicSol`, `MemEllipticKer`.
* `\label{def:distinguish}`, `\label{def:identifiable_3}`, `\label{def:identifiable_1}`,
  `\label{def:identifiable_2}` — `AreIndistinguishableOn`, `AreDistinguishableOn`,
  `AreUnconditionallyDistinguishableOn`, `IsNonIdentifiableSolOn`, `IsIdentifiableSomeICOn`,
  `IsIdentifiableFromICOn`, `IsUnconditionallyIdentifiableOn`, `IsPairIdentifiableFromICOn`,
  `IsPairUnconditionallyIdentifiableOn`, `IsPairIdentifiableForICSetOn`.
* Proposition 3.6 — `distinguishablePairs`,
  `prop_distinguish_identifiable_someIC`, `prop_distinguish_identifiable_fromIC_pair`,
  `prop_distinguish_identifiable_fromIC_iff`, `distinguishablePairs_not_transitive_counterexample`,
  `prop_distinguish_identifiable_unconditional_pair`,
  `prop_distinguish_identifiable_unconditional_iff`, `distinguishablePairs_zero_eq_empty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open InnerProductSpace Laplacian Filter
open scoped RealInnerProductSpace Gradient Topology

universe u v

/-! ### Parameter Space, Euclidean Identification, and Parameter Linearity -/

private def linearParamLinearEquiv (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 2)) where
  toFun A := WithLp.toLp 2 (Fin.cons A.1 (Fin.snoc A.2.1.ofLp A.2.2))
  invFun v := (v 0, WithLp.toLp 2 (fun i : Fin n ↦ v i.castSucc.succ), v (Fin.last (n + 1)))
  map_add' A₁ A₂ := by
    ext k
    refine Fin.cases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) k
  map_smul' r A := by
    ext k
    refine Fin.cases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) k
  left_inv A := by
    rcases A with ⟨d, b, c⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i; simp
    · dsimp only
      rw [← Fin.succ_last]
      simp
  right_inv v := by
    ext k
    refine Fin.cases (by simp) (fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j) k

/-- Canonical continuous linear equivalence between the structured parameter space
$\mathbb{R} \times \mathbb{R}^n \times \mathbb{R}$ (encoding diffusion $d$, drift $b$, and
growth rate $c$) and $\mathbb{R}^{n+2}$. -/
def linearParamEquivEuclidean (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (linearParamLinearEquiv n).toContinuousLinearEquiv

@[simp, grind =]
theorem linearParamEquivEuclidean_zero (n : ℕ) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    linearParamEquivEuclidean n A 0 = A.1 := by
  rfl

@[simp, grind =]
theorem linearParamEquivEuclidean_succ_castSucc (n : ℕ)
    (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (i : Fin n) :
    linearParamEquivEuclidean n A i.castSucc.succ = A.2.1 i := by
  change (linearParamLinearEquiv n A) i.castSucc.succ = A.2.1 i
  simp [linearParamLinearEquiv]

@[simp, grind =]
theorem linearParamEquivEuclidean_last (n : ℕ) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    linearParamEquivEuclidean n A (Fin.last (n + 1)) = A.2.2 := by
  change (linearParamLinearEquiv n A) (Fin.last (n + 1)) = A.2.2
  rw [← Fin.succ_last]
  simp [linearParamLinearEquiv]

@[simp, grind =]
theorem linearParamEquivEuclidean_symm_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin (n + 2))) :
    (linearParamEquivEuclidean n).symm v =
      (v 0, WithLp.toLp 2 (fun i : Fin n ↦ v i.castSucc.succ), v (Fin.last (n + 1))) := by
  rfl

/-- Linear isometric equivalence identifying 1D Euclidean space `EuclideanSpace ℝ (Fin 1)` with
`ℝ` by evaluation at coordinate `0`. -/
def euclideanFin1EquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 fun _ : Fin 1 ↦ r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

@[simp, grind =]
theorem euclideanFin1EquivReal_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFin1EquivReal x = x 0 := by
  rfl

@[simp, grind =]
theorem euclideanFin1EquivReal_symm_apply (r : ℝ) (i : Fin 1) :
    euclideanFin1EquivReal.symm r i = r := by
  rfl

/-- Parameter domain $[0, \infty) \times \mathbb{R}^n \times \mathbb{R}$ of parameter triples with
nonnegative diffusivity $d \ge 0$. -/
def nonnegDiffDomain (n : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {A | 0 ≤ A.1}

/-- Unapplied definitional equality for `nonnegDiffDomain`. -/
theorem nonnegDiffDomain_def (n : ℕ) :
    nonnegDiffDomain n = {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ | 0 ≤ A.1} := by
  rfl

@[simp, grind =]
theorem mem_nonnegDiffDomain_iff {n : ℕ} {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ nonnegDiffDomain n ↔ 0 ≤ A.1 := by
  exact Iff.rfl

/-- Parameter domain $(0, \infty) \times \mathbb{R}^n \times \mathbb{R}$ of uniformly elliptic
parameter triples with strictly positive diffusivity $d > 0$. -/
def posDiffDomain (n : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :=
  {A | 0 < A.1}

/-- Unapplied definitional equality for `posDiffDomain`. -/
theorem posDiffDomain_def (n : ℕ) :
    posDiffDomain n = {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ | 0 < A.1} := by
  rfl

@[simp, grind =]
theorem mem_posDiffDomain_iff {n : ℕ} {A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    A ∈ posDiffDomain n ↔ 0 < A.1 := by
  exact Iff.rfl

/-- Every uniformly elliptic parameter triple lies in `nonnegDiffDomain n`. -/
theorem posDiffDomain_subset_nonnegDiffDomain (n : ℕ) :
    posDiffDomain n ⊆ nonnegDiffDomain n :=
  fun _ hA ↦ mem_nonnegDiffDomain_iff.mpr (le_of_lt (mem_posDiffDomain_iff.mp hA))

/-- Homogeneous linearity-in-parameters property for reaction terms $f(x, u; B)$:
$f(x, 0; B) = 0$ and $f(x, u; B_1 + B_2) = f(x, u; B_1) + f(x, u; B_2)$ for all parameters and
state inputs. -/
def IsLinearInParam {B_sp : Type u} {X_sp : Type v} [Add B_sp]
    (f : B_sp → X_sp → ℝ → ℝ) : Prop :=
  (∀ B x, f B x 0 = 0) ∧ ∀ B₁ B₂ x u, f (B₁ + B₂) x u = f B₁ x u + f B₂ x u

/-- Unapplied definitional equality for `IsLinearInParam`. -/
theorem isLinearInParam_def {B_sp : Type u} {X_sp : Type v} [Add B_sp]
    (f : B_sp → X_sp → ℝ → ℝ) :
    IsLinearInParam f =
      ((∀ B x, f B x 0 = 0) ∧ ∀ B₁ B₂ x u, f (B₁ + B₂) x u = f B₁ x u + f B₂ x u) := by
  rfl

@[simp, grind =]
theorem isLinearInParam_iff {B_sp : Type u} {X_sp : Type v} [Add B_sp]
    (f : B_sp → X_sp → ℝ → ℝ) :
    IsLinearInParam f ↔
      (∀ B x, f B x 0 = 0) ∧ ∀ B₁ B₂ x u, f (B₁ + B₂) x u = f B₁ x u + f B₂ x u := by
  exact Iff.rfl

/-- The classical logistic reaction $f(x, u; (a, b)) = a u - b u^2$ is nonlinear in the state
variable $u$ while satisfying `IsLinearInParam` in $(a, b) \in \mathbb{R}^2$. -/
theorem isLinearInParam_logistic (X_sp : Type v) :
    IsLinearInParam (fun (B : ℝ × ℝ) (_ : X_sp) (u : ℝ) ↦ B.1 * u - B.2 * u ^ 2) := by
  refine ⟨fun B _ ↦ by ring, fun B₁ B₂ _ u ↦ ?_⟩
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-! ### Constant-Coefficient Second-Order Elliptic Operators and 1D Bridge -/

/-- The second-order constant-coefficient elliptic differential operator
$(L[A]\varphi)(x) = d\,\Delta\varphi(x) + \langle b, \nabla\varphi(x)\rangle + c\,\varphi(x)$
on `EuclideanSpace ℝ (Fin n)` for $A = (d, b, c)$. -/
def ellipticOp {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  A.1 * Δ φ x + ⟪A.2.1, ∇ φ x⟫_ℝ + A.2.2 * φ x

/-- Unapplied definitional equality for `ellipticOp`. -/
theorem ellipticOp_def {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ellipticOp A φ = fun x ↦ A.1 * Δ φ x + ⟪A.2.1, ∇ φ x⟫_ℝ + A.2.2 * φ x := by
  rfl

@[simp, grind =]
theorem ellipticOp_apply {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp A φ x = A.1 * Δ φ x + ⟪A.2.1, ∇ φ x⟫_ℝ + A.2.2 * φ x := by
  rfl

/-- The degenerate first-order advection--reaction operator
$(L_0[b, c]\varphi)(x) = \langle b, \nabla\varphi(x)\rangle + c\,\varphi(x)$ arising at $d = 0$. -/
def degenerateEllipticOp {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪b, ∇ φ x⟫_ℝ + c * φ x

/-- Unapplied definitional equality for `degenerateEllipticOp`. -/
theorem degenerateEllipticOp_def {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    degenerateEllipticOp b c φ = fun x ↦ ⟪b, ∇ φ x⟫_ℝ + c * φ x := by
  rfl

@[simp, grind =]
theorem degenerateEllipticOp_apply {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    degenerateEllipticOp b c φ x = ⟪b, ∇ φ x⟫_ℝ + c * φ x := by
  rfl

/-- At zero diffusivity $d = 0$, `ellipticOp` reduces to `degenerateEllipticOp`. -/
theorem ellipticOp_zero_diff {n : ℕ} (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp (0, b, c) φ x = degenerateEllipticOp b c φ x := by
  simp

/-- The principal diffusion--drift operator without zero-order growth term:
$(L_1[d, b]\varphi)(x) = d\,\Delta\varphi(x) + \langle b, \nabla\varphi(x)\rangle$. -/
def principalEllipticOp {n : ℕ} (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  d * Δ φ x + ⟪b, ∇ φ x⟫_ℝ

/-- Unapplied definitional equality for `principalEllipticOp`. -/
theorem principalEllipticOp_def {n : ℕ} (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    principalEllipticOp d b φ = fun x ↦ d * Δ φ x + ⟪b, ∇ φ x⟫_ℝ := by
  rfl

@[simp, grind =]
theorem principalEllipticOp_apply {n : ℕ} (d : ℝ) (b : EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    principalEllipticOp d b φ x = d * Δ φ x + ⟪b, ∇ φ x⟫_ℝ := by
  rfl

/-- Decomposition $L[(d, b, c)]\varphi = L_1[d, b]\varphi + c\,\varphi$ isolating the zero-order
growth rate $c$. -/
theorem ellipticOp_eq_principal_add {n : ℕ} (d : ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp (d, b, c) φ x = principalEllipticOp d b φ x + c * φ x := by
  simp

/-- Additivity of `ellipticOp` in the parameter point $A$:
$L[A_1 + A_2]\varphi = L[A_1]\varphi + L[A_2]\varphi$. -/
theorem ellipticOp_param_add {n : ℕ} (A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp (A₁ + A₂) φ x = ellipticOp A₁ φ x + ellipticOp A₂ φ x := by
  simp only [ellipticOp_apply, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

/-- Subtractivity of `ellipticOp` in the parameter point $A$:
$L[A_1 - A_2]\varphi = L[A_1]\varphi - L[A_2]\varphi$. -/
theorem ellipticOp_param_sub {n : ℕ} (A₁ A₂ : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp (A₁ - A₂) φ x = ellipticOp A₁ φ x - ellipticOp A₂ φ x := by
  simp only [ellipticOp_apply, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

/-- Negation in the parameter point $A$: $L[-A]\varphi = -L[A]\varphi$. -/
theorem ellipticOp_param_neg {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp (-A) φ x = -ellipticOp A φ x := by
  simp only [ellipticOp_apply, Prod.fst_neg, Prod.snd_neg, inner_neg_left]
  ring

/-- Homogeneity of `ellipticOp` in the parameter point $A$:
$L[\alpha A]\varphi = \alpha L[A]\varphi$. -/
theorem ellipticOp_param_smul {n : ℕ} (α : ℝ) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp (α • A) φ x = α * ellipticOp A φ x := by
  simp only [ellipticOp_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left]
  ring

/-- At the zero parameter point $A = 0$, `ellipticOp` vanishes identically. -/
theorem ellipticOp_param_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp 0 φ x = 0 := by
  simp

/-- Locality of `ellipticOp`: if $\varphi_1$ and $\varphi_2$ agree in a neighborhood of $x$, then
$L[A]\varphi_1(x) = L[A]\varphi_2(x)$. -/
theorem ellipticOp_congr_nhds {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : φ₁ =ᶠ[nhds x] φ₂) :
    ellipticOp A φ₁ x = ellipticOp A φ₂ x := by
  have hlap : Δ φ₁ x = Δ φ₂ x := (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds
  have hgrad : ∇ φ₁ x = ∇ φ₂ x := h.gradient_eq
  have hval : φ₁ x = φ₂ x := h.eq_of_nhds
  simp only [ellipticOp_apply, hlap, hgrad, hval]

/-- Locality of `ellipticOp` on an open domain $\Omega$: if $\varphi_1 = \varphi_2$ on $\Omega$,
then $L[A]\varphi_1(x) = L[A]\varphi_2(x)$ at every $x \in \Omega$. -/
theorem ellipticOp_congr_of_isOpen {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (heq : ∀ y ∈ Ω, φ₁ y = φ₂ y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    ellipticOp A φ₁ x = ellipticOp A φ₂ x := by
  refine ellipticOp_congr_nhds A ?_
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact heq y hy

/-- Spatial additivity of `ellipticOp` on functions $C^2$ at $x$. -/
theorem ellipticOp_fun_add {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : ContDiffAt ℝ 2 φ₁ x) (h₂ : ContDiffAt ℝ 2 φ₂ x) :
    ellipticOp A (φ₁ + φ₂) x = ellipticOp A φ₁ x + ellipticOp A φ₂ x := by
  have hd₁ : DifferentiableAt ℝ φ₁ x := h₁.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ φ₂ x := h₂.differentiableAt (by norm_num)
  simp only [ellipticOp_apply, Pi.add_apply, h₁.laplacian_add h₂, inner_gradient_right,
    RCLike.conj_to_real, fderiv_add hd₁ hd₂, add_apply]
  ring

/-- Spatial subtractivity of `ellipticOp` on functions $C^2$ at $x$. -/
theorem ellipticOp_fun_sub {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : ContDiffAt ℝ 2 φ₁ x) (h₂ : ContDiffAt ℝ 2 φ₂ x) :
    ellipticOp A (φ₁ - φ₂) x = ellipticOp A φ₁ x - ellipticOp A φ₂ x := by
  have hd₁ : DifferentiableAt ℝ φ₁ x := h₁.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ φ₂ x := h₂.differentiableAt (by norm_num)
  simp only [ellipticOp_apply, Pi.sub_apply, h₁.laplacian_sub h₂, inner_gradient_right,
    RCLike.conj_to_real, fderiv_sub hd₁ hd₂, sub_apply]
  ring

/-- Spatial scalar homogeneity of `ellipticOp` on functions $C^2$ at $x$. -/
theorem ellipticOp_fun_smul {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (α : ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : ContDiffAt ℝ 2 φ x) :
    ellipticOp A (α • φ) x = α * ellipticOp A φ x := by
  have hd : DifferentiableAt ℝ φ x := h.differentiableAt (by norm_num)
  simp only [ellipticOp_apply, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.laplacian_smul α h, inner_gradient_right, RCLike.conj_to_real,
    fderiv_const_smul hd, smul_apply]
  ring

/-- On a constant function $\varphi(x) = k$, `ellipticOp` evaluates to $c k$. -/
theorem ellipticOp_const {n : ℕ} (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOp A (fun _ ↦ k) x = A.2.2 * k := by
  simp

/-- One-dimensional bridge: for any scalar profile $\varphi : \mathbb{R} \to \mathbb{R}$ lifted to
`EuclideanSpace ℝ (Fin 1)` by $y \mapsto \varphi(y_0)$, `ellipticOp A` coincides with
`SturmLiouville.advDiffOp1D A.1 (A.2.1 0) A.2.2 φ (x 0)`. -/
theorem ellipticOp_oneDim_eq_advDiffOp1D
    (A : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (φ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ellipticOp A (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x =
      SturmLiouville.advDiffOp1D A.1 (A.2.1 0) A.2.2 φ (x 0) := by
  let eL := euclideanFin1EquivReal.toContinuousLinearEquiv
  have hlap : Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x = iteratedDeriv 2 φ (x 0) := by
    change Δ (φ ∘ euclideanFin1EquivReal) x = iteratedDeriv 2 φ (x 0)
    rw [congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right euclideanFin1EquivReal φ) x,
      Function.comp_apply, euclideanFin1EquivReal_apply,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real]
  have hgrad : ⟪A.2.1, ∇ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x⟫_ℝ =
      A.2.1 0 * deriv φ (x 0) := by
    have hcomp : (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) = φ ∘ eL := rfl
    rw [inner_gradient_right, RCLike.conj_to_real, hcomp, eL.comp_right_fderiv,
      ContinuousLinearMap.comp_apply]
    have heLx : eL x = x 0 := rfl
    have heLb : (eL : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) A.2.1 = A.2.1 0 • (1 : ℝ) := by
      change A.2.1 0 = A.2.1 0 • (1 : ℝ)
      simp
    rw [heLx, heLb, map_smul, smul_eq_mul]
    rfl
  rw [ellipticOp_apply, hlap, hgrad, SturmLiouville.advDiffOp1D_apply]

/-! ### Homogeneous Boundary Conditions, Parabolic IBVP, and Elliptic Kernel -/

/-- Homogeneous Dirichlet boundary condition $\varphi = 0$ on `dΩ`. -/
def dirichletBC {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ dΩ, φ x = 0

/-- Unapplied definitional equality for `dirichletBC`. -/
theorem dirichletBC_def {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dirichletBC dΩ φ = (∀ x ∈ dΩ, φ x = 0) := by
  rfl

@[simp, grind =]
theorem dirichletBC_iff {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    dirichletBC dΩ φ ↔ ∀ x ∈ dΩ, φ x = 0 := by
  exact Iff.rfl

/-- Homogeneous Neumann boundary condition: $\varphi$ is differentiable on `dΩ` and satisfies
$\langle \nabla\varphi(x), \nu(x)\rangle = 0$ on `dΩ` with outward normal field $\nu$. -/
def neumannBC {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ dΩ, DifferentiableAt ℝ φ x ∧ ⟪∇ φ x, ν x⟫_ℝ = 0

/-- Unapplied definitional equality for `neumannBC`. -/
theorem neumannBC_def {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    neumannBC dΩ ν φ = (∀ x ∈ dΩ, DifferentiableAt ℝ φ x ∧ ⟪∇ φ x, ν x⟫_ℝ = 0) := by
  rfl

@[simp, grind =]
theorem neumannBC_iff {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    neumannBC dΩ ν φ ↔ ∀ x ∈ dΩ, DifferentiableAt ℝ φ x ∧ ⟪∇ φ x, ν x⟫_ℝ = 0 := by
  exact Iff.rfl

/-- Homogeneous Robin boundary condition
$\varphi(x) + \sigma \langle \nabla\varphi(x), \nu(x)\rangle = 0$ on `dΩ` with real parameter
$\sigma$, guarding differentiability at `dΩ` whenever $\sigma \neq 0$. -/
def robinBC {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ dΩ, (σ ≠ 0 → DifferentiableAt ℝ φ x) ∧ φ x + σ * ⟪∇ φ x, ν x⟫_ℝ = 0

/-- Unapplied definitional equality for `robinBC`. -/
theorem robinBC_def {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    robinBC dΩ ν σ φ =
      (∀ x ∈ dΩ, (σ ≠ 0 → DifferentiableAt ℝ φ x) ∧ φ x + σ * ⟪∇ φ x, ν x⟫_ℝ = 0) := by
  rfl

@[simp, grind =]
theorem robinBC_iff {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    robinBC dΩ ν σ φ ↔
      ∀ x ∈ dΩ, (σ ≠ 0 → DifferentiableAt ℝ φ x) ∧ φ x + σ * ⟪∇ φ x, ν x⟫_ℝ = 0 := by
  exact Iff.rfl

/-- At $\sigma = 0$, the homogeneous Robin boundary condition reduces to `dirichletBC`. -/
theorem robinBC_zero_iff_dirichletBC {n : ℕ} (dΩ : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    robinBC dΩ ν 0 φ ↔ dirichletBC dΩ φ := by
  simp

/-- Coordinatewise periodic boundary condition $\varphi(x + L_i e_i) = \varphi(x)$ along each
standard basis direction $e_i$. -/
def periodicBC {n : ℕ} (periods : Fin n → ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ i : Fin n, ∀ x : EuclideanSpace ℝ (Fin n),
    φ (x + periods i • EuclideanSpace.single i 1) = φ x

/-- Unapplied definitional equality for `periodicBC`. -/
theorem periodicBC_def {n : ℕ} (periods : Fin n → ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    periodicBC periods φ =
      (∀ i : Fin n, ∀ x : EuclideanSpace ℝ (Fin n),
        φ (x + periods i • EuclideanSpace.single i 1) = φ x) := by
  rfl

@[simp, grind =]
theorem periodicBC_iff {n : ℕ} (periods : Fin n → ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    periodicBC periods φ ↔
      ∀ i : Fin n, ∀ x : EuclideanSpace ℝ (Fin n),
        φ (x + periods i • EuclideanSpace.single i 1) = φ x := by
  exact Iff.rfl

/-- Classical solution predicate for the linear homogeneous parabolic initial-boundary-value
problem $u_t = L[A] u$ on $\Omega \times (0, T)$ with joint continuity on
$\overline{\Omega} \times [0, T)$, spatial $C^2(\Omega)$ slices continuous on $\overline{\Omega}$,
boundary condition `bc`, initial profile $u(\cdot, 0) = u_0$ on $\overline{\Omega}$, and
right-continuity at $t = 0$. -/
def IsLinearParabolicSol {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Set.Ico 0 T) ∧
    (∀ t ∈ Set.Ioo 0 T,
      ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
    (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (u x) (ellipticOp A (fun y ↦ u y t) x) t) ∧
    (∀ t ∈ Set.Ioo 0 T, bc (fun x ↦ u x t)) ∧
    (∀ x ∈ closure Ω, u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Set.Ici 0) 0)

/-- Unapplied definitional equality for `IsLinearParabolicSol`. -/
theorem isLinearParabolicSol_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsLinearParabolicSol Ω T bc A u₀ u =
      (ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Set.Ico 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T,
          ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (u x) (ellipticOp A (fun y ↦ u y t) x) t) ∧
        (∀ t ∈ Set.Ioo 0 T, bc (fun x ↦ u x t)) ∧
        (∀ x ∈ closure Ω, u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Set.Ici 0) 0)) := by
  rfl

@[simp, grind =]
theorem isLinearParabolicSol_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsLinearParabolicSol Ω T bc A u₀ u ↔
      ContinuousOn (Function.uncurry u) (closure Ω ×ˢ Set.Ico 0 T) ∧
        (∀ t ∈ Set.Ioo 0 T,
          ContinuousOn (fun x ↦ u x t) (closure Ω) ∧ ContDiffOn ℝ 2 (fun x ↦ u x t) Ω) ∧
        (∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, HasDerivAt (u x) (ellipticOp A (fun y ↦ u y t) x) t) ∧
        (∀ t ∈ Set.Ioo 0 T, bc (fun x ↦ u x t)) ∧
        (∀ x ∈ closure Ω, u x 0 = u₀ x ∧ ContinuousWithinAt (u x) (Set.Ici 0) 0) := by
  exact Iff.rfl

/-- Membership in the boundary-constrained classical kernel $\ker(L[A])$: $\psi$ is continuous
on $\overline{\Omega}$, $C^2(\Omega)$, satisfies `bc ψ`, and $L[A]\psi(x) = 0$ on $\Omega$. -/
def MemEllipticKer {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContinuousOn ψ (closure Ω) ∧ ContDiffOn ℝ 2 ψ Ω ∧ bc ψ ∧ ∀ x ∈ Ω, ellipticOp A ψ x = 0

/-- Unapplied definitional equality for `MemEllipticKer`. -/
theorem memEllipticKer_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemEllipticKer Ω bc A ψ =
      (ContinuousOn ψ (closure Ω) ∧ ContDiffOn ℝ 2 ψ Ω ∧
        bc ψ ∧ ∀ x ∈ Ω, ellipticOp A ψ x = 0) := by
  rfl

@[simp, grind =]
theorem memEllipticKer_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemEllipticKer Ω bc A ψ ↔
      ContinuousOn ψ (closure Ω) ∧ ContDiffOn ℝ 2 ψ Ω ∧
        bc ψ ∧ ∀ x ∈ Ω, ellipticOp A ψ x = 0 := by
  exact Iff.rfl

/-- Negating the parameter point preserves `MemEllipticKer`:
$\psi \in \ker(L[-A]) \iff \psi \in \ker(L[A])$. -/
theorem memEllipticKer_neg_iff {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (bc : (EuclideanSpace ℝ (Fin n) → ℝ) → Prop) (A : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemEllipticKer Ω bc (-A) ψ ↔ MemEllipticKer Ω bc A ψ := by
  simp only [memEllipticKer_iff, ellipticOp_param_neg, neg_eq_zero]

/-! ### Flow Distinguishability, Identifiability Hierarchy, and Pair-Set Correspondence -/

section FlowIdentifiability

variable {P : Type u} {X_sp : Type v}

/-- Two distinct parameter points `A₁` and `A₂` are indistinguishable on $\Omega \times (0, T)$
with respect to initial condition `u₀` if their flow outputs agree at every
$(x, t) \in \Omega \times (0, T)$. -/
def AreIndistinguishableOn (Ω : Set X_sp) (T : ℝ) (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (u₀ : X_sp → ℝ) (A₁ A₂ : P) : Prop :=
  A₁ ≠ A₂ ∧ ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t = flow A₂ u₀ x t

/-- Unapplied definitional equality for `AreIndistinguishableOn`. -/
theorem areIndistinguishableOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (u₀ : X_sp → ℝ) (A₁ A₂ : P) :
    AreIndistinguishableOn Ω T flow u₀ A₁ A₂ =
      (A₁ ≠ A₂ ∧ ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t = flow A₂ u₀ x t) := by rfl

@[simp, grind =]
theorem areIndistinguishableOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (u₀ : X_sp → ℝ) (A₁ A₂ : P) :
    AreIndistinguishableOn Ω T flow u₀ A₁ A₂ ↔
      A₁ ≠ A₂ ∧ ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t = flow A₂ u₀ x t := by exact Iff.rfl

/-- Symmetry of `AreIndistinguishableOn`. -/
theorem AreIndistinguishableOn.symm {Ω : Set X_sp} {T : ℝ}
    {flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ} {u₀ : X_sp → ℝ} {A₁ A₂ : P}
    (h : AreIndistinguishableOn Ω T flow u₀ A₁ A₂) :
    AreIndistinguishableOn Ω T flow u₀ A₂ A₁ :=
  ⟨h.1.symm, fun x hx t ht ↦ (h.2 x hx t ht).symm⟩

/-- Two distinct parameter points `A₁` and `A₂` are distinguishable on $\Omega \times (0, T)$ with
respect to initial condition `u₀` if their flow outputs differ at some
$(x, t) \in \Omega \times (0, T)$. -/
def AreDistinguishableOn (Ω : Set X_sp) (T : ℝ) (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (u₀ : X_sp → ℝ) (A₁ A₂ : P) : Prop :=
  A₁ ≠ A₂ ∧ ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t

/-- Unapplied definitional equality for `AreDistinguishableOn`. -/
theorem areDistinguishableOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (u₀ : X_sp → ℝ) (A₁ A₂ : P) :
    AreDistinguishableOn Ω T flow u₀ A₁ A₂ =
      (A₁ ≠ A₂ ∧ ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t) := by rfl

@[simp, grind =]
theorem areDistinguishableOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (u₀ : X_sp → ℝ) (A₁ A₂ : P) :
    AreDistinguishableOn Ω T flow u₀ A₁ A₂ ↔
      A₁ ≠ A₂ ∧ ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t := by exact Iff.rfl

/-- Symmetry of `AreDistinguishableOn`. -/
theorem AreDistinguishableOn.symm {Ω : Set X_sp} {T : ℝ}
    {flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ} {u₀ : X_sp → ℝ} {A₁ A₂ : P}
    (h : AreDistinguishableOn Ω T flow u₀ A₁ A₂) :
    AreDistinguishableOn Ω T flow u₀ A₂ A₁ := by
  obtain ⟨hne, x, hx, t, ht, hdiff⟩ := h
  exact ⟨hne.symm, x, hx, t, ht, hdiff.symm⟩

/-- Negation duality between `AreDistinguishableOn` and `AreIndistinguishableOn` for distinct
parameter points `A₁ ≠ A₂`. -/
theorem areDistinguishableOn_iff_not_areIndistinguishableOn {Ω : Set X_sp} {T : ℝ}
    {flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ} {u₀ : X_sp → ℝ} {A₁ A₂ : P} (hne : A₁ ≠ A₂) :
    AreDistinguishableOn Ω T flow u₀ A₁ A₂ ↔
      ¬ AreIndistinguishableOn Ω T flow u₀ A₁ A₂ := by
  constructor
  · rintro ⟨_, x, hx, t, ht, hdiff⟩ ⟨_, hall⟩
    exact hdiff (hall x hx t ht)
  · intro hnot
    refine ⟨hne, ?_⟩
    by_contra! hall
    exact hnot ⟨hne, hall⟩

/-- Two distinct parameter points `A₁` and `A₂` are unconditionally distinguishable on
$\Omega \times (0, T)$ if they are distinguishable with respect to every initial condition `u₀`
that is nonzero somewhere in $\Omega$. -/
def AreUnconditionallyDistinguishableOn (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (A₁ A₂ : P) : Prop :=
  A₁ ≠ A₂ ∧ ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
    ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t

/-- Unapplied definitional equality for `AreUnconditionallyDistinguishableOn`. -/
theorem areUnconditionallyDistinguishableOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (A₁ A₂ : P) :
    AreUnconditionallyDistinguishableOn Ω T flow A₁ A₂ =
      (A₁ ≠ A₂ ∧ ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t) := by rfl

@[simp, grind =]
theorem areUnconditionallyDistinguishableOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (A₁ A₂ : P) :
    AreUnconditionallyDistinguishableOn Ω T flow A₁ A₂ ↔
      A₁ ≠ A₂ ∧ ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t := by exact Iff.rfl

/-- A trajectory `flow A u₀` is a non-identifiable solution on $\Omega \times (0, T)$ if there
exists another parameter point `A' ≠ A` indistinguishable from `A` with respect to `u₀`. -/
def IsNonIdentifiableSolOn (Ω : Set X_sp) (T : ℝ) (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (A : P) (u₀ : X_sp → ℝ) : Prop :=
  ∃ A' : P, AreIndistinguishableOn Ω T flow u₀ A A'

/-- Unapplied definitional equality for `IsNonIdentifiableSolOn`. -/
theorem isNonIdentifiableSolOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (A : P) (u₀ : X_sp → ℝ) :
    IsNonIdentifiableSolOn Ω T flow A u₀ =
      (∃ A' : P, AreIndistinguishableOn Ω T flow u₀ A A') := by rfl

@[simp, grind =]
theorem isNonIdentifiableSolOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (A : P) (u₀ : X_sp → ℝ) :
    IsNonIdentifiableSolOn Ω T flow A u₀ ↔
      ∃ A' : P, AreIndistinguishableOn Ω T flow u₀ A A' := by exact Iff.rfl

/-- Identifiability in `Γ` from some (pair-dependent) initial condition: for every distinct
`A₁, A₂ ∈ Γ`, there exists `u₀` separating `flow A₁ u₀` and `flow A₂ u₀` on
$\Omega \times (0, T)$. -/
def IsIdentifiableSomeICOn (Ω : Set X_sp) (T : ℝ) (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (Γ : Set P) : Prop :=
  ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ →
    ∃ u₀ : X_sp → ℝ, ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t

/-- Unapplied definitional equality for `IsIdentifiableSomeICOn`. -/
theorem isIdentifiableSomeICOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) :
    IsIdentifiableSomeICOn Ω T flow Γ =
      (∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ →
        ∃ u₀ : X_sp → ℝ, ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t) := by rfl

@[simp, grind =]
theorem isIdentifiableSomeICOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) :
    IsIdentifiableSomeICOn Ω T flow Γ ↔
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ →
        ∃ u₀ : X_sp → ℝ, ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t := by
  exact Iff.rfl

/-- Identifiability in `Γ` from a fixed initial condition `u₀`: every distinct `A₁, A₂ ∈ Γ`
produce distinct trajectories from `u₀` on $\Omega \times (0, T)$. -/
def IsIdentifiableFromICOn (Ω : Set X_sp) (T : ℝ) (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (Γ : Set P) (u₀ : X_sp → ℝ) : Prop :=
  ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ →
    ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t

/-- Unapplied definitional equality for `IsIdentifiableFromICOn`. -/
theorem isIdentifiableFromICOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) (u₀ : X_sp → ℝ) :
    IsIdentifiableFromICOn Ω T flow Γ u₀ =
      (∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t) := by rfl

@[simp, grind =]
theorem isIdentifiableFromICOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) (u₀ : X_sp → ℝ) :
    IsIdentifiableFromICOn Ω T flow Γ u₀ ↔
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t := by exact Iff.rfl

/-- Unconditional identifiability in `Γ`: every distinct `A₁, A₂ ∈ Γ` are distinguishable from
every initial condition `u₀` that is nonzero somewhere on $\Omega$. -/
def IsUnconditionallyIdentifiableOn (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) : Prop :=
  ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ → ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
    ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t

/-- Unapplied definitional equality for `IsUnconditionallyIdentifiableOn`. -/
theorem isUnconditionallyIdentifiableOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) :
    IsUnconditionallyIdentifiableOn Ω T flow Γ =
      (∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ → ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t) := by rfl

@[simp, grind =]
theorem isUnconditionallyIdentifiableOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) :
    IsUnconditionallyIdentifiableOn Ω T flow Γ ↔
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ → ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow A₁ u₀ x t ≠ flow A₂ u₀ x t := by exact Iff.rfl

/-- Hierarchy implication: unconditional identifiability in `Γ` implies identifiability from any
nontrivial initial condition `u₀` on $\Omega$. -/
theorem IsUnconditionallyIdentifiableOn.isIdentifiableFromICOn {Ω : Set X_sp} {T : ℝ}
    {flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ} {Γ : Set P}
    (h : IsUnconditionallyIdentifiableOn Ω T flow Γ)
    {u₀ : X_sp → ℝ} (hu₀ : ∃ x ∈ Ω, u₀ x ≠ 0) :
    IsIdentifiableFromICOn Ω T flow Γ u₀ :=
  fun A₁ h₁ A₂ h₂ hne ↦ h A₁ h₁ A₂ h₂ hne u₀ hu₀

/-- Hierarchy implication: identifiability in `Γ` from a fixed `u₀` implies identifiability in
`Γ` from some initial condition. -/
theorem IsIdentifiableFromICOn.isIdentifiableSomeICOn {Ω : Set X_sp} {T : ℝ}
    {flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ} {Γ : Set P} {u₀ : X_sp → ℝ}
    (h : IsIdentifiableFromICOn Ω T flow Γ u₀) :
    IsIdentifiableSomeICOn Ω T flow Γ :=
  fun A₁ h₁ A₂ h₂ hne ↦ ⟨u₀, h A₁ h₁ A₂ h₂ hne⟩

/-- Pair-relation counterpart of identifiability from a fixed initial condition `u₀` on a set
`S ⊆ P × P` of parameter pairs. -/
def IsPairIdentifiableFromICOn (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (S : Set (P × P)) (u₀ : X_sp → ℝ) : Prop :=
  ∀ p ∈ S, p.1 ≠ p.2 → ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t

/-- Unapplied definitional equality for `IsPairIdentifiableFromICOn`. -/
theorem isPairIdentifiableFromICOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (S : Set (P × P)) (u₀ : X_sp → ℝ) :
    IsPairIdentifiableFromICOn Ω T flow S u₀ =
      (∀ p ∈ S, p.1 ≠ p.2 → ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t) := by
  rfl

@[simp, grind =]
theorem isPairIdentifiableFromICOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (S : Set (P × P)) (u₀ : X_sp → ℝ) :
    IsPairIdentifiableFromICOn Ω T flow S u₀ ↔
      ∀ p ∈ S, p.1 ≠ p.2 → ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t := by
  exact Iff.rfl

/-- Pair-relation counterpart of unconditional identifiability on a set `S ⊆ P × P` of parameter
pairs. -/
def IsPairUnconditionallyIdentifiableOn (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (S : Set (P × P)) : Prop :=
  ∀ p ∈ S, p.1 ≠ p.2 → ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
    ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t

/-- Unapplied definitional equality for `IsPairUnconditionallyIdentifiableOn`. -/
theorem isPairUnconditionallyIdentifiableOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (S : Set (P × P)) :
    IsPairUnconditionallyIdentifiableOn Ω T flow S =
      (∀ p ∈ S, p.1 ≠ p.2 → ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t) := by rfl

@[simp, grind =]
theorem isPairUnconditionallyIdentifiableOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (S : Set (P × P)) :
    IsPairUnconditionallyIdentifiableOn Ω T flow S ↔
      ∀ p ∈ S, p.1 ≠ p.2 → ∀ u₀ : X_sp → ℝ, (∃ x ∈ Ω, u₀ x ≠ 0) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t := by exact Iff.rfl

/-- Pair-relation identifiability uniformly across all nontrivial initial conditions belonging to a
compatible family `compatIC`. -/
def IsPairIdentifiableForICSetOn (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (compatIC : Set (X_sp → ℝ)) (S : Set (P × P)) : Prop :=
  ∀ p ∈ S, p.1 ≠ p.2 → ∀ u₀ ∈ compatIC, (∃ x ∈ Ω, u₀ x ≠ 0) →
    ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t

/-- Unapplied definitional equality for `IsPairIdentifiableForICSetOn`. -/
theorem isPairIdentifiableForICSetOn_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (compatIC : Set (X_sp → ℝ)) (S : Set (P × P)) :
    IsPairIdentifiableForICSetOn Ω T flow compatIC S =
      (∀ p ∈ S, p.1 ≠ p.2 → ∀ u₀ ∈ compatIC, (∃ x ∈ Ω, u₀ x ≠ 0) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t) := by rfl

@[simp, grind =]
theorem isPairIdentifiableForICSetOn_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (compatIC : Set (X_sp → ℝ)) (S : Set (P × P)) :
    IsPairIdentifiableForICSetOn Ω T flow compatIC S ↔
      ∀ p ∈ S, p.1 ≠ p.2 → ∀ u₀ ∈ compatIC, (∃ x ∈ Ω, u₀ x ≠ 0) →
        ∃ x ∈ Ω, ∃ t ∈ Set.Ioo 0 T, flow p.1 u₀ x t ≠ flow p.2 u₀ x t := by exact Iff.rfl

/-- Set $\Theta(u_0) \subseteq P \times P$ of parameter pairs distinguishable on
$\Omega \times (0, T)$ with respect to a fixed initial condition `u₀`. -/
def distinguishablePairs (Ω : Set X_sp) (T : ℝ) (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (u₀ : X_sp → ℝ) : Set (P × P) :=
  {p | AreDistinguishableOn Ω T flow u₀ p.1 p.2}

/-- Unapplied definitional equality for `distinguishablePairs`. -/
theorem distinguishablePairs_def (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (u₀ : X_sp → ℝ) :
    distinguishablePairs Ω T flow u₀ = {p | AreDistinguishableOn Ω T flow u₀ p.1 p.2} := by rfl

@[simp, grind =]
theorem mem_distinguishablePairs_iff {Ω : Set X_sp} {T : ℝ}
    {flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ} {u₀ : X_sp → ℝ} {p : P × P} :
    p ∈ distinguishablePairs Ω T flow u₀ ↔ AreDistinguishableOn Ω T flow u₀ p.1 p.2 := by
  exact Iff.rfl

/-- Irreflexivity of `distinguishablePairs`: no parameter point is distinguishable from itself. -/
theorem distinguishablePairs_irrefl (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (u₀ : X_sp → ℝ) (A : P) :
    (A, A) ∉ distinguishablePairs Ω T flow u₀ := by simp

/-- Symmetry of `distinguishablePairs`. -/
theorem distinguishablePairs_symm (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (u₀ : X_sp → ℝ) (A₁ A₂ : P) :
    (A₁, A₂) ∈ distinguishablePairs Ω T flow u₀ ↔
      (A₂, A₁) ∈ distinguishablePairs Ω T flow u₀ :=
  ⟨AreDistinguishableOn.symm, AreDistinguishableOn.symm⟩

/-- Equivalence between global identifiability from some initial condition on the full parameter
space and existence of a separating `distinguishablePairs` set for every distinct pair `A₁ ≠ A₂`.
-/
theorem prop_distinguish_identifiable_someIC (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) :
    (∀ A₁ A₂ : P, A₁ ≠ A₂ → ∃ u₀ : X_sp → ℝ, (A₁, A₂) ∈ distinguishablePairs Ω T flow u₀) ↔
      IsIdentifiableSomeICOn Ω T flow Set.univ := by
  constructor
  · intro h A₁ _ A₂ _ hne
    obtain ⟨u₀, _, hsep⟩ := h A₁ A₂ hne
    exact ⟨u₀, hsep⟩
  · intro h A₁ A₂ hne
    obtain ⟨u₀, hsep⟩ := h A₁ (Set.mem_univ _) A₂ (Set.mem_univ _) hne
    exact ⟨u₀, hne, hsep⟩

/-- Tautological pair-level identifiability of `distinguishablePairs Ω T flow u₀` from `u₀`. -/
theorem prop_distinguish_identifiable_fromIC_pair (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (u₀ : X_sp → ℝ) :
    IsPairIdentifiableFromICOn Ω T flow (distinguishablePairs Ω T flow u₀) u₀ :=
  fun _ hp _ ↦ hp.2

/-- Set-level equivalence: a parameter subset `Γ` is identifiable from `u₀` if and only if every
distinct pair in `Γ` belongs to `distinguishablePairs Ω T flow u₀`. -/
theorem prop_distinguish_identifiable_fromIC_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) (u₀ : X_sp → ℝ) :
    IsIdentifiableFromICOn Ω T flow Γ u₀ ↔
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ → (A₁, A₂) ∈ distinguishablePairs Ω T flow u₀ :=
  ⟨fun h A₁ h₁ A₂ h₂ hne ↦ ⟨hne, h A₁ h₁ A₂ h₂ hne⟩,
    fun h A₁ h₁ A₂ h₂ hne ↦ (h A₁ h₁ A₂ h₂ hne).2⟩

/-- Pair-level unconditional identifiability on the intersection
$\widetilde{\Sigma} = \bigcap_{u_0 \in \mathrm{compatIC},\, u_0 \not\equiv 0} \Theta(u_0)$ across
all nontrivial compatible initial conditions, and full `IsPairUnconditionallyIdentifiableOn` when
`compatIC` contains all nontrivial initial conditions. -/
theorem prop_distinguish_identifiable_unconditional_pair (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (compatIC : Set (X_sp → ℝ)) :
    let tildeSigma : Set (P × P) :=
      ⋂ u₀ ∈ {u₀ ∈ compatIC | ∃ x ∈ Ω, u₀ x ≠ 0}, distinguishablePairs Ω T flow u₀
    IsPairIdentifiableForICSetOn Ω T flow compatIC tildeSigma ∧
      ({u₀ : X_sp → ℝ | ∃ x ∈ Ω, u₀ x ≠ 0} ⊆ compatIC →
        IsPairUnconditionallyIdentifiableOn Ω T flow tildeSigma) := by
  intro tildeSigma
  have hcompat : IsPairIdentifiableForICSetOn Ω T flow compatIC tildeSigma := by
    intro p hp _ u₀ hu₀_mem hu₀_ne
    simp only [tildeSigma, Set.mem_iInter] at hp
    exact (hp u₀ ⟨hu₀_mem, hu₀_ne⟩).2
  exact ⟨hcompat, fun hsub p hp hp_ne u₀ hu₀_ne ↦ hcompat p hp hp_ne u₀ (hsub hu₀_ne) hu₀_ne⟩

/-- Set-level equivalence: a parameter subset `Γ` is unconditionally identifiable if and only if
every distinct pair in `Γ` is unconditionally distinguishable. -/
theorem prop_distinguish_identifiable_unconditional_iff (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ) (Γ : Set P) :
    IsUnconditionallyIdentifiableOn Ω T flow Γ ↔
      ∀ A₁ ∈ Γ, ∀ A₂ ∈ Γ, A₁ ≠ A₂ → AreUnconditionallyDistinguishableOn Ω T flow A₁ A₂ :=
  ⟨fun h A₁ h₁ A₂ h₂ hne ↦ ⟨hne, h A₁ h₁ A₂ h₂ hne⟩,
    fun h A₁ h₁ A₂ h₂ hne ↦ (h A₁ h₁ A₂ h₂ hne).2⟩

/-- Sharpness witness for excluding $u_0 \equiv 0$ in unconditional intersections: for any
homogeneous flow sending the zero initial condition to $0$ on $\Omega \times (0, T)$,
$\Theta(0) = \emptyset$. -/
theorem distinguishablePairs_zero_eq_empty (Ω : Set X_sp) (T : ℝ)
    (flow : P → (X_sp → ℝ) → X_sp → ℝ → ℝ)
    (hzero : ∀ A : P, ∀ x ∈ Ω, ∀ t ∈ Set.Ioo 0 T, flow A 0 x t = 0) :
    distinguishablePairs Ω T flow 0 = ∅ := by
  ext p
  simp only [mem_distinguishablePairs_iff, areDistinguishableOn_iff, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨_, x, hx, t, ht, hne⟩
  exact hne ((hzero p.1 x hx t ht).trans (hzero p.2 x hx t ht).symm)

end FlowIdentifiability

/-- Concrete 1D Dirichlet parabolic PDE counterexample showing `distinguishablePairs` is not
transitive across distinct endpoints: for $A_1 = (1, 0, 1)$, $A_2 = (2, 0, 1)$, and
$A_3 = (3, 0, 3)$ in `posDiffDomain 1` and $u_0(x) = \sin(x_0)$ on $(0, \pi)$, the flow
$u(x, t) = \mathrm{e}^{(c - d) t} \sin(x_0)$ satisfies `IsLinearParabolicSol` for all three
parameter triples with `(A₁, A₂) ∈ distinguishablePairs`, `(A₂, A₃) ∈ distinguishablePairs`, and
$A_1 \neq A_3$, yet `(A₁, A₃) ∉ distinguishablePairs`. -/
theorem distinguishablePairs_not_transitive_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo 0 Real.pi}
    let bc := dirichletBC {x : EuclideanSpace ℝ (Fin 1) | x 0 = 0 ∨ x 0 = Real.pi}
    let A₁ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (1, 0, 1)
    let A₂ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (2, 0, 1)
    let A₃ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (3, 0, 3)
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
    let flow : (ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) →
        EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
      fun A u x t ↦ Real.exp ((A.2.2 - A.1) * t) * u x
    A₁ ∈ posDiffDomain 1 ∧ A₂ ∈ posDiffDomain 1 ∧ A₃ ∈ posDiffDomain 1 ∧
      IsLinearParabolicSol Ω 1 bc A₁ u₀ (flow A₁ u₀) ∧
      IsLinearParabolicSol Ω 1 bc A₂ u₀ (flow A₂ u₀) ∧
      IsLinearParabolicSol Ω 1 bc A₃ u₀ (flow A₃ u₀) ∧
      (A₁, A₂) ∈ distinguishablePairs Ω 1 flow u₀ ∧
      (A₂, A₃) ∈ distinguishablePairs Ω 1 flow u₀ ∧
      A₁ ≠ A₃ ∧ (A₁, A₃) ∉ distinguishablePairs Ω 1 flow u₀ := by
  intro Ω bc A₁ A₂ A₃ u₀ flow
  have hsol : ∀ d c : ℝ,
      IsLinearParabolicSol Ω 1 bc (d, (0 : EuclideanSpace ℝ (Fin 1)), c) u₀
        (flow (d, (0 : EuclideanSpace ℝ (Fin 1)), c) u₀) := fun d c ↦ by
    rw [isLinearParabolicSol_iff]
    have hsin_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0)) :=
      (show (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (x 0)) =
          Real.sin ∘ euclideanFin1EquivReal.toContinuousLinearEquiv from rfl) ▸
        Real.contDiff_sin.comp euclideanFin1EquivReal.toContinuousLinearEquiv.contDiff
    have huncurry_cont : Continuous (Function.uncurry fun x t ↦ Real.exp ((c - d) * t) * u₀ x) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
        (Real.continuous_sin.comp (euclideanFin1EquivReal.continuous.comp continuous_fst))
    refine ⟨huncurry_cont.continuousOn,
      fun t _ ↦ ⟨(continuous_const.mul hsin_cd.continuous).continuousOn,
        (contDiff_const.mul hsin_cd).contDiffOn⟩,
      fun x hx t _ ↦ ?_, fun t _ ↦ (dirichletBC_iff _ _).mpr fun x hx ↦ ?_, fun x _ ↦ ⟨?_, ?_⟩⟩
    · have htime : HasDerivAt (fun s : ℝ ↦ Real.exp ((c - d) * s) * Real.sin (x 0))
          ((c - d) * Real.exp ((c - d) * t) * Real.sin (x 0)) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp ((c - d) * s))
            ((c - d) * Real.exp ((c - d) * t)) t :=
          (((hasDerivAt_id' t).const_mul (c - d)).congr_deriv (mul_one (c - d))).exp.congr_deriv
            (mul_comm _ _)
        exact hexp.mul_const (Real.sin (x 0))
      have hsp : ellipticOp (d, (0 : EuclideanSpace ℝ (Fin 1)), c)
          (fun y ↦ Real.exp ((c - d) * t) * Real.sin (y 0)) x =
          (c - d) * Real.exp ((c - d) * t) * Real.sin (x 0) := by
        let φ : ℝ → ℝ := fun s ↦ Real.exp ((c - d) * t) * Real.sin s
        have h1 : ellipticOp (d, (0 : EuclideanSpace ℝ (Fin 1)), c)
            (fun y ↦ Real.exp ((c - d) * t) * Real.sin (y 0)) x =
            SturmLiouville.advDiffOp1D d 0 c φ (x 0) :=
          ellipticOp_oneDim_eq_advDiffOp1D (d, 0, c) φ x
        have hd1 : deriv φ = fun r ↦ Real.exp ((c - d) * t) * Real.cos r := by
          ext r
          exact ((Real.hasDerivAt_sin r).const_mul (Real.exp ((c - d) * t))).deriv
        have hd2 : iteratedDeriv 2 φ (x 0) = -(Real.exp ((c - d) * t) * Real.sin (x 0)) := by
          rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
          have h := ((Real.hasDerivAt_cos (x 0)).const_mul (Real.exp ((c - d) * t))).deriv
          rw [h, mul_neg]
        rw [h1, SturmLiouville.advDiffOp1D_apply, hd2]
        dsimp [φ]
        ring
      simpa only [flow, u₀] using htime.congr_deriv hsp.symm
    · rcases hx with hx0 | hxpi
      · simp [flow, u₀, hx0]
      · simp [flow, u₀, hxpi]
    · simp [flow, u₀]
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).continuousAt.continuousWithinAt
  have hx₀ : euclideanFin1EquivReal.symm (Real.pi / 2) ∈ Ω := by
    simp [Ω, half_pos Real.pi_pos, half_lt_self Real.pi_pos]
  have ht₀ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hne12 : A₁ ≠ A₂ := fun h ↦ by have h1 := congrArg Prod.fst h; norm_num at h1
  have hne23 : A₂ ≠ A₃ := fun h ↦ by have h1 := congrArg Prod.fst h; norm_num at h1
  have hne13 : A₁ ≠ A₃ := fun h ↦ by have h1 := congrArg Prod.fst h; norm_num at h1
  refine ⟨by simp [A₁], by simp [A₂], by simp [A₃], hsol 1 1, hsol 2 1, hsol 3 3, ?_, ?_,
    hne13, ?_⟩
  · refine ⟨hne12, _, hx₀, 1 / 2, ht₀, ?_⟩
    simp only [flow, u₀, A₁, A₂, euclideanFin1EquivReal_symm_apply, Real.sin_pi_div_two,
      sub_self, zero_mul, Real.exp_zero, mul_one, ne_eq]
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne'
  · refine ⟨hne23, _, hx₀, 1 / 2, ht₀, ?_⟩
    simp only [flow, u₀, A₂, A₃, euclideanFin1EquivReal_symm_apply, Real.sin_pi_div_two,
      sub_self, zero_mul, Real.exp_zero, mul_one, ne_eq]
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne
  · rintro ⟨_, x, _, t, _, hdiff⟩
    apply hdiff
    simp [flow, u₀, A₁, A₃]


end Papers.arxiv_2411_17553

end
