module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Del Monte, Pietro Longhi,
   "Monodromies of Second Order $q$-difference Equations from the WKB Approximation",
   arXiv:2406.00175 (v1), https://arxiv.org/abs/2406.00175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Basic Theory of Second-Order $q$-Difference Equations and WKB Curves

This module formalizes the foundational objects from Section 2 of Del Monte and Longhi,
*Monodromies of Second Order $q$-difference Equations from the WKB Approximation*
(`arXiv:2406.00175v1`):

* $q$-periodic functions (`IsQPeriodic`, `qPeriodicSubring`, `IsQPeriodicOnCover`), the logarithmic
  shift parameter `logShiftXi` representing $\xi(u) = e^{2\pi i (u - u_0)/\hbar}$, and the
  $\mathcal{M}_q$-module structure `qDESolutionSubmodule` / `involutiveQDESolutionSubmodule` on the
  solution space $\mathcal{H}$ of a second-order $q$-difference equation;
* the equivalent $2 \times 2$ first-order linear $q$-difference system
  $\Psi(qx) = A(x)\Psi(x)$ with companion matrices `qDECompanionMatrix` and
  `involutiveCompanionMatrix`, fundamental matrix `fundamentalMatrix`, determinant and trace
  identities, and left $q$-gauge transformations (`qGaugeTransform_solves` and its $q$-periodic
  specialization `qGaugeTransform_solves_of_qPeriodic`);
* the explicit scalar gauge reduction (`proposition_involutive_form`, `rationalGaugeFactor`,
  `polyGaugeFactor`) of a general second-order $q$-difference equation with nonzero rational
  coefficient $a_2 = P / Q$ into involutive form on the universal cover using infinite
  $q$-Pochhammer symbols `TauCeti.qPochhammerInf`, together with non-vacuity of the admissible
  cover domain (`exists_re_lt_admissible_cover`, `proposition_involutive_form_witness`);
* the involutive WKB spectral curve `wkbCurve` defined by $y + y^{-1} = 2 T_0(x)$ in
  $\mathbb{C}^* \times \mathbb{C}^*$, its sheet-exchange involution `wkbCurve_involution`,
  quadratic sheet roots `quadratic_sheet_roots`, and the characterization of square-root branch
  points `wkbCurve_branchPoint_iff`.

All theorems are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2406_00175

public section

/-! ### $q$-Periodic Functions and Second-Order $q$-Difference Equations -/

/-- A function `θ : ℂ → ℂ` is `$q$-periodic` if `θ (q * x) = θ x` for all `x : ℂ`. -/
def IsQPeriodic (q : ℂ) (θ : ℂ → ℂ) : Prop :=
  ∀ x : ℂ, θ (q * x) = θ x

@[simp]
theorem isQPeriodic_iff (q : ℂ) (θ : ℂ → ℂ) :
    IsQPeriodic q θ ↔ ∀ x : ℂ, θ (q * x) = θ x := by rfl

/-- Constant functions are $q$-periodic. -/
theorem isQPeriodic_const (q c : ℂ) : IsQPeriodic q (fun _ ↦ c) := fun _ ↦ rfl

/-- If `q ≠ 0` and `θ` is $q$-periodic, then `θ (q⁻¹ * x) = θ x` for all `x`. -/
theorem IsQPeriodic.apply_inv_mul {q : ℂ} (hq : q ≠ 0) {θ : ℂ → ℂ} (hθ : IsQPeriodic q θ)
    (x : ℂ) : θ (q⁻¹ * x) = θ x := by
  have h := hθ (q⁻¹ * x)
  rw [mul_inv_cancel_left₀ hq] at h
  exact h.symm

/-- The sum of two $q$-periodic functions is $q$-periodic. -/
theorem IsQPeriodic.add {q : ℂ} {θ₁ θ₂ : ℂ → ℂ} (h₁ : IsQPeriodic q θ₁)
    (h₂ : IsQPeriodic q θ₂) : IsQPeriodic q (θ₁ + θ₂) :=
  fun x ↦ by simp [h₁ x, h₂ x]

/-- The negation of a $q$-periodic function is $q$-periodic. -/
theorem IsQPeriodic.neg {q : ℂ} {θ : ℂ → ℂ} (hθ : IsQPeriodic q θ) : IsQPeriodic q (-θ) :=
  fun x ↦ by simp [hθ x]

/-- The product of two $q$-periodic functions is $q$-periodic. -/
theorem IsQPeriodic.mul {q : ℂ} {θ₁ θ₂ : ℂ → ℂ} (h₁ : IsQPeriodic q θ₁)
    (h₂ : IsQPeriodic q θ₂) : IsQPeriodic q (θ₁ * θ₂) :=
  fun x ↦ by simp [h₁ x, h₂ x]

/-- The ring of $q$-periodic complex-valued functions
$\mathcal{M}_q \subseteq (\mathbb{C} \to \mathbb{C})$. -/
def qPeriodicSubring (q : ℂ) : Subring (ℂ → ℂ) where
  carrier := {θ | IsQPeriodic q θ}
  mul_mem' h₁ h₂ := h₁.mul h₂
  one_mem' := isQPeriodic_const q 1
  add_mem' h₁ h₂ := h₁.add h₂
  zero_mem' := isQPeriodic_const q 0
  neg_mem' h := h.neg

theorem coe_qPeriodicSubring (q : ℂ) :
    (qPeriodicSubring q : Set (ℂ → ℂ)) = {θ | IsQPeriodic q θ} := by rfl

@[simp]
theorem mem_qPeriodicSubring (q : ℂ) (θ : ℂ → ℂ) :
    θ ∈ qPeriodicSubring q ↔ IsQPeriodic q θ := by rfl

/-- A function `θ : ℂ → ℂ` on the logarithmic universal cover is `ħ`-periodic (corresponding to
$q$-periodicity with $q = e^\hbar$) if `θ (u + ħ) = θ u` for all `u : ℂ`. -/
def IsQPeriodicOnCover (ħ : ℂ) (θ : ℂ → ℂ) : Prop :=
  ∀ u : ℂ, θ (u + ħ) = θ u

@[simp]
theorem isQPeriodicOnCover_iff (ħ : ℂ) (θ : ℂ → ℂ) :
    IsQPeriodicOnCover ħ θ ↔ ∀ u : ℂ, θ (u + ħ) = θ u := by rfl

/-- An `ħ`-periodic function on the universal cover is invariant under shifting by `-ħ`. -/
theorem IsQPeriodicOnCover.apply_sub {ħ : ℂ} {θ : ℂ → ℂ} (hθ : IsQPeriodicOnCover ħ θ)
    (u : ℂ) : θ (u - ħ) = θ u := by
  have h := hθ (u - ħ)
  rw [sub_add_cancel] at h
  exact h.symm

/-- Pulling back an `e^ħ`-periodic function along `Complex.exp` yields an `ħ`-periodic function on
the universal cover. -/
theorem isQPeriodicOnCover_comp_exp {ħ : ℂ} {θ : ℂ → ℂ} (hθ : IsQPeriodic (Complex.exp ħ) θ) :
    IsQPeriodicOnCover ħ (fun u ↦ θ (Complex.exp u)) := by
  intro u
  dsimp only
  rw [Complex.exp_add, mul_comm, hθ (Complex.exp u)]

/-- The logarithmic shift parameter $\xi(u) = \exp\!\left(\frac{2\pi i}{\hbar}(u - u_0)\right)$
on the universal cover, representing $(x / x_0)^{2\pi i / \hbar}$ with
$x = e^u$ and $x_0 = e^{u_0}$. -/
noncomputable def logShiftXi (ħ u₀ u : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ħ * (u - u₀))

theorem logShiftXi_def (ħ u₀ : ℂ) :
    logShiftXi ħ u₀ = fun u ↦ Complex.exp (2 * Real.pi * Complex.I / ħ * (u - u₀)) := by rfl

@[simp]
theorem logShiftXi_apply (ħ u₀ u : ℂ) :
    logShiftXi ħ u₀ u = Complex.exp (2 * Real.pi * Complex.I / ħ * (u - u₀)) := by rfl

/-- The logarithmic shift parameter is nowhere vanishing. -/
theorem logShiftXi_ne_zero (ħ u₀ u : ℂ) : logShiftXi ħ u₀ u ≠ 0 := by
  rw [logShiftXi_apply]
  exact Complex.exp_ne_zero _

/-- At the basepoint `u = u₀`, the logarithmic shift parameter equals `1`. -/
theorem logShiftXi_basepoint (ħ u₀ : ℂ) : logShiftXi ħ u₀ u₀ = 1 := by
  simp [logShiftXi_apply]

/-- For nonzero `ħ`, the logarithmic shift parameter `logShiftXi ħ u₀` is `ħ`-periodic on the
universal cover. -/
theorem isQPeriodicOnCover_logShiftXi {ħ : ℂ} (hħ : ħ ≠ 0) (u₀ : ℂ) :
    IsQPeriodicOnCover ħ (logShiftXi ħ u₀) := by
  intro u
  simp only [logShiftXi_apply]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I / ħ * (u + ħ - u₀) =
        2 * (Real.pi : ℂ) * Complex.I / ħ * (u - u₀) + 2 * (Real.pi : ℂ) * Complex.I := by
    field_simp [hħ]
    ring
  rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Every integer power of `logShiftXi ħ u₀` is `ħ`-periodic on the universal cover when
`ħ ≠ 0`. -/
theorem isQPeriodicOnCover_logShiftXi_zpow {ħ : ℂ} (hħ : ħ ≠ 0) (u₀ : ℂ) (k : ℤ) :
    IsQPeriodicOnCover ħ (fun u ↦ logShiftXi ħ u₀ u ^ k) := by
  intro u
  dsimp only
  rw [isQPeriodicOnCover_logShiftXi hħ u₀ u]

/-- A function `φ : ℂ → ℂ` satisfies the general second-order $q$-difference equation with
coefficients `a₁, a₂` if `φ (q * x) + a₁ x * φ x + a₂ x * φ (q⁻¹ * x) = 0` for all `x : ℂ`. -/
def IsSecondOrderQDE (q : ℂ) (a₁ a₂ : ℂ → ℂ) (φ : ℂ → ℂ) : Prop :=
  ∀ x : ℂ, φ (q * x) + a₁ x * φ x + a₂ x * φ (q⁻¹ * x) = 0

@[simp]
theorem isSecondOrderQDE_iff (q : ℂ) (a₁ a₂ φ : ℂ → ℂ) :
    IsSecondOrderQDE q a₁ a₂ φ ↔
      ∀ x : ℂ, φ (q * x) + a₁ x * φ x + a₂ x * φ (q⁻¹ * x) = 0 := by rfl

/-- A function `ψ : ℂ → ℂ` satisfies the involutive second-order $q$-difference equation with
potential (trace function) `T` if `ψ (q * x) + ψ (q⁻¹ * x) = 2 * T x * ψ x` for all `x : ℂ`. -/
def IsInvolutiveQDE (q : ℂ) (T : ℂ → ℂ) (ψ : ℂ → ℂ) : Prop :=
  ∀ x : ℂ, ψ (q * x) + ψ (q⁻¹ * x) = 2 * T x * ψ x

@[simp]
theorem isInvolutiveQDE_iff (q : ℂ) (T ψ : ℂ → ℂ) :
    IsInvolutiveQDE q T ψ ↔ ∀ x : ℂ, ψ (q * x) + ψ (q⁻¹ * x) = 2 * T x * ψ x := by rfl

/-- An involutive second-order $q$-difference equation with potential `T` is equivalent to the
general second-order $q$-difference equation with `a₁ x = -(2 * T x)` and `a₂ x = 1`. -/
theorem isInvolutiveQDE_iff_isSecondOrderQDE (q : ℂ) (T ψ : ℂ → ℂ) :
    IsInvolutiveQDE q T ψ ↔ IsSecondOrderQDE q (fun x ↦ -(2 * T x)) (fun _ ↦ 1) ψ := by
  simp only [isInvolutiveQDE_iff, isSecondOrderQDE_iff]
  refine forall_congr' fun x ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- The zero function solves every homogeneous second-order $q$-difference equation. -/
theorem isSecondOrderQDE_zero (q : ℂ) (a₁ a₂ : ℂ → ℂ) : IsSecondOrderQDE q a₁ a₂ 0 :=
  fun _ ↦ by simp

/-- Solutions of a general second-order $q$-difference equation are closed under addition. -/
theorem isSecondOrderQDE_add {q : ℂ} {a₁ a₂ φ₁ φ₂ : ℂ → ℂ}
    (h₁ : IsSecondOrderQDE q a₁ a₂ φ₁) (h₂ : IsSecondOrderQDE q a₁ a₂ φ₂) :
    IsSecondOrderQDE q a₁ a₂ (φ₁ + φ₂) := by
  intro x
  simp only [Pi.add_apply]
  linear_combination h₁ x + h₂ x

/-- Multiplying a solution of a general second-order $q$-difference equation by a $q$-periodic
function yields another solution when `q ≠ 0`. -/
theorem isSecondOrderQDE_qPeriodic_mul {q : ℂ} (hq : q ≠ 0) {a₁ a₂ θ φ : ℂ → ℂ}
    (hθ : IsQPeriodic q θ) (hφ : IsSecondOrderQDE q a₁ a₂ φ) :
    IsSecondOrderQDE q a₁ a₂ (θ * φ) := by
  intro x
  simp only [Pi.mul_apply, hθ x, hθ.apply_inv_mul hq x]
  linear_combination θ x * hφ x

/-- Multiplying a solution of an involutive $q$-difference equation by a $q$-periodic function
yields another solution when `q ≠ 0`. -/
theorem isInvolutiveQDE_qPeriodic_mul {q : ℂ} (hq : q ≠ 0) {T θ ψ : ℂ → ℂ}
    (hθ : IsQPeriodic q θ) (hψ : IsInvolutiveQDE q T ψ) :
    IsInvolutiveQDE q T (θ * ψ) := by
  rw [isInvolutiveQDE_iff_isSecondOrderQDE] at hψ ⊢
  exact isSecondOrderQDE_qPeriodic_mul hq hθ hψ

/-- The solution space $\mathcal{H}$ of a general second-order $q$-difference equation as a
submodule over the ring $\mathcal{M}_q$ of $q$-periodic functions. -/
def qDESolutionSubmodule (q : ℂ) (hq : q ≠ 0) (a₁ a₂ : ℂ → ℂ) :
    Submodule (qPeriodicSubring q) (ℂ → ℂ) where
  carrier := {φ | IsSecondOrderQDE q a₁ a₂ φ}
  add_mem' h₁ h₂ := isSecondOrderQDE_add h₁ h₂
  zero_mem' := isSecondOrderQDE_zero q a₁ a₂
  smul_mem' θ _ hφ := isSecondOrderQDE_qPeriodic_mul hq θ.2 hφ

@[simp]
theorem mem_qDESolutionSubmodule (q : ℂ) (hq : q ≠ 0) (a₁ a₂ φ : ℂ → ℂ) :
    φ ∈ qDESolutionSubmodule q hq a₁ a₂ ↔ IsSecondOrderQDE q a₁ a₂ φ := by rfl

/-- The solution space of an involutive second-order $q$-difference equation as a submodule over
the ring $\mathcal{M}_q$ of $q$-periodic functions. -/
def involutiveQDESolutionSubmodule (q : ℂ) (hq : q ≠ 0) (T : ℂ → ℂ) :
    Submodule (qPeriodicSubring q) (ℂ → ℂ) where
  carrier := {ψ | IsInvolutiveQDE q T ψ}
  add_mem' {ψ₁ ψ₂} h₁ h₂ := by
    change IsInvolutiveQDE q T ψ₁ at h₁
    change IsInvolutiveQDE q T ψ₂ at h₂
    change IsInvolutiveQDE q T (ψ₁ + ψ₂)
    rw [isInvolutiveQDE_iff_isSecondOrderQDE] at h₁ h₂ ⊢
    exact isSecondOrderQDE_add h₁ h₂
  zero_mem' := by
    change IsInvolutiveQDE q T 0
    rw [isInvolutiveQDE_iff_isSecondOrderQDE]
    exact isSecondOrderQDE_zero q _ _
  smul_mem' θ _ hψ := isInvolutiveQDE_qPeriodic_mul hq θ.2 hψ

@[simp]
theorem mem_involutiveQDESolutionSubmodule (q : ℂ) (hq : q ≠ 0) (T ψ : ℂ → ℂ) :
    ψ ∈ involutiveQDESolutionSubmodule q hq T ↔ IsInvolutiveQDE q T ψ := by rfl

/-! ### Associated Linear System and $q$-Gauge Transformations -/

/-- The $2 \times 2$ companion matrix associated to a general second-order $q$-difference equation
with coefficients `a₁, a₂`, given by `[[0, 1], [-a₂ (q * x), -a₁ (q * x)]]`. -/
def qDECompanionMatrix (q : ℂ) (a₁ a₂ : ℂ → ℂ) (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -a₂ (q * x)
    | 1, 1 => -a₁ (q * x)

theorem qDECompanionMatrix_def (q : ℂ) (a₁ a₂ : ℂ → ℂ) :
    qDECompanionMatrix q a₁ a₂ = fun x ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -a₂ (q * x)
      | 1, 1 => -a₁ (q * x) := by rfl

@[simp] theorem qDECompanionMatrix_apply_00 (q : ℂ) (a₁ a₂ : ℂ → ℂ) (x : ℂ) :
    qDECompanionMatrix q a₁ a₂ x 0 0 = 0 := by rfl

@[simp] theorem qDECompanionMatrix_apply_01 (q : ℂ) (a₁ a₂ : ℂ → ℂ) (x : ℂ) :
    qDECompanionMatrix q a₁ a₂ x 0 1 = 1 := by rfl

@[simp] theorem qDECompanionMatrix_apply_10 (q : ℂ) (a₁ a₂ : ℂ → ℂ) (x : ℂ) :
    qDECompanionMatrix q a₁ a₂ x 1 0 = -a₂ (q * x) := by rfl

@[simp] theorem qDECompanionMatrix_apply_11 (q : ℂ) (a₁ a₂ : ℂ → ℂ) (x : ℂ) :
    qDECompanionMatrix q a₁ a₂ x 1 1 = -a₁ (q * x) := by rfl

/-- The determinant of the general $q$-difference companion matrix is `a₂ (q * x)`. -/
@[simp]
theorem det_qDECompanionMatrix (q : ℂ) (a₁ a₂ : ℂ → ℂ) (x : ℂ) :
    (qDECompanionMatrix q a₁ a₂ x).det = a₂ (q * x) := by
  rw [Matrix.det_fin_two]
  simp

/-- The trace of the general $q$-difference companion matrix is `-a₁ (q * x)`. -/
@[simp]
theorem trace_qDECompanionMatrix (q : ℂ) (a₁ a₂ : ℂ → ℂ) (x : ℂ) :
    (qDECompanionMatrix q a₁ a₂ x).trace = -a₁ (q * x) := by
  rw [Matrix.trace_fin_two]
  simp

/-- The $2 \times 2$ companion matrix of an involutive second-order $q$-difference equation with
potential `T`, given by `[[0, 1], [-1, 2 * T (q * x)]]`. -/
def involutiveCompanionMatrix (q : ℂ) (T : ℂ → ℂ) (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 2 * T (q * x)

theorem involutiveCompanionMatrix_def (q : ℂ) (T : ℂ → ℂ) :
    involutiveCompanionMatrix q T = fun x ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => 2 * T (q * x) := by rfl

@[simp] theorem involutiveCompanionMatrix_apply_00 (q : ℂ) (T : ℂ → ℂ) (x : ℂ) :
    involutiveCompanionMatrix q T x 0 0 = 0 := by rfl

@[simp] theorem involutiveCompanionMatrix_apply_01 (q : ℂ) (T : ℂ → ℂ) (x : ℂ) :
    involutiveCompanionMatrix q T x 0 1 = 1 := by rfl

@[simp] theorem involutiveCompanionMatrix_apply_10 (q : ℂ) (T : ℂ → ℂ) (x : ℂ) :
    involutiveCompanionMatrix q T x 1 0 = -1 := by rfl

@[simp] theorem involutiveCompanionMatrix_apply_11 (q : ℂ) (T : ℂ → ℂ) (x : ℂ) :
    involutiveCompanionMatrix q T x 1 1 = 2 * T (q * x) := by rfl

/-- The involutive companion matrix is the specialization of `qDECompanionMatrix` to
`a₁ x = -(2 * T x)` and `a₂ x = 1`. -/
theorem involutiveCompanionMatrix_eq_qDECompanionMatrix (q : ℂ) (T : ℂ → ℂ) (x : ℂ) :
    involutiveCompanionMatrix q T x = qDECompanionMatrix q (fun y ↦ -(2 * T y)) (fun _ ↦ 1) x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The involutive companion matrix has unit determinant. -/
@[simp]
theorem det_involutiveCompanionMatrix (q : ℂ) (T : ℂ → ℂ) (x : ℂ) :
    (involutiveCompanionMatrix q T x).det = 1 := by
  rw [involutiveCompanionMatrix_eq_qDECompanionMatrix, det_qDECompanionMatrix]

/-- The trace of the involutive companion matrix is `2 * T (q * x)`. -/
@[simp]
theorem trace_involutiveCompanionMatrix (q : ℂ) (T : ℂ → ℂ) (x : ℂ) :
    (involutiveCompanionMatrix q T x).trace = 2 * T (q * x) := by
  rw [involutiveCompanionMatrix_eq_qDECompanionMatrix, trace_qDECompanionMatrix]
  ring

/-- The $2 \times 2$ fundamental solution matrix formed from two functions `ψ₁, ψ₂`,
given by `[[ψ₁ x, ψ₂ x], [ψ₁ (q * x), ψ₂ (q * x)]]`. -/
def fundamentalMatrix (q : ℂ) (ψ₁ ψ₂ : ℂ → ℂ) (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => ψ₁ x
    | 0, 1 => ψ₂ x
    | 1, 0 => ψ₁ (q * x)
    | 1, 1 => ψ₂ (q * x)

theorem fundamentalMatrix_def (q : ℂ) (ψ₁ ψ₂ : ℂ → ℂ) :
    fundamentalMatrix q ψ₁ ψ₂ = fun x ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => ψ₁ x
      | 0, 1 => ψ₂ x
      | 1, 0 => ψ₁ (q * x)
      | 1, 1 => ψ₂ (q * x) := by rfl

@[simp] theorem fundamentalMatrix_apply_00 (q : ℂ) (ψ₁ ψ₂ : ℂ → ℂ) (x : ℂ) :
    fundamentalMatrix q ψ₁ ψ₂ x 0 0 = ψ₁ x := by rfl

@[simp] theorem fundamentalMatrix_apply_01 (q : ℂ) (ψ₁ ψ₂ : ℂ → ℂ) (x : ℂ) :
    fundamentalMatrix q ψ₁ ψ₂ x 0 1 = ψ₂ x := by rfl

@[simp] theorem fundamentalMatrix_apply_10 (q : ℂ) (ψ₁ ψ₂ : ℂ → ℂ) (x : ℂ) :
    fundamentalMatrix q ψ₁ ψ₂ x 1 0 = ψ₁ (q * x) := by rfl

@[simp] theorem fundamentalMatrix_apply_11 (q : ℂ) (ψ₁ ψ₂ : ℂ → ℂ) (x : ℂ) :
    fundamentalMatrix q ψ₁ ψ₂ x 1 1 = ψ₂ (q * x) := by rfl

/-- When `q ≠ 0`, the fundamental matrix `fundamentalMatrix q ψ₁ ψ₂` solves the first-order
$q$-difference linear system `Ψ (q * x) = A x * Ψ x` if and only if both `ψ₁` and `ψ₂` solve the
general second-order $q$-difference equation. -/
theorem fundamentalMatrix_shift_eq_iff {q : ℂ} (hq : q ≠ 0) (a₁ a₂ ψ₁ ψ₂ : ℂ → ℂ) :
    (∀ x : ℂ, fundamentalMatrix q ψ₁ ψ₂ (q * x) =
        qDECompanionMatrix q a₁ a₂ x * fundamentalMatrix q ψ₁ ψ₂ x) ↔
      IsSecondOrderQDE q a₁ a₂ ψ₁ ∧ IsSecondOrderQDE q a₁ a₂ ψ₂ := by
  constructor
  · intro h
    constructor
    · intro x
      have h10 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) (h (q⁻¹ * x))
      simp only [Matrix.mul_apply, Fin.sum_univ_two, fundamentalMatrix_apply_00,
        fundamentalMatrix_apply_10, qDECompanionMatrix_apply_10, qDECompanionMatrix_apply_11,
        mul_inv_cancel_left₀ hq] at h10
      linear_combination h10
    · intro x
      have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) (h (q⁻¹ * x))
      simp only [Matrix.mul_apply, Fin.sum_univ_two, fundamentalMatrix_apply_01,
        fundamentalMatrix_apply_11, qDECompanionMatrix_apply_10, qDECompanionMatrix_apply_11,
        mul_inv_cancel_left₀ hq] at h11
      linear_combination h11
  · rintro ⟨h₁, h₂⟩ x
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have hx := h₁ (q * x)
      rw [inv_mul_cancel_left₀ hq] at hx
      change fundamentalMatrix q ψ₁ ψ₂ (q * x) 1 0 =
        (qDECompanionMatrix q a₁ a₂ x * fundamentalMatrix q ψ₁ ψ₂ x) 1 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, fundamentalMatrix_apply_00,
        fundamentalMatrix_apply_10, qDECompanionMatrix_apply_10, qDECompanionMatrix_apply_11]
      linear_combination hx
    · have hx := h₂ (q * x)
      rw [inv_mul_cancel_left₀ hq] at hx
      change fundamentalMatrix q ψ₁ ψ₂ (q * x) 1 1 =
        (qDECompanionMatrix q a₁ a₂ x * fundamentalMatrix q ψ₁ ψ₂ x) 1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, fundamentalMatrix_apply_01,
        fundamentalMatrix_apply_11, qDECompanionMatrix_apply_10, qDECompanionMatrix_apply_11]
      linear_combination hx

/-- Specialization of `fundamentalMatrix_shift_eq_iff` to the involutive companion system. -/
theorem fundamentalMatrix_shift_involutive_iff {q : ℂ} (hq : q ≠ 0) (T ψ₁ ψ₂ : ℂ → ℂ) :
    (∀ x : ℂ, fundamentalMatrix q ψ₁ ψ₂ (q * x) =
        involutiveCompanionMatrix q T x * fundamentalMatrix q ψ₁ ψ₂ x) ↔
      IsInvolutiveQDE q T ψ₁ ∧ IsInvolutiveQDE q T ψ₂ := by
  simp_rw [involutiveCompanionMatrix_eq_qDECompanionMatrix, isInvolutiveQDE_iff_isSecondOrderQDE]
  exact fundamentalMatrix_shift_eq_iff hq (fun y ↦ -(2 * T y)) (fun _ ↦ 1) ψ₁ ψ₂

/-- The determinant (Casoratian) of a fundamental matrix of an involutive $q$-difference equation
is $q$-periodic. -/
theorem isQPeriodic_det_fundamentalMatrix_of_involutive {q : ℂ} (hq : q ≠ 0) {T ψ₁ ψ₂ : ℂ → ℂ}
    (h₁ : IsInvolutiveQDE q T ψ₁) (h₂ : IsInvolutiveQDE q T ψ₂) :
    IsQPeriodic q (fun x ↦ (fundamentalMatrix q ψ₁ ψ₂ x).det) := by
  have hsys := (fundamentalMatrix_shift_involutive_iff hq T ψ₁ ψ₂).2 ⟨h₁, h₂⟩
  intro x
  dsimp only
  rw [hsys x, Matrix.det_mul, det_involutiveCompanionMatrix, one_mul]

/-- A left $q$-gauge transformation `Ψ' x = g x * Ψ x` by an invertible matrix `g x` transforms the
linear system `Ψ (q * x) = A x * Ψ x` into `Ψ' (q * x) = (g (q * x) * A x * (g x)⁻¹) * Ψ' x`. -/
theorem qGaugeTransform_solves {q x : ℂ} {A Ψ g : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : Ψ (q * x) = A x * Ψ x) (hg : (g x).det ≠ 0) :
    g (q * x) * Ψ (q * x) = (g (q * x) * A x * (g x)⁻¹) * (g x * Ψ x) := by
  have hunit : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hg
  calc
    g (q * x) * Ψ (q * x) = g (q * x) * (A x * Ψ x) := by rw [hΨ]
    _ = g (q * x) * A x * (1 * Ψ x) := by simp [Matrix.mul_assoc]
    _ = g (q * x) * A x * (((g x)⁻¹ * g x) * Ψ x) := by rw [Matrix.nonsing_inv_mul _ hunit]
    _ = (g (q * x) * A x * (g x)⁻¹) * (g x * Ψ x) := by simp [Matrix.mul_assoc]

/-- When the gauge transformation `g` is $q$-periodic (`g (q * x) = g x`), the transformed system
matrix reduces to pointwise conjugation `g x * A x * (g x)⁻¹`. -/
theorem qGaugeTransform_solves_of_qPeriodic {q x : ℂ} {A Ψ g : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hΨ : Ψ (q * x) = A x * Ψ x) (hg_per : g (q * x) = g x) (hg : (g x).det ≠ 0) :
    g (q * x) * Ψ (q * x) = (g x * A x * (g x)⁻¹) * (g x * Ψ x) := by
  simpa [hg_per] using qGaugeTransform_solves hΨ hg

/-! ### Reduction to Involutive Form -/

/-- Algebraic reduction to involutive form: if a scalar gauge factor `f` satisfies
`f (q * x) = a₂ x * f (q⁻¹ * x)` and `f (q * x) ≠ 0`, then `φ y = f y * ψ y` transforms the
general second-order $q$-difference equation at `x` into involutive form with potential
`-(a₁ x * f x) / (2 * f (q * x))`. -/
theorem involutive_of_gauge_factor {q x : ℂ} {a₁ a₂ f φ ψ : ℂ → ℂ}
    (hf : f (q * x) = a₂ x * f (q⁻¹ * x)) (hf0 : f (q * x) ≠ 0)
    (hφ : ∀ y, φ y = f y * ψ y) :
    φ (q * x) + a₁ x * φ x + a₂ x * φ (q⁻¹ * x) = 0 ↔
      ψ (q * x) + ψ (q⁻¹ * x) = 2 * (-(a₁ x * f x) / (2 * f (q * x))) * ψ x := by
  rw [hφ (q * x), hφ x, hφ (q⁻¹ * x)]
  have hmul : a₂ x * (f (q⁻¹ * x) * ψ (q⁻¹ * x)) = f (q * x) * ψ (q⁻¹ * x) := by
    rw [← mul_assoc, ← hf]
  have h2 : 2 * (-(a₁ x * f x) / (2 * f (q * x))) * ψ x =
      (-(a₁ x * f x) * ψ x) / f (q * x) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, div_mul_eq_mul_div]
  rw [hmul, h2, eq_div_iff hf0]
  constructor <;> intro h <;> linear_combination h

/-- Algebraic reduction to involutive form on the logarithmic universal cover (`x = e^u`,
`q = e^ħ`): if `F (u + ħ) = a₂ (exp u) * F (u - ħ)` and `F (u + ħ) ≠ 0`, then `Φ v = F v * Ψ v`
transforms the lifted general second-order $q$-difference equation at `u` into involutive form with
potential `-(a₁ (exp u) * F u) / (2 * F (u + ħ))`. -/
theorem involutive_of_cover_gauge_factor {ħ u : ℂ} {a₁ a₂ F Φ Ψ : ℂ → ℂ}
    (hF : F (u + ħ) = a₂ (Complex.exp u) * F (u - ħ)) (hF0 : F (u + ħ) ≠ 0)
    (hΦ : ∀ v, Φ v = F v * Ψ v) :
    Φ (u + ħ) + a₁ (Complex.exp u) * Φ u + a₂ (Complex.exp u) * Φ (u - ħ) = 0 ↔
      Ψ (u + ħ) + Ψ (u - ħ) =
        2 * (-(a₁ (Complex.exp u) * F u) / (2 * F (u + ħ))) * Ψ u := by
  rw [hΦ (u + ħ), hΦ u, hΦ (u - ħ)]
  have hmul : a₂ (Complex.exp u) * (F (u - ħ) * Ψ (u - ħ)) = F (u + ħ) * Ψ (u - ħ) := by
    rw [← mul_assoc, ← hF]
  have h2 : 2 * (-(a₁ (Complex.exp u) * F u) / (2 * F (u + ħ))) * Ψ u =
      (-(a₁ (Complex.exp u) * F u) * Ψ u) / F (u + ħ) := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero, div_mul_eq_mul_div]
  rw [hmul, h2, eq_div_iff hF0]
  constructor <;> intro h <;> linear_combination h

/-- Constant-factor building block for the gauge factor on the universal cover, solving
`G (u + 2 * ħ) = c * G u`. -/
noncomputable def constGaugeFactor (ħ c u : ℂ) : ℂ :=
  Complex.exp (Complex.log c / (2 * ħ) * u)

theorem constGaugeFactor_def (ħ c : ℂ) :
    constGaugeFactor ħ c = fun u ↦ Complex.exp (Complex.log c / (2 * ħ) * u) := by rfl

@[simp] theorem constGaugeFactor_apply (ħ c u : ℂ) :
    constGaugeFactor ħ c u = Complex.exp (Complex.log c / (2 * ħ) * u) := by rfl

/-- `constGaugeFactor` is nowhere vanishing. -/
theorem constGaugeFactor_ne_zero (ħ c u : ℂ) : constGaugeFactor ħ c u ≠ 0 := by
  rw [constGaugeFactor_apply]
  exact Complex.exp_ne_zero _

/-- Shift identity for `constGaugeFactor` under `u ↦ u + 2 * ħ`. -/
theorem constGaugeFactor_shift {ħ c : ℂ} (hħ : ħ ≠ 0) (hc : c ≠ 0) (u : ℂ) :
    constGaugeFactor ħ c (u + 2 * ħ) = c * constGaugeFactor ħ c u := by
  simp only [constGaugeFactor_apply]
  have harg : Complex.log c / (2 * ħ) * (u + 2 * ħ) =
      Complex.log c + Complex.log c / (2 * ħ) * u := by
    field_simp [hħ]
    ring
  rw [harg, Complex.exp_add, Complex.exp_log hc]

/-- Zero-root building block for the gauge factor on the universal cover, solving
`G (u + 2 * ħ) = exp (u + ħ) * G u`. -/
noncomputable def zeroRootGaugeFactor (ħ u : ℂ) : ℂ :=
  Complex.exp (u ^ 2 / (4 * ħ))

theorem zeroRootGaugeFactor_def (ħ : ℂ) :
    zeroRootGaugeFactor ħ = fun u ↦ Complex.exp (u ^ 2 / (4 * ħ)) := by rfl

@[simp] theorem zeroRootGaugeFactor_apply (ħ u : ℂ) :
    zeroRootGaugeFactor ħ u = Complex.exp (u ^ 2 / (4 * ħ)) := by rfl

/-- `zeroRootGaugeFactor` is nowhere vanishing. -/
theorem zeroRootGaugeFactor_ne_zero (ħ u : ℂ) : zeroRootGaugeFactor ħ u ≠ 0 := by
  rw [zeroRootGaugeFactor_apply]
  exact Complex.exp_ne_zero _

/-- Shift identity for `zeroRootGaugeFactor` under `u ↦ u + 2 * ħ`. -/
theorem zeroRootGaugeFactor_shift {ħ : ℂ} (hħ : ħ ≠ 0) (u : ℂ) :
    zeroRootGaugeFactor ħ (u + 2 * ħ) = Complex.exp (u + ħ) * zeroRootGaugeFactor ħ u := by
  simp only [zeroRootGaugeFactor_apply]
  have harg : (u + 2 * ħ) ^ 2 / (4 * ħ) = (u + ħ) + u ^ 2 / (4 * ħ) := by
    field_simp [hħ]
    ring
  rw [harg, Complex.exp_add]

/-- Nonzero-root building block for the gauge factor on the universal cover, solving
`G (u + 2 * ħ) = (exp (u + ħ) - r) * G u` for `Re ħ < 0` and `r ≠ 0` away from the discrete
pole lattice `r⁻¹ * exp (u + ħ) * exp (2 * ħ)^n = 1`. -/
noncomputable def nonzeroRootGaugeFactor (ħ r u : ℂ) : ℂ :=
  Complex.exp (Complex.log (-r) / (2 * ħ) * u) *
    (TauCeti.qPochhammerInf (r⁻¹ * Complex.exp (u + ħ)) (Complex.exp (2 * ħ)))⁻¹

theorem nonzeroRootGaugeFactor_def (ħ r : ℂ) :
    nonzeroRootGaugeFactor ħ r = fun u ↦
      Complex.exp (Complex.log (-r) / (2 * ħ) * u) *
        (TauCeti.qPochhammerInf (r⁻¹ * Complex.exp (u + ħ)) (Complex.exp (2 * ħ)))⁻¹ := by rfl

@[simp] theorem nonzeroRootGaugeFactor_apply (ħ r u : ℂ) :
    nonzeroRootGaugeFactor ħ r u =
      Complex.exp (Complex.log (-r) / (2 * ħ) * u) *
        (TauCeti.qPochhammerInf (r⁻¹ * Complex.exp (u + ħ)) (Complex.exp (2 * ħ)))⁻¹ := by rfl

private theorem norm_exp_two_mul_lt_one {ħ : ℂ} (hħ : ħ.re < 0) :
    ‖Complex.exp (2 * ħ)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have hre : (2 * ħ).re = 2 * ħ.re := by simp
  linarith

private theorem ne_zero_of_re_lt_zero {ħ : ℂ} (hħ : ħ.re < 0) : ħ ≠ 0 := by
  intro h
  rw [h] at hħ
  simp at hħ

/-- `nonzeroRootGaugeFactor ħ r u` is nonzero whenever `Re ħ < 0` and the $q$-Pochhammer argument
avoids the pole lattice `r⁻¹ * exp (u + ħ) * exp (2 * ħ)^n = 1`. -/
theorem nonzeroRootGaugeFactor_ne_zero {ħ r u : ℂ} (hħ : ħ.re < 0)
    (hlat : ∀ n : ℕ, r⁻¹ * Complex.exp (u + ħ) * Complex.exp (2 * ħ) ^ n ≠ 1) :
    nonzeroRootGaugeFactor ħ r u ≠ 0 := by
  simp only [nonzeroRootGaugeFactor_apply]
  refine mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero ?_)
  exact TauCeti.qPochhammerInf_ne_zero (norm_exp_two_mul_lt_one hħ) hlat

/-- Shift identity for `nonzeroRootGaugeFactor` under `u ↦ u + 2 * ħ`. -/
theorem nonzeroRootGaugeFactor_shift {ħ r u : ℂ} (hħ : ħ.re < 0) (hr : r ≠ 0)
    (hlat : ∀ n : ℕ, r⁻¹ * Complex.exp (u + ħ) * Complex.exp (2 * ħ) ^ n ≠ 1) :
    nonzeroRootGaugeFactor ħ r (u + 2 * ħ) =
      (Complex.exp (u + ħ) - r) * nonzeroRootGaugeFactor ħ r u := by
  have hħ0 : ħ ≠ 0 := ne_zero_of_re_lt_zero hħ
  have hq : ‖Complex.exp (2 * ħ)‖ < 1 := norm_exp_two_mul_lt_one hħ
  set a : ℂ := r⁻¹ * Complex.exp (u + ħ)
  set q₂ : ℂ := Complex.exp (2 * ħ)
  have hexp_shift : r⁻¹ * Complex.exp (u + 2 * ħ + ħ) = a * q₂ := by
    simp only [a, q₂, mul_assoc]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    ring
  have hpoch_shift : TauCeti.qPochhammerInf a q₂ = (1 - a) * TauCeti.qPochhammerInf (a * q₂) q₂ :=
    TauCeti.qPochhammerInf_eq_mul_shift hq a
  have h1a : 1 - a ≠ 0 := by
    intro h0
    apply hlat 0
    have ha1 : a = 1 := (sub_eq_zero.mp h0).symm
    simpa [a] using ha1
  have hinv_shift :
      (TauCeti.qPochhammerInf (a * q₂) q₂)⁻¹ = (1 - a) * (TauCeti.qPochhammerInf a q₂)⁻¹ := by
    rw [hpoch_shift, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1a, one_mul]
  have hexp_pre :
      Complex.exp (Complex.log (-r) / (2 * ħ) * (u + 2 * ħ)) =
        (-r) * Complex.exp (Complex.log (-r) / (2 * ħ) * u) :=
    constGaugeFactor_shift hħ0 (neg_ne_zero.mpr hr) u
  have hcoef : (-r) * (1 - a) = Complex.exp (u + ħ) - r := by
    simp only [a]
    field_simp [hr]
    ring
  simp only [nonzeroRootGaugeFactor_apply]
  rw [hexp_shift, hinv_shift, hexp_pre]
  calc
    (-r) * Complex.exp (Complex.log (-r) / (2 * ħ) * u) *
        ((1 - a) * (TauCeti.qPochhammerInf a q₂)⁻¹) =
      ((-r) * (1 - a)) *
        (Complex.exp (Complex.log (-r) / (2 * ħ) * u) * (TauCeti.qPochhammerInf a q₂)⁻¹) := by
          ring
    _ = (Complex.exp (u + ħ) - r) *
        (Complex.exp (Complex.log (-r) / (2 * ħ) * u) * (TauCeti.qPochhammerInf a q₂)⁻¹) := by
          rw [hcoef]

/-- Unified single-root gauge factor on the universal cover: `zeroRootGaugeFactor ħ u` when
`r = 0` and `nonzeroRootGaugeFactor ħ r u` when `r ≠ 0`. -/
noncomputable def rootGaugeFactor (ħ r u : ℂ) : ℂ :=
  @ite _ (r = 0) (Classical.propDecidable _)
    (zeroRootGaugeFactor ħ u) (nonzeroRootGaugeFactor ħ r u)

@[simp] theorem rootGaugeFactor_zero (ħ u : ℂ) :
    rootGaugeFactor ħ 0 u = zeroRootGaugeFactor ħ u := by
  classical
  simp [rootGaugeFactor]

@[simp] theorem rootGaugeFactor_of_ne_zero (ħ : ℂ) {r : ℂ} (hr : r ≠ 0) (u : ℂ) :
    rootGaugeFactor ħ r u = nonzeroRootGaugeFactor ħ r u := by
  classical
  simp [rootGaugeFactor, hr]

/-- Gauge factor associated to a polynomial `P : Polynomial ℂ` on the universal cover, built as the
product of the leading-coefficient factor and the root factors over the multiset `P.roots`. -/
noncomputable def polyGaugeFactor (ħ : ℂ) (P : Polynomial ℂ) (u : ℂ) : ℂ :=
  constGaugeFactor ħ P.leadingCoeff u * (P.roots.map fun r ↦ rootGaugeFactor ħ r u).prod

theorem polyGaugeFactor_def (ħ : ℂ) (P : Polynomial ℂ) :
    polyGaugeFactor ħ P = fun u ↦
      constGaugeFactor ħ P.leadingCoeff u * (P.roots.map fun r ↦ rootGaugeFactor ħ r u).prod := by
  rfl

@[simp] theorem polyGaugeFactor_apply (ħ : ℂ) (P : Polynomial ℂ) (u : ℂ) :
    polyGaugeFactor ħ P u =
      constGaugeFactor ħ P.leadingCoeff u * (P.roots.map fun r ↦ rootGaugeFactor ħ r u).prod := by
  rfl

private theorem inv_mul_lattice_ne_one {r z q₂ : ℂ} (hr : r ≠ 0) (n : ℕ)
    (h : z * q₂ ^ n ≠ r) : r⁻¹ * z * q₂ ^ n ≠ 1 := by
  intro heq
  apply h
  have h1 := congr_arg (fun w : ℂ ↦ r * w) heq
  simp only [mul_one] at h1
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hr, one_mul] at h1
  exact h1

/-- Nonvanishing of `polyGaugeFactor ħ P u` when `Re ħ < 0` and `exp (u + ħ) * exp (2 * ħ)^n`
avoids all roots of `P`. -/
theorem polyGaugeFactor_ne_zero {ħ : ℂ} (hħ : ħ.re < 0) (P : Polynomial ℂ) (u : ℂ)
    (hlat : ∀ r ∈ P.roots, ∀ n : ℕ, Complex.exp (u + ħ) * Complex.exp (2 * ħ) ^ n ≠ r) :
    polyGaugeFactor ħ P u ≠ 0 := by
  rw [polyGaugeFactor_apply]
  refine mul_ne_zero (constGaugeFactor_ne_zero _ _ _) (Multiset.prod_ne_zero fun h0 ↦ ?_)
  rcases Multiset.mem_map.mp h0 with ⟨r, hr_mem, hr_eq⟩
  by_cases hr0 : r = 0
  · subst hr0
    rw [rootGaugeFactor_zero] at hr_eq
    exact zeroRootGaugeFactor_ne_zero ħ u hr_eq
  · rw [rootGaugeFactor_of_ne_zero ħ hr0] at hr_eq
    exact nonzeroRootGaugeFactor_ne_zero hħ
      (fun n ↦ inv_mul_lattice_ne_one hr0 n (hlat r hr_mem n)) hr_eq

/-- Shift identity for `polyGaugeFactor`: for any nonzero polynomial `P : Polynomial ℂ` and
`Re ħ < 0`, `polyGaugeFactor ħ P (u + 2 * ħ) = P.eval (exp (u + ħ)) * polyGaugeFactor ħ P u`
whenever `exp (u + ħ) * exp (2 * ħ)^n` avoids all roots of `P`. -/
theorem polyGaugeFactor_shift {ħ : ℂ} (hħ : ħ.re < 0) {P : Polynomial ℂ} (hP : P ≠ 0) (u : ℂ)
    (hlat : ∀ r ∈ P.roots, ∀ n : ℕ, Complex.exp (u + ħ) * Complex.exp (2 * ħ) ^ n ≠ r) :
    polyGaugeFactor ħ P (u + 2 * ħ) = P.eval (Complex.exp (u + ħ)) * polyGaugeFactor ħ P u := by
  have hħ0 : ħ ≠ 0 := ne_zero_of_re_lt_zero hħ
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hfactor :
      (P.roots.map fun r ↦ rootGaugeFactor ħ r (u + 2 * ħ)) =
      P.roots.map fun r ↦ (Complex.exp (u + ħ) - r) * rootGaugeFactor ħ r u := by
    refine Multiset.map_congr rfl fun r hr_mem ↦ ?_
    by_cases hr0 : r = 0
    · subst hr0
      rw [rootGaugeFactor_zero, rootGaugeFactor_zero, sub_zero, zeroRootGaugeFactor_shift hħ0 u]
    · rw [rootGaugeFactor_of_ne_zero ħ hr0, rootGaugeFactor_of_ne_zero ħ hr0]
      exact nonzeroRootGaugeFactor_shift hħ hr0 fun n ↦
        inv_mul_lattice_ne_one hr0 n (hlat r hr_mem n)
  have hprod :
      (P.roots.map fun r ↦ rootGaugeFactor ħ r (u + 2 * ħ)).prod =
      (P.roots.map fun r ↦ Complex.exp (u + ħ) - r).prod *
        (P.roots.map fun r ↦ rootGaugeFactor ħ r u).prod := by
    rw [hfactor, Multiset.prod_map_mul]
  have hPeval :
      P.eval (Complex.exp (u + ħ)) =
        P.leadingCoeff * (P.roots.map fun r ↦ Complex.exp (u + ħ) - r).prod := by
    have hsplit :
        Polynomial.C P.leadingCoeff *
            (P.roots.map fun r ↦ Polynomial.X - Polynomial.C r).prod = P :=
      Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 2
    ext r
    simp
  simp only [polyGaugeFactor_apply]
  rw [constGaugeFactor_shift hħ0 hlc u, hprod, hPeval]
  ring

/-- Centered shift identity for `polyGaugeFactor`: substituting `u - ħ` into
`polyGaugeFactor_shift` gives
`polyGaugeFactor ħ P (u + ħ) = P.eval (exp u) * polyGaugeFactor ħ P (u - ħ)`. -/
theorem polyGaugeFactor_centered_shift {ħ : ℂ} (hħ : ħ.re < 0) {P : Polynomial ℂ} (hP : P ≠ 0)
    (u : ℂ) (hlat : ∀ r ∈ P.roots, ∀ n : ℕ, Complex.exp u * Complex.exp (2 * ħ) ^ n ≠ r) :
    polyGaugeFactor ħ P (u + ħ) = P.eval (Complex.exp u) * polyGaugeFactor ħ P (u - ħ) := by
  have h1 : u - ħ + 2 * ħ = u + ħ := by ring
  have h2 : u - ħ + ħ = u := sub_add_cancel u ħ
  have h := polyGaugeFactor_shift hħ hP (u - ħ) (by simpa [h2] using hlat)
  simpa [h1, h2] using h

/-- Explicit scalar gauge factor on the universal cover for a rational coefficient `a₂ = P / Q`. -/
noncomputable def rationalGaugeFactor (ħ : ℂ) (P Q : Polynomial ℂ) (u : ℂ) : ℂ :=
  polyGaugeFactor ħ P u / polyGaugeFactor ħ Q u

theorem rationalGaugeFactor_def (ħ : ℂ) (P Q : Polynomial ℂ) :
    rationalGaugeFactor ħ P Q = fun u ↦ polyGaugeFactor ħ P u / polyGaugeFactor ħ Q u := by rfl

@[simp] theorem rationalGaugeFactor_apply (ħ : ℂ) (P Q : Polynomial ℂ) (u : ℂ) :
    rationalGaugeFactor ħ P Q u = polyGaugeFactor ħ P u / polyGaugeFactor ħ Q u := by rfl

/-- Outside the discrete root/pole lattice, both `P.eval (exp u)` and `Q.eval (exp u)` are nonzero,
so `P.eval (exp u) / Q.eval (exp u)` is a genuine nonzero value with no pole. -/
theorem eval_exp_ne_zero_of_admissible {ħ u : ℂ} {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hlat : ∀ r ∈ P.roots + Q.roots, ∀ n : ℕ, Complex.exp u * Complex.exp (2 * ħ) ^ n ≠ r) :
    P.eval (Complex.exp u) ≠ 0 ∧ Q.eval (Complex.exp u) ≠ 0 := by
  constructor
  · intro h0
    have hmem : Complex.exp u ∈ P.roots := (Polynomial.mem_roots hP).mpr h0
    have hneq := hlat (Complex.exp u) (Multiset.mem_add.mpr (Or.inl hmem)) 0
    simp at hneq
  · intro h0
    have hmem : Complex.exp u ∈ Q.roots := (Polynomial.mem_roots hQ).mpr h0
    have hneq := hlat (Complex.exp u) (Multiset.mem_add.mpr (Or.inr hmem)) 0
    simp at hneq

/-- Nonvanishing of `rationalGaugeFactor ħ P Q (u + ħ)` outside the discrete root/pole lattice. -/
theorem rationalGaugeFactor_add_ne_zero {ħ : ℂ} (hħ : ħ.re < 0) (P Q : Polynomial ℂ) (u : ℂ)
    (hlat : ∀ r ∈ P.roots + Q.roots, ∀ n : ℕ, Complex.exp u * Complex.exp (2 * ħ) ^ n ≠ r) :
    rationalGaugeFactor ħ P Q (u + ħ) ≠ 0 := by
  have hshift :
      ∀ {R : Polynomial ℂ},
        (∀ r ∈ R.roots, ∀ n : ℕ, Complex.exp u * Complex.exp (2 * ħ) ^ n ≠ r) →
        polyGaugeFactor ħ R (u + ħ) ≠ 0 := by
    intro R hR
    refine polyGaugeFactor_ne_zero hħ R (u + ħ) fun r hr n ↦ ?_
    have h := hR r hr (n + 1)
    have hexp :
        Complex.exp (u + ħ + ħ) * Complex.exp (2 * ħ) ^ n =
          Complex.exp u * Complex.exp (2 * ħ) ^ (n + 1) := by
      have : u + ħ + ħ = u + 2 * ħ := by ring
      rw [this, Complex.exp_add, pow_succ', mul_assoc]
    rwa [hexp]
  rw [rationalGaugeFactor_apply]
  refine div_ne_zero ?_ ?_
  · exact hshift fun r hr n ↦ hlat r (Multiset.mem_add.mpr (Or.inl hr)) n
  · exact hshift fun r hr n ↦ hlat r (Multiset.mem_add.mpr (Or.inr hr)) n

/-- Centered shift identity for `rationalGaugeFactor ħ P Q`:
`F (u + ħ) = (P.eval (exp u) / Q.eval (exp u)) * F (u - ħ)` outside the root/pole lattice. -/
theorem rationalGaugeFactor_centered_shift {ħ : ℂ} (hħ : ħ.re < 0)
    {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) (u : ℂ)
    (hlat : ∀ r ∈ P.roots + Q.roots, ∀ n : ℕ, Complex.exp u * Complex.exp (2 * ħ) ^ n ≠ r) :
    rationalGaugeFactor ħ P Q (u + ħ) =
      (P.eval (Complex.exp u) / Q.eval (Complex.exp u)) * rationalGaugeFactor ħ P Q (u - ħ) := by
  have hPshift := polyGaugeFactor_centered_shift hħ hP u fun r hr n ↦
    hlat r (Multiset.mem_add.mpr (Or.inl hr)) n
  have hQshift := polyGaugeFactor_centered_shift hħ hQ u fun r hr n ↦
    hlat r (Multiset.mem_add.mpr (Or.inr hr)) n
  simp only [rationalGaugeFactor_apply, hPshift, hQshift]
  exact mul_div_mul_comm _ _ _ _

/-- Every general second-order $q$-difference equation on the universal cover with nonzero rational
coefficient `a₂ = P / Q` and `Re ħ < 0` admits an explicit scalar gauge factor `F` transforming it
into involutive form away from the discrete root/pole lattice. -/
theorem proposition_involutive_form {ħ : ℂ} (hħ : ħ.re < 0) (a₁ : ℂ → ℂ)
    {P Q : Polynomial ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ F : ℂ → ℂ, ∀ u : ℂ,
      (∀ r ∈ P.roots + Q.roots, ∀ n : ℕ, Complex.exp u * Complex.exp (2 * ħ) ^ n ≠ r) →
      F (u + ħ) ≠ 0 ∧
      F (u + ħ) = (P.eval (Complex.exp u) / Q.eval (Complex.exp u)) * F (u - ħ) ∧
      ∀ Φ Ψ : ℂ → ℂ, (∀ v, Φ v = F v * Ψ v) →
        (Φ (u + ħ) + a₁ (Complex.exp u) * Φ u +
            (P.eval (Complex.exp u) / Q.eval (Complex.exp u)) * Φ (u - ħ) = 0 ↔
          Ψ (u + ħ) + Ψ (u - ħ) =
            2 * (-(a₁ (Complex.exp u) * F u) / (2 * F (u + ħ))) * Ψ u) := by
  refine ⟨rationalGaugeFactor ħ P Q, fun u hlat ↦ ?_⟩
  have hne := rationalGaugeFactor_add_ne_zero hħ P Q u hlat
  have hsh := rationalGaugeFactor_centered_shift hħ hP hQ u hlat
  refine ⟨hne, hsh, fun Φ Ψ hΦ ↦ ?_⟩
  exact involutive_of_cover_gauge_factor (a₂ := fun z ↦ P.eval z / Q.eval z) hsh hne hΦ

/-- Non-vacuity of the admissible universal-cover domain: for any `ħ` with `Re ħ < 0` and any
polynomials `P, Q : Polynomial ℂ`, there is a left half-plane `Re u < R` completely disjoint from
the discrete root/pole lattice. -/
theorem exists_re_lt_admissible_cover {ħ : ℂ} (hħ : ħ.re < 0) (P Q : Polynomial ℂ) :
    ∃ R : ℝ, ∀ u : ℂ, u.re < R →
      ∀ r ∈ P.roots + Q.roots, ∀ n : ℕ, Complex.exp u * Complex.exp (2 * ħ) ^ n ≠ r := by
  classical
  set S : Finset ℂ := (P.roots + Q.roots).toFinset.filter (· ≠ 0)
  refine ⟨-(S.sum fun s ↦ |Real.log ‖s‖|) - 1, fun u hu r hr n ↦ ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    exact mul_ne_zero (Complex.exp_ne_zero u) (pow_ne_zero n (Complex.exp_ne_zero (2 * ħ)))
  · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hr, hr0⟩
    have hlog_le : |Real.log ‖r‖| ≤ S.sum fun s ↦ |Real.log ‖s‖| :=
      Finset.single_le_sum (f := fun s ↦ |Real.log ‖s‖|) (fun _ _ ↦ abs_nonneg _) hrS
    have hneg_le : -|Real.log ‖r‖| ≤ Real.log ‖r‖ := neg_abs_le _
    have hu_lt : u.re < Real.log ‖r‖ := by linarith
    have hq_le : ‖Complex.exp (2 * ħ)‖ ≤ 1 := le_of_lt (norm_exp_two_mul_lt_one hħ)
    have hpow_le : ‖Complex.exp (2 * ħ)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hq_le
    have hnorm_lt : ‖Complex.exp u * Complex.exp (2 * ħ) ^ n‖ < ‖r‖ := by
      rw [norm_mul, norm_pow, Complex.norm_exp]
      calc
        Real.exp u.re * ‖Complex.exp (2 * ħ)‖ ^ n ≤ Real.exp u.re * 1 :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp u.re := mul_one _
        _ < Real.exp (Real.log ‖r‖) := Real.exp_lt_exp.mpr hu_lt
        _ = ‖r‖ := Real.exp_log (norm_pos_iff.mpr hr0)
    intro heq
    rw [heq] at hnorm_lt
    exact lt_irrefl _ hnorm_lt

/-- Concrete non-vacuity witness for `proposition_involutive_form` with `P = X`, `Q = 1`, `ħ = -1`,
and `u = 0`. -/
theorem proposition_involutive_form_witness :
    (-1 : ℂ).re < 0 ∧
      (Polynomial.X : Polynomial ℂ) ≠ 0 ∧
      (1 : Polynomial ℂ) ≠ 0 ∧
      (∀ r ∈ (Polynomial.X : Polynomial ℂ).roots + (1 : Polynomial ℂ).roots,
        ∀ n : ℕ, Complex.exp (0 : ℂ) * Complex.exp (2 * (-1 : ℂ)) ^ n ≠ r) := by
  refine ⟨by norm_num, Polynomial.X_ne_zero, one_ne_zero, fun r hr n ↦ ?_⟩
  simp only [Polynomial.roots_X, Polynomial.roots_one, Multiset.empty_eq_zero, Multiset.add_zero,
    Multiset.mem_singleton] at hr
  subst hr
  exact mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Complex.exp_ne_zero _))

/-! ### WKB Spectral Curve and Square-Root Branch Points -/

/-- The involutive WKB spectral curve $\Sigma \subseteq \mathbb{C}^* \times \mathbb{C}^*$ defined
by $y + y^{-1} = 2 T_0(x)$ with $x \neq 0$ and $y \neq 0$. -/
def wkbCurve (T₀ : ℂ → ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 + p.2⁻¹ = 2 * T₀ p.1}

theorem wkbCurve_def (T₀ : ℂ → ℂ) :
    wkbCurve T₀ = {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 + p.2⁻¹ = 2 * T₀ p.1} := by rfl

@[simp] theorem mem_wkbCurve (T₀ : ℂ → ℂ) (p : ℂ × ℂ) :
    p ∈ wkbCurve T₀ ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 + p.2⁻¹ = 2 * T₀ p.1 := by rfl

/-- The sheet-exchange involution `(x, y) ↦ (x, y⁻¹)` preserves the WKB spectral curve. -/
theorem wkbCurve_involution {T₀ : ℂ → ℂ} {x y : ℂ} (h : (x, y) ∈ wkbCurve T₀) :
    (x, y⁻¹) ∈ wkbCurve T₀ := by
  rcases h with ⟨hx, hy, heq⟩
  refine ⟨hx, inv_ne_zero hy, ?_⟩
  rw [inv_inv, add_comm, heq]

/-- Characterization of invariance under `(x, y) ↦ (x, y⁻¹)` as an equivalence. -/
theorem wkbCurve_involution_iff {T₀ : ℂ → ℂ} {x y : ℂ} :
    (x, y⁻¹) ∈ wkbCurve T₀ ↔ (x, y) ∈ wkbCurve T₀ :=
  ⟨fun h ↦ by simpa [inv_inv] using wkbCurve_involution h, wkbCurve_involution⟩

/-- Every point `(x, y)` on the WKB spectral curve satisfies the quadratic equation
`y ^ 2 - 2 * T₀ x * y + 1 = 0`. -/
theorem wkbCurve_quadratic_eq {T₀ : ℂ → ℂ} {x y : ℂ} (h : (x, y) ∈ wkbCurve T₀) :
    y ^ 2 - 2 * T₀ x * y + 1 = 0 := by
  rcases h with ⟨_, hy, heq⟩
  have h1 := congr_arg (fun z : ℂ ↦ y * z) heq
  rw [mul_add, mul_inv_cancel₀ hy] at h1
  linear_combination h1

/-- Two points on the WKB curve over the same basepoint `x` either coincide or are exchanged by
the sheet involution `y ↦ y⁻¹`. -/
theorem wkbCurve_fiber_eq_or_inv {T₀ : ℂ → ℂ} {x y₁ y₂ : ℂ}
    (h₁ : (x, y₁) ∈ wkbCurve T₀) (h₂ : (x, y₂) ∈ wkbCurve T₀) :
    y₂ = y₁ ∨ y₂ = y₁⁻¹ := by
  have hq₁ := wkbCurve_quadratic_eq h₁
  have hq₂ := wkbCurve_quadratic_eq h₂
  have hfac : (y₂ - y₁) * (y₁ * y₂ - 1) = 0 := by
    linear_combination y₁ * hq₂ - y₂ * hq₁
  rcases mul_eq_zero.mp hfac with hsub | hprod
  · exact Or.inl (sub_eq_zero.mp hsub)
  · exact Or.inr (eq_inv_of_mul_eq_one_right (sub_eq_zero.mp hprod))

/-- On the WKB curve, `y = 1` holds if and only if `T₀ x = 1`. -/
theorem wkbCurve_eq_one_iff {T₀ : ℂ → ℂ} {x y : ℂ} (h : (x, y) ∈ wkbCurve T₀) :
    y = 1 ↔ T₀ x = 1 := by
  constructor
  · intro hy
    have heq := h.2.2
    rw [hy] at heq
    linear_combination -(1 / 2 : ℂ) * heq
  · intro hT
    have hq := wkbCurve_quadratic_eq h
    rw [hT] at hq
    have hsq : (y - 1) ^ 2 = 0 := by linear_combination hq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- On the WKB curve, `y = -1` holds if and only if `T₀ x = -1`. -/
theorem wkbCurve_eq_neg_one_iff {T₀ : ℂ → ℂ} {x y : ℂ} (h : (x, y) ∈ wkbCurve T₀) :
    y = -1 ↔ T₀ x = -1 := by
  constructor
  · intro hy
    have heq := h.2.2
    rw [hy] at heq
    linear_combination -(1 / 2 : ℂ) * heq
  · intro hT
    have hq := wkbCurve_quadratic_eq h
    rw [hT] at hq
    have hsq : (y + 1) ^ 2 = 0 := by linear_combination hq
    have : y + 1 = 0 := sq_eq_zero_iff.mp hsq
    linear_combination this

/-- Fixed points of the sheet involution on the WKB curve are precisely the points with
`y = 1` or `y = -1`. -/
theorem wkbCurve_branchPoint_eq_one_or_neg_one {T₀ : ℂ → ℂ} {x y : ℂ}
    (h : (x, y) ∈ wkbCurve T₀) :
    y = y⁻¹ ↔ y = 1 ∨ y = -1 := by
  have hy : y ≠ 0 := h.2.1
  constructor
  · intro heq
    have hsq : y ^ 2 = 1 := by
      have h1 := congr_arg (fun z : ℂ ↦ y * z) heq
      rw [mul_inv_cancel₀ hy] at h1
      linear_combination h1
    exact sq_eq_one_iff.mp hsq
  · rintro (rfl | rfl) <;> norm_num

/-- Square-root branch points on the involutive WKB curve (`y = y⁻¹`) occur precisely where
`T₀ x = 1` or `T₀ x = -1`. -/
theorem wkbCurve_branchPoint_iff {T₀ : ℂ → ℂ} {x y : ℂ} (h : (x, y) ∈ wkbCurve T₀) :
    y = y⁻¹ ↔ T₀ x = 1 ∨ T₀ x = -1 := by
  rw [wkbCurve_branchPoint_eq_one_or_neg_one h, wkbCurve_eq_one_iff h, wkbCurve_eq_neg_one_iff h]

/-- Algebraic identities for the two quadratic sheet roots `y₊ = T₀ + Δ` and `y₋ = T₀ - Δ` when
`Δ ^ 2 = T₀ ^ 2 - 1`. -/
theorem quadratic_sheet_roots {T₀ Δ : ℂ} (hΔ : Δ ^ 2 = T₀ ^ 2 - 1) :
    (T₀ + Δ) * (T₀ - Δ) = 1 ∧
      (T₀ + Δ) + (T₀ - Δ) = 2 * T₀ ∧
      (T₀ + Δ) + (T₀ + Δ)⁻¹ = 2 * T₀ ∧
      T₀ - Δ = (T₀ + Δ)⁻¹ := by
  have hprod : (T₀ + Δ) * (T₀ - Δ) = 1 := by linear_combination -hΔ
  have hinv : T₀ - Δ = (T₀ + Δ)⁻¹ := eq_inv_of_mul_eq_one_right hprod
  have hsum : (T₀ + Δ) + (T₀ - Δ) = 2 * T₀ := by ring
  refine ⟨hprod, hsum, ?_, hinv⟩
  rw [← hinv, hsum]

/-- Both quadratic sheet roots `(x, T₀ x ± Δ)` lie on the WKB spectral curve whenever `x ≠ 0` and
`Δ ^ 2 = (T₀ x) ^ 2 - 1`. -/
theorem mem_wkbCurve_of_sq_eq {T₀ : ℂ → ℂ} {x Δ : ℂ} (hx : x ≠ 0)
    (hΔ : Δ ^ 2 = T₀ x ^ 2 - 1) :
    (x, T₀ x + Δ) ∈ wkbCurve T₀ ∧ (x, T₀ x - Δ) ∈ wkbCurve T₀ := by
  obtain ⟨hprod, _, hsum_inv, hinv⟩ := quadratic_sheet_roots hΔ
  have hplus_ne : T₀ x + Δ ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hplus : (x, T₀ x + Δ) ∈ wkbCurve T₀ := ⟨hx, hplus_ne, hsum_inv⟩
  refine ⟨hplus, ?_⟩
  rw [hinv]
  exact wkbCurve_involution hplus

/-- The WKB spectral curve has a point above every nonzero basepoint `x ∈ ℂ*`. -/
theorem exists_mem_wkbCurve (T₀ : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0) :
    ∃ y : ℂ, (x, y) ∈ wkbCurve T₀ := by
  obtain ⟨Δ, hΔ⟩ := IsAlgClosed.exists_pow_nat_eq (T₀ x ^ 2 - 1) Nat.zero_lt_two
  exact ⟨T₀ x + Δ, (mem_wkbCurve_of_sq_eq hx hΔ).1⟩

end

end Papers.arxiv_2406_00175
