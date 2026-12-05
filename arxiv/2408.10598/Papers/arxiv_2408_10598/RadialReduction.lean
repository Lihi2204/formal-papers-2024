module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Baradaran, L. M. Nieto, S. Zarrinkamar,
   "Dirac Equation with Space Contributions Embedded in a Quantum-Corrected Gravitational
   Field", arXiv:2408.10598 (v1), https://arxiv.org/abs/2408.10598v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170033. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_10598.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Radial Reduction of the Curved-Spacetime Dirac System

This module formalizes the $SU(2)$ spinor reduction of the radial curved-spacetime Dirac system
from Section 2 of Baradaran, Nieto, and Zarrinkamar (`arXiv:2408.10598v1`, Ann. Phys. 478,
170033 (2025)), together with a direct verification of the Coulomb ($v = w = 0$) radial
eigenfunction ODE.

## Main declarations

* `diracVectorPotential`, `diracAlgebraicOperator`: the radial gauge field $A_r(r)$ (Section 2)
  and the $2 \times 2$ algebraic Dirac matrix operator conjugated by `spinorRotation η`.
* `IsDiracRadialSystem`, `IsRotatedDiracSystem`, `isDiracRadialSystem_iff_isRotatedDiracSystem`:
  equivalence between Eqs. (2.5) and (2.6) under $(\rho_1, \rho_2)^T = U'(\eta) (u, v)^T$.
* `secondComponentFromFirst`, `IsSecondOrderDiracEq`,
  `isRotatedDiracSystem_iff_secondOrderDiracEq`: decoupling of Eq. (2.6) into the second-order
  equation (2.8) for $\rho_1$ and the algebraic recovery formula (2.9) for $\rho_2$.
* `IsReducedDiracEq`, `isSecondOrderDiracEq_smul_iff_isReducedDiracEq`,
  `isDiracRadialSystem_iff_isReducedDiracEq`: specialization $V = a z$, $U = b z$ yielding
  Eq. (2.10), proved equivalent to the first-order radial Dirac system.
* `isReducedDiracEq_coulomb`: direct verification that $r^\delta e^{\lambda r}$ solves Eq. (2.10)
  for the pure Coulomb potential $z(r) = u / r$.

## Source correspondence

* `main.tex` (`arXiv:2408.10598v1`):
  - Section `\label{sec2}`: Eqs. (2.5)–(2.7), Eq. `\label{rho1}` (2.8), Eq. (2.9), and
    Eq. `\label{CurDirEq}` (2.10).
  - Section `\label{sect:CoulombGrn0}`: Coulomb ODE consistency check for $z(r) = u / r$.

## Formalization Notes

None in the reductions formalized in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2408_10598

open Filter Matrix Real Set
open scoped Topology

/-! ### 1. Gauge Potential Choice and $2 \times 2$ Matrix Conjugation -/

/-- The radial vector potential choice eliminating the upper-lower potential mismatch (Section 2,
$A_r(r) = \frac{\alpha C}{S}[\frac{V(r)}{C} - U(r)] - \frac{\lambda}{r}[1 + \alpha^2 U(r)]$). -/
def diracVectorPotential (α η lam : ℝ) (V U : ℝ → ℝ) (r : ℝ) : ℝ :=
  α * Real.cos (2 * η) / Real.sin (2 * η) * (V r / Real.cos (2 * η) - U r) -
    lam / r * (1 + α ^ 2 * U r)

theorem diracVectorPotential_def (α η lam : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    diracVectorPotential α η lam V U r =
      α * Real.cos (2 * η) / Real.sin (2 * η) * (V r / Real.cos (2 * η) - U r) -
        lam / r * (1 + α ^ 2 * U r) := rfl

@[simp]
theorem diracVectorPotential_apply (α η lam : ℝ) (V U : ℝ → ℝ) (r : ℝ) :
    diracVectorPotential α η lam V U r =
      α * Real.cos (2 * η) / Real.sin (2 * η) * (V r / Real.cos (2 * η) - U r) -
        lam / r * (1 + α ^ 2 * U r) := rfl

/-- Simplified form of `diracVectorPotential` when $C = \cos(2\eta) \neq 0$ and
$S = \sin(2\eta) \neq 0$. -/
theorem diracVectorPotential_eq (α η lam : ℝ) (V U : ℝ → ℝ) (r : ℝ)
    (hC : Real.cos (2 * η) ≠ 0) (hS : Real.sin (2 * η) ≠ 0) :
    diracVectorPotential α η lam V U r =
      α / Real.sin (2 * η) * (V r - Real.cos (2 * η) * U r) -
        lam / r * (1 + α ^ 2 * U r) := by
  simp only [diracVectorPotential_apply]
  field_simp [hC, hS]

/-- Algebraic $2 \times 2$ complex matrix part of the radial Dirac operator in Eq. (2.5),
with $W_r = \frac{\lambda}{r}(1 + \alpha^2 U(r)) + A_r(r)$. -/
def diracAlgebraicOperator (α ε Vr Ur Wr : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((α ^ 2 * Vr - ε : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((1 + α ^ 2 * Ur : ℝ) : ℂ) • pauli3 +
    ((α * Wr : ℝ) : ℂ) • pauli1

theorem diracAlgebraicOperator_def (α ε Vr Ur Wr : ℝ) :
    diracAlgebraicOperator α ε Vr Ur Wr =
      ((α ^ 2 * Vr - ε : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((1 + α ^ 2 * Ur : ℝ) : ℂ) • pauli3 +
        ((α * Wr : ℝ) : ℂ) • pauli1 := rfl

/-- Conjugating `diracAlgebraicOperator` by $U'(\eta) = \exp(i\eta\sigma_2)$ with the gauge
choice $W_r = \frac{\alpha}{S}(V_r - C U_r)$ produces the algebraic matrix of Eq. (2.6). -/
theorem spinorRotation_conj_diracAlgebraicOperator (α η ε Vr Ur : ℝ)
    (hS : Real.sin (2 * η) ≠ 0) :
    let C := Real.cos (2 * η)
    let S := Real.sin (2 * η)
    let Wr := α / S * (Vr - C * Ur)
    spinorRotation η * diracAlgebraicOperator α ε Vr Ur Wr * spinorRotation (-η) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => ((C + 2 * α ^ 2 * Vr - ε : ℝ) : ℂ)
        | 0, 1 => ((-S + α ^ 2 / S * (C * Vr - Ur) : ℝ) : ℂ)
        | 1, 0 => ((-S + α ^ 2 / S * (C * Vr - Ur) : ℝ) : ℂ)
        | 1, 1 => ((-C - ε : ℝ) : ℂ) := by
  intro C S Wr
  have h1 : spinorRotation η * (1 : Matrix (Fin 2) (Fin 2) ℂ) * spinorRotation (-η) = 1 := by
    rw [Matrix.mul_one, spinorRotation_mul_neg]
  have h3 := spinorRotation_conj_pauli3 η
  have hp1 := spinorRotation_conj_pauli1 η
  calc
    spinorRotation η * diracAlgebraicOperator α ε Vr Ur Wr * spinorRotation (-η)
      = ((α ^ 2 * Vr - ε : ℝ) : ℂ) •
          (spinorRotation η * (1 : Matrix (Fin 2) (Fin 2) ℂ) * spinorRotation (-η)) +
        ((1 + α ^ 2 * Ur : ℝ) : ℂ) • (spinorRotation η * pauli3 * spinorRotation (-η)) +
        ((α * Wr : ℝ) : ℂ) • (spinorRotation η * pauli1 * spinorRotation (-η)) := by
          simp only [diracAlgebraicOperator, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
            Matrix.smul_mul]
    _ = ((α ^ 2 * Vr - ε : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((1 + α ^ 2 * Ur : ℝ) : ℂ) • ((C : ℂ) • pauli3 - (S : ℂ) • pauli1) +
        ((α * Wr : ℝ) : ℂ) • ((S : ℂ) • pauli3 + (C : ℂ) • pauli1) := by
          rw [h1, h3, hp1]
    _ = Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => ((C + 2 * α ^ 2 * Vr - ε : ℝ) : ℂ)
        | 0, 1 => ((-S + α ^ 2 / S * (C * Vr - Ur) : ℝ) : ℂ)
        | 1, 0 => ((-S + α ^ 2 / S * (C * Vr - Ur) : ℝ) : ℂ)
        | 1, 1 => ((-C - ε : ℝ) : ℂ) := by
          have hCS : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 = 1 := by
            norm_cast
            exact Real.cos_sq_add_sin_sq (2 * η)
          have hS' : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
          ext i j
          fin_cases i <;> fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply_eq, Matrix.sub_apply, pauli3_apply, pauli1_apply, Matrix.of_apply,
              smul_eq_mul, mul_one, mul_zero, add_zero]
            dsimp only [Wr]
            push_cast
            field_simp [hS']
            ring
          · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.sub_apply, pauli3_apply,
              pauli1_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, zero_add]
            dsimp only [Wr]
            push_cast
            field_simp [hS']
            linear_combination -((α : ℂ) ^ 2 * (Ur : ℂ)) * hCS
          · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.sub_apply, pauli3_apply,
              pauli1_apply, Matrix.of_apply, smul_eq_mul, mul_one, mul_zero, zero_add]
            dsimp only [Wr]
            push_cast
            field_simp [hS']
            linear_combination -((α : ℂ) ^ 2 * (Ur : ℂ)) * hCS
          · simp only [Fin.mk_one, Fin.isValue, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply_eq, Matrix.sub_apply, pauli3_apply, pauli1_apply, Matrix.of_apply,
              smul_eq_mul, mul_one, mul_zero, add_zero]
            dsimp only [Wr]
            push_cast
            field_simp [hS']
            ring

/-! ### 2. First-Order Dirac Radial Systems (Eqs. 2.5 and 2.6) -/

/-- The first-order curved-spacetime radial Dirac system (Eq. 2.5) on `I`. -/
def IsDiracRadialSystem (α lam ε : ℝ) (V U Ar u v : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ v r ∧
    (1 + α ^ 2 * (V r + U r)) * u r -
      α * (deriv v r - lam / r * (1 + α ^ 2 * U r) * v r - Ar r * v r) = ε * u r ∧
    α * (deriv u r + lam / r * (1 + α ^ 2 * U r) * u r + Ar r * u r) +
      (-1 + α ^ 2 * (V r - U r)) * v r = ε * v r

theorem isDiracRadialSystem_def (α lam ε : ℝ) (V U Ar u v : ℝ → ℝ) (I : Set ℝ) :
    IsDiracRadialSystem α lam ε V U Ar u v I =
      (∀ r ∈ I, DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ v r ∧
        (1 + α ^ 2 * (V r + U r)) * u r -
          α * (deriv v r - lam / r * (1 + α ^ 2 * U r) * v r - Ar r * v r) = ε * u r ∧
        α * (deriv u r + lam / r * (1 + α ^ 2 * U r) * u r + Ar r * u r) +
          (-1 + α ^ 2 * (V r - U r)) * v r = ε * v r) := rfl

theorem isDiracRadialSystem_iff {α lam ε : ℝ} {V U Ar u v : ℝ → ℝ} {I : Set ℝ} :
    IsDiracRadialSystem α lam ε V U Ar u v I ↔
      ∀ r ∈ I, DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ v r ∧
        (1 + α ^ 2 * (V r + U r)) * u r -
          α * (deriv v r - lam / r * (1 + α ^ 2 * U r) * v r - Ar r * v r) = ε * u r ∧
        α * (deriv u r + lam / r * (1 + α ^ 2 * U r) * u r + Ar r * u r) +
          (-1 + α ^ 2 * (V r - U r)) * v r = ε * v r := Iff.rfl

/-- The $U'(\eta)$-rotated first-order radial Dirac system (Eq. 2.6) on `I`. -/
def IsRotatedDiracSystem (α η ε : ℝ) (V U ρ₁ ρ₂ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  let C := Real.cos (2 * η)
  let S := Real.sin (2 * η)
  ∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ ρ₂ r ∧
    (C + 2 * α ^ 2 * V r - ε) * ρ₁ r +
      (-S + α ^ 2 / S * (C * V r - U r)) * ρ₂ r - α * deriv ρ₂ r = 0 ∧
    (-S + α ^ 2 / S * (C * V r - U r)) * ρ₁ r + α * deriv ρ₁ r +
      (-C - ε) * ρ₂ r = 0

theorem isRotatedDiracSystem_def (α η ε : ℝ) (V U ρ₁ ρ₂ : ℝ → ℝ) (I : Set ℝ) :
    IsRotatedDiracSystem α η ε V U ρ₁ ρ₂ I =
      (∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ ρ₂ r ∧
        (Real.cos (2 * η) + 2 * α ^ 2 * V r - ε) * ρ₁ r +
          (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
            (Real.cos (2 * η) * V r - U r)) * ρ₂ r - α * deriv ρ₂ r = 0 ∧
        (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
          (Real.cos (2 * η) * V r - U r)) * ρ₁ r + α * deriv ρ₁ r +
          (-Real.cos (2 * η) - ε) * ρ₂ r = 0) := rfl

theorem isRotatedDiracSystem_iff {α η ε : ℝ} {V U ρ₁ ρ₂ : ℝ → ℝ} {I : Set ℝ} :
    IsRotatedDiracSystem α η ε V U ρ₁ ρ₂ I ↔
      ∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ ρ₂ r ∧
        (Real.cos (2 * η) + 2 * α ^ 2 * V r - ε) * ρ₁ r +
          (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
            (Real.cos (2 * η) * V r - U r)) * ρ₂ r - α * deriv ρ₂ r = 0 ∧
        (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
          (Real.cos (2 * η) * V r - U r)) * ρ₁ r + α * deriv ρ₁ r +
          (-Real.cos (2 * η) - ε) * ρ₂ r = 0 := Iff.rfl

private lemma rotatedSpinor_inverse (η : ℝ) (u v : ℝ → ℝ) (r : ℝ) :
    let ρ₁ := fun x ↦ (rotatedSpinorComponents η u v x).1
    let ρ₂ := fun x ↦ (rotatedSpinorComponents η u v x).2
    u r = Real.cos η * ρ₁ r - Real.sin η * ρ₂ r ∧
      v r = Real.sin η * ρ₁ r + Real.cos η * ρ₂ r := by
  have hcs : Real.cos η ^ 2 + Real.sin η ^ 2 = 1 := Real.cos_sq_add_sin_sq η
  constructor <;> simp only [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd]
  · linear_combination -u r * hcs
  · linear_combination -v r * hcs

private lemma rotatedSpinor_differentiableAt_iff (η : ℝ) (u v : ℝ → ℝ) (r : ℝ) :
    (DifferentiableAt ℝ u r ∧ DifferentiableAt ℝ v r) ↔
      (DifferentiableAt ℝ (fun x ↦ (rotatedSpinorComponents η u v x).1) r ∧
        DifferentiableAt ℝ (fun x ↦ (rotatedSpinorComponents η u v x).2) r) := by
  constructor
  · rintro ⟨hu, hv⟩
    simp only [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd]
    exact ⟨by fun_prop, by fun_prop⟩
  · rintro ⟨h1, h2⟩
    have h1' : DifferentiableAt ℝ
        (fun x ↦ Real.cos η * (rotatedSpinorComponents η u v x).1 -
          Real.sin η * (rotatedSpinorComponents η u v x).2) r :=
      (h1.const_mul _).fun_sub (h2.const_mul _)
    have h2' : DifferentiableAt ℝ
        (fun x ↦ Real.sin η * (rotatedSpinorComponents η u v x).1 +
          Real.cos η * (rotatedSpinorComponents η u v x).2) r :=
      (h1.const_mul _).fun_add (h2.const_mul _)
    exact ⟨h1'.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ (rotatedSpinor_inverse η u v x).1),
      h2'.congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ (rotatedSpinor_inverse η u v x).2)⟩

private lemma rotatedSpinor_deriv_eq (η : ℝ) {u v : ℝ → ℝ} {r : ℝ}
    (hu : DifferentiableAt ℝ u r) (hv : DifferentiableAt ℝ v r) :
    let ρ₁ := fun x ↦ (rotatedSpinorComponents η u v x).1
    let ρ₂ := fun x ↦ (rotatedSpinorComponents η u v x).2
    deriv ρ₁ r = Real.cos η * deriv u r + Real.sin η * deriv v r ∧
      deriv ρ₂ r = -Real.sin η * deriv u r + Real.cos η * deriv v r := by
  intro ρ₁ ρ₂
  have hd1 : HasDerivAt ρ₁ (Real.cos η * deriv u r + Real.sin η * deriv v r) r :=
    (hu.hasDerivAt.const_mul _).fun_add (hv.hasDerivAt.const_mul _)
  have hd2 : HasDerivAt ρ₂ (-Real.sin η * deriv u r + Real.cos η * deriv v r) r :=
    (hu.hasDerivAt.const_mul (-Real.sin η)).fun_add (hv.hasDerivAt.const_mul (Real.cos η))
  exact ⟨hd1.deriv, hd2.deriv⟩

private lemma vec2_zero_iff (a b : ℝ) :
    (![(a : ℂ), (b : ℂ)] = 0) ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact ⟨Complex.ofReal_eq_zero.mp h0, Complex.ofReal_eq_zero.mp h1⟩
  · rintro ⟨rfl, rfl⟩
    ext i
    fin_cases i <;> simp

private lemma spinorRotation_mulVec_eq_zero_iff (η : ℝ) (w : Fin 2 → ℂ) :
    (spinorRotation η).mulVec w = 0 ↔ w = 0 := by
  constructor
  · intro h
    calc w = (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec w := (Matrix.one_mulVec w).symm
      _ = (spinorRotation (-η) * spinorRotation η).mulVec w := by rw [spinorRotation_neg_mul]
      _ = (spinorRotation (-η)).mulVec ((spinorRotation η).mulVec w) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h, Matrix.mulVec_zero]
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- Equivalence between Eq. (2.5) and Eq. (2.6) via the spinor rotation
$(\rho_1, \rho_2)^T = U'(\eta)(u, v)^T$ and the radial vector potential `diracVectorPotential`. -/
theorem isDiracRadialSystem_iff_isRotatedDiracSystem (α η lam ε : ℝ) (V U u v : ℝ → ℝ)
    (I : Set ℝ) (hC : Real.cos (2 * η) ≠ 0) (hS : Real.sin (2 * η) ≠ 0) :
    let ρ₁ := fun r ↦ (rotatedSpinorComponents η u v r).1
    let ρ₂ := fun r ↦ (rotatedSpinorComponents η u v r).2
    IsDiracRadialSystem α lam ε V U (diracVectorPotential α η lam V U) u v I ↔
      IsRotatedDiracSystem α η ε V U ρ₁ ρ₂ I := by
  intro ρ₁ ρ₂
  have hpoint : ∀ r : ℝ,
      DifferentiableAt ℝ u r → DifferentiableAt ℝ v r →
      (let Wr := α / Real.sin (2 * η) * (V r - Real.cos (2 * η) * U r)
       let lhsUV : Fin 2 → ℂ :=
         (diracAlgebraicOperator α ε (V r) (U r) Wr).mulVec ![(u r : ℂ), (v r : ℂ)] +
           (-((α : ℂ))) • ((Complex.I • pauli2).mulVec
             ![((deriv u r : ℝ) : ℂ), ((deriv v r : ℝ) : ℂ)])
       let lhsRot : Fin 2 → ℂ :=
         ![(((Real.cos (2 * η) + 2 * α ^ 2 * V r - ε) * ρ₁ r +
               (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
                 (Real.cos (2 * η) * V r - U r)) * ρ₂ r - α * deriv ρ₂ r : ℝ) : ℂ),
           (((-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
               (Real.cos (2 * η) * V r - U r)) * ρ₁ r + α * deriv ρ₁ r +
               (-Real.cos (2 * η) - ε) * ρ₂ r : ℝ) : ℂ)]
       (spinorRotation η).mulVec lhsUV = lhsRot) := by
    intro r hu hv Wr lhsUV lhsRot
    rcases rotatedSpinor_deriv_eq η hu hv with ⟨hd1, hd2⟩
    have hrotUV : (spinorRotation η).mulVec ![(u r : ℂ), (v r : ℂ)] =
        ![(ρ₁ r : ℂ), (ρ₂ r : ℂ)] :=
      (rotatedSpinorComponents_eq_mulVec η u v r).symm
    have hrotUV' : (spinorRotation η).mulVec
        ![((deriv u r : ℝ) : ℂ), ((deriv v r : ℝ) : ℂ)] =
        ![((deriv ρ₁ r : ℝ) : ℂ), ((deriv ρ₂ r : ℝ) : ℂ)] := by
      have htmp := (rotatedSpinorComponents_eq_mulVec η (deriv u) (deriv v) r).symm
      rw [rotatedSpinorComponents_fst, rotatedSpinorComponents_snd] at htmp
      rw [htmp, ← hd1, ← hd2]
    have hA : (spinorRotation η).mulVec
        ((diracAlgebraicOperator α ε (V r) (U r) Wr).mulVec ![(u r : ℂ), (v r : ℂ)]) =
        (spinorRotation η * diracAlgebraicOperator α ε (V r) (U r) Wr *
          spinorRotation (-η)).mulVec ![(ρ₁ r : ℂ), (ρ₂ r : ℂ)] := by
      rw [Matrix.mulVec_mulVec]
      calc (spinorRotation η * diracAlgebraicOperator α ε (V r) (U r) Wr).mulVec
              ![(u r : ℂ), (v r : ℂ)]
          = (spinorRotation η * diracAlgebraicOperator α ε (V r) (U r) Wr *
              (spinorRotation (-η) * spinorRotation η)).mulVec ![(u r : ℂ), (v r : ℂ)] := by
                rw [spinorRotation_neg_mul, Matrix.mul_one]
        _ = ((spinorRotation η * diracAlgebraicOperator α ε (V r) (U r) Wr *
              spinorRotation (-η)) * spinorRotation η).mulVec ![(u r : ℂ), (v r : ℂ)] := by
                simp only [Matrix.mul_assoc]
        _ = (spinorRotation η * diracAlgebraicOperator α ε (V r) (U r) Wr *
              spinorRotation (-η)).mulVec ![(ρ₁ r : ℂ), (ρ₂ r : ℂ)] := by
                rw [← Matrix.mulVec_mulVec, hrotUV]
    have hD : (spinorRotation η).mulVec
        ((-((α : ℂ))) • ((Complex.I • pauli2).mulVec
          ![((deriv u r : ℝ) : ℂ), ((deriv v r : ℝ) : ℂ)])) =
        (-((α : ℂ))) • ((Complex.I • pauli2).mulVec
          ![((deriv ρ₁ r : ℝ) : ℂ), ((deriv ρ₂ r : ℝ) : ℂ)]) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hP2 : spinorRotation η * (Complex.I • pauli2) =
          (Complex.I • pauli2) * spinorRotation η := by
        calc spinorRotation η * (Complex.I • pauli2)
            = (Complex.I : ℂ) • (spinorRotation η * pauli2) := Matrix.mul_smul _ _ _
          _ = (Complex.I : ℂ) • (spinorRotation η * pauli2 *
                (spinorRotation (-η) * spinorRotation η)) := by
              rw [spinorRotation_neg_mul, Matrix.mul_one]
          _ = (Complex.I : ℂ) • ((spinorRotation η * pauli2 * spinorRotation (-η)) *
                spinorRotation η) := by simp only [Matrix.mul_assoc]
          _ = (Complex.I : ℂ) • (pauli2 * spinorRotation η) := by
              rw [spinorRotation_conj_pauli2]
          _ = (Complex.I • pauli2) * spinorRotation η := (Matrix.smul_mul _ _ _).symm
      rw [hP2, ← Matrix.mulVec_mulVec, hrotUV']
    have hconj := spinorRotation_conj_diracAlgebraicOperator α η ε (V r) (U r) hS
    dsimp only [lhsUV]
    rw [Matrix.mulVec_add, hA, hD]
    dsimp only [Wr] at hconj ⊢
    rw [hconj]
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply, pauli2_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, lhsRot]
    · push_cast; norm_num [Complex.I_sq]; ring
    · push_cast; norm_num [Complex.I_sq]; ring
  have hUV_apply : ∀ (Vr Ur Wr u_val v_val u'_val v'_val : ℝ),
      (diracAlgebraicOperator α ε Vr Ur Wr).mulVec ![(u_val : ℂ), (v_val : ℂ)] +
          (-((α : ℂ))) • ((Complex.I • pauli2).mulVec ![(u'_val : ℂ), (v'_val : ℂ)]) =
        ![(((1 + α ^ 2 * (Vr + Ur)) * u_val - α * (v'_val - Wr * v_val) -
              ε * u_val : ℝ) : ℂ),
          ((α * (u'_val + Wr * u_val) + (-1 + α ^ 2 * (Vr - Ur)) * v_val -
              ε * v_val : ℝ) : ℂ)] := by
    intro Vr Ur Wr u_val v_val u'_val v'_val
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, diracAlgebraicOperator, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), pauli3_apply, pauli1_apply,
        pauli2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
        zero_add]
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, diracAlgebraicOperator, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), pauli3_apply, pauli1_apply,
        pauli2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
        zero_add]
      push_cast; ring_nf; simp only [Complex.I_sq]; ring
  simp only [isDiracRadialSystem_iff, isRotatedDiracSystem_iff]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · rcases h r hr with ⟨hu, hv, he1, he2⟩
    rcases (rotatedSpinor_differentiableAt_iff η u v r).mp ⟨hu, hv⟩ with ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    have hA := diracVectorPotential_eq α η lam V U r hC hS
    rw [hA] at he1 he2
    have hUV : ((diracAlgebraicOperator α ε (V r) (U r)
        (α / Real.sin (2 * η) * (V r - Real.cos (2 * η) * U r))).mulVec ![(u r : ℂ), (v r : ℂ)] +
        (-((α : ℂ))) • ((Complex.I • pauli2).mulVec
          ![((deriv u r : ℝ) : ℂ), ((deriv v r : ℝ) : ℂ)])) = 0 := by
      rw [hUV_apply, vec2_zero_iff]
      exact ⟨by linear_combination he1, by linear_combination he2⟩
    have hrot0 := (spinorRotation_mulVec_eq_zero_iff η _).mpr hUV
    rw [hpoint r hu hv] at hrot0
    exact (vec2_zero_iff _ _).mp hrot0
  · rcases h r hr with ⟨h1, h2, hr1, hr2⟩
    rcases (rotatedSpinor_differentiableAt_iff η u v r).mpr ⟨h1, h2⟩ with ⟨hu, hv⟩
    refine ⟨hu, hv, ?_⟩
    have hrot0 :
        ![(((Real.cos (2 * η) + 2 * α ^ 2 * V r - ε) * ρ₁ r +
              (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
                (Real.cos (2 * η) * V r - U r)) * ρ₂ r - α * deriv ρ₂ r : ℝ) : ℂ),
          (((-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
              (Real.cos (2 * η) * V r - U r)) * ρ₁ r + α * deriv ρ₁ r +
              (-Real.cos (2 * η) - ε) * ρ₂ r : ℝ) : ℂ)] = 0 :=
      (vec2_zero_iff _ _).mpr ⟨hr1, hr2⟩
    rw [← hpoint r hu hv, spinorRotation_mulVec_eq_zero_iff, hUV_apply, vec2_zero_iff] at hrot0
    have hA := diracVectorPotential_eq α η lam V U r hC hS
    rw [hA]
    exact ⟨by linear_combination hrot0.1, by linear_combination hrot0.2⟩

/-! ### 3. Second-Order Decoupling (Eqs. 2.8, 2.9, and 2.10) -/

/-- Recovery formula (Eq. 2.9) for the lower rotated radial component $\rho_2(r)$ in terms of
$\rho_1(r)$, $\rho_1'(r)$, and the potentials $V(r), U(r)$. -/
def secondComponentFromFirst (α η ε : ℝ) (V U ρ₁ : ℝ → ℝ) (r : ℝ) : ℝ :=
  α / (Real.cos (2 * η) + ε) *
    ((-Real.sin (2 * η) / α +
      α / Real.sin (2 * η) * (Real.cos (2 * η) * V r - U r)) * ρ₁ r + deriv ρ₁ r)

theorem secondComponentFromFirst_def (α η ε : ℝ) (V U ρ₁ : ℝ → ℝ) (r : ℝ) :
    secondComponentFromFirst α η ε V U ρ₁ r =
      α / (Real.cos (2 * η) + ε) *
        ((-Real.sin (2 * η) / α +
          α / Real.sin (2 * η) * (Real.cos (2 * η) * V r - U r)) * ρ₁ r + deriv ρ₁ r) := rfl

@[simp]
theorem secondComponentFromFirst_apply (α η ε : ℝ) (V U ρ₁ : ℝ → ℝ) (r : ℝ) :
    secondComponentFromFirst α η ε V U ρ₁ r =
      α / (Real.cos (2 * η) + ε) *
        ((-Real.sin (2 * η) / α +
          α / Real.sin (2 * η) * (Real.cos (2 * η) * V r - U r)) * ρ₁ r + deriv ρ₁ r) := rfl

/-- Decoupled second-order curved-spacetime Dirac equation (Eq. 2.8) for
$\rho_1$ on `I`. -/
def IsSecondOrderDiracEq (α η ε : ℝ) (V U ρ₁ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  let C := Real.cos (2 * η)
  let S := Real.sin (2 * η)
  ∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
    DifferentiableAt ℝ V r ∧ DifferentiableAt ℝ U r ∧
    deriv (deriv ρ₁) r +
      α / S * (C * deriv V r - deriv U r) * ρ₁ r -
      2 * (U r + ε * V r) * ρ₁ r -
      α ^ 2 / S ^ 2 * (C * V r - U r) ^ 2 * ρ₁ r +
      (ε ^ 2 - 1) / α ^ 2 * ρ₁ r = 0

theorem isSecondOrderDiracEq_def (α η ε : ℝ) (V U ρ₁ : ℝ → ℝ) (I : Set ℝ) :
    IsSecondOrderDiracEq α η ε V U ρ₁ I =
      (∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
        DifferentiableAt ℝ V r ∧ DifferentiableAt ℝ U r ∧
        deriv (deriv ρ₁) r +
          α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r -
          2 * (U r + ε * V r) * ρ₁ r -
          α ^ 2 / Real.sin (2 * η) ^ 2 * (Real.cos (2 * η) * V r - U r) ^ 2 * ρ₁ r +
          (ε ^ 2 - 1) / α ^ 2 * ρ₁ r = 0) := rfl

theorem isSecondOrderDiracEq_iff {α η ε : ℝ} {V U ρ₁ : ℝ → ℝ} {I : Set ℝ} :
    IsSecondOrderDiracEq α η ε V U ρ₁ I ↔
      ∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
        DifferentiableAt ℝ V r ∧ DifferentiableAt ℝ U r ∧
        deriv (deriv ρ₁) r +
          α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r -
          2 * (U r + ε * V r) * ρ₁ r -
          α ^ 2 / Real.sin (2 * η) ^ 2 * (Real.cos (2 * η) * V r - U r) ^ 2 * ρ₁ r +
          (ε ^ 2 - 1) / α ^ 2 * ρ₁ r = 0 := Iff.rfl

private lemma hasDerivAt_secondComponentFromFirst {α η ε : ℝ} {V U ρ₁ : ℝ → ℝ} {r : ℝ}
    (hρ₁ : DifferentiableAt ℝ ρ₁ r) (hdρ₁ : DifferentiableAt ℝ (deriv ρ₁) r)
    (hV : DifferentiableAt ℝ V r) (hU : DifferentiableAt ℝ U r) :
    let C := Real.cos (2 * η)
    let S := Real.sin (2 * η)
    let W := fun x ↦ -S / α + α / S * (C * V x - U x)
    HasDerivAt (secondComponentFromFirst α η ε V U ρ₁)
      (α / (C + ε) * (α / S * (C * deriv V r - deriv U r) * ρ₁ r + W r * deriv ρ₁ r +
        deriv (deriv ρ₁) r)) r := by
  intro C S W
  have hW : HasDerivAt W (α / S * (C * deriv V r - deriv U r)) r := by
    have hVU : HasDerivAt (fun x ↦ C * V x - U x) (C * deriv V r - deriv U r) r :=
      (hV.hasDerivAt.const_mul C).fun_sub hU.hasDerivAt
    exact ((hasDerivAt_const r (-S / α)).fun_add (hVU.const_mul (α / S))).congr_deriv (by ring)
  have hprod : HasDerivAt (fun x ↦ W x * ρ₁ x + deriv ρ₁ x)
      (α / S * (C * deriv V r - deriv U r) * ρ₁ r + W r * deriv ρ₁ r + deriv (deriv ρ₁) r) r :=
    (hW.fun_mul hρ₁.hasDerivAt).fun_add hdρ₁.hasDerivAt
  exact (hprod.const_mul (α / (C + ε))).congr_deriv (by ring)

/-- Decoupling equivalence between the first-order rotated Dirac system (Eq. 2.6) and the
pair of Eq. (2.8) and Eq. (2.9) on any open set `I`. -/
theorem isRotatedDiracSystem_iff_secondOrderDiracEq (α η ε : ℝ) (V U ρ₁ ρ₂ : ℝ → ℝ)
    {I : Set ℝ} (hI : IsOpen I) (hα : α ≠ 0) (hS : Real.sin (2 * η) ≠ 0)
    (hCε : Real.cos (2 * η) + ε ≠ 0)
    (hVU : ∀ r ∈ I, DifferentiableAt ℝ V r ∧ DifferentiableAt ℝ U r) :
    IsRotatedDiracSystem α η ε V U ρ₁ ρ₂ I ↔
      IsSecondOrderDiracEq α η ε V U ρ₁ I ∧
        ∀ r ∈ I, ρ₂ r = secondComponentFromFirst α η ε V U ρ₁ r := by
  let W : ℝ → ℝ := fun x ↦ -Real.sin (2 * η) / α +
    α / Real.sin (2 * η) * (Real.cos (2 * η) * V x - U x)
  have hCS : Real.cos (2 * η) ^ 2 + Real.sin (2 * η) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * η)
  have hrow2_iff : ∀ r, ((-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
        (Real.cos (2 * η) * V r - U r)) * ρ₁ r + α * deriv ρ₁ r +
      (-Real.cos (2 * η) - ε) * ρ₂ r = 0) ↔
      ρ₂ r = secondComponentFromFirst α η ε V U ρ₁ r := by
    intro r
    simp only [secondComponentFromFirst_apply]
    constructor <;> intro h
    · field_simp [hα, hCε, hS] at h ⊢
      linear_combination -h
    · field_simp [hα, hCε, hS] at h ⊢
      linear_combination -h
  have halg : ∀ r, ∀ dρ₂ : ℝ,
      ρ₂ r = secondComponentFromFirst α η ε V U ρ₁ r →
      dρ₂ = α / (Real.cos (2 * η) + ε) *
        (α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r +
          W r * deriv ρ₁ r + deriv (deriv ρ₁) r) →
      (((Real.cos (2 * η) + 2 * α ^ 2 * V r - ε) * ρ₁ r +
          (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
            (Real.cos (2 * η) * V r - U r)) * ρ₂ r - α * dρ₂ = 0) ↔
        (deriv (deriv ρ₁) r +
          α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r -
          2 * (U r + ε * V r) * ρ₁ r -
          α ^ 2 / Real.sin (2 * η) ^ 2 * (Real.cos (2 * η) * V r - U r) ^ 2 * ρ₁ r +
          (ε ^ 2 - 1) / α ^ 2 * ρ₁ r = 0)) := by
    intro r dρ₂ h2 hd2
    rw [h2, hd2]
    simp only [secondComponentFromFirst_apply, W]
    have hcoeff : α ^ 2 * (deriv (deriv ρ₁) r +
        α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r -
        2 * (U r + ε * V r) * ρ₁ r -
        α ^ 2 / Real.sin (2 * η) ^ 2 * (Real.cos (2 * η) * V r - U r) ^ 2 * ρ₁ r +
        (ε ^ 2 - 1) / α ^ 2 * ρ₁ r) =
      -(Real.cos (2 * η) + ε) * ((Real.cos (2 * η) + 2 * α ^ 2 * V r - ε) * ρ₁ r +
        (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
          (Real.cos (2 * η) * V r - U r)) *
          (α / (Real.cos (2 * η) + ε) *
            ((-Real.sin (2 * η) / α + α / Real.sin (2 * η) *
              (Real.cos (2 * η) * V r - U r)) * ρ₁ r + deriv ρ₁ r)) -
        α * (α / (Real.cos (2 * η) + ε) *
          (α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r +
            (-Real.sin (2 * η) / α + α / Real.sin (2 * η) *
              (Real.cos (2 * η) * V r - U r)) * deriv ρ₁ r + deriv (deriv ρ₁) r))) := by
      field_simp [hα, hCε, hS]
      linear_combination Real.sin (2 * η) ^ 2 * ρ₁ r * hCS
    constructor <;> intro h
    · have hzero : α ^ 2 * (deriv (deriv ρ₁) r +
          α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r -
          2 * (U r + ε * V r) * ρ₁ r -
          α ^ 2 / Real.sin (2 * η) ^ 2 * (Real.cos (2 * η) * V r - U r) ^ 2 * ρ₁ r +
          (ε ^ 2 - 1) / α ^ 2 * ρ₁ r) = 0 := by
        rw [hcoeff, h, mul_zero]
      exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hα)
    · have hzero : -(Real.cos (2 * η) + ε) *
          ((Real.cos (2 * η) + 2 * α ^ 2 * V r - ε) * ρ₁ r +
            (-Real.sin (2 * η) + α ^ 2 / Real.sin (2 * η) *
              (Real.cos (2 * η) * V r - U r)) *
              (α / (Real.cos (2 * η) + ε) *
                ((-Real.sin (2 * η) / α + α / Real.sin (2 * η) *
                  (Real.cos (2 * η) * V r - U r)) * ρ₁ r + deriv ρ₁ r)) -
            α * (α / (Real.cos (2 * η) + ε) *
              (α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r +
                (-Real.sin (2 * η) / α + α / Real.sin (2 * η) *
                  (Real.cos (2 * η) * V r - U r)) * deriv ρ₁ r +
                deriv (deriv ρ₁) r))) = 0 := by
        rw [← hcoeff, h, mul_zero]
      exact (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr hCε)
  simp only [isRotatedDiracSystem_iff, isSecondOrderDiracEq_iff]
  constructor
  · intro h
    have hρ₂ : ∀ r ∈ I, ρ₂ r = secondComponentFromFirst α η ε V U ρ₁ r :=
      fun r hr ↦ (hrow2_iff r).mp (h r hr).2.2.2
    refine ⟨fun r hr ↦ ?_, hρ₂⟩
    rcases h r hr with ⟨h1, h2, hr1, _⟩
    rcases hVU r hr with ⟨hV, hU⟩
    have hdρ₁_eq : deriv ρ₁ =ᶠ[𝓝 r]
        fun x ↦ (Real.cos (2 * η) + ε) / α * ρ₂ x - W x * ρ₁ x := by
      filter_upwards [hI.mem_nhds hr] with x hx
      have hx2 := (h x hx).2.2.2
      dsimp only [W]
      field_simp [hα, hS] at hx2 ⊢
      linear_combination hx2
    have hW_diff : DifferentiableAt ℝ W r := by
      have hVU_diff : DifferentiableAt ℝ (fun x ↦ Real.cos (2 * η) * V x - U x) r :=
        (hV.const_mul (Real.cos (2 * η))).fun_sub hU
      exact (differentiableAt_const _).fun_add (hVU_diff.const_mul _)
    have hdρ₁_diff : DifferentiableAt ℝ (deriv ρ₁) r :=
      ((h2.const_mul _).fun_sub (hW_diff.fun_mul h1)).congr_of_eventuallyEq hdρ₁_eq
    have hρ₂_eq : ρ₂ =ᶠ[𝓝 r] secondComponentFromFirst α η ε V U ρ₁ := by
      filter_upwards [hI.mem_nhds hr] with x hx
      exact hρ₂ x hx
    have hd2 : HasDerivAt (secondComponentFromFirst α η ε V U ρ₁)
        (α / (Real.cos (2 * η) + ε) *
          (α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r +
            W r * deriv ρ₁ r + deriv (deriv ρ₁) r)) r :=
      hasDerivAt_secondComponentFromFirst h1 hdρ₁_diff hV hU
    have hdρ₂ : deriv ρ₂ r = α / (Real.cos (2 * η) + ε) *
        (α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r +
          W r * deriv ρ₁ r + deriv (deriv ρ₁) r) := by
      rw [hρ₂_eq.deriv_eq]
      exact hd2.deriv
    exact ⟨h1, hdρ₁_diff, hV, hU, (halg r (deriv ρ₂ r) (hρ₂ r hr) hdρ₂).mp hr1⟩
  · rintro ⟨hso, hρ₂⟩ r hr
    rcases hso r hr with ⟨h1, hd1, hV, hU, heq⟩
    have hρ₂_eq : ρ₂ =ᶠ[𝓝 r] secondComponentFromFirst α η ε V U ρ₁ := by
      filter_upwards [hI.mem_nhds hr] with x hx
      exact hρ₂ x hx
    have hd2 : HasDerivAt (secondComponentFromFirst α η ε V U ρ₁)
        (α / (Real.cos (2 * η) + ε) *
          (α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r +
            W r * deriv ρ₁ r + deriv (deriv ρ₁) r)) r :=
      hasDerivAt_secondComponentFromFirst h1 hd1 hV hU
    have h2 : DifferentiableAt ℝ ρ₂ r :=
      hd2.differentiableAt.congr_of_eventuallyEq hρ₂_eq
    have hdρ₂ : deriv ρ₂ r = α / (Real.cos (2 * η) + ε) *
        (α / Real.sin (2 * η) * (Real.cos (2 * η) * deriv V r - deriv U r) * ρ₁ r +
          W r * deriv ρ₁ r + deriv (deriv ρ₁) r) := by
      rw [hρ₂_eq.deriv_eq]
      exact hd2.deriv
    exact ⟨h1, h2, (halg r (deriv ρ₂ r) (hρ₂ r hr) hdρ₂).mpr heq, (hrow2_iff r).mpr (hρ₂ r hr)⟩

/-- Reduced second-order curved-spacetime Dirac equation (Eq. 2.10) for
proportional potentials $V(r) = a z(r)$ and $U(r) = b z(r)$ on `I`. -/
def IsReducedDiracEq (α η ε a b : ℝ) (z ρ₁ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  let C := Real.cos (2 * η)
  let S := Real.sin (2 * η)
  ∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
    DifferentiableAt ℝ z r ∧
    deriv (deriv ρ₁) r +
      α / S * (a * C - b) * deriv z r * ρ₁ r -
      2 * (b + ε * a) * z r * ρ₁ r -
      α ^ 2 / S ^ 2 * (a * C - b) ^ 2 * z r ^ 2 * ρ₁ r +
      (ε ^ 2 - 1) / α ^ 2 * ρ₁ r = 0

theorem isReducedDiracEq_def (α η ε a b : ℝ) (z ρ₁ : ℝ → ℝ) (I : Set ℝ) :
    IsReducedDiracEq α η ε a b z ρ₁ I =
      (∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
        DifferentiableAt ℝ z r ∧
        deriv (deriv ρ₁) r +
          α / Real.sin (2 * η) * (a * Real.cos (2 * η) - b) * deriv z r * ρ₁ r -
          2 * (b + ε * a) * z r * ρ₁ r -
          α ^ 2 / Real.sin (2 * η) ^ 2 * (a * Real.cos (2 * η) - b) ^ 2 * z r ^ 2 * ρ₁ r +
          (ε ^ 2 - 1) / α ^ 2 * ρ₁ r = 0) := rfl

theorem isReducedDiracEq_iff {α η ε a b : ℝ} {z ρ₁ : ℝ → ℝ} {I : Set ℝ} :
    IsReducedDiracEq α η ε a b z ρ₁ I ↔
      ∀ r ∈ I, DifferentiableAt ℝ ρ₁ r ∧ DifferentiableAt ℝ (deriv ρ₁) r ∧
        DifferentiableAt ℝ z r ∧
        deriv (deriv ρ₁) r +
          α / Real.sin (2 * η) * (a * Real.cos (2 * η) - b) * deriv z r * ρ₁ r -
          2 * (b + ε * a) * z r * ρ₁ r -
          α ^ 2 / Real.sin (2 * η) ^ 2 * (a * Real.cos (2 * η) - b) ^ 2 * z r ^ 2 * ρ₁ r +
          (ε ^ 2 - 1) / α ^ 2 * ρ₁ r = 0 := Iff.rfl

/-- Specialization of Eq. (2.8) to $V = a z$, $U = b z$ gives Eq. (2.10). -/
theorem isSecondOrderDiracEq_smul_iff_isReducedDiracEq (α η ε a b : ℝ) (z ρ₁ : ℝ → ℝ)
    (I : Set ℝ) (hz : ∀ r ∈ I, DifferentiableAt ℝ z r) :
    IsSecondOrderDiracEq α η ε (fun r ↦ a * z r) (fun r ↦ b * z r) ρ₁ I ↔
      IsReducedDiracEq α η ε a b z ρ₁ I := by
  simp only [isSecondOrderDiracEq_iff, isReducedDiracEq_iff]
  constructor
  · intro h r hr
    rcases h r hr with ⟨h1, hd1, _, _, heq⟩
    have hz' := hz r hr
    refine ⟨h1, hd1, hz', ?_⟩
    rw [deriv_const_mul a hz', deriv_const_mul b hz'] at heq
    convert heq using 1
    ring
  · intro h r hr
    rcases h r hr with ⟨h1, hd1, hz', heq⟩
    refine ⟨h1, hd1, hz'.const_mul a, hz'.const_mul b, ?_⟩
    rw [deriv_const_mul a hz', deriv_const_mul b hz']
    convert heq using 1
    ring

/-- End-to-end equivalence from the first-order curved-spacetime radial Dirac system (Eq. 2.5)
with $V = a z$, $U = b z$ to the reduced second-order ODE (Eq. 2.10) plus Eq. (2.9) on any open
set `I`. -/
theorem isDiracRadialSystem_iff_isReducedDiracEq (α η lam ε a b : ℝ) (z u v : ℝ → ℝ)
    {I : Set ℝ} (hI : IsOpen I) (hα : α ≠ 0) (hC : Real.cos (2 * η) ≠ 0)
    (hS : Real.sin (2 * η) ≠ 0) (hCε : Real.cos (2 * η) + ε ≠ 0)
    (hz : ∀ r ∈ I, DifferentiableAt ℝ z r) :
    let V := fun r ↦ a * z r
    let U := fun r ↦ b * z r
    let ρ₁ := fun r ↦ (rotatedSpinorComponents η u v r).1
    let ρ₂ := fun r ↦ (rotatedSpinorComponents η u v r).2
    IsDiracRadialSystem α lam ε V U (diracVectorPotential α η lam V U) u v I ↔
      IsReducedDiracEq α η ε a b z ρ₁ I ∧
        ∀ r ∈ I, ρ₂ r = secondComponentFromFirst α η ε V U ρ₁ r := by
  intro V U ρ₁ ρ₂
  have h1 := isDiracRadialSystem_iff_isRotatedDiracSystem α η lam ε V U u v I hC hS
  have hVU : ∀ r ∈ I, DifferentiableAt ℝ V r ∧ DifferentiableAt ℝ U r :=
    fun r hr ↦ ⟨(hz r hr).const_mul a, (hz r hr).const_mul b⟩
  have h2 := isRotatedDiracSystem_iff_secondOrderDiracEq α η ε V U ρ₁ ρ₂ hI hα hS hCε hVU
  have h3 := isSecondOrderDiracEq_smul_iff_isReducedDiracEq α η ε a b z ρ₁ I hz
  exact h1.trans (h2.trans (and_congr_left fun _ ↦ h3))

/-! ### 4. Direct Coulomb ODE Consistency Bridge ($v = w = 0$) -/

/-- Direct ODE verification for the pure Coulomb potential $z(r) = u / r$ (Section 3.4):
$\rho_1(r) = r^\delta e^{\lambda r}$ solves Eq. (2.10) on $(0, \infty)$ whenever the indicial,
exponential, and energy-coupling relations hold. -/
theorem isReducedDiracEq_coulomb (α η ε a b u δ lam : ℝ)
    (hα : α ≠ 0) (hS : Real.sin (2 * η) ≠ 0)
    (hlam : lam ^ 2 + (ε ^ 2 - 1) / α ^ 2 = 0)
    (hδ : δ * (δ - 1) - α / Real.sin (2 * η) * (a * Real.cos (2 * η) - b) * u -
      α ^ 2 / Real.sin (2 * η) ^ 2 * (a * Real.cos (2 * η) - b) ^ 2 * u ^ 2 = 0)
    (hcoup : 2 * δ * lam - 2 * (b + ε * a) * u = 0) :
    IsReducedDiracEq α η ε a b (fun r ↦ u / r)
      (fun r ↦ r ^ δ * Real.exp (lam * r)) (Set.Ioi 0) := by
  set z : ℝ → ℝ := fun r ↦ u / r
  set ρ₁ : ℝ → ℝ := fun r ↦ r ^ δ * Real.exp (lam * r)
  have hfirst : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivAt ρ₁ ((δ / r + lam) * ρ₁ r) r := by
    intro r hr
    have hr0 : r ≠ 0 := hr.ne'
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ δ) (δ * r ^ (δ - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr0)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (lam * x)) (lam * Real.exp (lam * r)) r := by
      have hl : HasDerivAt (fun x : ℝ ↦ lam * x) lam r := by
        simpa using (hasDerivAt_id r).const_mul lam
      simpa [mul_comm] using hl.exp
    refine (hrpow.fun_mul hexp).congr_deriv ?_
    have hpow_sub : r ^ (δ - 1) = r ^ δ / r := by
      rw [Real.rpow_sub hr δ 1, Real.rpow_one]
    rw [hpow_sub]
    dsimp only [ρ₁]
    field_simp [hr0]
  intro r hr
  have hr0 : r ∈ Set.Ioi (0 : ℝ) := hr
  have hne : r ≠ 0 := hr0.ne'
  have hz_deriv : HasDerivAt z (-u / r ^ 2) r := by
    have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hne
    have hfn : (fun x : ℝ ↦ u * x⁻¹) = z := by
      funext x
      simp [z, div_eq_mul_inv]
    rw [← hfn]
    refine (hinv.const_mul u).congr_deriv ?_
    field_simp [hne]
  have h1 : DifferentiableAt ℝ ρ₁ r := (hfirst r hr0).differentiableAt
  have hd_eq : deriv ρ₁ =ᶠ[𝓝 r] fun x ↦ (δ / x + lam) * ρ₁ x := by
    filter_upwards [isOpen_Ioi.mem_nhds hr0] with x hx
    exact (hfirst x hx).deriv
  have hd_inner : HasDerivAt (fun x : ℝ ↦ (δ / x + lam) * ρ₁ x)
      ((lam ^ 2 + 2 * δ * lam / r + δ * (δ - 1) / r ^ 2) * ρ₁ r) r := by
    have hinv_δ : HasDerivAt (fun x : ℝ ↦ δ / x) (-δ / r ^ 2) r := by
      have hfn : (fun x : ℝ ↦ δ * x⁻¹) = fun x ↦ δ / x := by
        funext x; simp [div_eq_mul_inv]
      rw [← hfn]
      refine ((hasDerivAt_inv hne).const_mul δ).congr_deriv ?_
      field_simp [hne]
    have hpref : HasDerivAt (fun x : ℝ ↦ δ / x + lam) (-δ / r ^ 2) r := by
      simpa using hinv_δ.fun_add (hasDerivAt_const r lam)
    refine (hpref.fun_mul (hfirst r hr0)).congr_deriv ?_
    field_simp [hne]
    ring
  have hd1 : DifferentiableAt ℝ (deriv ρ₁) r :=
    hd_inner.differentiableAt.congr_of_eventuallyEq hd_eq
  have hdd_val : deriv (deriv ρ₁) r = (lam ^ 2 + 2 * δ * lam / r + δ * (δ - 1) / r ^ 2) * ρ₁ r := by
    rw [hd_eq.deriv_eq]
    exact hd_inner.deriv
  refine ⟨h1, hd1, hz_deriv.differentiableAt, ?_⟩
  have hmain : deriv (deriv ρ₁) r +
      α / Real.sin (2 * η) * (a * Real.cos (2 * η) - b) * deriv z r * ρ₁ r -
      2 * (b + ε * a) * z r * ρ₁ r -
      α ^ 2 / Real.sin (2 * η) ^ 2 * (a * Real.cos (2 * η) - b) ^ 2 * z r ^ 2 * ρ₁ r +
      (ε ^ 2 - 1) / α ^ 2 * ρ₁ r =
    ((lam ^ 2 + (ε ^ 2 - 1) / α ^ 2) +
      (2 * δ * lam - 2 * (b + ε * a) * u) / r +
      (δ * (δ - 1) - α / Real.sin (2 * η) * (a * Real.cos (2 * η) - b) * u -
        α ^ 2 / Real.sin (2 * η) ^ 2 * (a * Real.cos (2 * η) - b) ^ 2 * u ^ 2) / r ^ 2) *
      ρ₁ r := by
    rw [hdd_val, hz_deriv.deriv]
    dsimp only [z]
    field_simp [hne, hα, hS]
    ring
  rw [hmain, hlam, hcoup, hδ]
  ring

end Papers.arxiv_2408_10598
