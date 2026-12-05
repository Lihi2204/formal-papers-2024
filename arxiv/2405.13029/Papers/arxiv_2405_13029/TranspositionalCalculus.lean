module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Equations of motion
   for general nonholonomic systems from the d'Alembert principle via an algebraic method",
   arXiv:2405.13029 (v1), https://arxiv.org/abs/2405.13029. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Transpositional Relations and Time-Derivative Identities

This module formalizes the differential-calculus identities and transpositional relations of
Sections 2.2, 2.4, and 3 of Federico Talamucci's paper *Equations of motion for general
nonholonomic systems from the d'Alembert principle via an algebraic method* (`arXiv:2405.13029v1`).

## Main declarations

- `Papers.arxiv_2405_13029.hasDerivAt_dotProduct`: Product rule for the Euclidean dot product
  of two differentiable vector curves `u, v : ℝ → Fin m → ℝ`.
- `Papers.arxiv_2405_13029.hasDerivAt_mulVec`: Product rule for a time-dependent matrix-vector
  product `t ↦ A t *ᵥ v t`.
- `Papers.arxiv_2405_13029.caseB_leibniz_expansion` and
  `Papers.arxiv_2405_13029.caseB_eq2_from_wdr`: Leibniz rearrangement deriving the Case `(B)`
  equations `(eq2)` and boundary-rate condition `(y1)` from `(eq2a)`, `(wdr)`, and `(w)`
  (`main.tex:295–336`).
- `Papers.arxiv_2405_13029.transpositional_relation_cartesian`: The general transpositional
  relation `(transpgen)` in physical coordinates (`main.tex:344–349`).
- `Papers.arxiv_2405_13029.transpgen1_of_simultaneous`: Specialization `(transpgen1)` when
  `A = C` and both `(delta1)` and `(delta2)` hold along the trajectory (`main.tex:377–386`).
- `Papers.arxiv_2405_13029.lagrangianDerivCartesian` and
  `Papers.arxiv_2405_13029.lagrangianDerivCoord`: Lagrangian derivative operators
  `𝒟^{(r)} F` (`(derlagr)`, `main.tex:697–700`) and `𝒟^{(q_j)} f` (`(derlagrqj)`,
  `main.tex:792–795`).
- `Papers.arxiv_2405_13029.transpositional_relation_constraint_cartesian`: Constraint
  transpositional relation `(transprc)` (`main.tex:691–694`).
- `Papers.arxiv_2405_13029.transpositional_relation_lagrangian`: General Lagrangian
  transpositional relation `(transplagr)` (`main.tex:617–624`).
- `Papers.arxiv_2405_13029.transpositional_relation_constraint_lagrangian` and
  `Papers.arxiv_2405_13029.transpositional_relation_constraint_lagrangian_omega`: Constraint
  transpositional relations `(transpfinale)` and `(transpfinale2)` (`main.tex:812–825`).

## Source correspondence

- `main.tex:295–336`:
  `caseB_leibniz_expansion`, `caseB_eq2_from_wdr`.
- `main.tex:344–349`: `transpositional_relation_cartesian`.
- `main.tex:377–386`: `transpgen1_of_simultaneous`.
- `main.tex:617–624`: `transpositional_relation_lagrangian`.
- `main.tex:691–700`: `lagrangianDerivCartesian`,
  `transpositional_relation_constraint_cartesian`.
- `main.tex:792–825`:
  `lagrangianDerivCoord`, `transpositional_relation_constraint_lagrangian`,
  `transpositional_relation_constraint_lagrangian_omega`.

## Formalization Notes

- None in the identities formalized in this module.
-/

public section

namespace Papers.arxiv_2405_13029

open Matrix

section CalculusHelpers

variable {κ m n : ℕ}

/-- Product rule for the dot product of two differentiable curves `u, v : ℝ → Fin m → ℝ`. -/
theorem hasDerivAt_dotProduct {u v : ℝ → Fin m → ℝ} {u' v' : Fin m → ℝ} {t : ℝ}
    (hu : ∀ i : Fin m, HasDerivAt (fun s ↦ u s i) (u' i) t)
    (hv : ∀ i : Fin m, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    HasDerivAt (fun s ↦ dotProduct (u s) (v s))
      (dotProduct u' (v t) + dotProduct (u t) v') t := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hu i).mul (hv i)

/-- Derivative of the dot product of two differentiable curves `u, v : ℝ → Fin m → ℝ`. -/
lemma deriv_dotProduct {u v : ℝ → Fin m → ℝ} {u' v' : Fin m → ℝ} {t : ℝ}
    (hu : ∀ i : Fin m, HasDerivAt (fun s ↦ u s i) (u' i) t)
    (hv : ∀ i : Fin m, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    deriv (fun s ↦ dotProduct (u s) (v s)) t =
      dotProduct u' (v t) + dotProduct (u t) v' :=
  (hasDerivAt_dotProduct hu hv).deriv

/-- Product rule for a time-dependent matrix-vector product `t ↦ A t *ᵥ v t`. -/
theorem hasDerivAt_mulVec {A : ℝ → Matrix (Fin κ) (Fin m) ℝ} {v : ℝ → Fin m → ℝ}
    {A' : Matrix (Fin κ) (Fin m) ℝ} {v' : Fin m → ℝ} {t : ℝ}
    (hA : ∀ (ν : Fin κ) (i : Fin m), HasDerivAt (fun s ↦ A s ν i) (A' ν i) t)
    (hv : ∀ i : Fin m, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    ∀ ν : Fin κ,
      HasDerivAt (fun s ↦ (A s *ᵥ v s) ν) ((A' *ᵥ v t + A t *ᵥ v') ν) t := by
  intro ν
  simpa [Matrix.mulVec] using hasDerivAt_dotProduct (hA ν) hv

/-- Product rule for scalar-vector multiplication `t ↦ a t • v t`. -/
lemma hasDerivAt_smul_vec {a : ℝ → ℝ} {v : ℝ → Fin m → ℝ} {a' : ℝ} {v' : Fin m → ℝ} {t : ℝ}
    (ha : HasDerivAt a a' t)
    (hv : ∀ i : Fin m, HasDerivAt (fun s ↦ v s i) (v' i) t) :
    ∀ i : Fin m, HasDerivAt (fun s ↦ (a s • v s) i) ((a' • v t + a t • v') i) t := by
  intro i
  convert ha.mul (hv i) using 1

end CalculusHelpers

section CaseBLeibniz

variable {κ m : ℕ}

/-- **Leibniz rearrangement in Case `(B)` (`main.tex:295–319`)**:
Along differentiable trajectories `μ(t)`, `C_ν(t)`, and `δr(t)` satisfying the non-commutation
relation `δrdot - dδr = W *ᵥ δr(t)` (`(w)`), the weighted velocity-variation sum expands into
a time derivative plus a virtual-displacement pairing. -/
theorem caseB_leibniz_expansion
    (C : ℝ → Matrix (Fin κ) (Fin m) ℝ) (Cdot : Matrix (Fin κ) (Fin m) ℝ)
    (μ : ℝ → Fin κ → ℝ) (μdot : Fin κ → ℝ)
    (δr : ℝ → Fin m → ℝ) (dδr δrdot : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (hC : ∀ (ν : Fin κ) (i : Fin m), HasDerivAt (fun s ↦ C s ν i) (Cdot ν i) t)
    (hμ : ∀ ν : Fin κ, HasDerivAt (fun s ↦ μ s ν) (μdot ν) t)
    (hδr : ∀ i : Fin m, HasDerivAt (fun s ↦ δr s i) (dδr i) t)
    (hw : δrdot - dδr = W *ᵥ δr t) :
    ∑ ν : Fin κ, μ t ν * dotProduct (C t ν) δrdot =
      (∑ ν : Fin κ,
        dotProduct (-(μdot ν • C t ν + μ t ν • Cdot ν) + μ t ν • (Wᵀ *ᵥ C t ν)) (δr t)) +
        deriv (fun s ↦ ∑ ν : Fin κ, μ s ν * dotProduct (C s ν) (δr s)) t := by
  have hterm : ∀ ν : Fin κ,
      HasDerivAt (fun s ↦ μ s ν * dotProduct (C s ν) (δr s))
        (dotProduct (μdot ν • C t ν + μ t ν • Cdot ν) (δr t) +
          μ t ν * dotProduct (C t ν) dδr) t := by
    intro ν
    have h1 := (hμ ν).mul (hasDerivAt_dotProduct (hC ν) hδr)
    convert h1 using 1
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hsum : HasDerivAt (fun s ↦ ∑ ν : Fin κ, μ s ν * dotProduct (C s ν) (δr s))
      (∑ ν : Fin κ,
        (dotProduct (μdot ν • C t ν + μ t ν • Cdot ν) (δr t) +
          μ t ν * dotProduct (C t ν) dδr)) t :=
    HasDerivAt.fun_sum fun ν _ ↦ hterm ν
  rw [hsum.deriv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hsplit : δrdot = dδr + W *ᵥ δr t := eq_add_of_sub_eq' hw
  have hadj : dotProduct (C t ν) (W *ᵥ δr t) = dotProduct (Wᵀ *ᵥ C t ν) (δr t) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]
  rw [hsplit, dotProduct_add, mul_add, hadj]
  simp only [add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- **Derivation of Case `(B)` equations `(eq2)` and `(y1)` (`main.tex:322–336`)**:
Combining `(eq2a)` (`Q̇ - F = ∑ ν, μ_ν • B_ν + y`), `(wdr)` (`y · δr = ∑ ν, μ_ν * (C_ν · δrdot)`),
and `caseB_leibniz_expansion` yields both equivalent forms of `(eq2)` with `y₁` verifying `(y1)`. -/
theorem caseB_eq2_from_wdr
    (B C : ℝ → Matrix (Fin κ) (Fin m) ℝ) (Cdot : Matrix (Fin κ) (Fin m) ℝ)
    (μ : ℝ → Fin κ → ℝ) (μdot : Fin κ → ℝ)
    (δr : ℝ → Fin m → ℝ) (dδr δrdot : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (Qdot F y : Fin m → ℝ) (t : ℝ)
    (hC : ∀ (ν : Fin κ) (i : Fin m), HasDerivAt (fun s ↦ C s ν i) (Cdot ν i) t)
    (hμ : ∀ ν : Fin κ, HasDerivAt (fun s ↦ μ s ν) (μdot ν) t)
    (hδr : ∀ i : Fin m, HasDerivAt (fun s ↦ δr s i) (dδr i) t)
    (hw : δrdot - dδr = W *ᵥ δr t)
    (heq2a : Qdot - F = (∑ ν : Fin κ, μ t ν • B t ν) + y)
    (hwdr : dotProduct y (δr t) = ∑ ν : Fin κ, μ t ν * dotProduct (C t ν) δrdot) :
    ∃ y₁ : Fin m → ℝ,
      Qdot - F =
        (∑ ν : Fin κ,
          (μ t ν • B t ν - (μdot ν • C t ν + μ t ν • Cdot ν) +
            μ t ν • (Wᵀ *ᵥ C t ν))) + y₁ ∧
      Qdot - F =
        (∑ ν : Fin κ, μ t ν • (B t ν - Cdot ν + Wᵀ *ᵥ C t ν)) -
          (∑ ν : Fin κ, μdot ν • C t ν) + y₁ ∧
      dotProduct y₁ (δr t) =
        deriv (fun s ↦ ∑ ν : Fin κ, μ s ν * dotProduct (C s ν) (δr s)) t := by
  let y₁ : Fin m → ℝ :=
    y - ∑ ν : Fin κ, (-(μdot ν • C t ν + μ t ν • Cdot ν) + μ t ν • (Wᵀ *ᵥ C t ν))
  have hy₁_dot : dotProduct y₁ (δr t) =
      deriv (fun s ↦ ∑ ν : Fin κ, μ s ν * dotProduct (C s ν) (δr s)) t := by
    have hleib := caseB_leibniz_expansion C Cdot μ μdot δr dδr δrdot W t hC hμ hδr hw
    dsimp [y₁]
    rw [sub_dotProduct, sum_dotProduct]
    linarith
  have hform1 : Qdot - F =
      (∑ ν : Fin κ,
        (μ t ν • B t ν - (μdot ν • C t ν + μ t ν • Cdot ν) +
          μ t ν • (Wᵀ *ᵥ C t ν))) + y₁ := by
    dsimp [y₁]
    rw [heq2a]
    ext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, sub_eq_add_neg]
    rw [← add_assoc, add_right_comm _ (y i), ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hform2 : Qdot - F =
      (∑ ν : Fin κ, μ t ν • (B t ν - Cdot ν + Wᵀ *ᵥ C t ν)) -
        (∑ ν : Fin κ, μdot ν • C t ν) + y₁ := by
    rw [hform1]
    ext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      sub_eq_add_neg]
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  exact ⟨y₁, hform1, hform2, hy₁_dot⟩

end CaseBLeibniz

section TranspositionalRelations

variable {κ m n : ℕ}

/-- **General transpositional relation in physical coordinates (`main.tex:344–349`)**:
For differentiable matrix curve `A(t)` and displacement curve `δr(t)` with derivatives `Adot`
and `dδr` at `t`, `B *ᵥ δr + C *ᵥ δrdot - d/dt (A *ᵥ δr)` decomposes into the commutation
discrepancy `A *ᵥ (δrdot - dδr)`, `(B - Adot) *ᵥ δr`, and `(C - A) *ᵥ δrdot`. -/
theorem transpositional_relation_cartesian
    (A : ℝ → Matrix (Fin κ) (Fin m) ℝ) (Adot B C : Matrix (Fin κ) (Fin m) ℝ)
    (δr : ℝ → Fin m → ℝ) (dδr δrdot : Fin m → ℝ) (t : ℝ)
    (hA : ∀ (ν : Fin κ) (i : Fin m), HasDerivAt (fun s ↦ A s ν i) (Adot ν i) t)
    (hδr : ∀ i : Fin m, HasDerivAt (fun s ↦ δr s i) (dδr i) t) :
    B *ᵥ δr t + C *ᵥ δrdot -
        (fun ν : Fin κ ↦ deriv (fun s ↦ (A s *ᵥ δr s) ν) t) =
      A t *ᵥ (δrdot - dδr) + (B - Adot) *ᵥ δr t + (C - A t) *ᵥ δrdot := by
  ext ν
  have hderiv := (hasDerivAt_mulVec hA hδr ν).deriv
  simp only [Pi.sub_apply, Pi.add_apply, hderiv, Matrix.sub_mulVec, Matrix.mulVec_sub]
  ring

/-- **Reduced transpositional relation (`main.tex:377–386`)**:
When `A(t) = C(t)`, `A(s) *ᵥ δr(s) = 0` identically, and `B *ᵥ δr(t) + C(t) *ᵥ δrdot = 0`,
`(transpgen)` reduces to
`A_ν(t) · (δrdot - dδr) + (B_ν - Adot_ν) · δr(t) = 0`. -/
theorem transpgen1_of_simultaneous
    (A : ℝ → Matrix (Fin κ) (Fin m) ℝ) (Adot B : Matrix (Fin κ) (Fin m) ℝ)
    (δr : ℝ → Fin m → ℝ) (dδr δrdot : Fin m → ℝ) (t : ℝ)
    (hA : ∀ (ν : Fin κ) (i : Fin m), HasDerivAt (fun s ↦ A s ν i) (Adot ν i) t)
    (hδr : ∀ i : Fin m, HasDerivAt (fun s ↦ δr s i) (dδr i) t)
    (hdelta1 : ∀ s, A s *ᵥ δr s = 0)
    (hdelta2 : B *ᵥ δr t + A t *ᵥ δrdot = 0) (ν : Fin κ) :
    dotProduct (A t ν) (δrdot - dδr) + dotProduct (B ν - Adot ν) (δr t) = 0 := by
  have htr := congr_fun
    (transpositional_relation_cartesian A Adot B (A t) δr dδr δrdot t hA hδr) ν
  have hzero : (fun s ↦ (A s *ᵥ δr s) ν) = fun _ ↦ 0 := by
    ext s
    exact congr_fun (hdelta1 s) ν
  simp only [Pi.sub_apply, Pi.add_apply, hzero, deriv_const, sub_self, Matrix.zero_mulVec] at htr
  have hd2 := congr_fun hdelta2 ν
  simp only [Pi.add_apply, Pi.zero_apply] at hd2
  rw [hd2, zero_sub, neg_zero] at htr
  simp only [Matrix.mulVec, Matrix.sub_apply, Pi.sub_apply, Pi.zero_apply, add_zero,
    dotProduct] at htr ⊢
  exact htr.symm

/-- **Lagrangian derivative in physical coordinates (`main.tex:697–700`)**:
`𝒟^{(r)} F = d/dt (∇_{ṙ} F) - ∇_r F`. -/
def lagrangianDerivCartesian (gradR dGradRdot : Fin m → ℝ) : Fin m → ℝ :=
  dGradRdot - gradR

@[simp]
theorem lagrangianDerivCartesian_def (gradR dGradRdot : Fin m → ℝ) :
    lagrangianDerivCartesian gradR dGradRdot = dGradRdot - gradR := by
  unfold lagrangianDerivCartesian
  rfl

/-- **Constraint transpositional relation in physical coordinates (`main.tex:691–694`)**:
With `δ^{(c)} Ψ = gradRdot · δr` and `δ^{(v)} Ψ = gradR · δr + gradRdot · δrdot`,
`δ^{(v)} Ψ - d/dt (δ^{(c)} Ψ) = gradRdot · (δrdot - dδr) - 𝒟^{(r)} Ψ · δr`. -/
theorem transpositional_relation_constraint_cartesian
    (gradRdot : ℝ → Fin m → ℝ) (gradR dGradRdot : Fin m → ℝ)
    (δr : ℝ → Fin m → ℝ) (dδr δrdot : Fin m → ℝ) (t : ℝ)
    (hGrad : ∀ i : Fin m, HasDerivAt (fun s ↦ gradRdot s i) (dGradRdot i) t)
    (hδr : ∀ i : Fin m, HasDerivAt (fun s ↦ δr s i) (dδr i) t) :
    (dotProduct gradR (δr t) + dotProduct (gradRdot t) δrdot) -
        deriv (fun s ↦ dotProduct (gradRdot s) (δr s)) t =
      dotProduct (gradRdot t) (δrdot - dδr) -
        dotProduct (lagrangianDerivCartesian gradR dGradRdot) (δr t) := by
  rw [(hasDerivAt_dotProduct hGrad hδr).deriv]
  simp only [lagrangianDerivCartesian, dotProduct_sub, sub_dotProduct]
  ring

/-- **Lagrangian derivative with respect to `q_j` (`main.tex:792–795`)**:
`𝒟^{(q_j)} f = d/dt (∂f / ∂q̇_j) - ∂f / ∂q_j`. -/
def lagrangianDerivCoord (dfDq dDfDqdot : ℝ) : ℝ :=
  dDfDqdot - dfDq

@[simp]
theorem lagrangianDerivCoord_def (dfDq dDfDqdot : ℝ) :
    lagrangianDerivCoord dfDq dDfDqdot = dDfDqdot - dfDq := by
  unfold lagrangianDerivCoord
  rfl

/-- **General transpositional relation in Lagrangian coordinates (`main.tex:617–624`)**:
For differentiable coefficient curves `α_{ν,j}(t)` and variation curves `δq_j(t)`,
`∑ j, (β_{ν,j} * δq_j + γ_{ν,j} * δqdot_j) - d/dt (∑ j, α_{ν,j} * δq_j)` decomposes into
`α_{ν,j} * (δqdot_j - dδq_j)`, `(β_{ν,j} - αdot_{ν,j}) * δq_j`, and
`(γ_{ν,j} - α_{ν,j}) * δqdot_j`. -/
theorem transpositional_relation_lagrangian
    (α : ℝ → Fin n → ℝ) (αdot β γ : Fin n → ℝ)
    (δq : ℝ → Fin n → ℝ) (dδq δqdot : Fin n → ℝ) (t : ℝ)
    (hα : ∀ j : Fin n, HasDerivAt (fun s ↦ α s j) (αdot j) t)
    (hδq : ∀ j : Fin n, HasDerivAt (fun s ↦ δq s j) (dδq j) t) :
    (∑ j : Fin n, (β j * δq t j + γ j * δqdot j)) -
        deriv (fun s ↦ ∑ j : Fin n, α s j * δq s j) t =
      (∑ j : Fin n, α t j * (δqdot j - dδq j)) +
        (∑ j : Fin n, (β j - αdot j) * δq t j) +
        (∑ j : Fin n, (γ j - α t j) * δqdot j) := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : Fin n, α s j * δq s j)
      (∑ j : Fin n, (αdot j * δq t j + α t j * dδq j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hα j).mul (hδq j)
  rw [hsum.deriv, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Constraint transpositional relation in Lagrangian coordinates (`main.tex:812–817`)**:
Expresses `δ^{(v)} g_ν - d/dt (δ^{(c)} g_ν)` via `∂g_ν / ∂q̇_j` and `𝒟^{(q_j)} g_ν`. -/
theorem transpositional_relation_constraint_lagrangian
    (dgDqdot : ℝ → Fin n → ℝ) (dgDq dDgDqdot : Fin n → ℝ)
    (δq : ℝ → Fin n → ℝ) (dδq δqdot : Fin n → ℝ) (t : ℝ)
    (hdg : ∀ j : Fin n, HasDerivAt (fun s ↦ dgDqdot s j) (dDgDqdot j) t)
    (hδq : ∀ j : Fin n, HasDerivAt (fun s ↦ δq s j) (dδq j) t) :
    ((∑ j : Fin n, dgDq j * δq t j) + (∑ j : Fin n, dgDqdot t j * δqdot j)) -
        deriv (fun s ↦ ∑ j : Fin n, dgDqdot s j * δq s j) t =
      (∑ j : Fin n, dgDqdot t j * (δqdot j - dδq j)) -
        (∑ j : Fin n, lagrangianDerivCoord (dgDq j) (dDgDqdot j) * δq t j) := by
  have htr := transpositional_relation_lagrangian dgDqdot dDgDqdot dgDq (dgDqdot t) δq dδq δqdot t
    hdg hδq
  simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero, Finset.sum_add_distrib] at htr
  rw [htr]
  simp only [lagrangianDerivCoord, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Constraint transpositional relation under `(omega)` (`main.tex:820–825`)**:
Substitutes `δqdot_j - dδq_j = ∑ h, ω_{j,h} * δq_h` into `(transpfinale)`. -/
theorem transpositional_relation_constraint_lagrangian_omega
    (dgDqdot : ℝ → Fin n → ℝ) (dgDq dDgDqdot : Fin n → ℝ)
    (δq : ℝ → Fin n → ℝ) (dδq δqdot : Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (hdg : ∀ j : Fin n, HasDerivAt (fun s ↦ dgDqdot s j) (dDgDqdot j) t)
    (hδq : ∀ j : Fin n, HasDerivAt (fun s ↦ δq s j) (dδq j) t)
    (homega : ∀ j : Fin n, δqdot j - dδq j = ∑ h : Fin n, Ω j h * δq t h) :
    ((∑ j : Fin n, dgDq j * δq t j) + (∑ j : Fin n, dgDqdot t j * δqdot j)) -
        deriv (fun s ↦ ∑ j : Fin n, dgDqdot s j * δq s j) t =
      (∑ h : Fin n, ∑ j : Fin n, dgDqdot t j * Ω j h * δq t h) -
        (∑ j : Fin n, lagrangianDerivCoord (dgDq j) (dDgDqdot j) * δq t j) := by
  rw [transpositional_relation_constraint_lagrangian dgDqdot dgDq dDgDqdot δq dδq δqdot t hdg hδq]
  congr 1
  simp only [homega, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end TranspositionalRelations

end Papers.arxiv_2405_13029
