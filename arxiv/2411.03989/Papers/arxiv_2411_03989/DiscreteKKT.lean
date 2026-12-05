module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03989.DiscretePenalty

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Positivity

/-!
# Discrete Linear-Quadratic Lagrangian, Full-Space KKT System, and Optimality

Formalization of the discrete Linear-Quadratic (LQ) Lagrangian, full-space KKT gradient and exact
Hessian calculus, constrained KKT variational inequality, and Monte Carlo specializations in
Sections 2.1, 2.3, and 2.4 of Harbir Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train
solution to uncertain optimization problems with shared sparsity penalty* (`arXiv:2411.03989`,
`2025-09-17` staged revision), proved under standard Lean axioms.

## Main declarations

- **Discrete LQ Lagrangian and exact KKT derivatives**: `lqDiscreteLagrangian`,
  `lqDiscreteObjective`, `lqGradY`, `lqGradU`, `lqGradLam`, `lqGrad`,
  `hasFDerivAt_lqDiscreteLagrangian`, `lqExactHess`, and `hasFDerivAt_lqGrad`.
- **Constrained KKT optimality & Monte Carlo (`1/N`) specialization**: `IsDiscreteKKTPoint`,
  `isDiscreteKKTPoint_univ_iff`, `lqGradLam_eq_zero_iff_constraint`,
  `lqDiscreteLagrangian_le_of_isDiscreteKKTPoint`, `isDiscreteKKTPoint_minimizes_feasible`,
  `lqDiscreteLagrangian_mc`, `lqGradY_mc`, `lqGradU_mc`, `lqGradLam_mc`, and `lqExactHess_mc`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 351–379, 450–500, 520–523: `lqDiscreteLagrangian`, `lqGrad`, `lqExactHess`,
  `hasFDerivAt_lqDiscreteLagrangian`, `hasFDerivAt_lqGrad`, `IsDiscreteKKTPoint`,
  `isDiscreteKKTPoint_minimizes_feasible`, `lqDiscreteLagrangian_mc`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03989

open Matrix
open scoped Kronecker

/-! ### 1. Discrete LQ Lagrangian and KKT Gradient (`sparsity2.tex`, lines 469–472, 520–523) -/

section Objective

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

/-- Fully discrete Linear-Quadratic Lagrangian `L_h(y, u, λ)` combining quadrature-weighted
tracking, control regularization, PDE residual pairing, and smoothed shared-sparsity penalty. -/
def lqDiscreteLagrangian (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (y u lam : κ × ι → ℝ) : ℝ :=
  ∑ j : κ, w_ξ j * ((1 / 2 : ℝ) * ((fun i ↦ y (j, i)) ⬝ᵥ (M_y *ᵥ fun i ↦ y (j, i))) -
      (fun i ↦ y_d (j, i)) ⬝ᵥ (fun i ↦ y (j, i)) +
      (α / 2 : ℝ) * ((fun i ↦ u (j, i)) ⬝ᵥ (M_u *ᵥ fun i ↦ u (j, i))) - (fun i ↦ lam (j, i)) ⬝ᵥ
        (A j *ᵥ (fun i ↦ y (j, i)) - B j *ᵥ (fun i ↦ u (j, i)) - fun i ↦ f (j, i))) +
    lqPenalty w_x w_ξ β ε u

theorem lqDiscreteLagrangian_def (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (y u lam : κ × ι → ℝ) :
    lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y u lam =
      ∑ j : κ, w_ξ j * ((1 / 2 : ℝ) * ((fun i ↦ y (j, i)) ⬝ᵥ (M_y *ᵥ fun i ↦ y (j, i))) -
        (fun i ↦ y_d (j, i)) ⬝ᵥ (fun i ↦ y (j, i)) +
        (α / 2 : ℝ) * ((fun i ↦ u (j, i)) ⬝ᵥ (M_u *ᵥ fun i ↦ u (j, i))) - (fun i ↦ lam (j, i)) ⬝ᵥ
          (A j *ᵥ (fun i ↦ y (j, i)) - B j *ᵥ (fun i ↦ u (j, i)) - fun i ↦ f (j, i))) +
        lqPenalty w_x w_ξ β ε u := by rfl

/-- Primal discrete LQ objective (tracking cost plus control regularization plus shared-sparsity
penalty), coinciding with `lqDiscreteLagrangian` when the PDE constraint is satisfied. -/
def lqDiscreteObjective (M_y M_u : Matrix ι ι ℝ) (y_d : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (α β ε : ℝ) (y u : κ × ι → ℝ) : ℝ :=
  ∑ j : κ, w_ξ j * ((1 / 2 : ℝ) * ((fun i ↦ y (j, i)) ⬝ᵥ (M_y *ᵥ fun i ↦ y (j, i))) -
      (fun i ↦ y_d (j, i)) ⬝ᵥ (fun i ↦ y (j, i)) +
      (α / 2 : ℝ) * ((fun i ↦ u (j, i)) ⬝ᵥ (M_u *ᵥ fun i ↦ u (j, i)))) + lqPenalty w_x w_ξ β ε u

theorem lqDiscreteObjective_def (M_y M_u : Matrix ι ι ℝ) (y_d : κ × ι → ℝ) (w_x : ι → ℝ)
    (w_ξ : κ → ℝ) (α β ε : ℝ) (y u : κ × ι → ℝ) :
    lqDiscreteObjective M_y M_u y_d w_x w_ξ α β ε y u =
      ∑ j : κ, w_ξ j * ((1 / 2 : ℝ) * ((fun i ↦ y (j, i)) ⬝ᵥ (M_y *ᵥ fun i ↦ y (j, i))) -
        (fun i ↦ y_d (j, i)) ⬝ᵥ (fun i ↦ y (j, i)) +
        (α / 2 : ℝ) * ((fun i ↦ u (j, i)) ⬝ᵥ (M_u *ᵥ fun i ↦ u (j, i)))) +
        lqPenalty w_x w_ξ β ε u := by rfl

end Objective

private lemma hasFDerivAt_blockY {κ ι : Type*} (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    HasFDerivAt blockY blockYCLM s :=
  blockYCLM.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hasFDerivAt_blockU {κ ι : Type*} (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    HasFDerivAt blockU blockUCLM s :=
  blockUCLM.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma hasFDerivAt_quadForm {γ : Type*} [Fintype γ] (M : Matrix γ γ ℝ) (hM : M.IsSymm)
    (x : γ → ℝ) :
    HasFDerivAt (fun z : γ → ℝ ↦ z ⬝ᵥ (M *ᵥ z)) (dotProductCLM ((2 : ℝ) • (M *ᵥ x))) x := by
  have hcoord (k : γ) : HasFDerivAt (fun z : γ → ℝ ↦ z k) (ContinuousLinearMap.proj (R := ℝ) k) x :=
    hasFDerivAt_apply k x
  have hmulVec (k : γ) :
      HasFDerivAt (fun z : γ → ℝ ↦ (M *ᵥ z) k) (dotProductCLM (fun l ↦ M k l)) x := by
    simpa [Matrix.mulVec, dotProduct, dotProductCLM_def] using
      HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) ↦ (hcoord l).const_mul (M k l)
  have hdot : HasFDerivAt (fun z : γ → ℝ ↦ ∑ k : γ, z k * (M *ᵥ z) k)
      (∑ k : γ, (x k • dotProductCLM (fun l ↦ M k l) +
        (M *ᵥ x) k • ContinuousLinearMap.proj (R := ℝ) k)) x :=
    HasFDerivAt.fun_sum fun k _ ↦ (hcoord k).fun_mul (hmulVec k)
  refine hdot.congr_fderiv ?_; ext h
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, dotProductCLM_apply,
    smul_eq_mul]
  have hsymm : ∑ k : γ, x k * ((fun l ↦ M k l) ⬝ᵥ h) = ∑ k : γ, (M *ᵥ x) k * h k := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [← hM.apply l k]; ring
  rw [Finset.sum_add_distrib, hsymm, ← Finset.sum_add_distrib]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma half_quadForm_add_dotProduct_le {γ : Type*} [Fintype γ] {Q : Matrix γ γ ℝ}
    (hQ : Q.PosSemidef) (x x' : γ → ℝ) :
    (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + (Q *ᵥ x) ⬝ᵥ (x' - x) ≤ (1 / 2 : ℝ) * (x' ⬝ᵥ (Q *ᵥ x')) := by
  obtain ⟨hsymm, hpos⟩ := Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ
  have hQT : Qᵀ = Q := by simpa [Matrix.IsHermitian] using hsymm
  have hdiff := hpos (x' - x)
  simp only [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub] at hdiff
  have h1 : x' ⬝ᵥ (Q *ᵥ x) = (Q *ᵥ x) ⬝ᵥ x' := dotProduct_comm _ _
  have h2 : x ⬝ᵥ (Q *ᵥ x') = (Q *ᵥ x) ⬝ᵥ x' := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT]
  have h3 : (Q *ᵥ x) ⬝ᵥ x = x ⬝ᵥ (Q *ᵥ x) := dotProduct_comm _ _
  rw [dotProduct_sub]; linarith

section KKTCalculus

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- Factored Kronecker/block-diagonal state gradient `∇_y L_h`. -/
def lqGradY (M_y : Matrix ι ι ℝ) (A : κ → Matrix ι ι ℝ) (y_d : κ × ι → ℝ) (w_ξ : κ → ℝ)
    (y lam : κ × ι → ℝ) : κ × ι → ℝ :=
  weightKronecker w_ξ *ᵥ (((1 : Matrix κ κ ℝ) ⊗ₖ M_y) *ᵥ y - (blockDiagMatrix A)ᵀ *ᵥ lam - y_d)

theorem lqGradY_def (M_y : Matrix ι ι ℝ) (A : κ → Matrix ι ι ℝ) (y_d : κ × ι → ℝ) (w_ξ : κ → ℝ)
    (y lam : κ × ι → ℝ) :
    lqGradY M_y A y_d w_ξ y lam = weightKronecker w_ξ *ᵥ
      (((1 : Matrix κ κ ℝ) ⊗ₖ M_y) *ᵥ y - (blockDiagMatrix A)ᵀ *ᵥ lam - y_d) := by rfl

/-- Factored Kronecker/block-diagonal control gradient `∇_u L_h`. -/
def lqGradU (M_u : Matrix ι ι ℝ) (B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (u lam : κ × ι → ℝ) : κ × ι → ℝ :=
  weightKronecker w_ξ *ᵥ ((α • ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) *ᵥ u + (blockDiagMatrix B)ᵀ *ᵥ lam +
    lqUnweightedPenaltyGrad w_x w_ξ β ε u)

theorem lqGradU_def (M_u : Matrix ι ι ℝ) (B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (α β ε : ℝ) (u lam : κ × ι → ℝ) :
    lqGradU M_u B w_x w_ξ α β ε u lam = weightKronecker w_ξ *ᵥ
      ((α • ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) *ᵥ u + (blockDiagMatrix B)ᵀ *ᵥ lam +
        lqUnweightedPenaltyGrad w_x w_ξ β ε u) := by rfl

/-- Factored Kronecker/block-diagonal multiplier gradient `∇_λ L_h`. -/
def lqGradLam (A B : κ → Matrix ι ι ℝ) (f : κ × ι → ℝ) (w_ξ : κ → ℝ) (y u : κ × ι → ℝ) :
    κ × ι → ℝ :=
  weightKronecker w_ξ *ᵥ (-blockDiagMatrix A *ᵥ y + blockDiagMatrix B *ᵥ u + f)

theorem lqGradLam_def (A B : κ → Matrix ι ι ℝ) (f : κ × ι → ℝ) (w_ξ : κ → ℝ) (y u : κ × ι → ℝ) :
    lqGradLam A B f w_ξ y u =
      weightKronecker w_ξ *ᵥ (-blockDiagMatrix A *ᵥ y + blockDiagMatrix B *ᵥ u + f) := by rfl

/-- Full-space KKT gradient `∇ L_h(s) = vec3 (∇_y L_h) (∇_u L_h) (∇_λ L_h)`. -/
def lqGrad (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ :=
  vec3 (lqGradY M_y A y_d w_ξ (blockY s) (blockLam s))
    (lqGradU M_u B w_x w_ξ α β ε (blockU s) (blockLam s))
    (lqGradLam A B f w_ξ (blockY s) (blockU s))

theorem lqGrad_def (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s =
      vec3 (lqGradY M_y A y_d w_ξ (blockY s) (blockLam s))
        (lqGradU M_u B w_x w_ξ α β ε (blockU s) (blockLam s))
        (lqGradLam A B f w_ξ (blockY s) (blockU s)) := by rfl

@[simp, grind =] theorem lqGrad_vec3 (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (y u lam : κ × ι → ℝ) :
    lqGrad M_y M_u A B y_d f w_x w_ξ α β ε (vec3 y u lam) =
      vec3 (lqGradY M_y A y_d w_ξ y lam) (lqGradU M_u B w_x w_ξ α β ε u lam)
        (lqGradLam A B f w_ξ y u) := by simp [lqGrad_def]

@[simp] theorem blockY_lqGrad (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockY (lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s) =
      lqGradY M_y A y_d w_ξ (blockY s) (blockLam s) := by rw [lqGrad_def, blockY_vec3]

@[simp] theorem blockU_lqGrad (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockU (lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s) =
      lqGradU M_u B w_x w_ξ α β ε (blockU s) (blockLam s) := by rw [lqGrad_def, blockU_vec3]

@[simp] theorem blockLam_lqGrad (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockLam (lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s) =
      lqGradLam A B f w_ξ (blockY s) (blockU s) := by rw [lqGrad_def, blockLam_vec3]

/-- Unconstrained first-order KKT stationarity `lqGrad ... s = 0` decomposed by block. -/
theorem lqGrad_eq_zero_iff (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s = 0 ↔
      lqGradY M_y A y_d w_ξ (blockY s) (blockLam s) = 0 ∧
        lqGradU M_u B w_x w_ξ α β ε (blockU s) (blockLam s) = 0 ∧
        lqGradLam A B f w_ξ (blockY s) (blockU s) = 0 := by
  rw [lqGrad_def, Matrix.vec3_eq_zero_iff]

/-- Entrywise expansion of the discrete state gradient `lqGradY`. -/
@[simp, grind =] theorem lqGradY_apply (M_y : Matrix ι ι ℝ) (A : κ → Matrix ι ι ℝ)
    (y_d : κ × ι → ℝ) (w_ξ : κ → ℝ) (y lam : κ × ι → ℝ) (j : κ) (i : ι) :
    lqGradY M_y A y_d w_ξ y lam (j, i) =
      w_ξ j * (∑ i' : ι, (M_y i i' * y (j, i') - lam (j, i') * A j i' i) - y_d (j, i)) := by
  rw [lqGradY_def, weightKronecker_mulVec]
  simp only [Pi.sub_apply, one_kronecker_eq_blockDiagMatrix, blockDiagMatrix_transpose,
    blockDiagMatrix_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ← Finset.sum_sub_distrib]
  congr 2; exact Finset.sum_congr rfl fun i' _ ↦ by ring

/-- Entrywise expansion of the discrete control gradient `lqGradU`. -/
@[simp, grind =] theorem lqGradU_apply (M_u : Matrix ι ι ℝ) (B : κ → Matrix ι ι ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u lam : κ × ι → ℝ) (j : κ) (i : ι) :
    lqGradU M_u B w_x w_ξ α β ε u lam (j, i) =
      w_ξ j * (∑ i' : ι, (α * M_u i i' * u (j, i') + lam (j, i') * B j i' i)) +
        lqPenaltyGrad w_x w_ξ β ε u (j, i) := by
  rw [lqGradU_def, weightKronecker_mulVec]
  simp only [Pi.add_apply, one_kronecker_eq_blockDiagMatrix, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, blockDiagMatrix_transpose, blockDiagMatrix_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, lqPenaltyGrad_apply,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [mul_add]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ ↦ by ring

/-- Entrywise expansion of the discrete multiplier gradient `lqGradLam`. -/
@[simp, grind =] theorem lqGradLam_apply (A B : κ → Matrix ι ι ℝ) (f : κ × ι → ℝ) (w_ξ : κ → ℝ)
    (y u : κ × ι → ℝ) (j : κ) (i : ι) :
    lqGradLam A B f w_ξ y u (j, i) =
      w_ξ j * (∑ i' : ι, (-A j i i' * y (j, i') + B j i i' * u (j, i')) + f (j, i)) := by
  rw [lqGradLam_def, weightKronecker_mulVec]
  simp only [Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, blockDiagMatrix_mulVec]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 2; exact Finset.sum_congr rfl fun i' _ ↦ by ring

/-- Global Kronecker/block-diagonal matrix-vector representation of `lqDiscreteLagrangian`. -/
theorem lqDiscreteLagrangian_eq_matrix (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (y u lam : κ × ι → ℝ) :
    lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y u lam =
      (1 / 2 : ℝ) * (y ⬝ᵥ (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)) *ᵥ y) -
        (weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ y +
        (α / 2 : ℝ) * (u ⬝ᵥ (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) *ᵥ u) -
        lam ⬝ᵥ (weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ y - blockDiagMatrix B *ᵥ u - f)) +
        lqPenalty w_x w_ξ β ε u := by
  have hquad (M : Matrix ι ι ℝ) (v : κ × ι → ℝ) :
      v ⬝ᵥ (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M)) *ᵥ v =
        ∑ j : κ, w_ξ j * ((fun i ↦ v (j, i)) ⬝ᵥ (M *ᵥ fun i ↦ v (j, i))) := by
    rw [weightKronecker_mul_one_kronecker, dotProduct_blockDiagMatrix_mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hyd : (weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ y =
      ∑ j : κ, w_ξ j * ((fun i ↦ y_d (j, i)) ⬝ᵥ (fun i ↦ y (j, i))) := by
    simp only [dotProduct, Fintype.sum_prod_type, weightKronecker_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hlam :
      lam ⬝ᵥ (weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ y - blockDiagMatrix B *ᵥ u - f)) =
        ∑ j : κ, w_ξ j * ((fun i ↦ lam (j, i)) ⬝ᵥ
          (A j *ᵥ (fun i ↦ y (j, i)) - B j *ᵥ (fun i ↦ u (j, i)) - fun i ↦ f (j, i))) := by
    simp only [dotProduct, Fintype.sum_prod_type, weightKronecker_mulVec, Pi.sub_apply,
      blockDiagMatrix_mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.mulVec, dotProduct, mul_sub, mul_left_comm]
  rw [lqDiscreteLagrangian_def, hquad M_y y, hquad M_u u, hyd, hlam, Finset.mul_sum, Finset.mul_sum]
  congr 1; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### 2. Exact First Fréchet and Directional Derivatives -/

private lemma dotProduct_weightKronecker_blockDiag (w_ξ : κ → ℝ) (M : κ → Matrix ι ι ℝ)
    (lam v : κ × ι → ℝ) :
    lam ⬝ᵥ (weightKronecker w_ξ *ᵥ (blockDiagMatrix M *ᵥ v)) =
      (weightKronecker w_ξ *ᵥ ((blockDiagMatrix M)ᵀ *ᵥ lam)) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, weightKronecker_transpose, dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, blockDiagMatrix_transpose,
    ← weightKronecker_mul_blockDiagMatrix_comm, ← blockDiagMatrix_transpose, ← Matrix.mulVec_mulVec]

/-- Exact joint Fréchet derivative of the discrete LQ Lagrangian: for symmetric `M_y` and `M_u`,
nonnegative quadrature weights `w_ξ`, and `ε ≠ 0`, the Fréchet derivative of `lqDiscreteLagrangian`
at `s` is `dotProductCLM (lqGrad ... s)`. -/
theorem hasFDerivAt_lqDiscreteLagrangian (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (hMy : M_y.IsSymm) (hMu : M_u.IsSymm) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    HasFDerivAt
      (fun z ↦ lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε
        (blockY z) (blockU z) (blockLam z))
      (dotProductCLM (lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s)) s := by
  let WMy : Matrix (κ × ι) (κ × ι) ℝ := weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)
  let WMu : Matrix (κ × ι) (κ × ι) ℝ := weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)
  have hW_symm (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
      (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M)).IsSymm := by
    rw [weightKronecker_mul_one_kronecker, isSymm_blockDiagMatrix_iff]
    intro j; rw [Matrix.IsSymm, Matrix.transpose_smul, hM.eq]
  have h1 := ((hasFDerivAt_quadForm WMy (hW_symm M_y hMy) (blockY s)).comp s
    (hasFDerivAt_blockY s)).const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun z ↦ (weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ blockY z)
      (dotProductCLM (weightKronecker w_ξ *ᵥ y_d) ∘L blockYCLM) s :=
    ((dotProductCLM (weightKronecker w_ξ *ᵥ y_d) ∘L blockYCLM).hasFDerivAt
      (x := s)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
  have h3 := ((hasFDerivAt_quadForm WMu (hW_symm M_u hMu) (blockU s)).comp s
    (hasFDerivAt_blockU s)).const_mul (α / 2 : ℝ)
  let cLin := (matrixCLM (weightKronecker w_ξ * blockDiagMatrix A)).comp blockYCLM -
    (matrixCLM (weightKronecker w_ξ * blockDiagMatrix B)).comp blockUCLM
  have hcLin_apply (z : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
      cLin z = weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ blockY z -
        blockDiagMatrix B *ᵥ blockU z) := by
    simp only [cLin, sub_apply, ContinuousLinearMap.comp_apply, matrixCLM_apply, blockYCLM_apply,
      blockUCLM_apply, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
  have h4 : HasFDerivAt
      (fun z ↦ blockLam z ⬝ᵥ (weightKronecker w_ξ *ᵥ
        (blockDiagMatrix A *ᵥ blockY z - blockDiagMatrix B *ᵥ blockU z - f)))
      (∑ ji : κ × ι, (blockLam s ji • ((ContinuousLinearMap.proj (R := ℝ) ji).comp cLin) +
        ((weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ blockY s -
          blockDiagMatrix B *ᵥ blockU s - f)) ji) •
          ((ContinuousLinearMap.proj (R := ℝ) ji).comp blockLamCLM))) s := by
    refine HasFDerivAt.fun_sum fun ji (_ : ji ∈ Finset.univ) ↦ ?_
    have hlam_ji : HasFDerivAt (fun z ↦ blockLam z ji)
        ((ContinuousLinearMap.proj (R := ℝ) ji).comp blockLamCLM) s :=
      (((ContinuousLinearMap.proj (R := ℝ) ji).comp blockLamCLM).hasFDerivAt
        (x := s)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hc_ji : HasFDerivAt
        (fun z ↦ (weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ blockY z -
          blockDiagMatrix B *ᵥ blockU z - f)) ji)
        ((ContinuousLinearMap.proj (R := ℝ) ji).comp cLin) s :=
      ((((ContinuousLinearMap.proj (R := ℝ) ji).comp cLin).hasFDerivAt (x := s)).sub_const
        ((weightKronecker w_ξ *ᵥ f) ji)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [hcLin_apply z, Matrix.mulVec_sub])
    simpa only [smul_eq_mul] using hlam_ji.fun_mul hc_ji
  have h5 := (hasFDerivAt_lqPenalty w_x w_ξ β ε hw_ξ hε (blockU s)).comp s (hasFDerivAt_blockU s)
  refine (((((h1.sub h2).add h3).sub h4).add h5).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ lqDiscreteLagrangian_eq_matrix M_y M_u A B y_d f
      w_x w_ξ α β ε (blockY z) (blockU z) (blockLam z))).congr_fderiv ?_
  ext h; conv_rhs => rw [dotProductCLM_apply, lqGrad_def, ← vec3_block_eq h, Matrix.dotProduct_vec3]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, dotProductCLM_apply, blockYCLM_apply, blockUCLM_apply,
    blockLamCLM_apply, smul_dotProduct, smul_eq_mul]
  have hc_h : ∑ ji : κ × ι, blockLam s ji * cLin h ji =
      (weightKronecker w_ξ *ᵥ ((blockDiagMatrix A)ᵀ *ᵥ blockLam s)) ⬝ᵥ blockY h -
        (weightKronecker w_ξ *ᵥ ((blockDiagMatrix B)ᵀ *ᵥ blockLam s)) ⬝ᵥ blockU h := by
    change blockLam s ⬝ᵥ cLin h = _
    rw [hcLin_apply h, Matrix.mulVec_sub, dotProduct_sub,
      dotProduct_weightKronecker_blockDiag, dotProduct_weightKronecker_blockDiag]
  have hsum_lam : ∑ ji : κ × ι, (weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ blockY s -
      blockDiagMatrix B *ᵥ blockU s - f)) ji * blockLam h ji =
        -(lqGradLam A B f w_ξ (blockY s) (blockU s) ⬝ᵥ blockLam h) := by
    rw [lqGradLam_def, ← dotProduct_neg]; simp only [dotProduct]
    exact Finset.sum_congr rfl fun ji _ ↦ by
      simp only [Pi.neg_apply, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.neg_mulVec,
        Matrix.mulVec_neg, Pi.sub_apply, Pi.add_apply]; ring
  have hy_term : lqGradY M_y A y_d w_ξ (blockY s) (blockLam s) ⬝ᵥ blockY h =
      (WMy *ᵥ blockY s) ⬝ᵥ blockY h - (weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ blockY h -
        (weightKronecker w_ξ *ᵥ ((blockDiagMatrix A)ᵀ *ᵥ blockLam s)) ⬝ᵥ blockY h := by
    rw [lqGradY_def, Matrix.mulVec_sub, Matrix.mulVec_sub, sub_dotProduct, sub_dotProduct,
      ← Matrix.mulVec_mulVec]; ring
  have hu_term : lqGradU M_u B w_x w_ξ α β ε (blockU s) (blockLam s) ⬝ᵥ blockU h =
      α * ((WMu *ᵥ blockU s) ⬝ᵥ blockU h) +
        (weightKronecker w_ξ *ᵥ ((blockDiagMatrix B)ᵀ *ᵥ blockLam s)) ⬝ᵥ blockU h +
        lqPenaltyGrad w_x w_ξ β ε (blockU s) ⬝ᵥ blockU h := by
    rw [lqGradU_def, Matrix.mulVec_add, Matrix.mulVec_add, add_dotProduct, add_dotProduct,
      ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
      smul_eq_mul, ← lqPenaltyGrad_eq_weightKronecker_mulVec]
  rw [Finset.sum_add_distrib, hc_h, hsum_lam, hy_term, hu_term]; ring

/-- Directional `HasDerivAt` agreement of `lqDiscreteLagrangian` with `lqGrad`. -/
theorem hasDerivAt_lqDiscreteLagrangian (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (hMy : M_y.IsSymm) (hMu : M_u.IsSymm) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    (s v : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε
        (blockY (s + t • v)) (blockU (s + t • v)) (blockLam (s + t • v)))
      (lqGrad M_y M_u A B y_d f w_x w_ξ α β ε s ⬝ᵥ v) 0 := by
  have hfd := hasFDerivAt_lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε hMy hMu hw_ξ hε
    (s + (0 : ℝ) • v)
  have hline : HasDerivAt (fun t : ℝ ↦ s + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add s
  simpa [Function.comp_def, dotProductCLM_apply] using hfd.comp_hasDerivAt (0 : ℝ) hline

/-- Partial `HasFDerivAt` of `lqDiscreteLagrangian` in `y` agrees with `lqGradY`. -/
theorem hasFDerivAt_lqDiscreteLagrangian_y (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (hMy : M_y.IsSymm)
    (hMu : M_u.IsSymm) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0) (y u lam : κ × ι → ℝ) :
    HasFDerivAt (fun y' ↦ lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y' u lam)
      (dotProductCLM (lqGradY M_y A y_d w_ξ y lam)) y := by
  have hfd := hasFDerivAt_lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε hMy hMu hw_ξ hε
    (vec3 y u lam)
  have hline : HasFDerivAt (fun y' ↦ vec3 y' u lam) embYCLM y :=
    (embYCLM.hasFDerivAt.const_add (vec3 0 u lam)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [embYCLM_apply, Matrix.vec3_add_vec3])
  refine ((hfd.comp y hline).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_fderiv (by
      ext h; simp [embYCLM_apply, lqGrad_def, dotProduct_vec3])

/-- Partial `HasFDerivAt` of `lqDiscreteLagrangian` in `u` agrees with `lqGradU`. -/
theorem hasFDerivAt_lqDiscreteLagrangian_u (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (hMy : M_y.IsSymm)
    (hMu : M_u.IsSymm) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0) (y u lam : κ × ι → ℝ) :
    HasFDerivAt (fun u' ↦ lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y u' lam)
      (dotProductCLM (lqGradU M_u B w_x w_ξ α β ε u lam)) u := by
  have hfd := hasFDerivAt_lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε hMy hMu hw_ξ hε
    (vec3 y u lam)
  have hline : HasFDerivAt (fun u' ↦ vec3 y u' lam) embUCLM u :=
    (embUCLM.hasFDerivAt.const_add (vec3 y 0 lam)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [embUCLM_apply, Matrix.vec3_add_vec3])
  refine ((hfd.comp u hline).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_fderiv (by
      ext h; simp [embUCLM_apply, lqGrad_def, dotProduct_vec3])

/-- Partial `HasFDerivAt` of `lqDiscreteLagrangian` in `λ` agrees with `lqGradLam`. -/
theorem hasFDerivAt_lqDiscreteLagrangian_lam (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (hMy : M_y.IsSymm)
    (hMu : M_u.IsSymm) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0) (y u lam : κ × ι → ℝ) :
    HasFDerivAt (fun lam' ↦ lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y u lam')
      (dotProductCLM (lqGradLam A B f w_ξ y u)) lam := by
  have hfd := hasFDerivAt_lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε hMy hMu hw_ξ hε
    (vec3 y u lam)
  have hline : HasFDerivAt (fun lam' ↦ vec3 y u lam') embLamCLM lam :=
    (embLamCLM.hasFDerivAt.const_add (vec3 y u 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [embLamCLM_apply, Matrix.vec3_add_vec3])
  refine ((hfd.comp lam hline).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_fderiv (by
      ext h; simp [embLamCLM_apply, lqGrad_def, dotProduct_vec3])

/-! ### 3. Exact KKT Hessian and Second Fréchet Derivative (`sparsity2.tex`, lines 493–497) -/

/-- Exact full-space 3×3 block KKT Hessian `∇² L_h`. -/
def lqExactHess (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (α β ε : ℝ) (u : κ × ι → ℝ) :
    Matrix (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι)) ℝ :=
  let W := weightKronecker w_ξ
  fromBlocks3 (W * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)) 0 (-W * (blockDiagMatrix A)ᵀ) 0
    (α • (W * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) + lqExactPenaltyHess w_x w_ξ β ε u)
    (W * (blockDiagMatrix B)ᵀ) (-W * blockDiagMatrix A) (W * blockDiagMatrix B) 0

theorem lqExactHess_def (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (w_x : ι → ℝ)
    (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ) :
    lqExactHess M_y M_u A B w_x w_ξ α β ε u =
      fromBlocks3 (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)) 0
        (-weightKronecker w_ξ * (blockDiagMatrix A)ᵀ) 0
        (α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) +
          lqExactPenaltyHess w_x w_ξ β ε u)
        (weightKronecker w_ξ * (blockDiagMatrix B)ᵀ) (-weightKronecker w_ξ * blockDiagMatrix A)
        (weightKronecker w_ξ * blockDiagMatrix B) 0 := by rfl

/-- Block matrix-vector product of `lqExactHess` on `vec3 y u lam`. -/
@[simp, grind =] theorem lqExactHess_mulVec_vec3 (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u0 y u lam : κ × ι → ℝ) :
    lqExactHess M_y M_u A B w_x w_ξ α β ε u0 *ᵥ vec3 y u lam =
      vec3 ((weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)) *ᵥ y +
          (-weightKronecker w_ξ * (blockDiagMatrix A)ᵀ) *ᵥ lam)
        ((α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) +
          lqExactPenaltyHess w_x w_ξ β ε u0) *ᵥ u +
            (weightKronecker w_ξ * (blockDiagMatrix B)ᵀ) *ᵥ lam)
        ((-weightKronecker w_ξ * blockDiagMatrix A) *ᵥ y +
          (weightKronecker w_ξ * blockDiagMatrix B) *ᵥ u) := by
  rw [lqExactHess_def, Matrix.fromBlocks3_mulVec_vec3]; simp

/-- `lqExactHess` equals its transpose whenever `M_y` and `M_u` are symmetric. -/
theorem lqExactHess_transpose (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ)
    (hMy : M_y.IsSymm) (hMu : M_u.IsSymm) :
    (lqExactHess M_y M_u A B w_x w_ξ α β ε u)ᵀ = lqExactHess M_y M_u A B w_x w_ξ α β ε u := by
  rw [lqExactHess_def, Matrix.fromBlocks3_transpose]
  have hW_symm (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
      (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M))ᵀ =
        weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M) := by
    rw [weightKronecker_mul_one_kronecker, blockDiagMatrix_transpose]
    congr 1; ext j; rw [Matrix.transpose_smul, hM.eq]
  have hcomm (M : κ → Matrix ι ι ℝ) :
      (weightKronecker w_ξ * blockDiagMatrix M)ᵀ = weightKronecker w_ξ * (blockDiagMatrix M)ᵀ := by
    rw [Matrix.transpose_mul, weightKronecker_transpose, blockDiagMatrix_transpose,
      ← weightKronecker_mul_blockDiagMatrix_comm]
  have hcomm' (M : κ → Matrix ι ι ℝ) :
      (weightKronecker w_ξ * (blockDiagMatrix M)ᵀ)ᵀ = weightKronecker w_ξ * blockDiagMatrix M := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, weightKronecker_transpose,
      ← weightKronecker_mul_blockDiagMatrix_comm]
  simp only [Matrix.transpose_zero, Matrix.transpose_add, Matrix.transpose_smul, Matrix.neg_mul,
    Matrix.transpose_neg, lqExactPenaltyHess_transpose, hW_symm M_y hMy, hW_symm M_u hMu,
    hcomm, hcomm']

theorem isSymm_lqExactHess (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (u : κ × ι → ℝ)
    (hMy : M_y.IsSymm) (hMu : M_u.IsSymm) :
    (lqExactHess M_y M_u A B w_x w_ξ α β ε u).IsSymm :=
  lqExactHess_transpose M_y M_u A B w_x w_ξ α β ε u hMy hMu

/-- Exact second Fréchet derivative of the discrete LQ Lagrangian: for `w_ξ ≥ 0` and `ε ≠ 0`,
the Fréchet derivative of `lqGrad` at `s` is `matrixCLM (lqExactHess ... (blockU s))`. -/
theorem hasFDerivAt_lqGrad (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0) (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    HasFDerivAt (lqGrad M_y M_u A B y_d f w_x w_ξ α β ε)
      (matrixCLM (lqExactHess M_y M_u A B w_x w_ξ α β ε (blockU s))) s := by
  let dY := (matrixCLM (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y))).comp blockYCLM +
    (matrixCLM (-weightKronecker w_ξ * (blockDiagMatrix A)ᵀ)).comp blockLamCLM
  let dU := (matrixCLM (α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) +
      lqExactPenaltyHess w_x w_ξ β ε (blockU s))).comp blockUCLM +
    (matrixCLM (weightKronecker w_ξ * (blockDiagMatrix B)ᵀ)).comp blockLamCLM
  let dLam := (matrixCLM (-weightKronecker w_ξ * blockDiagMatrix A)).comp blockYCLM +
    (matrixCLM (weightKronecker w_ξ * blockDiagMatrix B)).comp blockUCLM
  have hdY : HasFDerivAt (fun z ↦ lqGradY M_y A y_d w_ξ (blockY z) (blockLam z)) dY s := by
    refine (dY.hasFDerivAt.sub_const (weightKronecker w_ξ *ᵥ y_d)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [dY, add_apply, ContinuousLinearMap.comp_apply, matrixCLM_apply, blockYCLM_apply,
      blockLamCLM_apply, lqGradY_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.neg_mul,
      Matrix.neg_mulVec]; ring_nf
  have hdU : HasFDerivAt (fun z ↦ lqGradU M_u B w_x w_ξ α β ε (blockU z) (blockLam z)) dU s := by
    let dU_lin := (matrixCLM (α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)))).comp
      blockUCLM + (matrixCLM (weightKronecker w_ξ * (blockDiagMatrix B)ᵀ)).comp blockLamCLM
    have hpen := (hasFDerivAt_lqPenaltyGrad w_x w_ξ β ε hw_ξ hε (blockU s)).comp s
      (hasFDerivAt_blockU s)
    refine ((dU_lin.hasFDerivAt.add hpen).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.add_apply, Function.comp_apply, dU_lin, add_apply,
        ContinuousLinearMap.comp_apply, matrixCLM_apply, blockUCLM_apply, blockLamCLM_apply,
        lqGradU_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul, ← lqPenaltyGrad_eq_weightKronecker_mulVec]
    · ext h ji; simp [dU, dU_lin, Matrix.add_mulVec]; ring
  have hdLam : HasFDerivAt (fun z ↦ lqGradLam A B f w_ξ (blockY z) (blockU z)) dLam s :=
    (dLam.hasFDerivAt.add_const (weightKronecker w_ξ *ᵥ f)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [dLam, add_apply, ContinuousLinearMap.comp_apply, matrixCLM_apply,
          blockYCLM_apply, blockUCLM_apply, lqGradLam_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg])
  have hcomb := ((embYCLM.hasFDerivAt.comp s hdY).add (embUCLM.hasFDerivAt.comp s hdU)).add
    (embLamCLM.hasFDerivAt.comp s hdLam)
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      simp [lqGrad_def, embYCLM_apply, embUCLM_apply, embLamCLM_apply,
        Matrix.vec3_add_vec3])).congr_fderiv ?_
  ext h : 1
  conv_rhs => rw [matrixCLM_apply, ← vec3_block_eq h, lqExactHess_mulVec_vec3]
  simp only [add_apply, ContinuousLinearMap.comp_apply, embYCLM_apply, embUCLM_apply,
    embLamCLM_apply, Matrix.vec3_add_vec3, add_zero, zero_add]
  congr 1 <;> simp [dY, dU, dLam]

/-! ### 4. Constrained Discrete KKT Variational Inequality and Global Optimality
(`sparsity2.tex`, lines 353–360) -/

/-- First-order discrete KKT optimality condition over an admissible control set `U_ad`:
state and multiplier gradients vanish (`∇_y L_h = 0`, `∇_λ L_h = 0`), `u ∈ U_ad`, and the
control gradient satisfies the variational inequality `0 ≤ ∇_u L_h ⬝ᵥ (v - u)` for all `v ∈ U_ad`.
-/
def IsDiscreteKKTPoint (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (U_ad : Set (κ × ι → ℝ))
    (y u lam : κ × ι → ℝ) : Prop :=
  lqGradY M_y A y_d w_ξ y lam = 0 ∧ lqGradLam A B f w_ξ y u = 0 ∧ u ∈ U_ad ∧
    ∀ v ∈ U_ad, 0 ≤ lqGradU M_u B w_x w_ξ α β ε u lam ⬝ᵥ (v - u)

theorem isDiscreteKKTPoint_def (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (U_ad : Set (κ × ι → ℝ))
    (y u lam : κ × ι → ℝ) :
    IsDiscreteKKTPoint M_y M_u A B y_d f w_x w_ξ α β ε U_ad y u lam ↔
      lqGradY M_y A y_d w_ξ y lam = 0 ∧ lqGradLam A B f w_ξ y u = 0 ∧ u ∈ U_ad ∧
        ∀ v ∈ U_ad, 0 ≤ lqGradU M_u B w_x w_ξ α β ε u lam ⬝ᵥ (v - u) := by rfl

@[simp, grind =] theorem isDiscreteKKTPoint_iff (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (U_ad : Set (κ × ι → ℝ))
    (y u lam : κ × ι → ℝ) :
    IsDiscreteKKTPoint M_y M_u A B y_d f w_x w_ξ α β ε U_ad y u lam ↔
      lqGradY M_y A y_d w_ξ y lam = 0 ∧ lqGradLam A B f w_ξ y u = 0 ∧ u ∈ U_ad ∧
        ∀ v ∈ U_ad, 0 ≤ lqGradU M_u B w_x w_ξ α β ε u lam ⬝ᵥ (v - u) := by rfl

/-- In the unconstrained case `U_ad = Set.univ`, `IsDiscreteKKTPoint` is equivalent to full-space
stationarity `lqGrad ... (vec3 y u lam) = 0`. -/
theorem isDiscreteKKTPoint_univ_iff (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (y u lam : κ × ι → ℝ) :
    IsDiscreteKKTPoint M_y M_u A B y_d f w_x w_ξ α β ε Set.univ y u lam ↔
      lqGrad M_y M_u A B y_d f w_x w_ξ α β ε (vec3 y u lam) = 0 := by
  rw [isDiscreteKKTPoint_iff, lqGrad_eq_zero_iff, blockY_vec3, blockU_vec3, blockLam_vec3]
  constructor
  · rintro ⟨hy, hlam, -, hvi⟩; refine ⟨hy, ?_, hlam⟩
    let g := lqGradU M_u B w_x w_ξ α β ε u lam
    have h0 := hvi (u - g) (Set.mem_univ _)
    have hsub : u - g - u = -g := by abel
    rw [hsub, dotProduct_neg] at h0
    have hg_nonneg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun ji _ ↦ mul_self_nonneg (g ji)
    exact dotProduct_self_eq_zero.mp (by linarith)
  · rintro ⟨hy, hu, hlam⟩
    exact ⟨hy, hlam, Set.mem_univ u, fun v _ ↦ by rw [hu, zero_dotProduct]⟩

/-- For nonzero quadrature weights `w_ξ`, vanishing of `lqGradLam` is equivalent to the discrete
state equation `blockDiagMatrix A *ᵥ y - blockDiagMatrix B *ᵥ u = f`. -/
theorem lqGradLam_eq_zero_iff_constraint (A B : κ → Matrix ι ι ℝ) (f : κ × ι → ℝ)
    {w_ξ : κ → ℝ} (hw : ∀ j : κ, w_ξ j ≠ 0) (y u : κ × ι → ℝ) :
    lqGradLam A B f w_ξ y u = 0 ↔ blockDiagMatrix A *ᵥ y - blockDiagMatrix B *ᵥ u = f := by
  constructor
  · intro h; ext ⟨j, i⟩
    have hji := congrFun h (j, i)
    rw [lqGradLam_def, weightKronecker_mulVec, Pi.zero_apply, mul_eq_zero] at hji
    rcases hji with h0 | hres
    · exact absurd h0 (hw j)
    · simp only [Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply] at hres ⊢; linarith
  · intro h; rw [lqGradLam_def]
    have h0 : -blockDiagMatrix A *ᵥ y + blockDiagMatrix B *ᵥ u + f = 0 := by
      ext ji; have hji := congrFun h ji
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.neg_mulVec, Pi.neg_apply]
        at hji ⊢; linarith
    rw [h0, Matrix.mulVec_zero]

/-- Any `IsDiscreteKKTPoint` globally minimizes `(y', u') ↦ lqDiscreteLagrangian ... y' u' lam`
over `y' : κ × ι → ℝ` and `u' ∈ U_ad` when `M_y` and `M_u` are positive semidefinite, `0 ≤ α`,
`0 ≤ β`, `0 ≤ w_x`, `0 ≤ w_ξ`, and `ε ≠ 0`. -/
theorem lqDiscreteLagrangian_le_of_isDiscreteKKTPoint (M_y M_u : Matrix ι ι ℝ)
    (A B : κ → Matrix ι ι ℝ) (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ)
    (U_ad : Set (κ × ι → ℝ)) (hMy : M_y.PosSemidef) (hMu : M_u.PosSemidef) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hw_x : ∀ i, 0 ≤ w_x i) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    {y u lam : κ × ι → ℝ} (hkkt : IsDiscreteKKTPoint M_y M_u A B y_d f w_x w_ξ α β ε U_ad y u lam)
    (y' : κ × ι → ℝ) {u' : κ × ι → ℝ} (hu' : u' ∈ U_ad) :
    lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y u lam ≤
      lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y' u' lam := by
  obtain ⟨hy0, -, -, hu_vi⟩ := hkkt
  let Qy := weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_y)
  let Qu := α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u))
  have hQy := half_quadForm_add_dotProduct_le
    (posSemidef_weightKronecker_mul_one_kronecker hw_ξ hMy) y y'
  have hQu : (α / 2 : ℝ) * (u ⬝ᵥ (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) *ᵥ u) +
      ((α • (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u))) *ᵥ u) ⬝ᵥ (u' - u) ≤
      (α / 2 : ℝ) * (u' ⬝ᵥ (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M_u)) *ᵥ u') := by
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, div_eq_mul_inv, mul_assoc,
      mul_left_comm, mul_comm] using half_quadForm_add_dotProduct_le
        ((posSemidef_weightKronecker_mul_one_kronecker hw_ξ hMu).smul hα) u u'
  have hpen := lqPenalty_add_dotProduct_grad_le w_x w_ξ β ε hβ hw_x hw_ξ hε u u'
  have hgradY_dot : (Qy *ᵥ y - weightKronecker w_ξ *ᵥ ((blockDiagMatrix A)ᵀ *ᵥ lam) -
      weightKronecker w_ξ *ᵥ y_d) ⬝ᵥ (y' - y) = 0 := by
    have hgy : Qy *ᵥ y - weightKronecker w_ξ *ᵥ ((blockDiagMatrix A)ᵀ *ᵥ lam) -
        weightKronecker w_ξ *ᵥ y_d = lqGradY M_y A y_d w_ξ y lam := by
      simp only [Qy, lqGradY_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [hgy, hy0, zero_dotProduct]
  have hgradU_dot : 0 ≤ (Qu *ᵥ u + weightKronecker w_ξ *ᵥ ((blockDiagMatrix B)ᵀ *ᵥ lam) +
      lqPenaltyGrad w_x w_ξ β ε u) ⬝ᵥ (u' - u) := by
    have hgu : Qu *ᵥ u + weightKronecker w_ξ *ᵥ ((blockDiagMatrix B)ᵀ *ᵥ lam) +
        lqPenaltyGrad w_x w_ξ β ε u = lqGradU M_u B w_x w_ξ α β ε u lam := by
      simp only [Qu, lqGradU_def, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul, ← lqPenaltyGrad_eq_weightKronecker_mulVec]
    rw [hgu]; exact hu_vi u' hu'
  have hadj (M : κ → Matrix ι ι ℝ) (v v' : κ × ι → ℝ) :
      lam ⬝ᵥ (weightKronecker w_ξ *ᵥ (blockDiagMatrix M *ᵥ v')) -
        lam ⬝ᵥ (weightKronecker w_ξ *ᵥ (blockDiagMatrix M *ᵥ v)) =
        (weightKronecker w_ξ *ᵥ ((blockDiagMatrix M)ᵀ *ᵥ lam)) ⬝ᵥ (v' - v) := by
    rw [← dotProduct_sub, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub,
      dotProduct_weightKronecker_blockDiag]
  have hA_adj := hadj A y y'; have hB_adj := hadj B u u'
  rw [lqDiscreteLagrangian_eq_matrix M_y M_u A B y_d f w_x w_ξ α β ε y u lam,
    lqDiscreteLagrangian_eq_matrix M_y M_u A B y_d f w_x w_ξ α β ε y' u' lam]
  simp only [Matrix.mulVec_sub, dotProduct_sub] at hgradY_dot ⊢
  simp only [sub_dotProduct] at hgradY_dot
  simp only [add_dotProduct, dotProduct_sub] at hgradU_dot
  simp only [dotProduct_sub] at hQy hQu hpen hA_adj hB_adj
  dsimp only [Qy, Qu] at hQy hgradY_dot hgradU_dot; linarith

/-- On any feasible pair `(y', u')` satisfying `u' ∈ U_ad` and `A y' - B u' = f`, a discrete KKT
point `(y, u, lam)` minimizes both `lqDiscreteLagrangian ... y' u' lam` and the primal objective
`lqDiscreteObjective ... y' u'`. -/
theorem isDiscreteKKTPoint_minimizes_feasible (M_y M_u : Matrix ι ι ℝ) (A B : κ → Matrix ι ι ℝ)
    (y_d f : κ × ι → ℝ) (w_x : ι → ℝ) (w_ξ : κ → ℝ) (α β ε : ℝ) (U_ad : Set (κ × ι → ℝ))
    (hMy : M_y.PosSemidef) (hMu : M_u.PosSemidef) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hw_x : ∀ i, 0 ≤ w_x i) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    {y u lam : κ × ι → ℝ} (hkkt : IsDiscreteKKTPoint M_y M_u A B y_d f w_x w_ξ α β ε U_ad y u lam)
    {y' u' : κ × ι → ℝ} (hu' : u' ∈ U_ad)
    (hfeas : blockDiagMatrix A *ᵥ y' - blockDiagMatrix B *ᵥ u' = f) :
    lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y u lam ≤
        lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε y' u' lam ∧
      lqDiscreteObjective M_y M_u y_d w_x w_ξ α β ε y u ≤
        lqDiscreteObjective M_y M_u y_d w_x w_ξ α β ε y' u' := by
  have hlag := lqDiscreteLagrangian_le_of_isDiscreteKKTPoint M_y M_u A B y_d f w_x w_ξ α β ε U_ad
    hMy hMu hα hβ hw_x hw_ξ hε hkkt y' hu'
  refine ⟨hlag, ?_⟩
  have hobj_eq (z w : κ × ι → ℝ)
      (hres : weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ z - blockDiagMatrix B *ᵥ w - f) = 0) :
      lqDiscreteLagrangian M_y M_u A B y_d f w_x w_ξ α β ε z w lam =
        lqDiscreteObjective M_y M_u y_d w_x w_ξ α β ε z w := by
    have h0 := lqDiscreteLagrangian_eq_matrix M_y M_u A B y_d f w_x w_ξ α β ε z w 0
    have hl := lqDiscreteLagrangian_eq_matrix M_y M_u A B y_d f w_x w_ξ α β ε z w lam
    rw [hres, dotProduct_zero] at hl; rw [zero_dotProduct] at h0
    rw [hl, ← h0, lqDiscreteLagrangian_def, lqDiscreteObjective_def]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp [dotProduct]
  have hres_yu :
      weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ y - blockDiagMatrix B *ᵥ u - f) = 0 := by
    have hgl := hkkt.2.1; rw [lqGradLam_def] at hgl
    have hneg : blockDiagMatrix A *ᵥ y - blockDiagMatrix B *ᵥ u - f =
        -(-blockDiagMatrix A *ᵥ y + blockDiagMatrix B *ᵥ u + f) := by
      ext ji; simp [Matrix.neg_mulVec]; ring
    rw [hneg, Matrix.mulVec_neg, hgl, neg_zero]
  have hres_feas :
      weightKronecker w_ξ *ᵥ (blockDiagMatrix A *ᵥ y' - blockDiagMatrix B *ᵥ u' - f) = 0 := by
    rw [hfeas, sub_self, Matrix.mulVec_zero]
  rwa [hobj_eq y u hres_yu, hobj_eq y' u' hres_feas] at hlag

end KKTCalculus

/-! ### 5. Monte Carlo (`1/N`) Specializations (`sparsity2.tex`, lines 363–379, 474, 499) -/

section MonteCarloKKT

variable {ι : Type*}

/-- Monte Carlo (`1/N`) specialization of `lqDiscreteLagrangian`. -/
theorem lqDiscreteLagrangian_mc [Fintype ι] (N : ℕ) (M_y M_u : Matrix ι ι ℝ)
    (A B : Fin N → Matrix ι ι ℝ) (y_d f : Fin N × ι → ℝ) (w_x : ι → ℝ) (α β ε : ℝ)
    (y u lam : Fin N × ι → ℝ) :
    lqDiscreteLagrangian M_y M_u A B y_d f w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) α β ε y u lam =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ((1 / 2 : ℝ) * ((fun i ↦ y (j, i)) ⬝ᵥ (M_y *ᵥ fun i ↦ y (j, i))) -
        (fun i ↦ y_d (j, i)) ⬝ᵥ (fun i ↦ y (j, i)) +
        (α / 2 : ℝ) * ((fun i ↦ u (j, i)) ⬝ᵥ (M_u *ᵥ fun i ↦ u (j, i))) - (fun i ↦ lam (j, i)) ⬝ᵥ
          (A j *ᵥ (fun i ↦ y (j, i)) - B j *ᵥ (fun i ↦ u (j, i)) - fun i ↦ f (j, i))) +
        lqPenalty w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) β ε u := by
  rw [lqDiscreteLagrangian_def, Finset.mul_sum]

/-- Monte Carlo (`1/N`) specialization of `lqGradY`. -/
theorem lqGradY_mc [Fintype ι] [DecidableEq ι] (N : ℕ) (M_y : Matrix ι ι ℝ)
    (A : Fin N → Matrix ι ι ℝ) (y_d y lam : Fin N × ι → ℝ) (j : Fin N) (i : ι) :
    lqGradY M_y A y_d (fun _ : Fin N ↦ (N : ℝ)⁻¹) y lam (j, i) =
      (N : ℝ)⁻¹ * (∑ i' : ι, (M_y i i' * y (j, i') - lam (j, i') * A j i' i) - y_d (j, i)) :=
  lqGradY_apply M_y A y_d (fun _ ↦ (N : ℝ)⁻¹) y lam j i

/-- Monte Carlo (`1/N`) specialization of `lqGradU`. -/
theorem lqGradU_mc [Fintype ι] [DecidableEq ι] (N : ℕ) (M_u : Matrix ι ι ℝ)
    (B : Fin N → Matrix ι ι ℝ) (w_x : ι → ℝ) (α β ε : ℝ) (u lam : Fin N × ι → ℝ)
    (j : Fin N) (i : ι) :
    lqGradU M_u B w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) α β ε u lam (j, i) =
      (N : ℝ)⁻¹ * (∑ i' : ι, (α * M_u i i' * u (j, i') + lam (j, i') * B j i' i)) +
        lqPenaltyGrad w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) β ε u (j, i) :=
  lqGradU_apply M_u B w_x (fun _ ↦ (N : ℝ)⁻¹) α β ε u lam j i

/-- Monte Carlo (`1/N`) specialization of `lqGradLam`. -/
theorem lqGradLam_mc [Fintype ι] [DecidableEq ι] (N : ℕ) (A B : Fin N → Matrix ι ι ℝ)
    (f y u : Fin N × ι → ℝ) (j : Fin N) (i : ι) :
    lqGradLam A B f (fun _ : Fin N ↦ (N : ℝ)⁻¹) y u (j, i) =
      (N : ℝ)⁻¹ * (∑ i' : ι, (-A j i i' * y (j, i') + B j i i' * u (j, i')) + f (j, i)) :=
  lqGradLam_apply A B f (fun _ ↦ (N : ℝ)⁻¹) y u j i

/-- Monte Carlo (`1/N`) specialization of `lqExactHess`. -/
theorem lqExactHess_mc [Fintype ι] [DecidableEq ι] (N : ℕ) (M_y M_u : Matrix ι ι ℝ)
    (A B : Fin N → Matrix ι ι ℝ) (w_x : ι → ℝ) (α β ε : ℝ) (u : Fin N × ι → ℝ) :
    lqExactHess M_y M_u A B w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) α β ε u =
      fromBlocks3 ((N : ℝ)⁻¹ • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_y)) 0
        (-((N : ℝ)⁻¹ • (blockDiagMatrix A)ᵀ)) 0
        (((N : ℝ)⁻¹ * α) • ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M_u) +
          lqExactPenaltyHess w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) β ε u)
        ((N : ℝ)⁻¹ • (blockDiagMatrix B)ᵀ) (-((N : ℝ)⁻¹ • blockDiagMatrix A))
        ((N : ℝ)⁻¹ • blockDiagMatrix B) 0 := by
  rw [lqExactHess_def, weightKronecker_const]; simp [smul_smul, mul_comm]

end MonteCarloKKT

end Papers.arxiv_2411_03989
