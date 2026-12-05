module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniela Lupu and Ion Necoara, "Exact representation and efficient approximations of linear model
predictive control laws via HardTanh type deep neural networks", arXiv:2401.05076 (v1),
https://arxiv.org/abs/2401.05076 (Systems and Control Letters, 2024). Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2401_05076.MinMaxLattice

import PaperLib.Optimization.FirstOrder.StronglyConvexAPG
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Linear Model Predictive Control Condensed Quadratic Program and First-Order Methods

This module formalizes Section 2 of Lupu and Necoara, *Exact representation and efficient
approximations of linear model predictive control laws via HardTanh type deep neural networks*
(`arXiv:2401.05076v1`):

1. **Discrete-time linear MPC formulation and state elimination (Eq. (1)–(4))**:
   linear dynamics $x_{t+1} = A x_t + B u_t$, quadratic stage and terminal costs
   $\ell(x, u) = \tfrac{1}{2}(x^\top Q x + u^\top R u)$ and $\ell_f(x) = \tfrac{1}{2} x^\top P x$,
   horizon-$N$ prediction matrices $\mathbf{A}$, $\mathbf{A}_N$, block-diagonal cost matrices
   $\mathbf{Q}$ and $\mathbf{R}$, and the exact algebraic condensation equivalence showing that the
   horizon-$N$ MPC cost equals $\tfrac{1}{2}\mathbf{u}^\top \mathbf{H} \mathbf{u} +
   \mathbf{q}(x_0)^\top \mathbf{u} + \text{const}(x_0)$ with
   $\mathbf{H} = \mathbf{R} + \mathbf{A}^\top \mathbf{Q} \mathbf{A}$ and
   $\mathbf{q}(x_0) = \mathbf{A}^\top \mathbf{Q} \mathbf{A}_N x_0$.
2. **Positive definiteness and unique optimal control law $\mathbf{u}^*(x_0)$**:
   when $Q, P \succeq 0$ and $R \succ 0$, $\mathbf{H}$ is positive definite, so for any nonempty
   input box $\mathbb{U}^N = [\underline{\mathbf{u}}, \overline{\mathbf{u}}]$ the condensed QP has a
   unique global minimizer $\mathbf{u}^*(x_0)$ characterized by box variational inequalities.
3. **Projected Gradient Descent (PGD, Eq. (7)) and Accelerated PGD (APGD, Eq. (8))**:
   box projection equals `vecHardTanh`, APGD with $\beta_k = 0$ recovers PGD exactly, every
   $K$-step PGD/APGD iterate is a coordinatewise min-max affine function of $x_0$ (Eq. (9)), and
   both PGD and strongly convex constant-momentum APGD satisfy explicit linear convergence rates
   (Eq. (10) / `\label{conv-fom}`):
   - PGD with $\alpha = 1 / L$: $\|\mathbf{u}_K - \mathbf{u}^*\|_2^2 \le (1 - \mu / L)^K
     \|\mathbf{u}_0 - \mathbf{u}^*\|_2^2$,
   - APGD with $\alpha = 1 / L$ and
     $\beta = (\sqrt{L} - \sqrt{\mu}) / (\sqrt{L} + \sqrt{\mu})$:
     $\|\mathbf{u}_K - \mathbf{u}^*\|_2^2 \le (1 - \sqrt{\mu / L})^K \cdot (4 L / \mu)
     \|\mathbf{u}_0 - \mathbf{u}^*\|_2^2$
     (with uniform box-diameter constant independent of $x_0$).

## Main declarations

- `Papers.arxiv_2401_05076.stageCost`, `Papers.arxiv_2401_05076.terminalCost`,
  `Papers.arxiv_2401_05076.mpcState`, `Papers.arxiv_2401_05076.mpcCost`,
  `Papers.arxiv_2401_05076.mpcPredMatrix`, `Papers.arxiv_2401_05076.mpcFreeMatrix`,
  `Papers.arxiv_2401_05076.mpcStateCostMatrix`, `Papers.arxiv_2401_05076.mpcInputCostMatrix`,
  `Papers.arxiv_2401_05076.mpcHessian`, `Papers.arxiv_2401_05076.mpcLinearTerm`,
  `Papers.arxiv_2401_05076.stackControl`, `Papers.arxiv_2401_05076.mpcStateCostMatrix_isSymm`,
  `Papers.arxiv_2401_05076.mpcCost_eq_condensed_qp`,
  `Papers.arxiv_2401_05076.mpcStateCostMatrix_posSemidef`,
  `Papers.arxiv_2401_05076.mpcInputCostMatrix_posDef`,
  `Papers.arxiv_2401_05076.mpcHessian_posDef`,
  `Papers.arxiv_2401_05076.existsUnique_mpc_optimal_control`.
- `Papers.arxiv_2401_05076.boxProj`, `Papers.arxiv_2401_05076.boxProj_eq_vecHardTanh`,
  `Papers.arxiv_2401_05076.boxProj_isMinOn_dist_sq`, `Papers.arxiv_2401_05076.pgdStep`,
  `Papers.arxiv_2401_05076.pgdStep_eq_sub_grad`, `Papers.arxiv_2401_05076.pgdIter`,
  `Papers.arxiv_2401_05076.apgdState`, `Papers.arxiv_2401_05076.apgdIter`,
  `Papers.arxiv_2401_05076.apgdExtrap`,
  `Papers.arxiv_2401_05076.apgdIter_zero_beta_eq_pgdIter`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_pgdIter`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_apgdIter`.
- `Papers.arxiv_2401_05076.pgdIter_dist_sq_le`,
  `Papers.arxiv_2401_05076.pgdIter_dist_sq_le_box_diam`,
  `Papers.arxiv_2401_05076.apgdIter_dist_sq_le`,
  `Papers.arxiv_2401_05076.apgdIter_dist_sq_le_box_diam`.

## Source correspondence

Corresponds to `main_rev1.tex` (`arXiv:2401.05076v1`):

- Section 2, Eq. (1)–(4) (lines 249–294): `Papers.arxiv_2401_05076.mpcCost`,
  `Papers.arxiv_2401_05076.mpcPredMatrix`, `Papers.arxiv_2401_05076.mpcFreeMatrix`,
  `Papers.arxiv_2401_05076.mpcStateCostMatrix`, `Papers.arxiv_2401_05076.mpcInputCostMatrix`,
  `Papers.arxiv_2401_05076.mpcHessian`, `Papers.arxiv_2401_05076.mpcLinearTerm`,
  `Papers.arxiv_2401_05076.mpcCost_eq_condensed_qp`, `Papers.arxiv_2401_05076.mpcHessian_posDef`,
  `Papers.arxiv_2401_05076.existsUnique_mpc_optimal_control`.
- Section 2.2, Eq. (7)–(9) (lines 344–368):
  `Papers.arxiv_2401_05076.boxProj`, `Papers.arxiv_2401_05076.boxProj_eq_vecHardTanh`,
  `Papers.arxiv_2401_05076.pgdIter`, `Papers.arxiv_2401_05076.apgdIter`,
  `Papers.arxiv_2401_05076.apgdIter_zero_beta_eq_pgdIter`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_pgdIter`,
  `Papers.arxiv_2401_05076.isMinMaxAffineOn_apgdIter`.
- Section 2.2, Eq. (10) (lines 369–375):
  `Papers.arxiv_2401_05076.pgdIter_dist_sq_le`,
  `Papers.arxiv_2401_05076.pgdIter_dist_sq_le_box_diam`,
  `Papers.arxiv_2401_05076.apgdIter_dist_sq_le`,
  `Papers.arxiv_2401_05076.apgdIter_dist_sq_le_box_diam`.
-/

@[expose] public section

open Matrix Set Optimization
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2401_05076

/-! ### 1. Discrete-time linear MPC formulation and exact QP condensation -/

section CondensedMPC

variable {nx nu N : ℕ}

/-- Stage quadratic cost $\ell(x, u) = \tfrac{1}{2}(x^\top Q x + u^\top R u)$. -/
noncomputable def stageCost (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u))

/-- Defining formula for `Optimization.stageCost`. -/
theorem stageCost_def (Q : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    stageCost Q R x u = (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u)) := rfl

/-- Terminal quadratic cost $\ell_f(x) = \tfrac{1}{2} x^\top P x$. -/
noncomputable def terminalCost (P : Matrix (Fin nx) (Fin nx) ℝ) (x : Fin nx → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x))

/-- Defining formula for `Optimization.terminalCost`. -/
theorem terminalCost_def (P : Matrix (Fin nx) (Fin nx) ℝ) (x : Fin nx → ℝ) :
    terminalCost P x = (1 / 2 : ℝ) * (x ⬝ᵥ (P *ᵥ x)) := rfl

/-- Horizon-$N$ linear MPC state trajectory $x_0, x_1, \dots, x_N$ generated by
$x_{t+1} = A x_t + B u_t$ from initial state $x_0$ and stacked control sequence
`u : Fin N → Fin nu → ℝ`. -/
def mpcState (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) : ℕ → Fin nx → ℝ
  | 0 => x₀
  | t + 1 =>
    if ht : t < N then A *ᵥ mpcState A B x₀ u t + B *ᵥ u ⟨t, ht⟩
    else A *ᵥ mpcState A B x₀ u t

@[simp, grind =]
theorem mpcState_zero (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) :
    mpcState A B x₀ u 0 = x₀ := rfl

@[simp, grind =]
theorem mpcState_succ_of_lt (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) {t : ℕ} (ht : t < N) :
    mpcState A B x₀ u (t + 1) = A *ᵥ mpcState A B x₀ u t + B *ᵥ u ⟨t, ht⟩ := by
  simp [mpcState, ht]

/-- Recursive characterization of `Optimization.mpcState`. -/
theorem mpcState_def (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) (t : ℕ) :
    mpcState A B x₀ u t = Nat.casesOn t x₀ fun m ↦
      if hm : m < N then A *ᵥ mpcState A B x₀ u m + B *ᵥ u ⟨m, hm⟩
      else A *ᵥ mpcState A B x₀ u m := by
  cases t <;> rfl

/-- Closed-form variation-of-constants expansion of `mpcState` for `t ≤ N`:
$x_t = A^t x_0 + \sum_{k < t} A^{t - 1 - k} B u_k$. -/
theorem mpcState_eq_pow_add_sum (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) {t : ℕ} (ht : t ≤ N) :
    mpcState A B x₀ u t =
      (A ^ t) *ᵥ x₀ +
        ∑ k : Fin N, if _ : k.val < t then (A ^ (t - 1 - k.val) * B) *ᵥ u k else 0 := by
  induction t with
  | zero =>
    simp [mpcState_zero]
  | succ t ih =>
    have hlt : t < N := ht
    rw [mpcState_succ_of_lt A B x₀ u hlt, ih (Nat.le_of_succ_le ht),
      mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum]
    have hstep :
        (∑ k : Fin N, A *ᵥ (if _ : k.val < t then (A ^ (t - 1 - k.val) * B) *ᵥ u k else 0)) +
          B *ᵥ u ⟨t, hlt⟩ =
        ∑ k : Fin N, if _ : k.val < t + 1 then (A ^ (t - k.val) * B) *ᵥ u k else 0 := by
      have hterm : B *ᵥ u ⟨t, hlt⟩ =
          ∑ k : Fin N, if k = ⟨t, hlt⟩ then B *ᵥ u k else 0 := by
        rw [Finset.sum_ite_eq']
        simp
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hkt : k.val < t
      · have hne : k ≠ ⟨t, hlt⟩ := fun h ↦ by rw [h] at hkt; exact Nat.lt_irrefl t hkt
        have hlt1 : k.val < t + 1 := by omega
        have hexp : t - 1 - k.val + 1 = t - k.val := by omega
        simp only [hkt, ↓reduceDIte, hne, ↓reduceIte, add_zero, hlt1]
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', hexp]
      · by_cases hkeq : k = ⟨t, hlt⟩
        · subst hkeq
          simp only [hkt, ↓reduceDIte, mulVec_zero, ↓reduceIte, zero_add,
            Nat.lt_succ_self, Nat.sub_self, pow_zero, Matrix.one_mul]
        · have hnotlt : ¬ k.val < t + 1 := by
            intro h1
            apply hkeq
            ext
            dsimp
            omega
          simp [hkt, hkeq, hnotlt]
    simpa only [add_assoc, Nat.add_sub_cancel] using congrArg ((A ^ (t + 1)) *ᵥ x₀ + ·) hstep

/-- Horizon-$N$ linear MPC objective functional:
$\sum_{t=0}^{N-1} \ell(x_t, u_t) + \ell_f(x_N)$. -/
noncomputable def mpcCost (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) : ℝ :=
  (∑ t : Fin N, stageCost Q R (mpcState A B x₀ u t.val) (u t)) +
    terminalCost P (mpcState A B x₀ u N)

/-- Defining formula for `Optimization.mpcCost`. -/
theorem mpcCost_def (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) :
    mpcCost A B Q P R x₀ u =
      (∑ t : Fin N, stageCost Q R (mpcState A B x₀ u t.val) (u t)) +
        terminalCost P (mpcState A B x₀ u N) := rfl

/-- Block-Toeplitz forced-response prediction matrix $\mathbf{A} \in \mathbb{R}^{(N \times n_x)
\times (N \times n_u)}$: block $(t, k)$ is $A^{t - k} B$ for $k \le t$ and $0$ for $k > t$. -/
def mpcPredMatrix (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (Fin N × Fin nx) (Fin N × Fin nu) ℝ :=
  Matrix.of fun (t, i) (k, j) ↦
    if k.val ≤ t.val then (A ^ (t.val - k.val) * B) i j else 0

/-- Defining formula for `Optimization.mpcPredMatrix`. -/
theorem mpcPredMatrix_def (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ) :
    mpcPredMatrix (N := N) A B = Matrix.of fun (t, i) (k, j) ↦
      if k.val ≤ t.val then (A ^ (t.val - k.val) * B) i j else 0 := rfl

@[simp, grind =]
theorem mpcPredMatrix_apply (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (t : Fin N) (i : Fin nx) (k : Fin N) (j : Fin nu) :
    mpcPredMatrix (N := N) A B (t, i) (k, j) =
      if k.val ≤ t.val then (A ^ (t.val - k.val) * B) i j else 0 := rfl

/-- Free-response prediction matrix $\mathbf{A}_N \in \mathbb{R}^{(N \times n_x) \times n_x}$:
block row $t \in \{0, \dots, N-1\}$ is $A^{t+1}$. -/
def mpcFreeMatrix (A : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin N × Fin nx) (Fin nx) ℝ :=
  Matrix.of fun (t, i) j ↦ (A ^ (t.val + 1)) i j

/-- Defining formula for `Optimization.mpcFreeMatrix`. -/
theorem mpcFreeMatrix_def (A : Matrix (Fin nx) (Fin nx) ℝ) :
    mpcFreeMatrix (N := N) A = Matrix.of fun (t, i) j ↦ (A ^ (t.val + 1)) i j := rfl

@[simp, grind =]
theorem mpcFreeMatrix_apply (A : Matrix (Fin nx) (Fin nx) ℝ) (t : Fin N) (i j : Fin nx) :
    mpcFreeMatrix (N := N) A (t, i) j = (A ^ (t.val + 1)) i j := rfl

/-- Block-diagonal state cost matrix $\mathbf{Q} = \mathrm{diag}(Q, \dots, Q, P)$ on
`Fin N × Fin nx`: the first $N - 1$ diagonal blocks are $Q$ (corresponding to
$x_1, \dots, x_{N-1}$) and the last block is $P$ (corresponding to $x_N$). -/
def mpcStateCostMatrix (Q P : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin N × Fin nx) (Fin N × Fin nx) ℝ :=
  Matrix.of fun (t₁, i₁) (t₂, i₂) ↦
    if t₁ = t₂ then
      if t₁.val + 1 = N then P i₁ i₂ else Q i₁ i₂
    else 0

/-- Defining formula for `Optimization.mpcStateCostMatrix`. -/
theorem mpcStateCostMatrix_def (Q P : Matrix (Fin nx) (Fin nx) ℝ) :
    mpcStateCostMatrix (N := N) Q P = Matrix.of fun (t₁, i₁) (t₂, i₂) ↦
      if t₁ = t₂ then
        if t₁.val + 1 = N then P i₁ i₂ else Q i₁ i₂
      else 0 := rfl

@[simp, grind =]
theorem mpcStateCostMatrix_apply (Q P : Matrix (Fin nx) (Fin nx) ℝ)
    (t₁ : Fin N) (i₁ : Fin nx) (t₂ : Fin N) (i₂ : Fin nx) :
    mpcStateCostMatrix (N := N) Q P (t₁, i₁) (t₂, i₂) =
      if t₁ = t₂ then (if t₁.val + 1 = N then P i₁ i₂ else Q i₁ i₂) else 0 := rfl

/-- Block-diagonal input cost matrix $\mathbf{R} = \mathrm{diag}(R, \dots, R)$ on
`Fin N × Fin nu`. -/
def mpcInputCostMatrix (R : Matrix (Fin nu) (Fin nu) ℝ) :
    Matrix (Fin N × Fin nu) (Fin N × Fin nu) ℝ :=
  Matrix.of fun (t₁, j₁) (t₂, j₂) ↦ if t₁ = t₂ then R j₁ j₂ else 0

/-- Defining formula for `Optimization.mpcInputCostMatrix`. -/
theorem mpcInputCostMatrix_def (R : Matrix (Fin nu) (Fin nu) ℝ) :
    mpcInputCostMatrix (N := N) R =
      Matrix.of fun (t₁, j₁) (t₂, j₂) ↦ if t₁ = t₂ then R j₁ j₂ else 0 := rfl

@[simp, grind =]
theorem mpcInputCostMatrix_apply (R : Matrix (Fin nu) (Fin nu) ℝ)
    (t₁ : Fin N) (j₁ : Fin nu) (t₂ : Fin N) (j₂ : Fin nu) :
    mpcInputCostMatrix (N := N) R (t₁, j₁) (t₂, j₂) = if t₁ = t₂ then R j₁ j₂ else 0 := rfl

/-- Condensed MPC QP Hessian
$\mathbf{H} = \mathbf{R} + \mathbf{A}^\top \mathbf{Q} \mathbf{A}$. -/
def mpcHessian (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ) :
    Matrix (Fin N × Fin nu) (Fin N × Fin nu) ℝ :=
  mpcInputCostMatrix (N := N) R +
    (mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcPredMatrix (N := N) A B

/-- Defining formula for `Optimization.mpcHessian`. -/
theorem mpcHessian_def (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ) :
    mpcHessian (N := N) A B Q P R =
      mpcInputCostMatrix (N := N) R +
        (mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P *
          mpcPredMatrix (N := N) A B := rfl

/-- Condensed MPC QP linear term
$\mathbf{q}(x_0) = \mathbf{A}^\top \mathbf{Q} \mathbf{A}_N x_0$. -/
def mpcLinearTerm (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) : Fin N × Fin nu → ℝ :=
  ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P *
    mpcFreeMatrix (N := N) A) *ᵥ x₀

/-- Defining formula for `Optimization.mpcLinearTerm`. -/
theorem mpcLinearTerm_def (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) :
    mpcLinearTerm (N := N) A B Q P x₀ =
      ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P *
        mpcFreeMatrix (N := N) A) *ᵥ x₀ := rfl

/-- Flattening a control sequence `u : Fin N → Fin nu → ℝ` to a stacked vector
`Fin N × Fin nu → ℝ`. -/
def stackControl (u : Fin N → Fin nu → ℝ) : Fin N × Fin nu → ℝ :=
  fun p ↦ u p.1 p.2

/-- Defining formula for `Optimization.stackControl`. -/
theorem stackControl_def (u : Fin N → Fin nu → ℝ) :
    stackControl u = fun p ↦ u p.1 p.2 := rfl

@[simp, grind =]
theorem stackControl_apply (u : Fin N → Fin nu → ℝ) (t : Fin N) (j : Fin nu) :
    stackControl u (t, j) = u t j := rfl

/-- The stacked state trajectory `[x₁; …; x_N]` satisfies the exact matrix identity
`X = A_N *ᵥ x₀ + A_pred *ᵥ U`. -/
theorem mpcState_succ_eq_free_add_pred (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nu) ℝ) (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ)
    (t : Fin N) (i : Fin nx) :
    mpcState A B x₀ u (t.val + 1) i =
      (mpcFreeMatrix (N := N) A *ᵥ x₀ +
        mpcPredMatrix (N := N) A B *ᵥ stackControl u) (t, i) := by
  have hst := congrFun (mpcState_eq_pow_add_sum A B x₀ u t.isLt) i
  rw [hst]
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, mpcFreeMatrix,
    mpcPredMatrix, Matrix.of_apply, stackControl]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkt : k.val < t.val + 1
  · have hle : k.val ≤ t.val := Nat.lt_succ_iff.mp hkt
    have hsub : t.val + 1 - 1 - k.val = t.val - k.val := by omega
    simp only [hkt, ↓reduceDIte, hle, ↓reduceIte, hsub, Matrix.mulVec, dotProduct]
  · have hnle : ¬ k.val ≤ t.val := fun h ↦ hkt (Nat.lt_succ_of_le h)
    simp [hkt, hnle]

/-- Block-diagonal state quadratic form equals the sum of shifted stage/terminal state costs
$x_1^\top Q x_1 + \dots + x_{N-1}^\top Q x_{N-1} + x_N^\top P x_N$. -/
private lemma dotProduct_mpcStateCostMatrix (Q P : Matrix (Fin nx) (Fin nx) ℝ)
    (X : Fin N × Fin nx → ℝ) :
    X ⬝ᵥ (mpcStateCostMatrix (N := N) Q P *ᵥ X) =
      ∑ t : Fin N,
        let xt : Fin nx → ℝ := fun i ↦ X (t, i)
        if t.val + 1 = N then xt ⬝ᵥ (P *ᵥ xt) else xt ⬝ᵥ (Q *ᵥ xt) := by
  simp only [dotProduct, Matrix.mulVec, mpcStateCostMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hinner : ∀ i₁ : Fin nx,
      (∑ p : Fin N × Fin nx,
        (if t = p.1 then if t.val + 1 = N then P i₁ p.2 else Q i₁ p.2 else 0) * X p) =
      if t.val + 1 = N then (P *ᵥ fun i ↦ X (t, i)) i₁ else (Q *ᵥ fun i ↦ X (t, i)) i₁ := by
    intro i₁
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single t]
    · simp only [↓reduceIte, Matrix.mulVec, dotProduct]
      split_ifs <;> rfl
    · intro t₂ _ ht₂
      have : t ≠ t₂ := ht₂.symm
      simp [this]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  simp_rw [hinner]
  split_ifs <;> rfl

/-- Block-diagonal input quadratic form equals $\sum_{t=0}^{N-1} u_t^\top R u_t$. -/
private lemma dotProduct_mpcInputCostMatrix (R : Matrix (Fin nu) (Fin nu) ℝ)
    (u : Fin N → Fin nu → ℝ) :
    stackControl u ⬝ᵥ (mpcInputCostMatrix (N := N) R *ᵥ stackControl u) =
      ∑ t : Fin N, u t ⬝ᵥ (R *ᵥ u t) := by
  simp only [dotProduct, Matrix.mulVec, mpcInputCostMatrix, Matrix.of_apply, stackControl]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
  · simp
  · intro t₂ _ ht₂; simp [ht₂.symm]
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- Symmetry of `mpcStateCostMatrix Q P` when `Q` and `P` are symmetric. -/
theorem mpcStateCostMatrix_isSymm {Q P : Matrix (Fin nx) (Fin nx) ℝ}
    (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (mpcStateCostMatrix (N := N) Q P).IsSymm := by
  ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
  simp only [Matrix.transpose_apply, mpcStateCostMatrix, Matrix.of_apply]
  by_cases h12 : t₂ = t₁
  · subst h12
    simp only [↓reduceIte]
    split_ifs
    · exact congrFun (congrFun hP.eq i₁) i₂
    · exact congrFun (congrFun hQ.eq i₁) i₂
  · have h21 : t₁ ≠ t₂ := Ne.symm h12
    simp [h12, h21]

/-- **Exact MPC-to-QP condensation theorem**:
for symmetric cost matrices $Q, P$ and positive horizon $N \ge 1$, the horizon-$N$ linear MPC cost
equals the condensed quadratic program objective
$\tfrac{1}{2} \mathbf{u}^\top \mathbf{H} \mathbf{u} + \mathbf{q}(x_0)^\top \mathbf{u}$
plus an input-independent constant $c_0(x_0) = \tfrac{1}{2} x_0^\top (Q + \mathbf{A}_N^\top
\mathbf{Q} \mathbf{A}_N) x_0$. -/
theorem mpcCost_eq_condensed_qp (hN : 0 < N)
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.IsSymm) (hP : P.IsSymm)
    (R : Matrix (Fin nu) (Fin nu) ℝ)
    (x₀ : Fin nx → ℝ) (u : Fin N → Fin nu → ℝ) :
    let U := stackControl u
    let H := mpcHessian (N := N) A B Q P R
    let q := mpcLinearTerm (N := N) A B Q P x₀
    let c₀ := (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Q *ᵥ x₀) +
      (mpcFreeMatrix (N := N) A *ᵥ x₀) ⬝ᵥ
        (mpcStateCostMatrix (N := N) Q P *ᵥ (mpcFreeMatrix (N := N) A *ᵥ x₀)))
    mpcCost A B Q P R x₀ u =
      (1 / 2 : ℝ) * (U ⬝ᵥ (H *ᵥ U)) + q ⬝ᵥ U + c₀ := by
  intro U H q c₀
  let X : Fin N × Fin nx → ℝ := fun p ↦ mpcState A B x₀ u (p.1.val + 1) p.2
  have hX : X = mpcFreeMatrix (N := N) A *ᵥ x₀ + mpcPredMatrix (N := N) A B *ᵥ U := by
    funext ⟨t, i⟩
    exact mpcState_succ_eq_free_add_pred A B x₀ u t i
  have hstate_sum :
      (∑ t : Fin N, mpcState A B x₀ u t.val ⬝ᵥ (Q *ᵥ mpcState A B x₀ u t.val)) +
        mpcState A B x₀ u N ⬝ᵥ (P *ᵥ mpcState A B x₀ u N) =
      x₀ ⬝ᵥ (Q *ᵥ x₀) + X ⬝ᵥ (mpcStateCostMatrix (N := N) Q P *ᵥ X) := by
    rw [dotProduct_mpcStateCostMatrix]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Fin.sum_univ_succ, Fin.val_zero, mpcState_zero, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceIte, X]
    have hmid :
        (∑ t : Fin M, mpcState A B x₀ u (t.val + 1) ⬝ᵥ (Q *ᵥ mpcState A B x₀ u (t.val + 1))) =
        ∑ t : Fin M,
          (if t.castSucc.val + 1 = M + 1 then
            (fun i ↦ mpcState A B x₀ u (t.castSucc.val + 1) i) ⬝ᵥ
              (P *ᵥ fun i ↦ mpcState A B x₀ u (t.castSucc.val + 1) i)
          else
            (fun i ↦ mpcState A B x₀ u (t.castSucc.val + 1) i) ⬝ᵥ
              (Q *ᵥ fun i ↦ mpcState A B x₀ u (t.castSucc.val + 1) i)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hne : t.val + 1 ≠ M + 1 := by omega
      simp only [Fin.val_castSucc, hne, ↓reduceIte]
    simp only [Fin.val_succ]
    rw [hmid]
    ring
  have hmpc :
      mpcCost A B Q P R x₀ u =
        (1 / 2 : ℝ) * (x₀ ⬝ᵥ (Q *ᵥ x₀) + X ⬝ᵥ (mpcStateCostMatrix (N := N) Q P *ᵥ X) +
          U ⬝ᵥ (mpcInputCostMatrix (N := N) R *ᵥ U)) := by
    rw [mpcCost_def, dotProduct_mpcInputCostMatrix]
    simp only [stageCost_def, terminalCost_def, ← Finset.mul_sum, Finset.sum_add_distrib]
    linarith [hstate_sum]
  rw [hmpc, hX]
  set f := mpcFreeMatrix (N := N) A *ᵥ x₀
  set Ap := mpcPredMatrix (N := N) A B
  set Qblk := mpcStateCostMatrix (N := N) Q P
  set Rblk := mpcInputCostMatrix (N := N) R
  have hQsymm : Qblk.IsSymm := mpcStateCostMatrix_isSymm hQ hP
  have hcross : (Ap *ᵥ U) ⬝ᵥ (Qblk *ᵥ f) = f ⬝ᵥ (Qblk *ᵥ (Ap *ᵥ U)) := by
    calc (Ap *ᵥ U) ⬝ᵥ (Qblk *ᵥ f)
        = ((Ap *ᵥ U) ᵥ* Qblk) ⬝ᵥ f := dotProduct_mulVec _ _ _
      _ = (Qblkᵀ *ᵥ (Ap *ᵥ U)) ⬝ᵥ f := by rw [← mulVec_transpose]
      _ = (Qblk *ᵥ (Ap *ᵥ U)) ⬝ᵥ f := by rw [hQsymm.eq]
      _ = f ⬝ᵥ (Qblk *ᵥ (Ap *ᵥ U)) := dotProduct_comm _ _
  have hq_dot : q ⬝ᵥ U = (Ap *ᵥ U) ⬝ᵥ (Qblk *ᵥ f) := by
    dsimp only [q]
    rw [mpcLinearTerm_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    change (Apᵀ *ᵥ (Qblk *ᵥ f)) ⬝ᵥ U = (Ap *ᵥ U) ⬝ᵥ (Qblk *ᵥ f)
    rw [mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]
  have hH_dot : U ⬝ᵥ (H *ᵥ U) =
      U ⬝ᵥ (Rblk *ᵥ U) + (Ap *ᵥ U) ⬝ᵥ (Qblk *ᵥ (Ap *ᵥ U)) := by
    dsimp only [H]
    rw [mpcHessian_def, add_mulVec, dotProduct_add]
    congr 1
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    change U ⬝ᵥ (Apᵀ *ᵥ (Qblk *ᵥ (Ap *ᵥ U))) = _
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
  have hexp : (f + Ap *ᵥ U) ⬝ᵥ (Qblk *ᵥ (f + Ap *ᵥ U)) =
      f ⬝ᵥ (Qblk *ᵥ f) + 2 * ((Ap *ᵥ U) ⬝ᵥ (Qblk *ᵥ f)) +
        (Ap *ᵥ U) ⬝ᵥ (Qblk *ᵥ (Ap *ᵥ U)) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross]
    ring
  dsimp only [c₀]
  rw [hexp, hH_dot, hq_dot]
  ring

/-- `mpcStateCostMatrix Q P` is positive semidefinite whenever `Q` and `P` are positive
semidefinite. -/
theorem mpcStateCostMatrix_posSemidef {Q P : Matrix (Fin nx) (Fin nx) ℝ}
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) :
    (mpcStateCostMatrix (N := N) Q P).PosSemidef := by
  have hQsymm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (mpcStateCostMatrix_isSymm (N := N) hQsymm hPsymm),
    fun X ↦ ?_⟩
  simp only [star_trivial, dotProduct_mpcStateCostMatrix]
  refine Finset.sum_nonneg fun t _ ↦ ?_
  split_ifs
  · simpa using hP.dotProduct_mulVec_nonneg (fun i ↦ X (t, i))
  · simpa using hQ.dotProduct_mulVec_nonneg (fun i ↦ X (t, i))

/-- `mpcInputCostMatrix R` is positive definite whenever `R` is positive definite. -/
theorem mpcInputCostMatrix_posDef {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef) :
    (mpcInputCostMatrix (N := N) R).PosDef := by
  have hRsymm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.isHermitian
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun U hU ↦ ?_⟩
  · ext ⟨t₁, j₁⟩ ⟨t₂, j₂⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, mpcInputCostMatrix_apply]
    by_cases h12 : t₂ = t₁
    · subst h12
      simp only [↓reduceIte]
      exact congrFun (congrFun hRsymm.eq j₁) j₂
    · simp [h12, Ne.symm h12]
  · simp only [star_trivial]
    have heq : U ⬝ᵥ (mpcInputCostMatrix (N := N) R *ᵥ U) =
        ∑ t : Fin N, (fun j ↦ U (t, j)) ⬝ᵥ (R *ᵥ fun j ↦ U (t, j)) :=
      dotProduct_mpcInputCostMatrix R (fun t j ↦ U (t, j))
    rw [heq]
    have ⟨⟨t₀, j₀⟩, hne⟩ : ∃ p, U p ≠ 0 := Function.ne_iff.mp hU
    have ht₀_ne : (fun j ↦ U (t₀, j)) ≠ 0 := fun h0 ↦ hne (congrFun h0 j₀)
    refine Finset.sum_pos' (fun t _ ↦ ?_) ⟨t₀, Finset.mem_univ t₀, ?_⟩
    · simpa using hR.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ U (t, j))
    · simpa using hR.dotProduct_mulVec_pos ht₀_ne

/-- **Strong convexity of the condensed MPC QP Hessian**:
if $Q, P \succeq 0$ and $R \succ 0$, then $\mathbf{H} = \mathbf{R} + \mathbf{A}^\top \mathbf{Q}
\mathbf{A} \succ 0$. -/
theorem mpcHessian_posDef (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    {Q P : Matrix (Fin nx) (Fin nx) ℝ} (hQ : Q.PosSemidef) (hP : P.PosSemidef)
    {R : Matrix (Fin nu) (Fin nu) ℝ} (hR : R.PosDef) :
    (mpcHessian (N := N) A B Q P R).PosDef := by
  have hRblk := mpcInputCostMatrix_posDef (N := N) hR
  have hQblk := mpcStateCostMatrix_posSemidef (N := N) hQ hP
  have hAQA : ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P *
      mpcPredMatrix (N := N) A B).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQblk.conjTranspose_mul_mul_same (mpcPredMatrix (N := N) A B)
  exact hRblk.add_posSemidef hAQA

/-- **Existence and uniqueness of the box-constrained condensed MPC optimal control**:
when $\mathbf{H} \succ 0$ and $\underline{\mathbf{u}} \le \overline{\mathbf{u}}$, the condensed
quadratic program $\min_{\underline{\mathbf{u}} \le \mathbf{u} \le \overline{\mathbf{u}}}
\tfrac{1}{2}\mathbf{u}^\top \mathbf{H}\mathbf{u} + \mathbf{q}(x_0)^\top \mathbf{u}$ has a unique
global minimizer. -/
theorem existsUnique_mpc_optimal_control {ν : ℕ}
    {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.PosDef) (q : Fin ν → ℝ)
    {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i) :
    ∃! u : Fin ν → ℝ,
      (∀ i, u i ∈ Icc (lo i) (hi i)) ∧
      ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
        (1 / 2 : ℝ) * (u ⬝ᵥ (H *ᵥ u)) + q ⬝ᵥ u ≤ (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ v := by
  let Abox : Matrix (Fin ν ⊕ Fin ν) (Fin ν) ℝ :=
    Matrix.of fun r j ↦ match r with
      | Sum.inl i => if i = j then -1 else 0
      | Sum.inr i => if i = j then 1 else 0
  let bbox : Fin ν ⊕ Fin ν → ℝ := Sum.elim (fun i ↦ -lo i) hi
  have hfeas_iff : ∀ u : Fin ν → ℝ,
      IsQPFeasible Abox bbox u ↔ ∀ i, u i ∈ Icc (lo i) (hi i) := fun u ↦ by
    rw [isQPFeasible_iff, Sum.forall]
    constructor
    · rintro ⟨h1, h2⟩ i
      have h1i : -u i ≤ -lo i := by
        simpa [Abox, bbox, Matrix.mulVec, dotProduct] using h1 i
      have h2i : u i ≤ hi i := by
        simpa [Abox, bbox, Matrix.mulVec, dotProduct] using h2 i
      exact ⟨by linarith, h2i⟩
    · intro hu
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · simpa [Abox, bbox, Matrix.mulVec, dotProduct] using neg_le_neg (hu i).1
      · simpa [Abox, bbox, Matrix.mulVec, dotProduct] using (hu i).2
  have hnonempty : ∃ u₀ : Fin ν → ℝ, IsQPFeasible Abox bbox u₀ :=
    ⟨lo, (hfeas_iff lo).mpr fun i ↦ ⟨le_rfl, hlohi i⟩⟩
  obtain ⟨uStar, huOpt, huUniq⟩ :=
    existsUnique_isQPPrimalOpt_of_posDef hH q Abox bbox hnonempty
  refine ⟨uStar, ⟨(hfeas_iff uStar).mp huOpt.1, fun v hv ↦ ?_⟩, fun v ⟨hv, hmin⟩ ↦ ?_⟩
  · have hle := huOpt.2 v ((hfeas_iff v).mpr hv)
    rw [qpObj_def, qpObj_def] at hle
    linarith
  · refine huUniq v ⟨(hfeas_iff v).mpr hv, fun w hw ↦ ?_⟩
    rw [qpObj_def, qpObj_def]
    linarith [hmin w ((hfeas_iff w).mp hw)]

end CondensedMPC

/-! ### 2. Box projection, PGD, APGD, and min-max representation -/

section FirstOrderMethods

/-- Coordinatewise Euclidean projection $\Pi_{[\underline{u}, \overline{u}]}$ onto the box
`{u | ∀ i, u i ∈ Icc (lo i) (hi i)}`. -/
def boxProj {ν : ℕ} (lo hi u : Fin ν → ℝ) : Fin ν → ℝ :=
  vecHardTanh lo hi u

/-- Defining formula for `Optimization.boxProj`. -/
theorem boxProj_def {ν : ℕ} (lo hi : Fin ν → ℝ) :
    boxProj lo hi = vecHardTanh lo hi := rfl

/-- Definitional identification of box projection with `vecHardTanh`. -/
@[simp, grind =]
theorem boxProj_eq_vecHardTanh {ν : ℕ} (lo hi u : Fin ν → ℝ) :
    boxProj lo hi u = vecHardTanh lo hi u := rfl

/-- Coordinatewise formula `boxProj lo hi u i = min (hi i) (max (u i) (lo i))`. -/
theorem boxProj_apply {ν : ℕ} (lo hi u : Fin ν → ℝ) (i : Fin ν) :
    boxProj lo hi u i = min (hi i) (max (u i) (lo i)) := rfl

/-- `boxProj lo hi u` is the unique Euclidean metric projection of `u` onto the box `[lo, hi]`. -/
theorem boxProj_isMinOn_dist_sq {ν : ℕ} {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    (y : Fin ν → ℝ) :
    (∀ i, boxProj lo hi y i ∈ Icc (lo i) (hi i)) ∧
    ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
      ∑ i : Fin ν, (boxProj lo hi y i - y i) ^ 2 +
        ∑ i : Fin ν, (v i - boxProj lo hi y i) ^ 2 ≤
      ∑ i : Fin ν, (v i - y i) ^ 2 := by
  refine ⟨fun i ↦ hardTanh_mem_Icc (hlohi i) (y i), fun v hv ↦ ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcross : 0 ≤ (v i - boxProj lo hi y i) * (boxProj lo hi y i - y i) := by
    rw [boxProj_apply]
    rcases le_total (y i) (lo i) with hyl | hly
    · rw [max_eq_right hyl, min_eq_right (hlohi i)]
      exact mul_nonneg (sub_nonneg.mpr (hv i).1) (sub_nonneg.mpr hyl)
    · rcases le_total (y i) (hi i) with hyh | hhy
      · rw [max_eq_left hly, min_eq_right hyh, sub_self, mul_zero]
      · rw [max_eq_left hly, min_eq_left hhy]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hv i).2) (sub_nonpos.mpr hhy)
  linarith [show (v i - y i) ^ 2 = (boxProj lo hi y i - y i) ^ 2 +
    (v i - boxProj lo hi y i) ^ 2 +
    2 * ((v i - boxProj lo hi y i) * (boxProj lo hi y i - y i)) by ring]

/-- One step of Projected Gradient Descent (PGD):
$u_{k+1} = \Pi_{[\underline{u}, \overline{u}]}((I_\nu - \alpha_k H) u_k - \alpha_k q)$. -/
def pgdStep {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ) (α : ℝ)
    (u : Fin ν → ℝ) : Fin ν → ℝ :=
  boxProj lo hi ((1 - α • H) *ᵥ u - α • q)

/-- Defining formula for `Optimization.pgdStep`. -/
theorem pgdStep_def {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ) (α : ℝ)
    (u : Fin ν → ℝ) :
    pgdStep H q lo hi α u = boxProj lo hi ((1 - α • H) *ᵥ u - α • q) := rfl

/-- Equivalent gradient-step form `pgdStep H q lo hi α u = boxProj lo hi (u - α • (H *ᵥ u + q))`.
-/
theorem pgdStep_eq_sub_grad {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ) (α : ℝ)
    (u : Fin ν → ℝ) :
    pgdStep H q lo hi α u = boxProj lo hi (u - α • (H *ᵥ u + q)) := by
  rw [pgdStep_def]
  congr 1
  ext i
  simp [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ring

/-- `K`-step Projected Gradient Descent (PGD) iterate sequence with stepsizes `α : ℕ → ℝ` and
initial iterate `u₀`. -/
def pgdIter {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ) (α : ℕ → ℝ)
    (u₀ : Fin ν → ℝ) : ℕ → Fin ν → ℝ
  | 0 => u₀
  | k + 1 => pgdStep H q lo hi (α k) (pgdIter H q lo hi α u₀ k)

@[simp, grind =]
theorem pgdIter_zero {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ) (α : ℕ → ℝ)
    (u₀ : Fin ν → ℝ) :
    pgdIter H q lo hi α u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem pgdIter_succ {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ) (α : ℕ → ℝ)
    (u₀ : Fin ν → ℝ) (k : ℕ) :
    pgdIter H q lo hi α u₀ (k + 1) = pgdStep H q lo hi (α k) (pgdIter H q lo hi α u₀ k) := rfl

/-- Recursive characterization of `Optimization.pgdIter`. -/
theorem pgdIter_def {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ) (α : ℕ → ℝ)
    (u₀ : Fin ν → ℝ) (k : ℕ) :
    pgdIter H q lo hi α u₀ k =
      Nat.casesOn k u₀ fun m ↦ pgdStep H q lo hi (α m) (pgdIter H q lo hi α u₀ m) := by
  cases k <;> rfl

/-- Accelerated Projected Gradient Descent (APGD) state pair `(u_k, y_k)` starting at `(u₀, u₀)`
with stepsizes `α : ℕ → ℝ` and extrapolation parameters `β : ℕ → ℝ`:
$u_{k+1} = \Pi_{[\underline{u}, \overline{u}]}((I_\nu - \alpha_k H) y_k - \alpha_k q)$,
$y_{k+1} = (1 + \beta_k) u_{k+1} - \beta_k u_k$. -/
def apgdState {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) : ℕ → (Fin ν → ℝ) × (Fin ν → ℝ)
  | 0 => (u₀, u₀)
  | k + 1 =>
    let st := apgdState H q lo hi α β u₀ k
    let uNext := pgdStep H q lo hi (α k) st.2
    (uNext, (1 + β k) • uNext - β k • st.1)

@[simp, grind =]
theorem apgdState_zero {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) :
    apgdState H q lo hi α β u₀ 0 = (u₀, u₀) := rfl

@[simp, grind =]
theorem apgdState_succ {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) :
    apgdState H q lo hi α β u₀ (k + 1) =
      let st := apgdState H q lo hi α β u₀ k
      let uNext := pgdStep H q lo hi (α k) st.2
      (uNext, (1 + β k) • uNext - β k • st.1) := rfl

/-- Recursive characterization of `Optimization.apgdState`. -/
theorem apgdState_def {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) :
    apgdState H q lo hi α β u₀ k = Nat.casesOn k (u₀, u₀) fun m ↦
      let st := apgdState H q lo hi α β u₀ m
      let uNext := pgdStep H q lo hi (α m) st.2
      (uNext, (1 + β m) • uNext - β m • st.1) := by
  cases k <;> rfl

/-- Primal iterate `u_k` of APGD. -/
def apgdIter {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) : Fin ν → ℝ :=
  (apgdState H q lo hi α β u₀ k).1

/-- Defining formula for `Optimization.apgdIter`. -/
theorem apgdIter_def {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) :
    apgdIter H q lo hi α β u₀ k = (apgdState H q lo hi α β u₀ k).1 := rfl

/-- Extrapolated iterate `y_k` of APGD. -/
def apgdExtrap {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) : Fin ν → ℝ :=
  (apgdState H q lo hi α β u₀ k).2

/-- Defining formula for `Optimization.apgdExtrap`. -/
theorem apgdExtrap_def {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) :
    apgdExtrap H q lo hi α β u₀ k = (apgdState H q lo hi α β u₀ k).2 := rfl

@[simp, grind =]
theorem apgdIter_zero {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) :
    apgdIter H q lo hi α β u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem apgdExtrap_zero {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) :
    apgdExtrap H q lo hi α β u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem apgdIter_succ {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) :
    apgdIter H q lo hi α β u₀ (k + 1) =
      pgdStep H q lo hi (α k) (apgdExtrap H q lo hi α β u₀ k) := rfl

@[simp, grind =]
theorem apgdExtrap_succ {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) :
    apgdExtrap H q lo hi α β u₀ (k + 1) =
      (1 + β k) • apgdIter H q lo hi α β u₀ (k + 1) - β k • apgdIter H q lo hi α β u₀ k := rfl

/-- **Exact PGD recovery from APGD**:
setting $\beta_k = 0$ for all $k$ recovers PGD identically at every iteration. -/
theorem apgdIter_zero_beta_eq_pgdIter {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q lo hi : Fin ν → ℝ)
    (α : ℕ → ℝ) (u₀ : Fin ν → ℝ) (k : ℕ) :
    apgdIter H q lo hi α (fun _ ↦ 0) u₀ k = pgdIter H q lo hi α u₀ k := by
  suffices h : apgdState H q lo hi α (fun _ ↦ 0) u₀ k =
      (pgdIter H q lo hi α u₀ k, pgdIter H q lo hi α u₀ k) by
    rw [apgdIter_def, h]
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [apgdState_succ, ih]

/-- **Min-max affine representation of $K$-step APGD control map**:
when $\mathbf{q}(x_0) = Q_2 x_0$ depends linearly on $x_0 \in \mathbb{R}^{n_x}$, every coordinate
of the $K$-step APGD iterate $\mathbf{u}_K^{\mathrm{FOM}}(x_0)$ is a min-max affine function of
$x_0$. -/
theorem isMinMaxAffineOn_apgdIter {nx ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (K : ℕ) (i : Fin ν) :
    IsMinMaxAffineOn Set.univ (fun x₀ : Fin nx → ℝ ↦ apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ K i) := by
  suffices h : ∀ k,
      (∀ j : Fin ν, IsMinMaxAffineOn Set.univ
        (fun x₀ : Fin nx → ℝ ↦ apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ k j)) ∧
      (∀ j : Fin ν, IsMinMaxAffineOn Set.univ
        (fun x₀ : Fin nx → ℝ ↦ apgdExtrap H (Q₂ *ᵥ x₀) lo hi α β u₀ k j)) from
    (h K).1 i
  intro k
  induction k with
  | zero =>
    exact ⟨fun j ↦ isMinMaxAffineOn_const Set.univ (u₀ j),
      fun j ↦ isMinMaxAffineOn_const Set.univ (u₀ j)⟩
  | succ k ih =>
    have huNext : ∀ j : Fin ν, IsMinMaxAffineOn Set.univ
        (fun x₀ : Fin nx → ℝ ↦ apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ (k + 1) j) := fun j ↦ by
      have hlin : IsMinMaxAffineOn Set.univ (fun x₀ : Fin nx → ℝ ↦
          (((1 - α k • H) *ᵥ apgdExtrap H (Q₂ *ᵥ x₀) lo hi α β u₀ k -
            α k • (Q₂ *ᵥ x₀) : Fin ν → ℝ) j)) := by
        have h1 : IsMinMaxAffineOn Set.univ (fun x₀ : Fin nx → ℝ ↦
            ∑ r : Fin ν, (1 - α k • H) j r * apgdExtrap H (Q₂ *ᵥ x₀) lo hi α β u₀ k r) :=
          isMinMaxAffineOn_sum Finset.univ fun r _ ↦ (ih.2 r).smul ((1 - α k • H) j r)
        have h2 : IsMinMaxAffineOn Set.univ (fun x₀ : Fin nx → ℝ ↦
            (-α k • Q₂ j) ⬝ᵥ x₀ + 0) :=
          isMinMaxAffineOn_affine Set.univ (-α k • Q₂ j) 0
        refine (h1.add h2).congr fun x₀ _ ↦ ?_
        simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul, add_zero,
          neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc, sub_eq_add_neg]
      simpa only [apgdIter_succ, pgdStep_def, boxProj_eq_vecHardTanh, vecHardTanh_apply] using
        hlin.hardTanh (lo j) (hi j)
    refine ⟨huNext, fun j ↦ ?_⟩
    have hcomb := ((huNext j).smul (1 + β k)).add ((ih.1 j).smul (-β k))
    refine hcomb.congr fun x₀ _ ↦ ?_
    simp only [apgdExtrap_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Min-max affine representation of $K$-step PGD control map**:
corollary of `isMinMaxAffineOn_apgdIter` at $\beta \equiv 0$. -/
theorem isMinMaxAffineOn_pgdIter {nx ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi : Fin ν → ℝ)
    (α : ℕ → ℝ) (u₀ : Fin ν → ℝ) (K : ℕ) (i : Fin ν) :
    IsMinMaxAffineOn Set.univ (fun x₀ : Fin nx → ℝ ↦ pgdIter H (Q₂ *ᵥ x₀) lo hi α u₀ K i) := by
  refine (isMinMaxAffineOn_apgdIter H Q₂ lo hi α (fun _ ↦ 0) u₀ K i).congr fun x₀ _ ↦ ?_
  dsimp only
  rw [apgdIter_zero_beta_eq_pgdIter]

/-! ### 3. Linear convergence certificates for PGD and APGD -/

section ConvergenceRates

private def boxSet {ν : ℕ} (lo hi : Fin ν → ℝ) : Set (EuclideanSpace ℝ (Fin ν)) :=
  {u | ∀ i, u.ofLp i ∈ Icc (lo i) (hi i)}

private noncomputable def boxInd {ν : ℕ} (lo hi : Fin ν → ℝ) :
    EuclideanSpace ℝ (Fin ν) → EReal :=
  VariationalAnalysis.charIndicator (boxSet lo hi)

private lemma boxInd_properties {ν : ℕ} {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i) :
    TauCeti.IsProper (boxInd lo hi) ∧ LowerSemicontinuous (boxInd lo hi) ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin ν) × ℝ | boxInd lo hi p.1 ≤ p.2} := by
  have hB_conv : Convex ℝ (boxSet lo hi) := fun u hu v hv a b ha hb hab i ↦
    convex_Icc (lo i) (hi i) (hu i) (hv i) ha hb hab
  have hB_closed : IsClosed (boxSet lo hi) := by
    have heq : boxSet lo hi = ⋂ i : Fin ν, (EuclideanSpace.proj i) ⁻¹' Icc (lo i) (hi i) := by
      ext u; simp [boxSet]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous
  have hlo : WithLp.toLp 2 lo ∈ boxSet lo hi := fun i ↦ ⟨le_rfl, hlohi i⟩
  refine ⟨TauCeti.isProper_iff.2 ⟨VariationalAnalysis.charIndicator_ne_bot _,
      ⟨WithLp.toLp 2 lo, ?_⟩⟩,
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hB_closed,
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hB_conv⟩
  dsimp only [boxInd]
  rw [VariationalAnalysis.charIndicator_of_mem hlo]
  exact EReal.zero_ne_top

/-- Helper connecting `EuclideanSpace ℝ (Fin ν)` box indicator proximal map with `boxProj`. -/
private lemma proximalMap_box_eq_boxProj {ν : ℕ} {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    {γ : NNReal} (hγ : 0 < γ) (z : EuclideanSpace ℝ (Fin ν)) :
    TauCeti.proximalMap (boxInd lo hi) γ z = WithLp.toLp 2 (boxProj lo hi z.ofLp) := by
  let p : EuclideanSpace ℝ (Fin ν) := WithLp.toLp 2 (boxProj lo hi z.ofLp)
  obtain ⟨hψ, hlsc, hconv⟩ := boxInd_properties hlohi
  have hpB : p ∈ boxSet lo hi := fun i ↦ hardTanh_mem_Icc (hlohi i) (z.ofLp i)
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent (boxInd lo hi) γ z := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top z p, fun w _ ↦ ?_⟩
    · by_cases hw : w ∈ boxSet lo hi
      · dsimp only [boxInd]
        rw [VariationalAnalysis.charIndicator_of_mem hpB,
          VariationalAnalysis.charIndicator_of_mem hw, zero_add, zero_add,
          EReal.coe_ennreal_le_coe_ennreal_iff]
        have hsq : ‖p - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hpyth := (boxProj_isMinOn_dist_sq hlohi z.ofLp).2 w.ofLp hw
          have hnn : 0 ≤ ∑ i : Fin ν, (w.ofLp i - boxProj lo hi z.ofLp i) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          simp only [Real.norm_eq_abs, sq_abs]
          change ∑ i : Fin ν, (boxProj lo hi z.ofLp i - z.ofLp i) ^ 2 ≤
            ∑ i : Fin ν, (w.ofLp i - z.ofLp i) ^ 2
          linarith
        have hnorm_le : ‖p - z‖ ≤ ‖w - z‖ := by nlinarith [norm_nonneg (p - z), norm_nonneg (w - z)]
        have hed : edist z p ≤ edist z w := by
          rw [edist_comm z p, edist_comm z w, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
          exact ENNReal.ofReal_le_ofReal hnorm_le
        exact ENNReal.div_le_div_right (pow_le_pow_left' hed 2) _
      · dsimp only [boxInd]
        rw [VariationalAnalysis.charIndicator_of_notMem hw,
          EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)]
        exact le_top
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hψ hconv hlsc hγ).mpr hp_mem).symm

/-- Exact quadratic Taylor identity on `EuclideanSpace ℝ (Fin ν)` for symmetric `H`. -/
private lemma qpObj_euclidean_taylor {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.IsSymm)
    (q : Fin ν → ℝ) (x y : EuclideanSpace ℝ (Fin ν)) :
    qpObj H q y.ofLp =
      qpObj H q x.ofLp + ⟪WithLp.toLp 2 (H *ᵥ x.ofLp + q), y - x⟫ +
        (1 / 2 : ℝ) * ((y.ofLp - x.ofLp) ⬝ᵥ (H *ᵥ (y.ofLp - x.ofLp))) := by
  have hinner : ⟪WithLp.toLp 2 (H *ᵥ x.ofLp + q), y - x⟫ =
      (q + H *ᵥ x.ofLp) ⬝ᵥ (y.ofLp - x.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (y.ofLp i - x.ofLp i) * ((H *ᵥ x.ofLp) i + q i) =
      (q i + (H *ᵥ x.ofLp) i) * (y.ofLp i - x.ofLp i)
    ring
  rw [hinner]
  linarith [qpObj_sub_eq hH q x.ofLp y.ofLp]

private lemma euclidean_dotProduct_self {ν : ℕ} (v : EuclideanSpace ℝ (Fin ν)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

private lemma qpObj_smooth {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.IsSymm) {L : ℝ}
    (hupper : ∀ v : Fin ν → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ L * (v ⬝ᵥ v)) (q : Fin ν → ℝ)
    (x y : EuclideanSpace ℝ (Fin ν)) :
    qpObj H q y.ofLp ≤
      qpObj H q x.ofLp + ⟪WithLp.toLp 2 (H *ᵥ x.ofLp + q), y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  have ht := qpObj_euclidean_taylor hH q x y
  have hup := hupper (y.ofLp - x.ofLp)
  have hdot : (y.ofLp - x.ofLp) ⬝ᵥ (y.ofLp - x.ofLp) = ‖y - x‖ ^ 2 := by
    rw [← WithLp.ofLp_sub, euclidean_dotProduct_self]
  rw [hdot] at hup; linarith

private lemma qpObj_strong {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.IsSymm) {μ : ℝ}
    (hlower : ∀ v : Fin ν → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)) (q : Fin ν → ℝ)
    (x z : EuclideanSpace ℝ (Fin ν)) :
    qpObj H q x.ofLp + ⟪WithLp.toLp 2 (H *ᵥ x.ofLp + q), z - x⟫ + μ / 2 * ‖z - x‖ ^ 2 ≤
      qpObj H q z.ofLp := by
  have ht := qpObj_euclidean_taylor hH q x z
  have hlo := hlower (z.ofLp - x.ofLp)
  have hdot : (z.ofLp - x.ofLp) ⬝ᵥ (z.ofLp - x.ofLp) = ‖z - x‖ ^ 2 := by
    rw [← WithLp.ofLp_sub, euclidean_dotProduct_self]
  rw [hdot] at hlo; linarith

private lemma proxGradStep_qp_eq_pgdStep {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q : Fin ν → ℝ)
    {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i) {L : ℝ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin ν)) :
    TauCeti.proxGradStep (fun z ↦ WithLp.toLp 2 (H *ᵥ z.ofLp + q)) (boxInd lo hi)
        (Real.toNNReal L⁻¹) x =
      WithLp.toLp 2 (pgdStep H q lo hi (1 / L) x.ofLp) := by
  have hγ_pos : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hγ_coe : (Real.toNNReal L⁻¹ : ℝ) = 1 / L := by
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hL.le), one_div]
  rw [TauCeti.proxGradStep_def, proximalMap_box_eq_boxProj hlohi hγ_pos, pgdStep_eq_sub_grad]
  congr 2; funext i; simp [hγ_coe]

private lemma boxInd_xStar_min {ν : ℕ} (H : Matrix (Fin ν) (Fin ν) ℝ) (q : Fin ν → ℝ)
    {lo hi : Fin ν → ℝ} {uStar : Fin ν → ℝ} (huStar_mem : ∀ i, uStar i ∈ Icc (lo i) (hi i))
    (huStar_min : ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
      (1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + q ⬝ᵥ uStar ≤
        (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ v) :
    boxInd lo hi (WithLp.toLp 2 uStar) ≠ ⊤ ∧
      ∀ y : EuclideanSpace ℝ (Fin ν), boxInd lo hi y ≠ ⊤ →
        TauCeti.compositeObj (fun x ↦ qpObj H q x.ofLp) (boxInd lo hi) (WithLp.toLp 2 uStar) ≤
          TauCeti.compositeObj (fun x ↦ qpObj H q x.ofLp) (boxInd lo hi) y := by
  have hxStar_mem : WithLp.toLp 2 uStar ∈ boxSet lo hi := huStar_mem
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [boxInd, VariationalAnalysis.charIndicator_of_mem hxStar_mem]; exact EReal.zero_ne_top
  · have hyB : y ∈ boxSet lo hi :=
      not_not.mp ((VariationalAnalysis.charIndicator_eq_top_iff).not.mp hy)
    simp only [TauCeti.compositeObj_def, boxInd,
      VariationalAnalysis.charIndicator_of_mem hxStar_mem,
      VariationalAnalysis.charIndicator_of_mem hyB, EReal.toReal_zero, add_zero, qpObj_def]
    linarith [huStar_min y.ofLp hyB]

private lemma norm_affine_sq_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : ℝ) (hab : a + b = 1) (x y : H) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * ⟪x, y⟫ + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  nlinarith [norm_sub_sq_real x y,
    show a ^ 2 = a - a * b by rw [show b = 1 - a by linarith]; ring,
    show b ^ 2 = b - a * b by rw [show a = 1 - b by linarith]; ring]

private lemma qpObj_box_min_quad_growth {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.IsSymm)
    {μ : ℝ} (hμ : 0 < μ) (hlower : ∀ v : Fin ν → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (q : Fin ν → ℝ) {lo hi : Fin ν → ℝ}
    {uStar : Fin ν → ℝ} (huStar_mem : ∀ i, uStar i ∈ Icc (lo i) (hi i))
    (huStar_min : ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
      (1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + q ⬝ᵥ uStar ≤
        (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ v)
    {v : Fin ν → ℝ} (hv_mem : ∀ i, v i ∈ Icc (lo i) (hi i)) :
    (μ / 2) * ∑ i : Fin ν, (v i - uStar i) ^ 2 ≤
      ((1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ v) -
        ((1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + q ⬝ᵥ uStar) := by
  let d : Fin ν → ℝ := v - uStar
  let c : ℝ := (q + H *ᵥ uStar) ⬝ᵥ d
  let qd : ℝ := (1 / 2 : ℝ) * (d ⬝ᵥ (H *ᵥ d))
  have hd_dot : d ⬝ᵥ d = ∑ i : Fin ν, (v i - uStar i) ^ 2 := by
    simp only [dotProduct, d, Pi.sub_apply, sq]
  have hd_nn : 0 ≤ d ⬝ᵥ d := hd_dot ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hqd_lb : (μ / 2) * (d ⬝ᵥ d) ≤ qd := by dsimp only [qd]; linarith [hlower d]
  have hqd_nn : 0 ≤ qd := le_trans (mul_nonneg (by positivity) hd_nn) hqd_lb
  have hc_nn : 0 ≤ c := by
    by_contra hc_lt; push Not at hc_lt
    let t : ℝ := min 1 (-c / (2 * (qd + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hc_lt) (by positivity))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    let w : Fin ν → ℝ := (1 - t) • uStar + t • v
    have hw_mem : ∀ i, w i ∈ Icc (lo i) (hi i) := fun i ↦ convex_Icc (lo i) (hi i)
      (huStar_mem i) (hv_mem i) (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hwu : w - uStar = t • d := by
      ext i; simp only [w, d, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hexp : qpObj H q w - qpObj H q uStar = t * c + t ^ 2 * qd := by
      rw [qpObj_sub_eq hH q uStar w, hwu, dotProduct_smul, mulVec_smul, smul_dotProduct,
        dotProduct_smul]; simp only [smul_eq_mul, c, qd]; ring
    have hw_min : qpObj H q uStar ≤ qpObj H q w := by
      rw [qpObj_def, qpObj_def]; linarith [huStar_min w hw_mem]
    have hquad_nn : 0 ≤ c + t * qd :=
      nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t * (c + t * qd)) ht_pos
    have h2qd : t * (2 * (qd + 1)) ≤ -c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have h1 : (qd + 1) * (2 * t * qd) ≤ (qd + 1) * (-c) := by nlinarith
    linarith [le_of_mul_le_mul_left h1 (by positivity : 0 < qd + 1)]
  have hexp_v : qpObj H q v - qpObj H q uStar = c + qd := qpObj_sub_eq hH q uStar v
  rw [qpObj_def, qpObj_def] at hexp_v; rw [← hd_dot]; linarith

private lemma apgd_lyapunov_one_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {G : E → ℝ} {g : E → E} {ψ : E → EReal} {L μ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hsurr : TauCeti.IsScApgSurrogate G G g ψ L μ) (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : E} (hxStar_dom : ψ xStar ≠ ⊤)
    (hxStar_min : ∀ y : E, ψ y ≠ ⊤ → TauCeti.compositeObj G ψ xStar ≤ TauCeti.compositeObj G ψ y)
    (x₀ : E) :
    let x₁ := TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) x₀
    TauCeti.scApgLyapunov G ψ L μ xStar x₀ x₁ ≤
      2 * L * (1 - Real.sqrt (μ / L)) * ‖x₀ - xStar‖ ^ 2 := by
  intro x₁
  have hL : 0 < L := hμ.trans_le hμL; set q := Real.sqrt (μ / L)
  have hq_pos : 0 < q := Real.sqrt_pos.2 (div_pos hμ hL); have hq_ne : q ≠ 0 := hq_pos.ne'
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  have hLq2 : L * q ^ 2 = μ := by rw [Real.sq_sqrt (div_nonneg hμ.le hL.le)]; field_simp
  have hx₁_dom : ψ x₁ ≠ ⊤ :=
    TauCeti.apply_proxGradStep_ne_top g hψ hlsc hconv (Real.toNNReal_pos.2 (inv_pos.2 hL)) x₀
  have h3 := TauCeti.compositeObj_proxGradStep_surrogate_sub_le hψ hlsc hconv hsurr hL x₀ hxStar_dom
  have h2 := norm_sub_sq_real (x₁ - x₀) (xStar - x₀)
  rw [show (x₁ - x₀) - (xStar - x₀) = x₁ - xStar by abel, norm_sub_rev xStar x₀] at h2
  rw [norm_sub_rev xStar x₀] at h3
  have h2' : L / 2 * ‖x₁ - xStar‖ ^ 2 =
      L / 2 * ‖x₁ - x₀‖ ^ 2 - L * ⟪x₁ - x₀, xStar - x₀⟫ + L / 2 * ‖x₀ - xStar‖ ^ 2 := by
    rw [h2]; ring
  have hobj : TauCeti.compositeObj G ψ x₁ - TauCeti.compositeObj G ψ xStar ≤
      (L - μ) / 2 * ‖x₀ - xStar‖ ^ 2 - L / 2 * ‖x₁ - xStar‖ ^ 2 := by
    dsimp only [x₁] at h2' h3 ⊢; linarith
  have hobj_nn : 0 ≤ TauCeti.compositeObj G ψ x₁ - TauCeti.compositeObj G ψ xStar :=
    sub_nonneg.2 (hxStar_min x₁ hx₁_dom)
  have hnorm1_sq : ‖x₁ - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := le_of_mul_le_mul_left
    (by nlinarith [sq_nonneg ‖x₀ - xStar‖] : L / 2 * ‖x₁ - xStar‖ ^ 2 ≤ L / 2 * ‖x₀ - xStar‖ ^ 2)
    (by positivity)
  have hnorm1 : ‖x₁ - xStar‖ ≤ ‖x₀ - xStar‖ := by
    nlinarith [norm_nonneg (x₁ - xStar), norm_nonneg (x₀ - xStar)]
  set v₁ := TauCeti.scApgAnchor L μ x₀ x₁
  have hv_rel : q • (v₁ - xStar) = (x₁ - xStar) - (1 - q) • (x₀ - xStar) := by
    dsimp only [v₁]
    rw [TauCeti.scApgAnchor_def, smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hq_ne]; module
  have hv_sq : μ / 2 * ‖v₁ - xStar‖ ^ 2 = L / 2 * ‖x₁ - xStar‖ ^ 2 -
      L * (1 - q) * ⟪x₁ - xStar, x₀ - xStar⟫ + L / 2 * (1 - q) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
    have hv_lhs : q ^ 2 * ‖v₁ - xStar‖ ^ 2 = ‖q • (v₁ - xStar)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hq_pos.le, mul_pow]
    have hv_rhs : ‖(x₁ - xStar) - (1 - q) • (x₀ - xStar)‖ ^ 2 = ‖x₁ - xStar‖ ^ 2 -
        2 * (1 - q) * ⟪x₁ - xStar, x₀ - xStar⟫ + (1 - q) ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg h1q, mul_pow, real_inner_smul_right]
      ring
    have hq_eq := hv_lhs.trans ((congrArg (‖·‖ ^ 2) hv_rel).trans hv_rhs)
    calc μ / 2 * ‖v₁ - xStar‖ ^ 2 = L / 2 * (q ^ 2 * ‖v₁ - xStar‖ ^ 2) := by
          rw [← mul_assoc, show L / 2 * q ^ 2 = (L * q ^ 2) / 2 by ring, hLq2]
      _ = _ := by rw [hq_eq]; ring
  have hcs : -⟪x₁ - xStar, x₀ - xStar⟫ ≤ ‖x₀ - xStar‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hnorm1 (norm_nonneg (x₀ - xStar))
    linarith [abs_real_inner_le_norm (x₁ - xStar) (x₀ - xStar), neg_le_abs ⟪x₁ - xStar, x₀ - xStar⟫,
      show ‖x₀ - xStar‖ * ‖x₀ - xStar‖ = ‖x₀ - xStar‖ ^ 2 by ring]
  have hcs_scaled : -(L * (1 - q) * ⟪x₁ - xStar, x₀ - xStar⟫) ≤ L * (1 - q) * ‖x₀ - xStar‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg hL.le h1q)]
  have hcoeff : (L - μ) / 2 * ‖x₀ - xStar‖ ^ 2 + L / 2 * (1 - q) ^ 2 * ‖x₀ - xStar‖ ^ 2 =
      L * (1 - q) * ‖x₀ - xStar‖ ^ 2 := by rw [← hLq2]; ring
  rw [TauCeti.scApgLyapunov_def]
  change TauCeti.compositeObj G ψ x₁ - TauCeti.compositeObj G ψ xStar + μ / 2 * ‖v₁ - xStar‖ ^ 2 ≤
    2 * L * (1 - q) * ‖x₀ - xStar‖ ^ 2
  linarith

private lemma apgd_lyapunov_succ_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {G : E → ℝ} {g : E → E} {ψ : E → EReal} {L μ : ℝ}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2})
    (hsurr : TauCeti.IsScApgSurrogate G G g ψ L μ) (hμ : 0 < μ) (hμL : μ ≤ L)
    {z : E} (hz : ψ z ≠ ⊤) (xPrev : E) {xt : E} (hxt_dom : ψ xt ≠ ⊤) :
    let yt := xt + TauCeti.scApgMomentum L μ • (xt - xPrev)
    let xNext := TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) yt
    TauCeti.scApgLyapunov G ψ L μ z xt xNext ≤
      (1 - Real.sqrt (μ / L)) * TauCeti.scApgLyapunov G ψ L μ z xPrev xt := by
  intro yt xNext
  have hL : 0 < L := hμ.trans_le hμL; set q := Real.sqrt (μ / L)
  have hq_pos : 0 < q := Real.sqrt_pos.2 (div_pos hμ hL); have hq_ne : q ≠ 0 := hq_pos.ne'
  have hLq2 : L * q ^ 2 = μ := by rw [Real.sq_sqrt (div_nonneg hμ.le hL.le)]; field_simp
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
  set vt := TauCeti.scApgAnchor L μ xPrev xt; set vNext := TauCeti.scApgAnchor L μ xt xNext
  set pt := (1 - q) • vt + q • yt
  have hrel : (1 + q) • yt = xt + q • vt := by
    dsimp only [yt, vt]
    rw [TauCeti.scApgAnchor_def, TauCeti.scApgMomentum_eq_div_sqrt_div hμ.le hL,
      smul_add, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (by positivity),
      mul_div_cancel₀ _ hq_ne]; module
  have hinner : (1 - q) * (L * ⟪xNext - yt, xt - yt⟫) + q * (L * ⟪xNext - yt, z - yt⟫) =
      -(L * q) * ⟪xNext - yt, pt - z⟫ := by
    rw [show (1 - q) * (L * ⟪xNext - yt, xt - yt⟫) + q * (L * ⟪xNext - yt, z - yt⟫) =
        L * ⟪xNext - yt, (1 - q) • (xt - yt) + q • (z - yt)⟫ by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring,
      show (1 - q) • (xt - yt) + q • (z - yt) = (-q) • (pt - z) by
        rw [show xt - yt = (-q) • (vt - yt) by
          rw [show xt - yt = (1 + q) • yt - q • vt - yt by rw [hrel]; abel]; module]
        dsimp only [pt]; module, real_inner_smul_right]; ring
  have hv_sq : μ / 2 * ‖vNext - z‖ ^ 2 =
      μ / 2 * ‖pt - z‖ ^ 2 + (L * q) * ⟪xNext - yt, pt - z⟫ + L / 2 * ‖xNext - yt‖ ^ 2 := by
    rw [show vNext - z = (pt - z) + q⁻¹ • (xNext - yt) from smul_right_injective E hq_ne (by
      dsimp only; rw [smul_add, smul_inv_smul₀ hq_ne, smul_sub,
        show q • vNext = xNext - (1 - q) • xt by
          dsimp only [vNext]
          rw [TauCeti.scApgAnchor_def, smul_add, smul_smul, mul_div_cancel₀ _ hq_ne]; module,
        show xt = (1 + q) • yt - q • vt by rw [hrel]; abel]; dsimp only [pt]; module),
      norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq_pos.le), mul_pow,
      real_inner_smul_right, real_inner_comm (xNext - yt) (pt - z), ← hLq2]; field_simp
  have hpt_sq : ‖pt - z‖ ^ 2 ≤ (1 - q) * ‖vt - z‖ ^ 2 + q * ‖z - yt‖ ^ 2 := by
    rw [show pt - z = (1 - q) • (vt - z) + q • (yt - z) by dsimp only [pt]; module,
      norm_affine_sq_eq (1 - q) q (sub_add_cancel 1 q), norm_sub_rev yt z]
    nlinarith [mul_nonneg h1q hq_pos.le, sq_nonneg ‖(vt - z) - (yt - z)‖]
  rw [TauCeti.scApgLyapunov_def, TauCeti.scApgLyapunov_def]
  change (TauCeti.compositeObj G ψ xNext - TauCeti.compositeObj G ψ z) +
      μ / 2 * ‖vNext - z‖ ^ 2 ≤
    (1 - q) * ((TauCeti.compositeObj G ψ xt - TauCeti.compositeObj G ψ z) +
      μ / 2 * ‖vt - z‖ ^ 2)
  linarith [mul_le_mul_of_nonneg_left (TauCeti.compositeObj_proxGradStep_surrogate_sub_le hψ hlsc
      hconv hsurr hL yt hxt_dom) h1q,
    mul_le_mul_of_nonneg_left (TauCeti.compositeObj_proxGradStep_surrogate_sub_le hψ hlsc hconv
      hsurr hL yt hz) hq_pos.le,
    show 0 ≤ (1 - q) * (μ / 2 * ‖xt - yt‖ ^ 2) by positivity,
    mul_le_mul_of_nonneg_left hpt_sq (by positivity : 0 ≤ μ / 2)]

/-- **PGD linear convergence certificate**:
for symmetric `H` with Rayleigh bounds `0 < μ ≤ L` (i.e. `μ ‖v‖² ≤ vᵀ H v ≤ L ‖v‖²` for all `v`),
stepsize `α = 1 / L`, and unique box minimizer `uStar`, the `K`-step PGD iterate satisfies
`‖u_K - uStar‖₂² ≤ (1 - μ / L)^K * ‖u₀ - uStar‖₂²`. -/
theorem pgdIter_dist_sq_le {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.IsSymm)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlower : ∀ v : Fin ν → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (hupper : ∀ v : Fin ν → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ L * (v ⬝ᵥ v))
    (q : Fin ν → ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    {uStar : Fin ν → ℝ} (huStar_mem : ∀ i, uStar i ∈ Icc (lo i) (hi i))
    (huStar_min : ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
      (1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + q ⬝ᵥ uStar ≤
        (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ v)
    (u₀ : Fin ν → ℝ) (K : ℕ) :
    ∑ i : Fin ν, (pgdIter H q lo hi (fun _ ↦ 1 / L) u₀ K i - uStar i) ^ 2 ≤
      (1 - μ / L) ^ K * ∑ i : Fin ν, (u₀ i - uStar i) ^ 2 := by
  have hL : 0 < L := hμ.trans_le hμL
  let ψ : EuclideanSpace ℝ (Fin ν) → EReal := boxInd lo hi
  let g : EuclideanSpace ℝ (Fin ν) → EuclideanSpace ℝ (Fin ν) :=
    fun x ↦ WithLp.toLp 2 (H *ᵥ x.ofLp + q)
  let γ : NNReal := Real.toNNReal (1 / L)
  have hγ_pos : 0 < γ := Real.toNNReal_pos.2 (one_div_pos.2 hL)
  have hγ_coe : (γ : ℝ) = 1 / L := Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le)
  obtain ⟨hψ, hlsc, hconv⟩ := boxInd_properties hlohi
  have hstep_eq : ∀ x : EuclideanSpace ℝ (Fin ν),
      TauCeti.proxGradStep g ψ γ x = WithLp.toLp 2 (pgdStep H q lo hi (1 / L) x.ofLp) := by
    simpa only [γ, one_div] using proxGradStep_qp_eq_pgdStep H q hlohi hL
  have hiter_eq : ∀ k : ℕ,
      TauCeti.proxGradIter g ψ γ (WithLp.toLp 2 u₀) k =
        WithLp.toLp 2 (pgdIter H q lo hi (fun _ ↦ 1 / L) u₀ k) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [TauCeti.proxGradIter_succ, ih, hstep_eq, pgdIter_succ]
  obtain ⟨hxStar_dom, hxStar_min⟩ := boxInd_xStar_min H q huStar_mem huStar_min
  have hrate := TauCeti.norm_proxGradIter_sub_sq_le hψ hlsc hconv hγ_pos
    (qpObj_smooth hH hupper q) (qpObj_strong hH hlower q)
    (by rw [hγ_coe, one_div_mul_eq_div]; exact (div_le_one hL).mpr hμL)
    (by rw [hγ_coe, one_div_mul_cancel hL.ne'])
    hxStar_dom hxStar_min (WithLp.toLp 2 u₀) K
  rw [hiter_eq K, hγ_coe, one_div_mul_eq_div] at hrate
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, WithLp.ofLp_sub,
    Pi.sub_apply] using hrate

/-- **Uniform-in-$x_0$ PGD linear convergence bound on a bounded box**:
for any feasible starting point `u₀ ∈ [lo, hi]`, the squared distance to `uStar` is bounded
uniformly in `x₀` (depending only on the box squared diameter `∑ i, (hi i - lo i) ^ 2`). -/
theorem pgdIter_dist_sq_le_box_diam {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.IsSymm)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlower : ∀ v : Fin ν → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (hupper : ∀ v : Fin ν → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ L * (v ⬝ᵥ v))
    (q : Fin ν → ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    {uStar : Fin ν → ℝ} (huStar_mem : ∀ i, uStar i ∈ Icc (lo i) (hi i))
    (huStar_min : ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
      (1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + q ⬝ᵥ uStar ≤
        (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ v)
    {u₀ : Fin ν → ℝ} (hu₀_mem : ∀ i, u₀ i ∈ Icc (lo i) (hi i)) (K : ℕ) :
    ∑ i : Fin ν, (pgdIter H q lo hi (fun _ ↦ 1 / L) u₀ K i - uStar i) ^ 2 ≤
      (1 - μ / L) ^ K * ∑ i : Fin ν, (hi i - lo i) ^ 2 := by
  have h1 := pgdIter_dist_sq_le hH hμ hμL hlower hupper q hlohi huStar_mem huStar_min u₀ K
  have hbase : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one (hμ.trans_le hμL)).mpr hμL)
  refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (pow_nonneg hbase K))
  have habs : |u₀ i - uStar i| ≤ hi i - lo i := abs_le.mpr
    ⟨by linarith [(hu₀_mem i).1, (huStar_mem i).2], by linarith [(hu₀_mem i).2, (huStar_mem i).1]⟩
  rw [← sq_abs (u₀ i - uStar i)]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- **APGD accelerated linear convergence certificate**:
for symmetric `H` with Rayleigh bounds `0 < μ ≤ L`, Nesterov constant stepsize `α = 1 / L`, and
momentum `β = (√L - √μ) / (√L + √μ)`, starting from any `u₀`, the `K`-step APGD iterate
satisfies `‖u_K - uStar‖₂² ≤ (1 - √(μ / L))^K * ((4 * L / μ) * ‖u₀ - uStar‖₂²)`. -/
theorem apgdIter_dist_sq_le {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.IsSymm)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlower : ∀ v : Fin ν → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (hupper : ∀ v : Fin ν → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ L * (v ⬝ᵥ v))
    (q : Fin ν → ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    {uStar : Fin ν → ℝ} (huStar_mem : ∀ i, uStar i ∈ Icc (lo i) (hi i))
    (huStar_min : ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
      (1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + q ⬝ᵥ uStar ≤
        (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ v)
    (u₀ : Fin ν → ℝ) (K : ℕ) :
    let β : ℝ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    ∑ i : Fin ν, (apgdIter H q lo hi (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ K i - uStar i) ^ 2 ≤
      (1 - Real.sqrt (μ / L)) ^ K *
        ((4 * L / μ) * ∑ i : Fin ν, (u₀ i - uStar i) ^ 2) := by
  intro β
  have hL : 0 < L := hμ.trans_le hμL
  cases K with
  | zero =>
    simp only [apgdIter_zero, pow_zero, one_mul]
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ((one_le_div hμ).mpr (by linarith))
  | succ m =>
    let ψ : EuclideanSpace ℝ (Fin ν) → EReal := boxInd lo hi
    let f : EuclideanSpace ℝ (Fin ν) → ℝ := fun x ↦ qpObj H q x.ofLp
    let g : EuclideanSpace ℝ (Fin ν) → EuclideanSpace ℝ (Fin ν) :=
      fun x ↦ WithLp.toLp 2 (H *ᵥ x.ofLp + q)
    obtain ⟨hψ, hlsc, hconv⟩ := boxInd_properties hlohi
    have hsurr : TauCeti.IsScApgSurrogate f f g ψ L μ :=
      ⟨fun x z _ ↦ qpObj_strong hH hlower q x z, fun x y _ ↦ qpObj_smooth hH hupper q x y⟩
    obtain ⟨hxStar_dom, hxStar_min⟩ := boxInd_xStar_min H q huStar_mem huStar_min
    let x : ℕ → EuclideanSpace ℝ (Fin ν) := fun k ↦
      WithLp.toLp 2 (apgdIter H q lo hi (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ k)
    let y : ℕ → EuclideanSpace ℝ (Fin ν) := fun k ↦
      WithLp.toLp 2 (apgdExtrap H q lo hi (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ k)
    let xStar : EuclideanSpace ℝ (Fin ν) := WithLp.toLp 2 uStar
    have hy0 : y 0 = x 0 := rfl
    have hx_succ : ∀ k : ℕ,
        x (k + 1) = TauCeti.proxGradStep g ψ (Real.toNNReal L⁻¹) (y k) := fun k ↦ by
      dsimp only [x, y]; rw [apgdIter_succ, proxGradStep_qp_eq_pgdStep H q hlohi hL]
    have hy_succ : ∀ k : ℕ,
        y (k + 1) = x (k + 1) + TauCeti.scApgMomentum L μ • (x (k + 1) - x k) := fun k ↦ by
      ext i; dsimp only [x, y, β]
      rw [apgdExtrap_succ, ← TauCeti.scApgMomentum_def L μ]
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]; ring
    have hx_dom : ∀ k : ℕ, ψ (x (k + 1)) ≠ ⊤ := fun k ↦ by
      rw [hx_succ k]
      exact TauCeti.apply_proxGradStep_ne_top g hψ hlsc hconv
        (Real.toNNReal_pos.2 (inv_pos.2 hL)) (y k)
    have hqRate_nn : 0 ≤ 1 - Real.sqrt (μ / L) :=
      sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hL).2 hμL))
    have hlyap : ∀ k : ℕ,
        TauCeti.scApgLyapunov f ψ L μ xStar (x k) (x (k + 1)) ≤
          2 * L * (1 - Real.sqrt (μ / L)) ^ (k + 1) * ‖x 0 - xStar‖ ^ 2 := fun k ↦ by
      induction k with
      | zero =>
        rw [pow_one, hx_succ 0, hy0]
        exact apgd_lyapunov_one_step hψ hlsc hconv hsurr hμ hμL hxStar_dom hxStar_min (x 0)
      | succ k ih =>
        have hstep := apgd_lyapunov_succ_le hψ hlsc hconv hsurr hμ hμL hxStar_dom (x k) (hx_dom k)
        dsimp only at hstep; rw [← hy_succ k, ← hx_succ (k + 1)] at hstep
        calc TauCeti.scApgLyapunov f ψ L μ xStar (x (k + 1)) (x (k + 2))
            ≤ (1 - Real.sqrt (μ / L)) *
                TauCeti.scApgLyapunov f ψ L μ xStar (x k) (x (k + 1)) := hstep
          _ ≤ (1 - Real.sqrt (μ / L)) *
                (2 * L * (1 - Real.sqrt (μ / L)) ^ (k + 1) * ‖x 0 - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left ih hqRate_nn
          _ = 2 * L * (1 - Real.sqrt (μ / L)) ^ (k + 2) * ‖x 0 - xStar‖ ^ 2 := by ring
    have hxm_mem : ∀ i, apgdIter H q lo hi (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ (m + 1) i ∈
        Icc (lo i) (hi i) := fun i ↦ by
      rw [apgdIter_succ, pgdStep_def, boxProj_eq_vecHardTanh, vecHardTanh_apply]
      exact hardTanh_mem_Icc (hlohi i) _
    have hqg := qpObj_box_min_quad_growth hH hμ hlower q huStar_mem huStar_min hxm_mem
    have hxm_B : x (m + 1) ∈ boxSet lo hi := hxm_mem
    have hxStar_B : xStar ∈ boxSet lo hi := huStar_mem
    have hdiff_eq : TauCeti.compositeObj f ψ (x (m + 1)) - TauCeti.compositeObj f ψ xStar =
        ((1 / 2 : ℝ) * ((x (m + 1)).ofLp ⬝ᵥ (H *ᵥ (x (m + 1)).ofLp)) + q ⬝ᵥ (x (m + 1)).ofLp) -
        ((1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + q ⬝ᵥ uStar) := by
      simp only [TauCeti.compositeObj_def, ψ, boxInd,
        VariationalAnalysis.charIndicator_of_mem hxm_B,
        VariationalAnalysis.charIndicator_of_mem hxStar_B,
        EReal.toReal_zero, add_zero, f, qpObj_def, x, xStar]; ring
    have hlyap_m := hlyap m; rw [TauCeti.scApgLyapunov_def, hdiff_eq] at hlyap_m
    have hanchor_nn : 0 ≤ μ / 2 * ‖TauCeti.scApgAnchor L μ (x m) (x (m + 1)) - xStar‖ ^ 2 := by
      positivity
    have hnorm0 : ‖x 0 - xStar‖ ^ 2 = ∑ i : Fin ν, (u₀ i - uStar i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [x, xStar, Real.norm_eq_abs, sq_abs]
    rw [hnorm0] at hlyap_m
    have hmul : (μ / 2) *
        ∑ i : Fin ν, (apgdIter H q lo hi (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ (m + 1) i - uStar i) ^ 2 ≤
        (μ / 2) * ((1 - Real.sqrt (μ / L)) ^ (m + 1) *
          ((4 * L / μ) * ∑ i : Fin ν, (u₀ i - uStar i) ^ 2)) := by
      calc (μ / 2) * ∑ i : Fin ν,
            (apgdIter H q lo hi (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ (m + 1) i - uStar i) ^ 2
          ≤ 2 * L * (1 - Real.sqrt (μ / L)) ^ (m + 1) *
              ∑ i : Fin ν, (u₀ i - uStar i) ^ 2 := by linarith
        _ = (μ / 2) * ((1 - Real.sqrt (μ / L)) ^ (m + 1) *
              ((4 * L / μ) * ∑ i : Fin ν, (u₀ i - uStar i) ^ 2)) := by
            field_simp [hμ.ne']; ring
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- **Uniform-in-$x_0$ APGD accelerated linear convergence bound on a bounded box**:
for any feasible starting point `u₀ ∈ [lo, hi]`, the squared distance to `uStar` is bounded
uniformly in `x₀` (depending only on the box squared diameter `∑ i, (hi i - lo i) ^ 2`). -/
theorem apgdIter_dist_sq_le_box_diam {ν : ℕ} {H : Matrix (Fin ν) (Fin ν) ℝ} (hH : H.IsSymm)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlower : ∀ v : Fin ν → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v))
    (hupper : ∀ v : Fin ν → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ L * (v ⬝ᵥ v))
    (q : Fin ν → ℝ) {lo hi : Fin ν → ℝ} (hlohi : ∀ i, lo i ≤ hi i)
    {uStar : Fin ν → ℝ} (huStar_mem : ∀ i, uStar i ∈ Icc (lo i) (hi i))
    (huStar_min : ∀ v : Fin ν → ℝ, (∀ i, v i ∈ Icc (lo i) (hi i)) →
      (1 / 2 : ℝ) * (uStar ⬝ᵥ (H *ᵥ uStar)) + q ⬝ᵥ uStar ≤
        (1 / 2 : ℝ) * (v ⬝ᵥ (H *ᵥ v)) + q ⬝ᵥ v)
    {u₀ : Fin ν → ℝ} (hu₀_mem : ∀ i, u₀ i ∈ Icc (lo i) (hi i)) (K : ℕ) :
    let β : ℝ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    ∑ i : Fin ν, (apgdIter H q lo hi (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ K i - uStar i) ^ 2 ≤
      (1 - Real.sqrt (μ / L)) ^ K *
        ((4 * L / μ) * ∑ i : Fin ν, (hi i - lo i) ^ 2) := by
  intro β
  have h1 := apgdIter_dist_sq_le hH hμ hμL hlower hupper q hlohi huStar_mem huStar_min u₀ K
  have hbase : 0 ≤ 1 - Real.sqrt (μ / L) :=
    sub_nonneg.mpr (Real.sqrt_le_one.mpr ((div_le_one (hμ.trans_le hμL)).mpr hμL))
  refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ ?_) (div_nonneg (by linarith) hμ.le)) (pow_nonneg hbase K))
  have habs : |u₀ i - uStar i| ≤ hi i - lo i := abs_le.mpr
    ⟨by linarith [(hu₀_mem i).1, (huStar_mem i).2], by linarith [(hu₀_mem i).2, (huStar_mem i).1]⟩
  rw [← sq_abs (u₀ i - uStar i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2

end ConvergenceRates

end FirstOrderMethods

end Papers.arxiv_2401_05076
