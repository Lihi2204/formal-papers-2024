module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniela Lupu and Ion Necoara, "Exact representation and efficient approximations of linear model
predictive control laws via HardTanh type deep neural networks", arXiv:2401.05076 (v1),
https://arxiv.org/abs/2401.05076 (Systems and Control Letters, 2024). Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2401_05076.HTNN
public import Papers.arxiv_2401_05076.MPCQP

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Unfolded HardTanh Deep Neural Networks (`U-HTNN`), Structured Variants, and Lipschitz Robustness

This module formalizes Section 4 of Lupu and Necoara, *Exact representation and efficient
approximations of linear model predictive control laws via HardTanh type deep neural networks*
(`arXiv:2401.05076v1`):

1. **Unfolded HardTanh deep neural network (`U-HTNN`)** (Section 4, Eq. (20) / `\label{eq:1}`,
   lines 634–704): unrolled $\zeta$-layer ($\zeta \ge 2$) architecture with block weights
   $W^{[1]} \in \mathbb{R}^{2\nu \times \nu}$, $W^{[k]} \in \mathbb{R}^{2\nu \times 2\nu}$
   ($2 \le k \le \zeta - 1$), $W^{[\zeta]} = I_{2\nu}$, state biases
   $b^{[k]}(x_0) = [0; -\alpha^{[k]} Q_2^{[k]} x_0]$, mixed identity/HardTanh activations, and
   final extraction $\eta^{[\zeta]} = \{0, \mathcal{I}_d\}$ returning $\mathbf{u}_{\zeta - 1}$.
2. **Theorem 3 (Section 4, unlabeled, lines 702–704) — exact (A)PGD recovery and MPC convergence**:
   when $Q_1^{[k]} = \mathbf{H}$ and $Q_2^{[k]} = \mathbf{A}^\top \mathbf{Q} \mathbf{A}_N$ with
   $\mathbf{u}_0 = \mathbf{u}_1 = \mathbf{y}_1$, `U-HTNN` reproduces the exact $(\zeta - 1)$-step
   PGD ($\beta_k = 0$) and APGD iterates of Section 2.2 identically for every $x_0$, both on
   abstract QP data and specialized to `mpcHessian` and `mpcLinearTerm`, inheriting the PGD and
   accelerated APGD distance bounds to $\mathbf{u}^*(x_0)$. Every output coordinate is a min-max
   affine function of $x_0$ (Eq. (21) / `\label{mm-uhtnn}`).
3. **Structured and super-structured architectures (`S-U-HTNN`, `SS-U-HTNN`)** (Section 4.1,
   `\label{sec:suhtnn}`, lines 711–738): under $\mathbf{R} = I_\nu$, factorizing
   $Q_1^{[k]} = I_\nu + Q_{11}^{[k]} Q_{12}^{[k]}$ and $Q_2^{[k]} = Q_{11}^{[k]} Q_{21}^{[k]}$
   matches `U-HTNN` step weights for $k \ge 2$, while `SS-U-HTNN` imposes block-triangular
   sparsity on $Q_{11}^{[k]}, Q_{12}^{[k]}$ and $Q_{21}^{[k]} = \mathbf{A}_N(A^{[k]})$, recovering
   condensed MPC APGD iterates on any linear MPC system $(A, B, Q, P)$ with $R = I_{n_u}$.
4. **Lipschitz robustness certificates (`HTNN` and `U-HTNN`, Section 4.2, lines 743–752)**:
   `HardTanhNetwork.norm_eval_sub_le` proves $\|f(x_0 + \varepsilon) - f(x_0)\|_2 \le
   (\prod_{k=1}^\zeta \|W^{[k]}\|_2)\,\|\varepsilon\|_2$; for `U-HTNN`, the weight-norm product
   bounds $\mathbf{u}_0$-perturbations (`uhtnn_norm_eval_sub_u0_le`), while $x_0$-perturbations
   through the layer biases are bounded by `uhtnnStateLipConst` (`uhtnn_norm_eval_sub_x0_le`).

## Main declarations

- `Papers.arxiv_2401_05076.UhtnnParams`, `Papers.arxiv_2401_05076.uhtnnFirstWeight`,
  `Papers.arxiv_2401_05076.uhtnnStepWeight`, `Papers.arxiv_2401_05076.uhtnnBias`,
  `Papers.arxiv_2401_05076.uhtnnActivation`, `Papers.arxiv_2401_05076.uhtnn_firstLayer_apply`,
  `Papers.arxiv_2401_05076.uhtnn_stepLayer_apply`, `Papers.arxiv_2401_05076.uhtnnForward`,
  `Papers.arxiv_2401_05076.uhtnnEval`, `Papers.arxiv_2401_05076.isMinMaxAffineOn_uhtnnEval`.
- `Papers.arxiv_2401_05076.uhtnn_eq_apgdIter`, `Papers.arxiv_2401_05076.uhtnn_eq_pgdIter`,
  `Papers.arxiv_2401_05076.uhtnn_mpc_eq_apgdIter`, `Papers.arxiv_2401_05076.uhtnn_mpc_eq_pgdIter`,
  `Papers.arxiv_2401_05076.uhtnn_mpc_pgd_dist_sq_le`,
  `Papers.arxiv_2401_05076.uhtnn_mpc_apgd_dist_sq_le`,
  `Papers.arxiv_2401_05076.uhtnn_source_alpha_double_count_counterexample`.
- `Papers.arxiv_2401_05076.SuhtnnParams`, `Papers.arxiv_2401_05076.SuhtnnParams.toUhtnnParams`,
  `Papers.arxiv_2401_05076.suhtnnStepWeight_eq_uhtnnStepWeight`,
  `Papers.arxiv_2401_05076.suhtnn_firstWeight_missing_R_counterexample`,
  `Papers.arxiv_2401_05076.IsBlockLowerTriangular`,
  `Papers.arxiv_2401_05076.IsBlockUpperTriangular`,
  `Papers.arxiv_2401_05076.mpcPredMatrix_isBlockLowerTriangular`,
  `Papers.arxiv_2401_05076.mpcPredTransposeMulStateCost_isBlockUpperTriangular`,
  `Papers.arxiv_2401_05076.SsuhtnnParams`, `Papers.arxiv_2401_05076.SsuhtnnParams.toSuhtnnParams`,
  `Papers.arxiv_2401_05076.suhtnn_mpc_exact_recovery`,
  `Papers.arxiv_2401_05076.ssuhtnn_mpc_exact_recovery`.
- `Papers.arxiv_2401_05076.eucNorm`, `Papers.arxiv_2401_05076.sumEucNorm`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.lipConst`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.norm_eval_sub_le`,
  `Papers.arxiv_2401_05076.uhtnnWeightLipProd`,
  `Papers.arxiv_2401_05076.uhtnn_norm_eval_sub_u0_le`,
  `Papers.arxiv_2401_05076.uhtnnStateLipConst`,
  `Papers.arxiv_2401_05076.uhtnn_norm_eval_sub_x0_le`,
  `Papers.arxiv_2401_05076.uhtnn_weight_prod_not_x0_lip_counterexample`.

## Source correspondence

Corresponds to `main_rev1.tex` (`arXiv:2401.05076v1`):

- Section 4, Eq. (20)–(21) (lines 639–691):
  `Papers.arxiv_2401_05076.UhtnnParams`, `Papers.arxiv_2401_05076.uhtnnFirstWeight`,
  `Papers.arxiv_2401_05076.uhtnnStepWeight`, `Papers.arxiv_2401_05076.uhtnnBias`,
  `Papers.arxiv_2401_05076.uhtnnActivation`, `Papers.arxiv_2401_05076.uhtnnForward`,
  `Papers.arxiv_2401_05076.uhtnnEval`, `Papers.arxiv_2401_05076.isMinMaxAffineOn_uhtnnEval`.
- Section 4, Theorem 3 (unlabeled, lines 702–704) and Eq. (10) bridge:
  `Papers.arxiv_2401_05076.uhtnn_eq_apgdIter`, `Papers.arxiv_2401_05076.uhtnn_eq_pgdIter`,
  `Papers.arxiv_2401_05076.uhtnn_mpc_eq_apgdIter`, `Papers.arxiv_2401_05076.uhtnn_mpc_eq_pgdIter`,
  `Papers.arxiv_2401_05076.uhtnn_mpc_pgd_dist_sq_le`,
  `Papers.arxiv_2401_05076.uhtnn_mpc_apgd_dist_sq_le`,
  `Papers.arxiv_2401_05076.uhtnn_source_alpha_double_count_counterexample`.
- Section 4.1 (lines 711–738):
  `Papers.arxiv_2401_05076.SuhtnnParams`,
  `Papers.arxiv_2401_05076.suhtnnStepWeight_eq_uhtnnStepWeight`,
  `Papers.arxiv_2401_05076.suhtnn_firstWeight_missing_R_counterexample`,
  `Papers.arxiv_2401_05076.mpcPredMatrix_isBlockLowerTriangular`,
  `Papers.arxiv_2401_05076.mpcPredTransposeMulStateCost_isBlockUpperTriangular`,
  `Papers.arxiv_2401_05076.SsuhtnnParams`, `Papers.arxiv_2401_05076.SsuhtnnParams.toSuhtnnParams`,
  `Papers.arxiv_2401_05076.suhtnn_mpc_exact_recovery`,
  `Papers.arxiv_2401_05076.ssuhtnn_mpc_exact_recovery`.
- Section 4.2 (lines 743–752):
  `Papers.arxiv_2401_05076.HardTanhNetwork.lipConst`,
  `Papers.arxiv_2401_05076.HardTanhNetwork.norm_eval_sub_le`,
  `Papers.arxiv_2401_05076.uhtnn_norm_eval_sub_u0_le`,
  `Papers.arxiv_2401_05076.uhtnnStateLipConst`,
  `Papers.arxiv_2401_05076.uhtnn_norm_eval_sub_x0_le`,
  `Papers.arxiv_2401_05076.uhtnn_weight_prod_not_x0_lip_counterexample`.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2401_05076

/-! ### 1. Unfolded HardTanh deep neural networks (`U-HTNN`) and MPC recovery -/

section UHTNN

/-- Parameter bundle for an unfolded HardTanh deep neural network (`U-HTNN`) with `K` active
unfolded steps (total depth `ζ = K + 1` when `K ≥ 1`), control horizon dimension `ν`, and state
dimension `nx`:
- Active layer `0`: weight $[I_\nu; I_\nu - \alpha_0 Q_1(0)]$, bias $[0; -\alpha_0 Q_2(0) x_0]$.
- Active layer `k + 1`: weight $\begin{bmatrix} 0 & I_\nu \\ -\beta_k (I_\nu - \alpha_{k+1}
  Q_1(k+1)) & (1 + \beta_k)(I_\nu - \alpha_{k+1} Q_1(k+1)) \end{bmatrix}$, bias
  $[0; -\alpha_{k+1} Q_2(k+1) x_0]$.
- Final readout layer: identity weight and zero bias extracting the bottom `ν` coordinates. -/
@[ext]
structure UhtnnParams (nx ν K : ℕ) where
  /-- Learned curvature matrices $Q_1(k) \in \mathbb{R}^{\nu \times \nu}$. -/
  Q₁ : Fin K → Matrix (Fin ν) (Fin ν) ℝ
  /-- Learned state-to-gradient matrices $Q_2(k) \in \mathbb{R}^{\nu \times n_x}$. -/
  Q₂ : Fin K → Matrix (Fin ν) (Fin nx) ℝ
  /-- Layer step sizes $\alpha_k$. -/
  α : Fin K → ℝ
  /-- Extrapolation coefficients $\beta_k$ (setting $\beta = 0$ specializes APGD to PGD). -/
  β : Fin K → ℝ
  /-- Input box lower bounds $\underline{\mathbf{u}} \in \mathbb{R}^\nu$. -/
  lo : Fin ν → ℝ
  /-- Input box upper bounds $\overline{\mathbf{u}} \in \mathbb{R}^\nu$. -/
  hi : Fin ν → ℝ
  /-- Coordinatewise box validity $\underline{\mathbf{u}}_i \le \overline{\mathbf{u}}_i$. -/
  lo_le_hi : ∀ i, lo i ≤ hi i

/-- First-layer weight matrix $\begin{bmatrix} I_\nu \\ I_\nu - \alpha Q_1 \end{bmatrix} \in
\mathbb{R}^{(\nu + \nu) \times \nu}$ of an unfolded HardTanh network. -/
def uhtnnFirstWeight {ν : ℕ} (α : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) :
    Matrix (Fin ν ⊕ Fin ν) (Fin ν) ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl i => (1 : Matrix (Fin ν) (Fin ν) ℝ) i j
    | Sum.inr i => (1 - α • Q₁) i j

/-- Defining formula for `Optimization.uhtnnFirstWeight`. -/
theorem uhtnnFirstWeight_def {ν : ℕ} (α : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) :
    uhtnnFirstWeight α Q₁ = Matrix.of fun r j ↦ match r with
      | Sum.inl i => (1 : Matrix (Fin ν) (Fin ν) ℝ) i j
      | Sum.inr i => (1 - α • Q₁) i j := rfl

@[simp, grind =]
theorem uhtnnFirstWeight_inl {ν : ℕ} (α : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) (i j : Fin ν) :
    uhtnnFirstWeight α Q₁ (Sum.inl i) j = (1 : Matrix (Fin ν) (Fin ν) ℝ) i j := rfl

@[simp, grind =]
theorem uhtnnFirstWeight_inr {ν : ℕ} (α : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) (i j : Fin ν) :
    uhtnnFirstWeight α Q₁ (Sum.inr i) j = (1 - α • Q₁) i j := rfl

/-- Intermediate-layer weight matrix $\begin{bmatrix} 0 & I_\nu \\ -\beta (I_\nu - \alpha Q_1) &
(1 + \beta)(I_\nu - \alpha Q_1) \end{bmatrix} \in \mathbb{R}^{(\nu + \nu) \times (\nu + \nu)}$ of
an unfolded HardTanh network. -/
def uhtnnStepWeight {ν : ℕ} (α β : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) :
    Matrix (Fin ν ⊕ Fin ν) (Fin ν ⊕ Fin ν) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl i, Sum.inr j => (1 : Matrix (Fin ν) (Fin ν) ℝ) i j
    | Sum.inr i, Sum.inl j => (-(β • (1 - α • Q₁))) i j
    | Sum.inr i, Sum.inr j => ((1 + β) • (1 - α • Q₁)) i j

/-- Defining formula for `Optimization.uhtnnStepWeight`. -/
theorem uhtnnStepWeight_def {ν : ℕ} (α β : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) :
    uhtnnStepWeight α β Q₁ = Matrix.of fun r c ↦ match r, c with
      | Sum.inl _, Sum.inl _ => 0
      | Sum.inl i, Sum.inr j => (1 : Matrix (Fin ν) (Fin ν) ℝ) i j
      | Sum.inr i, Sum.inl j => (-(β • (1 - α • Q₁))) i j
      | Sum.inr i, Sum.inr j => ((1 + β) • (1 - α • Q₁)) i j := rfl

@[simp, grind =]
theorem uhtnnStepWeight_inl_inl {ν : ℕ} (α β : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) (i j : Fin ν) :
    uhtnnStepWeight α β Q₁ (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem uhtnnStepWeight_inl_inr {ν : ℕ} (α β : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) (i j : Fin ν) :
    uhtnnStepWeight α β Q₁ (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin ν) (Fin ν) ℝ) i j := rfl

@[simp, grind =]
theorem uhtnnStepWeight_inr_inl {ν : ℕ} (α β : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) (i j : Fin ν) :
    uhtnnStepWeight α β Q₁ (Sum.inr i) (Sum.inl j) = (-(β • (1 - α • Q₁))) i j := rfl

@[simp, grind =]
theorem uhtnnStepWeight_inr_inr {ν : ℕ} (α β : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ) (i j : Fin ν) :
    uhtnnStepWeight α β Q₁ (Sum.inr i) (Sum.inr j) = ((1 + β) • (1 - α • Q₁)) i j := rfl

/-- State-dependent layer bias vector $\begin{bmatrix} 0 \\ -\alpha Q_2 x_0 \end{bmatrix}$ on
`Fin ν ⊕ Fin ν`. -/
def uhtnnBias {nx ν : ℕ} (α : ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) :
    Fin ν ⊕ Fin ν → ℝ :=
  Sum.elim 0 (-(α • (Q₂ *ᵥ x₀)))

/-- Defining formula for `Optimization.uhtnnBias`. -/
theorem uhtnnBias_def {nx ν : ℕ} (α : ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) :
    uhtnnBias α Q₂ x₀ = Sum.elim (0 : Fin ν → ℝ) (-(α • (Q₂ *ᵥ x₀))) := rfl

@[simp, grind =]
theorem uhtnnBias_inl {nx ν : ℕ} (α : ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (x₀ : Fin nx → ℝ)
    (i : Fin ν) : uhtnnBias α Q₂ x₀ (Sum.inl i) = 0 := rfl

@[simp, grind =]
theorem uhtnnBias_inr {nx ν : ℕ} (α : ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (x₀ : Fin nx → ℝ)
    (i : Fin ν) : uhtnnBias α Q₂ x₀ (Sum.inr i) = -(α * (Q₂ *ᵥ x₀) i) := rfl

/-- Mixed identity and coordinatewise HardTanh activation on `Fin ν ⊕ Fin ν`, acting as the
identity on the top `Fin ν` block and as `vecHardTanh lo hi` on the bottom `Fin ν` block. -/
def uhtnnActivation {ν : ℕ} (lo hi : Fin ν → ℝ) (z : Fin ν ⊕ Fin ν → ℝ) : Fin ν ⊕ Fin ν → ℝ :=
  Sum.elim (fun i ↦ z (Sum.inl i)) (vecHardTanh lo hi (fun i ↦ z (Sum.inr i)))

/-- Defining formula for `Optimization.uhtnnActivation`. -/
theorem uhtnnActivation_def {ν : ℕ} (lo hi : Fin ν → ℝ) (z : Fin ν ⊕ Fin ν → ℝ) :
    uhtnnActivation lo hi z =
      Sum.elim (fun i ↦ z (Sum.inl i)) (vecHardTanh lo hi (fun i ↦ z (Sum.inr i))) := rfl

@[simp, grind =]
theorem uhtnnActivation_inl {ν : ℕ} (lo hi : Fin ν → ℝ) (z : Fin ν ⊕ Fin ν → ℝ) (i : Fin ν) :
    uhtnnActivation lo hi z (Sum.inl i) = z (Sum.inl i) := rfl

@[simp, grind =]
theorem uhtnnActivation_inr {ν : ℕ} (lo hi : Fin ν → ℝ) (z : Fin ν ⊕ Fin ν → ℝ) (i : Fin ν) :
    uhtnnActivation lo hi z (Sum.inr i) = hardTanh (lo i) (hi i) (z (Sum.inr i)) := rfl

/-- Exact action of `uhtnnFirstWeight` plus `uhtnnBias` followed by `uhtnnActivation` on `u₀`. -/
theorem uhtnn_firstLayer_apply {nx ν : ℕ} (α : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi u₀ : Fin ν → ℝ) (x₀ : Fin nx → ℝ) :
    uhtnnActivation lo hi (uhtnnFirstWeight α Q₁ *ᵥ u₀ + uhtnnBias α Q₂ x₀) =
      Sum.elim u₀ (vecHardTanh lo hi ((1 - α • Q₁) *ᵥ u₀ - α • (Q₂ *ᵥ x₀))) := by
  ext r; cases r with
  | inl i =>
    simp only [uhtnnActivation_inl, Sum.elim_inl, Pi.add_apply, uhtnnBias_inl, add_zero]
    exact congrFun (Matrix.one_mulVec u₀) i
  | inr i =>
    simp only [uhtnnActivation_inr, Sum.elim_inr, vecHardTanh_apply, Pi.add_apply, uhtnnBias_inr,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 1

/-- Exact action of `uhtnnStepWeight` plus `uhtnnBias` followed by `uhtnnActivation` on a stacked
state `Sum.elim uPrev uCurr`. -/
theorem uhtnn_stepLayer_apply {nx ν : ℕ} (α β : ℝ) (Q₁ : Matrix (Fin ν) (Fin ν) ℝ)
    (Q₂ : Matrix (Fin ν) (Fin nx) ℝ) (lo hi uPrev uCurr : Fin ν → ℝ) (x₀ : Fin nx → ℝ) :
    uhtnnActivation lo hi (uhtnnStepWeight α β Q₁ *ᵥ Sum.elim uPrev uCurr + uhtnnBias α Q₂ x₀) =
      Sum.elim uCurr (vecHardTanh lo hi
        ((1 - α • Q₁) *ᵥ ((1 + β) • uCurr - β • uPrev) - α • (Q₂ *ᵥ x₀))) := by
  ext r; cases r with
  | inl i =>
    simp only [uhtnnActivation_inl, Sum.elim_inl, Pi.add_apply, uhtnnBias_inl, add_zero,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, uhtnnStepWeight_inl_inl,
      uhtnnStepWeight_inl_inr, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr]
    exact congrFun (Matrix.one_mulVec uCurr) i
  | inr i =>
    simp only [uhtnnActivation_inr, Sum.elim_inr, vecHardTanh_apply, Pi.add_apply, uhtnnBias_inr,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    have hmv : (uhtnnStepWeight α β Q₁ *ᵥ Sum.elim uPrev uCurr) (Sum.inr i) =
        ((1 - α • Q₁) *ᵥ ((1 + β) • uCurr - β • uPrev)) i := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, uhtnnStepWeight_inr_inl,
        uhtnnStepWeight_inr_inr, Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Pi.sub_apply, Pi.smul_apply, mul_sub]
      rw [Finset.sum_sub_distrib, show (∑ x : Fin ν, -(β * (1 - α • Q₁) i x) * uPrev x) =
          -(∑ x : Fin ν, (1 - α • Q₁) i x * (β * uPrev x)) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        show (∑ x : Fin ν, (1 + β) * (1 - α • Q₁) i x * uCurr x) =
          ∑ x : Fin ν, (1 - α • Q₁) i x * ((1 + β) * uCurr x) from
            Finset.sum_congr rfl fun _ _ ↦ by ring]
      ring
    rw [hmv]; ring

/-- Forward pass of an unfolded HardTanh network with `K + 1` active layers through layers
`0, …, k` (`k : Fin (K + 1)`), producing the stacked pair `Fin ν ⊕ Fin ν → ℝ`. -/
def uhtnnForward {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (u₀ : Fin ν → ℝ)
    (x₀ : Fin nx → ℝ) : Fin (K + 1) → Fin ν ⊕ Fin ν → ℝ :=
  Fin.induction
    (uhtnnActivation P.lo P.hi (uhtnnFirstWeight (P.α 0) (P.Q₁ 0) *ᵥ u₀ +
      uhtnnBias (P.α 0) (P.Q₂ 0) x₀))
    (fun k prev ↦ uhtnnActivation P.lo P.hi
      (uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ) *ᵥ prev +
        uhtnnBias (P.α k.succ) (P.Q₂ k.succ) x₀))

/-- Defining recursion for `Optimization.uhtnnForward`. -/
theorem uhtnnForward_def {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (u₀ : Fin ν → ℝ)
    (x₀ : Fin nx → ℝ) :
    uhtnnForward P u₀ x₀ = Fin.induction
      (uhtnnActivation P.lo P.hi (uhtnnFirstWeight (P.α 0) (P.Q₁ 0) *ᵥ u₀ +
        uhtnnBias (P.α 0) (P.Q₂ 0) x₀))
      (fun k prev ↦ uhtnnActivation P.lo P.hi
        (uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ) *ᵥ prev +
          uhtnnBias (P.α k.succ) (P.Q₂ k.succ) x₀)) := rfl

@[simp, grind =]
theorem uhtnnForward_zero {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (u₀ : Fin ν → ℝ)
    (x₀ : Fin nx → ℝ) : uhtnnForward P u₀ x₀ 0 = uhtnnActivation P.lo P.hi
      (uhtnnFirstWeight (P.α 0) (P.Q₁ 0) *ᵥ u₀ + uhtnnBias (P.α 0) (P.Q₂ 0) x₀) :=
  Fin.induction_zero ..

@[simp, grind =]
theorem uhtnnForward_succ {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (u₀ : Fin ν → ℝ)
    (x₀ : Fin nx → ℝ) (k : Fin K) : uhtnnForward P u₀ x₀ k.succ = uhtnnActivation P.lo P.hi
      (uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ) *ᵥ
        uhtnnForward P u₀ x₀ k.castSucc + uhtnnBias (P.α k.succ) (P.Q₂ k.succ) x₀) :=
  Fin.induction_succ ..

/-- Output evaluation of an unfolded HardTanh network with `K + 1` active layers (total depth
`ζ = K + 2`), applying the final readout projection onto the bottom `Fin ν` coordinates. -/
def uhtnnEval {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (u₀ : Fin ν → ℝ)
    (x₀ : Fin nx → ℝ) : Fin ν → ℝ :=
  fun i ↦ uhtnnForward P u₀ x₀ (Fin.last K) (Sum.inr i)

/-- Defining formula for `Optimization.uhtnnEval`. -/
theorem uhtnnEval_def {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (u₀ : Fin ν → ℝ)
    (x₀ : Fin nx → ℝ) :
    uhtnnEval P u₀ x₀ = fun i ↦ uhtnnForward P u₀ x₀ (Fin.last K) (Sum.inr i) := rfl

@[simp, grind =]
theorem uhtnnEval_apply {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (u₀ : Fin ν → ℝ)
    (x₀ : Fin nx → ℝ) (i : Fin ν) :
    uhtnnEval P u₀ x₀ i = uhtnnForward P u₀ x₀ (Fin.last K) (Sum.inr i) := rfl

/-- Every output coordinate of `uhtnnEval P u₀` is globally a min-max affine function of the
initial state `x₀ ∈ ℝ^{nx}`. -/
theorem isMinMaxAffineOn_uhtnnEval {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1))
    (u₀ : Fin ν → ℝ) (i : Fin ν) :
    IsMinMaxAffineOn Set.univ (fun x₀ : Fin nx → ℝ ↦ uhtnnEval P u₀ x₀ i) := by
  suffices h : ∀ k : Fin (K + 1), ∀ r : Fin ν ⊕ Fin ν,
      IsMinMaxAffineOn Set.univ (fun x₀ : Fin nx → ℝ ↦ uhtnnForward P u₀ x₀ k r) from
    h (Fin.last K) (Sum.inr i)
  intro k; induction k using Fin.induction with
  | zero =>
    intro r
    rw [show (fun x₀ ↦ uhtnnForward P u₀ x₀ 0 r) = fun x₀ ↦ (Sum.elim u₀ (vecHardTanh P.lo P.hi
        ((1 - P.α 0 • P.Q₁ 0) *ᵥ u₀ - P.α 0 • (P.Q₂ 0 *ᵥ x₀)))) r by
      funext x₀; rw [uhtnnForward_zero, uhtnn_firstLayer_apply]]
    cases r with
    | inl j => exact isMinMaxAffineOn_const Set.univ (u₀ j)
    | inr j =>
      refine ((isMinMaxAffineOn_affine Set.univ (-P.α 0 • P.Q₂ 0 j)
        (((1 - P.α 0 • P.Q₁ 0) *ᵥ u₀) j)).hardTanh (P.lo j) (P.hi j)).congr fun x₀ _ ↦ ?_
      simp only [Sum.elim_inr, vecHardTanh_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec,
        dotProduct, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
      congr 1; ring
  | succ k ih =>
    intro r
    have hpre : ∀ s : Fin ν ⊕ Fin ν, IsMinMaxAffineOn Set.univ (fun x₀ : Fin nx → ℝ ↦
        (uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ) *ᵥ
            uhtnnForward P u₀ x₀ k.castSucc + uhtnnBias (P.α k.succ) (P.Q₂ k.succ) x₀) s) :=
      fun s ↦ by
        refine (isMinMaxAffineOn_sum Finset.univ fun c _ ↦ (ih c).smul _).add ?_
        cases s with
        | inl _ => exact isMinMaxAffineOn_const Set.univ 0
        | inr j =>
          refine (isMinMaxAffineOn_affine Set.univ (-P.α k.succ • P.Q₂ k.succ j) 0).congr
            fun x₀ _ ↦ ?_
          simp only [uhtnnBias_inr, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
            add_zero, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_assoc]
    cases r with
    | inl j => refine (hpre (Sum.inl j)).congr fun x₀ _ ↦ by rw [uhtnnForward_succ]; rfl
    | inr j =>
      refine ((hpre (Sum.inr j)).hardTanh (P.lo j) (P.hi j)).congr fun x₀ _ ↦ ?_
      rw [uhtnnForward_succ]; rfl

/-- When $Q_1(k) = H$ and $Q_2(k) = Q_2$ across all `K + 1` active layers, with step sizes
`α` and extrapolation coefficients `β`, `uhtnnForward` at every layer `k` reproduces the exact
APGD iterate pair `(u_k, u_{k+1})` for linear term `Q₂ *ᵥ x₀`, and `uhtnnEval` equals `apgdIter`
at step `K + 1`. -/
theorem uhtnn_eq_apgdIter {nx ν K : ℕ}
    (H : Matrix (Fin ν) (Fin ν) ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ)
    (lo hi : Fin ν → ℝ) (hlohi : ∀ i, lo i ≤ hi i)
    (α β : ℕ → ℝ) (u₀ : Fin ν → ℝ) (x₀ : Fin nx → ℝ) :
    let P : UhtnnParams nx ν (K + 1) :=
      { Q₁ := fun _ ↦ H, Q₂ := fun _ ↦ Q₂, α := fun k ↦ α k.val, β := fun k ↦ β k.val,
        lo := lo, hi := hi, lo_le_hi := hlohi }
    (∀ k : Fin (K + 1), uhtnnForward P u₀ x₀ k =
      Sum.elim (apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ k.val)
        (apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ (k.val + 1))) ∧
    uhtnnEval P u₀ x₀ = apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ (K + 1) := by
  intro P
  have hfwd : ∀ k : Fin (K + 1), uhtnnForward P u₀ x₀ k =
      Sum.elim (apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ k.val)
        (apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ (k.val + 1)) := fun k ↦ by
    induction k using Fin.induction with
    | zero => rw [uhtnnForward_zero, uhtnn_firstLayer_apply]; rfl
    | succ k ih =>
      rw [uhtnnForward_succ, ih, uhtnn_stepLayer_apply]
      have h1 : apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ (k.val + 1 + 1) = vecHardTanh lo hi
          ((1 - α (k.val + 1) • H) *ᵥ
            ((1 + β k.val) • apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ (k.val + 1) -
              β k.val • apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ k.val) -
            α (k.val + 1) • (Q₂ *ᵥ x₀)) := by
        rw [apgdIter_succ, apgdExtrap_succ, pgdStep_def, boxProj_eq_vecHardTanh]
      simpa [P, Fin.val_succ, Fin.val_castSucc] using congrArg
        (Sum.elim (apgdIter H (Q₂ *ᵥ x₀) lo hi α β u₀ (k.val + 1))) h1.symm
  refine ⟨hfwd, funext fun i ↦ ?_⟩
  rw [uhtnnEval_apply, hfwd (Fin.last K)]; simp

/-- Setting the extrapolation coefficients `β` to zero in an unfolded HardTanh network with
constant matrices `H` and `Q₂` reproduces the exact `(K + 1)`-step PGD iterate. -/
theorem uhtnn_eq_pgdIter {nx ν K : ℕ}
    (H : Matrix (Fin ν) (Fin ν) ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ)
    (lo hi : Fin ν → ℝ) (hlohi : ∀ i, lo i ≤ hi i)
    (α : ℕ → ℝ) (u₀ : Fin ν → ℝ) (x₀ : Fin nx → ℝ) :
    let P : UhtnnParams nx ν (K + 1) :=
      { Q₁ := fun _ ↦ H, Q₂ := fun _ ↦ Q₂, α := fun k ↦ α k.val, β := fun _ ↦ 0,
        lo := lo, hi := hi, lo_le_hi := hlohi }
    uhtnnEval P u₀ x₀ = pgdIter H (Q₂ *ᵥ x₀) lo hi α u₀ (K + 1) := by
  intro P; rw [(uhtnn_eq_apgdIter H Q₂ lo hi hlohi α (fun _ ↦ 0) u₀ x₀).2]
  exact apgdIter_zero_beta_eq_pgdIter H (Q₂ *ᵥ x₀) lo hi α u₀ (K + 1)

private lemma reindex_mpcLinearTerm {nx nu N : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (x₀ : Fin nx → ℝ) :
    Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
        ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P *
          mpcFreeMatrix (N := N) A) *ᵥ x₀ =
      mpcLinearTerm (N := N) A B Q P x₀ ∘ finProdFinEquiv.symm := by
  ext i; rw [Function.comp_apply, mpcLinearTerm_def]; rfl

/-- Exact recovery of condensed linear MPC APGD iterates by an unfolded HardTanh network
parameterized directly by `mpcHessian A B Q P R` and
`(mpcPredMatrix A B)ᵀ * mpcStateCostMatrix Q P * mpcFreeMatrix A` (whose action on `x₀` equals
`mpcLinearTerm A B Q P x₀`). -/
theorem uhtnn_mpc_eq_apgdIter {nx nu N K : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (lo hi : Fin N × Fin nu → ℝ) (hlohi : ∀ p, lo p ≤ hi p)
    (α β : ℕ → ℝ) (u₀ : Fin (N * nu) → ℝ) (x₀ : Fin nx → ℝ) :
    let H := Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcHessian (N := N) A B Q P R)
    let Q₂ := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
      ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A)
    let q := mpcLinearTerm (N := N) A B Q P x₀ ∘ finProdFinEquiv.symm
    let loFlat := lo ∘ finProdFinEquiv.symm
    let hiFlat := hi ∘ finProdFinEquiv.symm
    let P_net : UhtnnParams nx (N * nu) (K + 1) :=
      { Q₁ := fun _ ↦ H, Q₂ := fun _ ↦ Q₂, α := fun k ↦ α k.val, β := fun k ↦ β k.val,
        lo := loFlat, hi := hiFlat, lo_le_hi := fun i ↦ hlohi (finProdFinEquiv.symm i) }
    (∀ k : Fin (K + 1),
      uhtnnForward P_net u₀ x₀ k =
        Sum.elim (apgdIter H q loFlat hiFlat α β u₀ k.val)
          (apgdIter H q loFlat hiFlat α β u₀ (k.val + 1))) ∧
    uhtnnEval P_net u₀ x₀ = apgdIter H q loFlat hiFlat α β u₀ (K + 1) := by
  intro H Q₂ q loFlat hiFlat P_net
  have hq : Q₂ *ᵥ x₀ = q := reindex_mpcLinearTerm A B Q P x₀
  simpa only [hq] using
    uhtnn_eq_apgdIter H Q₂ loFlat hiFlat (fun i ↦ hlohi (finProdFinEquiv.symm i)) α β u₀ x₀

/-- Exact recovery of condensed linear MPC PGD iterates (`β = 0`) by an unfolded HardTanh network
parameterized by `mpcHessian A B Q P R` and
`(mpcPredMatrix A B)ᵀ * mpcStateCostMatrix Q P * mpcFreeMatrix A`. -/
theorem uhtnn_mpc_eq_pgdIter {nx nu N K : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (lo hi : Fin N × Fin nu → ℝ) (hlohi : ∀ p, lo p ≤ hi p)
    (α : ℕ → ℝ) (u₀ : Fin (N * nu) → ℝ) (x₀ : Fin nx → ℝ) :
    let H := Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcHessian (N := N) A B Q P R)
    let Q₂ := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
      ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A)
    let q := mpcLinearTerm (N := N) A B Q P x₀ ∘ finProdFinEquiv.symm
    let loFlat := lo ∘ finProdFinEquiv.symm
    let hiFlat := hi ∘ finProdFinEquiv.symm
    let P_net : UhtnnParams nx (N * nu) (K + 1) :=
      { Q₁ := fun _ ↦ H, Q₂ := fun _ ↦ Q₂, α := fun k ↦ α k.val, β := fun _ ↦ 0,
        lo := loFlat, hi := hiFlat, lo_le_hi := fun i ↦ hlohi (finProdFinEquiv.symm i) }
    uhtnnEval P_net u₀ x₀ = pgdIter H q loFlat hiFlat α u₀ (K + 1) := by
  intro H Q₂ q loFlat hiFlat P_net
  have hq : Q₂ *ᵥ x₀ = q := reindex_mpcLinearTerm A B Q P x₀
  simpa only [hq] using
    uhtnn_eq_pgdIter H Q₂ loFlat hiFlat (fun i ↦ hlohi (finProdFinEquiv.symm i)) α u₀ x₀

/-- Setting $Q_1(k) = \alpha_k H$ in an unfolded HardTanh network whose layer weights already form
$I_\nu - \alpha_k Q_1(k)$ squares the step size to $I_\nu - \alpha_k^2 H$ and therefore diverges
from the 1-step PGD iterate whenever $\alpha_0 = 1 / 2$ on positive-definite $H = I_1$. -/
theorem uhtnn_source_alpha_double_count_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q₂ : Matrix (Fin 1) (Fin 1) ℝ := 0
    let lo : Fin 1 → ℝ := fun _ ↦ -10
    let hi : Fin 1 → ℝ := fun _ ↦ 10
    let α : ℕ → ℝ := fun _ ↦ 1 / 2
    let u₀ : Fin 1 → ℝ := fun _ ↦ 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 0
    let P_literal : UhtnnParams 1 1 1 :=
      { Q₁ := fun k ↦ α k.val • H, Q₂ := fun _ ↦ Q₂, α := fun k ↦ α k.val, β := fun _ ↦ 0,
        lo := lo, hi := hi, lo_le_hi := fun _ ↦ by norm_num }
    H.PosDef ∧
    uhtnnEval P_literal u₀ x₀ 0 = 3 / 4 ∧
    pgdIter H (Q₂ *ᵥ x₀) lo hi α u₀ 1 0 = 1 / 2 ∧
    uhtnnEval P_literal u₀ x₀ ≠ pgdIter H (Q₂ *ᵥ x₀) lo hi α u₀ 1 := by
  intro H Q₂ lo hi α u₀ x₀ P_literal
  have hH : H.PosDef := Matrix.PosDef.one
  have hu : uhtnnEval P_literal u₀ x₀ 0 = 3 / 4 := by
    rw [uhtnnEval_apply, show Fin.last 0 = (0 : Fin 1) from rfl, uhtnnForward_zero,
      uhtnn_firstLayer_apply]
    simp only [P_literal, H, Q₂, lo, hi, α, u₀, x₀, Sum.elim_inr, vecHardTanh_apply,
      Matrix.zero_mulVec, smul_zero, sub_zero, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hardTanh_of_mem (by norm_num : (1 : ℝ) - 1 / 2 * (1 / 2 * 1) ∈ Icc (-10 : ℝ) 10)]
    norm_num
  have hpgd : pgdIter H (Q₂ *ᵥ x₀) lo hi α u₀ 1 0 = 1 / 2 := by
    simp only [pgdIter_succ, pgdIter_zero, pgdStep_def, boxProj_eq_vecHardTanh, vecHardTanh_apply,
      H, Q₂, lo, hi, α, u₀, x₀, Matrix.zero_mulVec, smul_zero, sub_zero, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hardTanh_of_mem (by norm_num : (1 : ℝ) - 1 / 2 * 1 ∈ Icc (-10 : ℝ) 10)]
    norm_num
  refine ⟨hH, hu, hpgd, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0; linarith

end UHTNN

/-! ### 2. Structured and super-structured unfolded architectures (`S-U-HTNN`, `SS-U-HTNN`) -/

section StructuredUHTNN

/-- Parameter bundle for a structured unfolded HardTanh network (`S-U-HTNN`) under unit input-cost
normalization, sharing the factor $Q_{11}(k) \in \mathbb{R}^{\nu \times n_{\mathrm{st}}}$ between
$Q_1(k) = I_\nu + Q_{11}(k) Q_{12}(k)$ and $Q_2(k) = Q_{11}(k) Q_{21}(k)$. -/
@[ext]
structure SuhtnnParams (nx ν nst K : ℕ) where
  /-- Shared factor $Q_{11}(k) \in \mathbb{R}^{\nu \times n_{\mathrm{st}}}$ modelling
  $\mathbf{A}^\top \mathbf{Q}$. -/
  Q₁₁ : Fin K → Matrix (Fin ν) (Fin nst) ℝ
  /-- Prediction-like factor $Q_{12}(k) \in \mathbb{R}^{n_{\mathrm{st}} \times \nu}$ modelling
  $\mathbf{A}$. -/
  Q₁₂ : Fin K → Matrix (Fin nst) (Fin ν) ℝ
  /-- Free-response factor $Q_{21}(k) \in \mathbb{R}^{n_{\mathrm{st}} \times n_x}$ modelling
  $\mathbf{A}_N$. -/
  Q₂₁ : Fin K → Matrix (Fin nst) (Fin nx) ℝ
  /-- Layer step sizes $\alpha_k$. -/
  α : Fin K → ℝ
  /-- Extrapolation coefficients $\beta_k$. -/
  β : Fin K → ℝ
  /-- Input box lower bounds. -/
  lo : Fin ν → ℝ
  /-- Input box upper bounds. -/
  hi : Fin ν → ℝ
  /-- Coordinatewise box validity. -/
  lo_le_hi : ∀ i, lo i ≤ hi i

/-- Canonical embedding of `SuhtnnParams` into `UhtnnParams` via
$Q_1(k) = I_\nu + Q_{11}(k) Q_{12}(k)$ and $Q_2(k) = Q_{11}(k) Q_{21}(k)$. -/
def SuhtnnParams.toUhtnnParams {nx ν nst K : ℕ} (S : SuhtnnParams nx ν nst K) :
    UhtnnParams nx ν K where
  Q₁ := fun k ↦ (1 : Matrix (Fin ν) (Fin ν) ℝ) + S.Q₁₁ k * S.Q₁₂ k
  Q₂ := fun k ↦ S.Q₁₁ k * S.Q₂₁ k
  α := S.α
  β := S.β
  lo := S.lo
  hi := S.hi
  lo_le_hi := S.lo_le_hi

/-- Defining formula for `Optimization.SuhtnnParams.toUhtnnParams`. -/
theorem SuhtnnParams.toUhtnnParams_def {nx ν nst K : ℕ} (S : SuhtnnParams nx ν nst K) :
    S.toUhtnnParams =
      { Q₁ := fun k ↦ (1 : Matrix (Fin ν) (Fin ν) ℝ) + S.Q₁₁ k * S.Q₁₂ k
        Q₂ := fun k ↦ S.Q₁₁ k * S.Q₂₁ k
        α := S.α, β := S.β, lo := S.lo, hi := S.hi, lo_le_hi := S.lo_le_hi } := rfl

/-- The structured step blocks $W_1 = -\beta(1 - \alpha) I_\nu + \beta \alpha Q_{11} Q_{12}$ and
$W_2 = (1 + \beta)(1 - \alpha) I_\nu - (1 + \beta)\alpha Q_{11} Q_{12}$ assemble into
`uhtnnStepWeight α β (1 + Q₁₁ * Q₁₂)` identically. -/
theorem suhtnnStepWeight_eq_uhtnnStepWeight {ν nst : ℕ} (α β : ℝ)
    (Q₁₁ : Matrix (Fin ν) (Fin nst) ℝ) (Q₁₂ : Matrix (Fin nst) (Fin ν) ℝ) :
    let W₁ : Matrix (Fin ν) (Fin ν) ℝ :=
      (-(β * (1 - α))) • (1 : Matrix (Fin ν) (Fin ν) ℝ) + (β * α) • (Q₁₁ * Q₁₂)
    let W₂ : Matrix (Fin ν) (Fin ν) ℝ :=
      ((1 + β) * (1 - α)) • (1 : Matrix (Fin ν) (Fin ν) ℝ) - ((1 + β) * α) • (Q₁₁ * Q₁₂)
    (Matrix.of fun r c ↦ match r, c with
      | Sum.inl _, Sum.inl _ => (0 : ℝ)
      | Sum.inl i, Sum.inr j => (1 : Matrix (Fin ν) (Fin ν) ℝ) i j
      | Sum.inr i, Sum.inl j => W₁ i j
      | Sum.inr i, Sum.inr j => W₂ i j) =
      uhtnnStepWeight α β ((1 : Matrix (Fin ν) (Fin ν) ℝ) + Q₁₁ * Q₁₂) := by
  intro W₁ W₂; ext r c
  cases r <;> cases c <;>
    simp only [W₁, W₂, uhtnnStepWeight, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- For positive-definite $H = I_1 + Q_{11} Q_{12}$ with $Q_{11} = I_1$, $Q_{12} = I_1$, and step
size $\alpha = 1 / 4$, the exact first-layer bottom block
$I_1 - \alpha H = (1 - \alpha) I_1 - \alpha Q_{11} Q_{12}$ equals $1 / 2$, whereas omitting the
$-\alpha I_1$ contribution from the unit input-cost identity gives
$I_1 - \alpha Q_{11} Q_{12} = 3 / 4 \ne 1 / 2$. -/
theorem suhtnn_firstWeight_missing_R_counterexample :
    let α : ℝ := 1 / 4
    let Q₁₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q₁₂ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1 + Q₁₁ * Q₁₂
    H.PosDef ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - α • H) 0 0 = 1 / 2 ∧
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - α • (Q₁₁ * Q₁₂)) 0 0 = 3 / 4 ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ) - α • (Q₁₁ * Q₁₂) ≠
      (1 : Matrix (Fin 1) (Fin 1) ℝ) - α • H := by
  intro α Q₁₁ Q₁₂ H
  have hH : H.PosDef := by
    simpa only [H, Q₁₁, Q₁₂, Matrix.mul_one] using
      (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).add Matrix.PosDef.one
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - α • H) 0 0 = 1 / 2 := by
    simp only [α, H, Q₁₁, Q₁₂, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]; norm_num
  have h2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - α • (Q₁₁ * Q₁₂)) 0 0 = 3 / 4 := by
    simp only [α, Q₁₁, Q₁₂, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul]; norm_num
  refine ⟨hH, h1, h2, fun heq ↦ ?_⟩
  have h00 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) - α • (Q₁₁ * Q₁₂)) 0 0 =
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) - α • H) 0 0 := congrFun (congrFun heq 0) 0
  rw [h2, h1] at h00; norm_num at h00

/-- Block-lower-triangularity predicate on horizon-indexed matrices
`Matrix (Fin N × Fin nx) (Fin N × Fin nu) ℝ`: blocks strictly above the horizon diagonal vanish. -/
def IsBlockLowerTriangular {N nx nu : ℕ}
    (M : Matrix (Fin N × Fin nx) (Fin N × Fin nu) ℝ) : Prop :=
  ∀ t₁ t₂ : Fin N, t₁.val < t₂.val → ∀ i j, M (t₁, i) (t₂, j) = 0

/-- Characterization of `Optimization.IsBlockLowerTriangular`. -/
theorem isBlockLowerTriangular_iff {N nx nu : ℕ}
    (M : Matrix (Fin N × Fin nx) (Fin N × Fin nu) ℝ) :
    IsBlockLowerTriangular M ↔
      ∀ t₁ t₂ : Fin N, t₁.val < t₂.val → ∀ i j, M (t₁, i) (t₂, j) = 0 := Iff.rfl

/-- Block-upper-triangularity predicate on horizon-indexed matrices
`Matrix (Fin N × Fin nu) (Fin N × Fin nx) ℝ`: blocks strictly below the horizon diagonal vanish. -/
def IsBlockUpperTriangular {N nu nx : ℕ}
    (M : Matrix (Fin N × Fin nu) (Fin N × Fin nx) ℝ) : Prop :=
  ∀ t₁ t₂ : Fin N, t₂.val < t₁.val → ∀ j i, M (t₁, j) (t₂, i) = 0

/-- Characterization of `Optimization.IsBlockUpperTriangular`. -/
theorem isBlockUpperTriangular_iff {N nu nx : ℕ}
    (M : Matrix (Fin N × Fin nu) (Fin N × Fin nx) ℝ) :
    IsBlockUpperTriangular M ↔
      ∀ t₁ t₂ : Fin N, t₂.val < t₁.val → ∀ j i, M (t₁, j) (t₂, i) = 0 := Iff.rfl

/-- The forced-response MPC prediction matrix `mpcPredMatrix A B` is block-lower-triangular. -/
theorem mpcPredMatrix_isBlockLowerTriangular {N nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ) :
    IsBlockLowerTriangular (mpcPredMatrix (N := N) A B) := fun t₁ t₂ hlt i j ↦ by
  rw [mpcPredMatrix_apply, ite_eq_right (not_le.mpr hlt)]

/-- The transposed prediction times block-diagonal state cost product
`(mpcPredMatrix A B)ᵀ * mpcStateCostMatrix Q P` is block-upper-triangular. -/
theorem mpcPredTransposeMulStateCost_isBlockUpperTriangular {N nx nu : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) :
    IsBlockUpperTriangular
      ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P) :=
  fun t₁ t₂ hlt j i ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, mpcPredMatrix_apply,
      mpcStateCostMatrix_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases ht : t = t₂
    · subst ht; rw [ite_eq_right (not_le.mpr hlt), zero_mul]
    · simp [ht]

/-- Parameter bundle for a super-structured unfolded HardTanh network (`SS-U-HTNN`): `Q₁₁` is
block-upper-triangular, `Q₁₂` is block-lower-triangular, and the free-response factor is generated
from a learned state matrix `Amat k : Matrix (Fin nx) (Fin nx) ℝ` via `mpcFreeMatrix (Amat k)`. -/
@[ext]
structure SsuhtnnParams (nx nu N K : ℕ) where
  /-- Block-upper-triangular factor $Q_{11}(k)$. -/
  Q₁₁ : Fin K → Matrix (Fin N × Fin nu) (Fin N × Fin nx) ℝ
  /-- Block-lower-triangular factor $Q_{12}(k)$. -/
  Q₁₂ : Fin K → Matrix (Fin N × Fin nx) (Fin N × Fin nu) ℝ
  /-- Learned state transition matrix $A(k) \in \mathbb{R}^{n_x \times n_x}$ generating
  $Q_{21}(k) = \mathbf{A}_N(A(k))$. -/
  Amat : Fin K → Matrix (Fin nx) (Fin nx) ℝ
  /-- Block-upper-triangularity of $Q_{11}(k)$. -/
  Q₁₁_upper : ∀ k, IsBlockUpperTriangular (Q₁₁ k)
  /-- Block-lower-triangularity of $Q_{12}(k)$. -/
  Q₁₂_lower : ∀ k, IsBlockLowerTriangular (Q₁₂ k)
  /-- Layer step sizes $\alpha_k$. -/
  α : Fin K → ℝ
  /-- Extrapolation coefficients $\beta_k$. -/
  β : Fin K → ℝ
  /-- Horizon-stacked input box lower bounds. -/
  lo : Fin N × Fin nu → ℝ
  /-- Horizon-stacked input box upper bounds. -/
  hi : Fin N × Fin nu → ℝ
  /-- Coordinatewise box validity. -/
  lo_le_hi : ∀ p, lo p ≤ hi p

/-- Canonical flattening embedding of `SsuhtnnParams` into `SuhtnnParams` along `finProdFinEquiv`
(`Fin N × Fin nu ≃ Fin (N * nu)` and `Fin N × Fin nx ≃ Fin (N * nx)`). -/
def SsuhtnnParams.toSuhtnnParams {nx nu N K : ℕ} (SS : SsuhtnnParams nx nu N K) :
    SuhtnnParams nx (N * nu) (N * nx) K where
  Q₁₁ := fun k ↦ Matrix.of fun i j ↦ SS.Q₁₁ k (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  Q₁₂ := fun k ↦ Matrix.of fun i j ↦ SS.Q₁₂ k (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
  Q₂₁ := fun k ↦ Matrix.of fun i j ↦ mpcFreeMatrix (N := N) (SS.Amat k) (finProdFinEquiv.symm i) j
  α := SS.α
  β := SS.β
  lo := fun i ↦ SS.lo (finProdFinEquiv.symm i)
  hi := fun i ↦ SS.hi (finProdFinEquiv.symm i)
  lo_le_hi := fun i ↦ SS.lo_le_hi (finProdFinEquiv.symm i)

/-- Defining formula for `Optimization.SsuhtnnParams.toSuhtnnParams`. -/
theorem SsuhtnnParams.toSuhtnnParams_def {nx nu N K : ℕ} (SS : SsuhtnnParams nx nu N K) :
    SS.toSuhtnnParams =
      { Q₁₁ := fun k ↦ Matrix.of fun i j ↦
          SS.Q₁₁ k (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
        Q₁₂ := fun k ↦ Matrix.of fun i j ↦
          SS.Q₁₂ k (finProdFinEquiv.symm i) (finProdFinEquiv.symm j)
        Q₂₁ := fun k ↦ Matrix.of fun i j ↦
          mpcFreeMatrix (N := N) (SS.Amat k) (finProdFinEquiv.symm i) j
        α := SS.α, β := SS.β
        lo := fun i ↦ SS.lo (finProdFinEquiv.symm i)
        hi := fun i ↦ SS.hi (finProdFinEquiv.symm i)
        lo_le_hi := fun i ↦ SS.lo_le_hi (finProdFinEquiv.symm i) } := rfl

private lemma mpcInputCostMatrix_one {N nu : ℕ} :
    mpcInputCostMatrix (N := N) (1 : Matrix (Fin nu) (Fin nu) ℝ) = 1 := by
  ext ⟨t₁, j₁⟩ ⟨t₂, j₂⟩
  by_cases ht : t₁ = t₂
  · subst ht; simp [mpcInputCostMatrix_apply, Matrix.one_apply]
  · simp [mpcInputCostMatrix_apply, ht]

/-- Instantiating `SuhtnnParams` on linear MPC matrices `(A, B, Q, P)` with unit input weight
`R = 1` recovers the condensed MPC Hessian `mpcHessian A B Q P 1`, linear term
`mpcLinearTerm A B Q P x₀`, and exact `(K + 1)`-step APGD iterates via `S.toUhtnnParams`. -/
theorem suhtnn_mpc_exact_recovery {nx nu N K : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ)
    (lo hi : Fin N × Fin nu → ℝ) (hlohi : ∀ p, lo p ≤ hi p)
    (α β : ℕ → ℝ) (u₀ : Fin (N * nu) → ℝ) (x₀ : Fin nx → ℝ) :
    let H := Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcHessian (N := N) A B Q P 1)
    let q := mpcLinearTerm (N := N) A B Q P x₀ ∘ finProdFinEquiv.symm
    let loFlat := lo ∘ finProdFinEquiv.symm
    let hiFlat := hi ∘ finProdFinEquiv.symm
    let S : SuhtnnParams nx (N * nu) (N * nx) (K + 1) :=
      { Q₁₁ := fun _ ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv
          ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P)
        Q₁₂ := fun _ ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcPredMatrix (N := N) A B)
        Q₂₁ := fun _ ↦ Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
          (mpcFreeMatrix (N := N) A)
        α := fun k ↦ α k.val, β := fun k ↦ β k.val, lo := loFlat, hi := hiFlat
        lo_le_hi := fun i ↦ hlohi (finProdFinEquiv.symm i) }
    (∀ k : Fin (K + 1),
      uhtnnForward S.toUhtnnParams u₀ x₀ k =
        Sum.elim (apgdIter H q loFlat hiFlat α β u₀ k.val)
          (apgdIter H q loFlat hiFlat α β u₀ (k.val + 1))) ∧
    uhtnnEval S.toUhtnnParams u₀ x₀ = apgdIter H q loFlat hiFlat α β u₀ (K + 1) := by
  intro H q loFlat hiFlat S
  let Q₂ := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
    ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A)
  let P_net : UhtnnParams nx (N * nu) (K + 1) :=
    { Q₁ := fun _ ↦ H, Q₂ := fun _ ↦ Q₂, α := fun k ↦ α k.val, β := fun k ↦ β k.val,
      lo := loFlat, hi := hiFlat, lo_le_hi := fun i ↦ hlohi (finProdFinEquiv.symm i) }
  have hSP : S.toUhtnnParams = P_net := by
    ext k i j
    · simp only [SuhtnnParams.toUhtnnParams, S, P_net, H, mpcHessian_def, mpcInputCostMatrix_one,
        Matrix.add_apply, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      congr 1
      · by_cases hij : i = j
        · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
        · rw [Matrix.one_apply_ne hij,
            Matrix.one_apply_ne fun h ↦ hij (finProdFinEquiv.symm.injective h)]
      · exact Equiv.sum_comp finProdFinEquiv.symm fun p ↦
          ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P)
            (finProdFinEquiv.symm i) p *
          mpcPredMatrix (N := N) A B p (finProdFinEquiv.symm j)
    · simp only [SuhtnnParams.toUhtnnParams, S, P_net, Q₂, Matrix.mul_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
      exact Equiv.sum_comp finProdFinEquiv.symm fun p ↦
        ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P)
          (finProdFinEquiv.symm i) p * mpcFreeMatrix (N := N) A p j
    · rfl
    · rfl
    · rfl
    · rfl
  rw [hSP]; exact uhtnn_mpc_eq_apgdIter A B Q P 1 lo hi hlohi α β u₀ x₀

/-- Instantiating `SsuhtnnParams` on arbitrary linear MPC problem data `(A, B, Q, P)` with unit
input weight `R = 1` satisfies both block-triangular sparsity invariants and recovers the exact
condensed MPC APGD iterates through `SS.toSuhtnnParams.toUhtnnParams`. -/
theorem ssuhtnn_mpc_exact_recovery {nx nu N K : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (lo hi : Fin N × Fin nu → ℝ) (hlohi : ∀ p, lo p ≤ hi p)
    (α β : ℕ → ℝ) (u₀ : Fin (N * nu) → ℝ) (x₀ : Fin nx → ℝ) :
    let H := Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcHessian (N := N) A B Q P 1)
    let q := mpcLinearTerm (N := N) A B Q P x₀ ∘ finProdFinEquiv.symm
    let loFlat := lo ∘ finProdFinEquiv.symm
    let hiFlat := hi ∘ finProdFinEquiv.symm
    let SS : SsuhtnnParams nx nu N (K + 1) :=
      { Q₁₁ := fun _ ↦ (mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P
        Q₁₂ := fun _ ↦ mpcPredMatrix (N := N) A B, Amat := fun _ ↦ A
        Q₁₁_upper := fun _ ↦ mpcPredTransposeMulStateCost_isBlockUpperTriangular A B Q P
        Q₁₂_lower := fun _ ↦ mpcPredMatrix_isBlockLowerTriangular A B
        α := fun k ↦ α k.val, β := fun k ↦ β k.val, lo := lo, hi := hi, lo_le_hi := hlohi }
    (∀ k : Fin (K + 1),
      uhtnnForward SS.toSuhtnnParams.toUhtnnParams u₀ x₀ k =
        Sum.elim (apgdIter H q loFlat hiFlat α β u₀ k.val)
          (apgdIter H q loFlat hiFlat α β u₀ (k.val + 1))) ∧
    uhtnnEval SS.toSuhtnnParams.toUhtnnParams u₀ x₀ =
      apgdIter H q loFlat hiFlat α β u₀ (K + 1) := by
  intro H q loFlat hiFlat SS
  let S : SuhtnnParams nx (N * nu) (N * nx) (K + 1) :=
    { Q₁₁ := fun _ ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P)
      Q₁₂ := fun _ ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcPredMatrix (N := N) A B)
      Q₂₁ := fun _ ↦ Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx)) (mpcFreeMatrix (N := N) A)
      α := fun k ↦ α k.val, β := fun k ↦ β k.val, lo := loFlat, hi := hiFlat
      lo_le_hi := fun i ↦ hlohi (finProdFinEquiv.symm i) }
  have hSS : SS.toSuhtnnParams = S := by ext k i j <;> rfl
  rw [hSS]; exact suhtnn_mpc_exact_recovery A B Q P lo hi hlohi α β u₀ x₀

end StructuredUHTNN

/-! ### 3. Euclidean approximation bounds and Lipschitz robustness certificates -/

section Robustness

/-- Euclidean (`L²`) norm of a vector `v : Fin n → ℝ`, computed via `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def eucNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖

/-- Defining formula for `Optimization.eucNorm`. -/
theorem eucNorm_def {n : ℕ} (v : Fin n → ℝ) :
    eucNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖ := rfl

/-- Nonnegativity of `eucNorm`. -/
theorem eucNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ eucNorm v := norm_nonneg _

/-- Squared Euclidean norm equals the sum of squared coordinates `∑ i, (v i) ^ 2`. -/
theorem eucNorm_sq {n : ℕ} (v : Fin n → ℝ) : eucNorm v ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [eucNorm_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma isSymm_reindex {α β : Type*} (e : α ≃ β) {H : Matrix α α ℝ} (hH : H.IsSymm) :
    (Matrix.reindex e e H).IsSymm := by
  ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun hH.eq (e.symm i)) (e.symm j)

private lemma dotProduct_self_comp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℝ) : v ⬝ᵥ v = (v ∘ e) ⬝ᵥ (v ∘ e) := by
  simp only [dotProduct, Function.comp_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Equiv.sum_comp e.symm fun p ↦ v (e p) * v (e p))
  rw [e.apply_symm_apply]

private lemma dotProduct_reindex_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (H : Matrix α α ℝ) (v : β → ℝ) :
    v ⬝ᵥ (Matrix.reindex e e H *ᵥ v) = (v ∘ e) ⬝ᵥ (H *ᵥ (v ∘ e)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Equiv.sum_comp e.symm fun p ↦ v (e p) * ∑ q : α, H p q * v (e q))
  rw [e.apply_symm_apply]; congr 1
  exact (Finset.sum_congr rfl fun j _ ↦ by rw [e.apply_symm_apply]).trans
    (Equiv.sum_comp e.symm fun p ↦ H (e.symm i) p * v (e p))

private lemma dotProduct_comp_symm_left {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (q : α → ℝ) (v : β → ℝ) : (q ∘ e.symm) ⬝ᵥ v = q ⬝ᵥ (v ∘ e) := by
  simp only [dotProduct, Function.comp_apply]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [e.apply_symm_apply]).trans
    (Equiv.sum_comp e.symm fun p ↦ q p * v (e p))

/-- Linear approximation error certificate for an unfolded PGD HardTanh network (`β = 0`) on the
condensed MPC quadratic program with Rayleigh bounds `0 < μ ≤ L` and step size `α = 1 / L`:
`‖u*(x₀) - u^{U-HTNN}(x₀)‖₂² ≤ (1 - μ / L)^(K + 1) * ‖u₀ - u*(x₀)‖₂²`. -/
theorem uhtnn_mpc_pgd_dist_sq_le {nx nu N K : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (hH : (mpcHessian (N := N) A B Q P R).IsSymm) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlower : ∀ V : Fin N × Fin nu → ℝ, μ * (V ⬝ᵥ V) ≤ V ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ V))
    (hupper : ∀ V : Fin N × Fin nu → ℝ, V ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ V) ≤ L * (V ⬝ᵥ V))
    {lo hi : Fin N × Fin nu → ℝ} (hlohi : ∀ p, lo p ≤ hi p) (x₀ : Fin nx → ℝ)
    {uStar : Fin N × Fin nu → ℝ} (huStar_mem : ∀ p, uStar p ∈ Icc (lo p) (hi p))
    (huStar_min : ∀ V : Fin N × Fin nu → ℝ, (∀ p, V p ∈ Icc (lo p) (hi p)) →
      (1 / 2 : ℝ) * (uStar ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ uStar)) +
        mpcLinearTerm (N := N) A B Q P x₀ ⬝ᵥ uStar ≤
      (1 / 2 : ℝ) * (V ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ V)) +
        mpcLinearTerm (N := N) A B Q P x₀ ⬝ᵥ V)
    (u₀ : Fin (N * nu) → ℝ) :
    let HFlat := Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcHessian (N := N) A B Q P R)
    let Q₂Flat := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
      ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A)
    let P_net : UhtnnParams nx (N * nu) (K + 1) :=
      { Q₁ := fun _ ↦ HFlat, Q₂ := fun _ ↦ Q₂Flat, α := fun _ ↦ 1 / L, β := fun _ ↦ 0,
        lo := lo ∘ finProdFinEquiv.symm, hi := hi ∘ finProdFinEquiv.symm,
        lo_le_hi := fun i ↦ hlohi (finProdFinEquiv.symm i) }
    let uStarFlat := uStar ∘ finProdFinEquiv.symm
    eucNorm (uStarFlat - uhtnnEval P_net u₀ x₀) ^ 2 ≤
      (1 - μ / L) ^ (K + 1) * eucNorm (u₀ - uStarFlat) ^ 2 := by
  intro HFlat Q₂Flat P_net uStarFlat
  let qFlat := mpcLinearTerm (N := N) A B Q P x₀ ∘ finProdFinEquiv.symm
  have huStar_comp : uStarFlat ∘ finProdFinEquiv = uStar := by ext p; simp [uStarFlat]
  have hrate := pgdIter_dist_sq_le (H := HFlat) (lo := lo ∘ finProdFinEquiv.symm)
    (hi := hi ∘ finProdFinEquiv.symm) (uStar := uStarFlat) (isSymm_reindex finProdFinEquiv hH)
    hμ hμL
    (fun v ↦ by
      rw [dotProduct_self_comp finProdFinEquiv, dotProduct_reindex_mulVec]
      exact hlower (v ∘ finProdFinEquiv))
    (fun v ↦ by
      rw [dotProduct_self_comp finProdFinEquiv, dotProduct_reindex_mulVec]
      exact hupper (v ∘ finProdFinEquiv))
    qFlat (fun i ↦ hlohi (finProdFinEquiv.symm i)) (fun i ↦ huStar_mem (finProdFinEquiv.symm i))
    (fun v hv ↦ by
      rw [dotProduct_reindex_mulVec, dotProduct_reindex_mulVec, dotProduct_comp_symm_left,
        dotProduct_comp_symm_left, huStar_comp]
      exact huStar_min (v ∘ finProdFinEquiv) fun p ↦ by simpa using hv (finProdFinEquiv p))
    u₀ (K + 1)
  have heval : uhtnnEval P_net u₀ x₀ = pgdIter HFlat qFlat (lo ∘ finProdFinEquiv.symm)
      (hi ∘ finProdFinEquiv.symm) (fun _ ↦ 1 / L) u₀ (K + 1) :=
    uhtnn_mpc_eq_pgdIter A B Q P R lo hi hlohi (fun _ ↦ 1 / L) u₀ x₀
  rw [eucNorm_sq, eucNorm_sq, heval, show (∑ i : Fin (N * nu), ((uStarFlat - pgdIter HFlat qFlat
      (lo ∘ finProdFinEquiv.symm) (hi ∘ finProdFinEquiv.symm) (fun _ ↦ 1 / L) u₀ (K + 1)) i) ^ 2) =
    ∑ i : Fin (N * nu), (pgdIter HFlat qFlat (lo ∘ finProdFinEquiv.symm)
      (hi ∘ finProdFinEquiv.symm) (fun _ ↦ 1 / L) u₀ (K + 1) i - uStarFlat i) ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring]
  exact hrate

/-- Accelerated linear approximation error certificate for an unfolded APGD HardTanh network on
the condensed MPC quadratic program with Rayleigh bounds `0 < μ ≤ L`, step size `α = 1 / L`, and
momentum `β = (√L - √μ) / (√L + √μ)`:
`‖u*(x₀) - u^{U-HTNN}(x₀)‖₂² ≤ (1 - √(μ / L))^(K + 1) * ((4 * L / μ) * ‖u₀ - u*(x₀)‖₂²)`. -/
theorem uhtnn_mpc_apgd_dist_sq_le {nx nu N K : ℕ}
    (A : Matrix (Fin nx) (Fin nx) ℝ) (B : Matrix (Fin nx) (Fin nu) ℝ)
    (Q P : Matrix (Fin nx) (Fin nx) ℝ) (R : Matrix (Fin nu) (Fin nu) ℝ)
    (hH : (mpcHessian (N := N) A B Q P R).IsSymm) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlower : ∀ V : Fin N × Fin nu → ℝ, μ * (V ⬝ᵥ V) ≤ V ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ V))
    (hupper : ∀ V : Fin N × Fin nu → ℝ, V ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ V) ≤ L * (V ⬝ᵥ V))
    {lo hi : Fin N × Fin nu → ℝ} (hlohi : ∀ p, lo p ≤ hi p) (x₀ : Fin nx → ℝ)
    {uStar : Fin N × Fin nu → ℝ} (huStar_mem : ∀ p, uStar p ∈ Icc (lo p) (hi p))
    (huStar_min : ∀ V : Fin N × Fin nu → ℝ, (∀ p, V p ∈ Icc (lo p) (hi p)) →
      (1 / 2 : ℝ) * (uStar ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ uStar)) +
        mpcLinearTerm (N := N) A B Q P x₀ ⬝ᵥ uStar ≤
      (1 / 2 : ℝ) * (V ⬝ᵥ (mpcHessian (N := N) A B Q P R *ᵥ V)) +
        mpcLinearTerm (N := N) A B Q P x₀ ⬝ᵥ V)
    (u₀ : Fin (N * nu) → ℝ) :
    let β : ℝ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let HFlat := Matrix.reindex finProdFinEquiv finProdFinEquiv (mpcHessian (N := N) A B Q P R)
    let Q₂Flat := Matrix.reindex finProdFinEquiv (Equiv.refl (Fin nx))
      ((mpcPredMatrix (N := N) A B)ᵀ * mpcStateCostMatrix (N := N) Q P * mpcFreeMatrix (N := N) A)
    let P_net : UhtnnParams nx (N * nu) (K + 1) :=
      { Q₁ := fun _ ↦ HFlat, Q₂ := fun _ ↦ Q₂Flat, α := fun _ ↦ 1 / L, β := fun _ ↦ β,
        lo := lo ∘ finProdFinEquiv.symm, hi := hi ∘ finProdFinEquiv.symm,
        lo_le_hi := fun i ↦ hlohi (finProdFinEquiv.symm i) }
    let uStarFlat := uStar ∘ finProdFinEquiv.symm
    eucNorm (uStarFlat - uhtnnEval P_net u₀ x₀) ^ 2 ≤
      (1 - Real.sqrt (μ / L)) ^ (K + 1) * ((4 * L / μ) * eucNorm (u₀ - uStarFlat) ^ 2) := by
  intro β HFlat Q₂Flat P_net uStarFlat
  let qFlat := mpcLinearTerm (N := N) A B Q P x₀ ∘ finProdFinEquiv.symm
  have huStar_comp : uStarFlat ∘ finProdFinEquiv = uStar := by ext p; simp [uStarFlat]
  have hrate := apgdIter_dist_sq_le (H := HFlat) (lo := lo ∘ finProdFinEquiv.symm)
    (hi := hi ∘ finProdFinEquiv.symm) (uStar := uStarFlat) (isSymm_reindex finProdFinEquiv hH)
    hμ hμL
    (fun v ↦ by
      rw [dotProduct_self_comp finProdFinEquiv, dotProduct_reindex_mulVec]
      exact hlower (v ∘ finProdFinEquiv))
    (fun v ↦ by
      rw [dotProduct_self_comp finProdFinEquiv, dotProduct_reindex_mulVec]
      exact hupper (v ∘ finProdFinEquiv))
    qFlat (fun i ↦ hlohi (finProdFinEquiv.symm i)) (fun i ↦ huStar_mem (finProdFinEquiv.symm i))
    (fun v hv ↦ by
      rw [dotProduct_reindex_mulVec, dotProduct_reindex_mulVec, dotProduct_comp_symm_left,
        dotProduct_comp_symm_left, huStar_comp]
      exact huStar_min (v ∘ finProdFinEquiv) fun p ↦ by simpa using hv (finProdFinEquiv p))
    u₀ (K + 1)
  have heval : uhtnnEval P_net u₀ x₀ = apgdIter HFlat qFlat (lo ∘ finProdFinEquiv.symm)
      (hi ∘ finProdFinEquiv.symm) (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ (K + 1) :=
    (uhtnn_mpc_eq_apgdIter A B Q P R lo hi hlohi (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ x₀).2
  rw [eucNorm_sq, eucNorm_sq, heval, show (∑ i : Fin (N * nu), ((uStarFlat - apgdIter HFlat qFlat
      (lo ∘ finProdFinEquiv.symm) (hi ∘ finProdFinEquiv.symm) (fun _ ↦ 1 / L) (fun _ ↦ β) u₀
      (K + 1)) i) ^ 2) = ∑ i : Fin (N * nu), (apgdIter HFlat qFlat (lo ∘ finProdFinEquiv.symm)
      (hi ∘ finProdFinEquiv.symm) (fun _ ↦ 1 / L) (fun _ ↦ β) u₀ (K + 1) i - uStarFlat i) ^ 2 from
    Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring]
  exact hrate

/-- `L²` operator norm bound `eucNorm (W *ᵥ v) ≤ ‖W‖ * eucNorm v`. -/
theorem eucNorm_mulVec_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    eucNorm (W *ᵥ v) ≤ ‖W‖ * eucNorm v := by
  simpa [eucNorm_def] using Matrix.l2_opNorm_mulVec W (WithLp.toLp 2 v)

/-- Non-expansiveness (`1`-Lipschitzness) of `vecHardTanh` in `eucNorm`. -/
theorem eucNorm_vecHardTanh_sub_le {n : ℕ} {lo hi : Fin n → ℝ} (h : ∀ i, lo i ≤ hi i)
    (x y : Fin n → ℝ) :
    eucNorm (vecHardTanh lo hi x - vecHardTanh lo hi y) ≤ eucNorm (x - y) := by
  have hsq : eucNorm (vecHardTanh lo hi x - vecHardTanh lo hi y) ^ 2 ≤ eucNorm (x - y) ^ 2 := by
    rw [eucNorm_sq, eucNorm_sq]
    exact sum_sq_vecHardTanh_sub_le h x y
  nlinarith [eucNorm_nonneg (vecHardTanh lo hi x - vecHardTanh lo hi y), eucNorm_nonneg (x - y)]

/-- Lipschitz bound for a single `HardTanhLayer` with constant `‖L.weight‖`. -/
theorem HardTanhLayer.eucNorm_eval_sub_le {inDim outDim : ℕ} (L : HardTanhLayer inDim outDim)
    (x y : Fin inDim → ℝ) :
    eucNorm (L.eval x - L.eval y) ≤ ‖L.weight‖ * eucNorm (x - y) := by
  have h1 := eucNorm_vecHardTanh_sub_le L.lo_le_hi (L.weight *ᵥ x + L.bias)
    (L.weight *ᵥ y + L.bias)
  have hsub : (L.weight *ᵥ x + L.bias) - (L.weight *ᵥ y + L.bias) = L.weight *ᵥ (x - y) := by
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
  rw [hsub] at h1
  exact h1.trans (eucNorm_mulVec_le L.weight (x - y))

/-- Product-of-weight-norms Lipschitz constant $\prod_{k=1}^\zeta \|W^{[k]}\|_2$ of a feed-forward
`HardTanhNetwork`. -/
noncomputable def HardTanhNetwork.lipConst :
    {inDim outDim : ℕ} → HardTanhNetwork inDim outDim → ℝ
  | _, _, .affine W _ => ‖W‖
  | _, _, .cons L tail => tail.lipConst * ‖L.weight‖

@[simp, grind =]
theorem HardTanhNetwork.lipConst_affine {inDim outDim : ℕ}
    (W : Matrix (Fin outDim) (Fin inDim) ℝ) (b : Fin outDim → ℝ) :
    (HardTanhNetwork.affine W b).lipConst = ‖W‖ := rfl

@[simp, grind =]
theorem HardTanhNetwork.lipConst_cons {inDim midDim outDim : ℕ}
    (L : HardTanhLayer inDim midDim) (tail : HardTanhNetwork midDim outDim) :
    (HardTanhNetwork.cons L tail).lipConst = tail.lipConst * ‖L.weight‖ := rfl

/-- Nonnegativity of `HardTanhNetwork.lipConst`. -/
theorem HardTanhNetwork.lipConst_nonneg {inDim outDim : ℕ}
    (net : HardTanhNetwork inDim outDim) : 0 ≤ net.lipConst := by
  induction net with
  | affine W _ => exact norm_nonneg W
  | cons L _ ih => exact mul_nonneg ih (norm_nonneg L.weight)

private lemma HardTanhNetwork.eucNorm_eval_sub_le {inDim outDim : ℕ}
    (net : HardTanhNetwork inDim outDim) (x y : Fin inDim → ℝ) :
    eucNorm (net.eval x - net.eval y) ≤ net.lipConst * eucNorm (x - y) := by
  induction net with
  | affine W b =>
    have hsub : (W *ᵥ x + b) - (W *ᵥ y + b) = W *ᵥ (x - y) := by
      rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    simpa only [HardTanhNetwork.eval_affine, HardTanhNetwork.lipConst_affine, hsub] using
      eucNorm_mulVec_le W (x - y)
  | cons L tail ih =>
    simp only [HardTanhNetwork.eval_cons, HardTanhNetwork.lipConst_cons]
    calc eucNorm (tail.eval (L.eval x) - tail.eval (L.eval y))
        ≤ tail.lipConst * eucNorm (L.eval x - L.eval y) := ih (L.eval x) (L.eval y)
      _ ≤ tail.lipConst * (‖L.weight‖ * eucNorm (x - y)) :=
          mul_le_mul_of_nonneg_left (L.eucNorm_eval_sub_le x y) tail.lipConst_nonneg
      _ = tail.lipConst * ‖L.weight‖ * eucNorm (x - y) := by ring

/-- Global Euclidean Lipschitz robustness bound for any feed-forward `HardTanhNetwork`: for every
input `x₀` and perturbation `ε`, the output change is bounded by `net.lipConst * eucNorm ε`. -/
theorem HardTanhNetwork.norm_eval_sub_le {inDim outDim : ℕ}
    (net : HardTanhNetwork inDim outDim) (x₀ ε : Fin inDim → ℝ) :
    eucNorm (net.eval (x₀ + ε) - net.eval x₀) ≤ net.lipConst * eucNorm ε := by
  simpa only [add_sub_cancel_left] using net.eucNorm_eval_sub_le (x₀ + ε) x₀

/-- Euclidean (`L²`) norm of a stacked vector `z : Fin ν ⊕ Fin ν → ℝ`. -/
noncomputable def sumEucNorm {ν : ℕ} (z : Fin ν ⊕ Fin ν → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin ν ⊕ Fin ν))‖

/-- Defining formula for `Optimization.sumEucNorm`. -/
theorem sumEucNorm_def {ν : ℕ} (z : Fin ν ⊕ Fin ν → ℝ) :
    sumEucNorm z = ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin ν ⊕ Fin ν))‖ := rfl

private lemma sumEucNorm_nonneg {ν : ℕ} (z : Fin ν ⊕ Fin ν → ℝ) : 0 ≤ sumEucNorm z :=
  norm_nonneg _

private lemma eucNorm_inr_le_sumEucNorm {ν : ℕ} (z : Fin ν ⊕ Fin ν → ℝ) :
    eucNorm (fun i ↦ z (Sum.inr i)) ≤ sumEucNorm z := by
  have hsq : eucNorm (fun i ↦ z (Sum.inr i)) ^ 2 ≤ sumEucNorm z ^ 2 := by
    rw [eucNorm_sq, sumEucNorm_def, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs]
    have hnn : 0 ≤ ∑ i : Fin ν, (z (Sum.inl i)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  nlinarith [eucNorm_nonneg (fun i ↦ z (Sum.inr i)), sumEucNorm_nonneg z]

private lemma sumEucNorm_uhtnnActivation_sub_le {ν : ℕ} {lo hi : Fin ν → ℝ}
    (h : ∀ i, lo i ≤ hi i) (z₁ z₂ : Fin ν ⊕ Fin ν → ℝ) :
    sumEucNorm (uhtnnActivation lo hi z₁ - uhtnnActivation lo hi z₂) ≤ sumEucNorm (z₁ - z₂) := by
  have hsq : sumEucNorm (uhtnnActivation lo hi z₁ - uhtnnActivation lo hi z₂) ^ 2 ≤
      sumEucNorm (z₁ - z₂) ^ 2 := by
    rw [sumEucNorm_def, sumEucNorm_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, uhtnnActivation_inl, uhtnnActivation_inr]
    exact add_le_add le_rfl (sum_sq_vecHardTanh_sub_le h _ _)
  nlinarith [sumEucNorm_nonneg (uhtnnActivation lo hi z₁ - uhtnnActivation lo hi z₂),
    sumEucNorm_nonneg (z₁ - z₂)]

/-- Cumulative product of active-layer weight operator norms $\prod_{j=0}^k \|W^{[j+1]}\|_2$ of an
unfolded HardTanh network. -/
noncomputable def uhtnnWeightLipProd {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) :
    Fin (K + 1) → ℝ :=
  Fin.induction
    ‖uhtnnFirstWeight (P.α 0) (P.Q₁ 0)‖
    (fun k prev ↦ ‖uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ)‖ * prev)

/-- Defining recursion for `Optimization.uhtnnWeightLipProd`. -/
theorem uhtnnWeightLipProd_def {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) :
    uhtnnWeightLipProd P = Fin.induction
      ‖uhtnnFirstWeight (P.α 0) (P.Q₁ 0)‖
      (fun k prev ↦ ‖uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ)‖ * prev) := rfl

@[simp, grind =]
theorem uhtnnWeightLipProd_zero {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) :
    uhtnnWeightLipProd P 0 = ‖uhtnnFirstWeight (P.α 0) (P.Q₁ 0)‖ := Fin.induction_zero ..

@[simp, grind =]
theorem uhtnnWeightLipProd_succ {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (k : Fin K) :
    uhtnnWeightLipProd P k.succ =
      ‖uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ)‖ *
        uhtnnWeightLipProd P k.castSucc := Fin.induction_succ ..

/-- Weight-product Lipschitz bound for an unfolded HardTanh network with respect to perturbations
of the initial iterate `u₀` at fixed initial state `x₀`, with Lipschitz constant
`uhtnnWeightLipProd P (Fin.last K)`. -/
theorem uhtnn_norm_eval_sub_u0_le {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1))
    (u₀ ε : Fin ν → ℝ) (x₀ : Fin nx → ℝ) :
    eucNorm (uhtnnEval P (u₀ + ε) x₀ - uhtnnEval P u₀ x₀) ≤
      uhtnnWeightLipProd P (Fin.last K) * eucNorm ε := by
  suffices h : ∀ k : Fin (K + 1),
      sumEucNorm (uhtnnForward P (u₀ + ε) x₀ k - uhtnnForward P u₀ x₀ k) ≤
        uhtnnWeightLipProd P k * eucNorm ε by
    have heq : uhtnnEval P (u₀ + ε) x₀ - uhtnnEval P u₀ x₀ =
        fun i ↦ (uhtnnForward P (u₀ + ε) x₀ (Fin.last K) -
          uhtnnForward P u₀ x₀ (Fin.last K)) (Sum.inr i) := rfl
    rw [heq]; exact (eucNorm_inr_le_sumEucNorm _).trans (h (Fin.last K))
  intro k; induction k using Fin.induction with
  | zero =>
    rw [uhtnnForward_zero, uhtnnForward_zero, uhtnnWeightLipProd_zero]
    refine (sumEucNorm_uhtnnActivation_sub_le P.lo_le_hi _ _).trans ?_
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, add_sub_cancel_left]
    simpa [sumEucNorm_def, eucNorm_def] using
      Matrix.l2_opNorm_mulVec (uhtnnFirstWeight (P.α 0) (P.Q₁ 0)) (WithLp.toLp 2 ε)
  | succ k ih =>
    rw [uhtnnForward_succ, uhtnnForward_succ, uhtnnWeightLipProd_succ]
    refine (sumEucNorm_uhtnnActivation_sub_le P.lo_le_hi _ _).trans ?_
    set W := uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ)
    rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]
    have hmv : sumEucNorm
        (W *ᵥ (uhtnnForward P (u₀ + ε) x₀ k.castSucc - uhtnnForward P u₀ x₀ k.castSucc)) ≤
        ‖W‖ * sumEucNorm
          (uhtnnForward P (u₀ + ε) x₀ k.castSucc - uhtnnForward P u₀ x₀ k.castSucc) := by
      simpa [sumEucNorm_def] using Matrix.l2_opNorm_mulVec W (WithLp.toLp 2
        (uhtnnForward P (u₀ + ε) x₀ k.castSucc - uhtnnForward P u₀ x₀ k.castSucc))
    linarith [mul_le_mul_of_nonneg_left ih (norm_nonneg W)]

/-- Recursive initial-state Lipschitz constant for an unfolded HardTanh network accounting for
state-dependent bias injections at every layer:
$L_0 = |\alpha_0|\,\|Q_2(0)\|_2$ and
$L_{k+1} = \|W^{[k+2]}\|_2 L_k + |\alpha_{k+1}|\,\|Q_2(k+1)\|_2$. -/
noncomputable def uhtnnStateLipConst {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) :
    Fin (K + 1) → ℝ :=
  Fin.induction (|P.α 0| * ‖P.Q₂ 0‖) (fun k prev ↦
    ‖uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ)‖ * prev +
      |P.α k.succ| * ‖P.Q₂ k.succ‖)

/-- Defining recursion for `Optimization.uhtnnStateLipConst`. -/
theorem uhtnnStateLipConst_def {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) :
    uhtnnStateLipConst P = Fin.induction (|P.α 0| * ‖P.Q₂ 0‖) (fun k prev ↦
      ‖uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ)‖ * prev +
        |P.α k.succ| * ‖P.Q₂ k.succ‖) := rfl

@[simp, grind =]
theorem uhtnnStateLipConst_zero {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) :
    uhtnnStateLipConst P 0 = |P.α 0| * ‖P.Q₂ 0‖ := Fin.induction_zero ..

@[simp, grind =]
theorem uhtnnStateLipConst_succ {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1)) (k : Fin K) :
    uhtnnStateLipConst P k.succ =
      ‖uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ)‖ *
        uhtnnStateLipConst P k.castSucc + |P.α k.succ| * ‖P.Q₂ k.succ‖ := Fin.induction_succ ..

private lemma sumEucNorm_uhtnnBias_sub_le {nx ν : ℕ} (α : ℝ) (Q₂ : Matrix (Fin ν) (Fin nx) ℝ)
    (x y : Fin nx → ℝ) :
    sumEucNorm (uhtnnBias α Q₂ x - uhtnnBias α Q₂ y) ≤ |α| * ‖Q₂‖ * eucNorm (x - y) := by
  have heq : sumEucNorm (uhtnnBias α Q₂ x - uhtnnBias α Q₂ y) =
      |α| * eucNorm (Q₂ *ᵥ (x - y)) := by
    have hsq : sumEucNorm (uhtnnBias α Q₂ x - uhtnnBias α Q₂ y) ^ 2 =
        (|α| * eucNorm (Q₂ *ᵥ (x - y))) ^ 2 := by
      rw [sumEucNorm_def, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, mul_pow, eucNorm_sq,
        sq_abs, Finset.mul_sum]
      simp only [Pi.sub_apply, uhtnnBias_inl, uhtnnBias_inr, sub_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add,
        Real.norm_eq_abs, sq_abs, Matrix.mulVec_sub]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    nlinarith [sumEucNorm_nonneg (uhtnnBias α Q₂ x - uhtnnBias α Q₂ y),
      mul_nonneg (abs_nonneg α) (eucNorm_nonneg (Q₂ *ᵥ (x - y)))]
  rw [heq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (eucNorm_mulVec_le Q₂ (x - y)) (abs_nonneg α)

/-- Global Euclidean Lipschitz robustness bound for an unfolded HardTanh network with respect to
perturbations of the initial state `x₀` at fixed initial iterate `u₀`, with Lipschitz constant
`uhtnnStateLipConst P (Fin.last K)`. -/
theorem uhtnn_norm_eval_sub_x0_le {nx ν K : ℕ} (P : UhtnnParams nx ν (K + 1))
    (u₀ : Fin ν → ℝ) (x₀ ε : Fin nx → ℝ) :
    eucNorm (uhtnnEval P u₀ (x₀ + ε) - uhtnnEval P u₀ x₀) ≤
      uhtnnStateLipConst P (Fin.last K) * eucNorm ε := by
  suffices h : ∀ k : Fin (K + 1),
      sumEucNorm (uhtnnForward P u₀ (x₀ + ε) k - uhtnnForward P u₀ x₀ k) ≤
        uhtnnStateLipConst P k * eucNorm ε by
    have heq : uhtnnEval P u₀ (x₀ + ε) - uhtnnEval P u₀ x₀ =
        fun i ↦ (uhtnnForward P u₀ (x₀ + ε) (Fin.last K) -
          uhtnnForward P u₀ x₀ (Fin.last K)) (Sum.inr i) := rfl
    rw [heq]; exact (eucNorm_inr_le_sumEucNorm _).trans (h (Fin.last K))
  intro k; induction k using Fin.induction with
  | zero =>
    rw [uhtnnForward_zero, uhtnnForward_zero, uhtnnStateLipConst_zero]
    refine (sumEucNorm_uhtnnActivation_sub_le P.lo_le_hi _ _).trans ?_
    rw [show (uhtnnFirstWeight (P.α 0) (P.Q₁ 0) *ᵥ u₀ + uhtnnBias (P.α 0) (P.Q₂ 0) (x₀ + ε)) -
        (uhtnnFirstWeight (P.α 0) (P.Q₁ 0) *ᵥ u₀ + uhtnnBias (P.α 0) (P.Q₂ 0) x₀) =
        uhtnnBias (P.α 0) (P.Q₂ 0) (x₀ + ε) - uhtnnBias (P.α 0) (P.Q₂ 0) x₀ by abel]
    simpa [add_sub_cancel_left] using sumEucNorm_uhtnnBias_sub_le (P.α 0) (P.Q₂ 0) (x₀ + ε) x₀
  | succ k ih =>
    rw [uhtnnForward_succ, uhtnnForward_succ, uhtnnStateLipConst_succ]
    refine (sumEucNorm_uhtnnActivation_sub_le P.lo_le_hi _ _).trans ?_
    set W := uhtnnStepWeight (P.α k.succ) (P.β k.castSucc) (P.Q₁ k.succ)
    set Δf := uhtnnForward P u₀ (x₀ + ε) k.castSucc - uhtnnForward P u₀ x₀ k.castSucc
    set Δb := uhtnnBias (P.α k.succ) (P.Q₂ k.succ) (x₀ + ε) -
      uhtnnBias (P.α k.succ) (P.Q₂ k.succ) x₀
    rw [show (W *ᵥ uhtnnForward P u₀ (x₀ + ε) k.castSucc +
          uhtnnBias (P.α k.succ) (P.Q₂ k.succ) (x₀ + ε)) -
        (W *ᵥ uhtnnForward P u₀ x₀ k.castSucc + uhtnnBias (P.α k.succ) (P.Q₂ k.succ) x₀) =
        W *ᵥ Δf + Δb by dsimp [Δf, Δb]; rw [Matrix.mulVec_sub]; abel]
    have htri : sumEucNorm (W *ᵥ Δf + Δb) ≤ sumEucNorm (W *ᵥ Δf) + sumEucNorm Δb := by
      simpa [sumEucNorm_def] using norm_add_le (WithLp.toLp 2 (W *ᵥ Δf)) (WithLp.toLp 2 Δb)
    have hmv : sumEucNorm (W *ᵥ Δf) ≤ ‖W‖ * sumEucNorm Δf := by
      simpa [sumEucNorm_def] using Matrix.l2_opNorm_mulVec W (WithLp.toLp 2 Δf)
    have hb : sumEucNorm Δb ≤ |P.α k.succ| * ‖P.Q₂ k.succ‖ * eucNorm ε := by
      simpa [Δb, add_sub_cancel_left] using
        sumEucNorm_uhtnnBias_sub_le (P.α k.succ) (P.Q₂ k.succ) (x₀ + ε) x₀
    rw [add_mul]; linarith [mul_le_mul_of_nonneg_left ih (norm_nonneg W)]

/-- The layer weight operator-norm product alone does not bound initial-state perturbations of
`uhtnnEval`: for positive-definite $H = I_1$, $Q_2 = 10 I_1$, step size $\alpha = 1$, box
$[-100, 100]$, $u_0 = 0$, $x_0 = 0$, and $\varepsilon = 1$, the weight-norm product satisfies
`uhtnnWeightLipProd P (Fin.last 0) * eucNorm ε = 1`, whereas the output perturbation is `10 > 1`
because `x₀` enters through the bias `-α Q₂ x₀`. -/
theorem uhtnn_weight_prod_not_x0_lip_counterexample :
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : UhtnnParams 1 1 1 :=
      { Q₁ := fun _ ↦ H, Q₂ := fun _ ↦ (10 : ℝ) • 1, α := fun _ ↦ 1, β := fun _ ↦ 0,
        lo := fun _ ↦ -100, hi := fun _ ↦ 100, lo_le_hi := fun _ ↦ by norm_num }
    let u₀ : Fin 1 → ℝ := 0
    let x₀ : Fin 1 → ℝ := 0
    let ε : Fin 1 → ℝ := fun _ ↦ 1
    H.PosDef ∧
    eucNorm (uhtnnEval P u₀ (x₀ + ε) - uhtnnEval P u₀ x₀) = 10 ∧
    uhtnnWeightLipProd P (Fin.last 0) * eucNorm ε = 1 ∧
    uhtnnWeightLipProd P (Fin.last 0) * eucNorm ε <
      eucNorm (uhtnnEval P u₀ (x₀ + ε) - uhtnnEval P u₀ x₀) := by
  intro H P u₀ x₀ ε
  have heps : eucNorm ε = 1 := by
    nlinarith [eucNorm_nonneg ε, show eucNorm ε ^ 2 = 1 by rw [eucNorm_sq]; simp [ε]]
  have hdiff : eucNorm (uhtnnEval P u₀ (x₀ + ε) - uhtnnEval P u₀ x₀) = 10 := by
    have hv1 : uhtnnEval P u₀ (x₀ + ε) 0 = -10 := by
      rw [uhtnnEval_apply, show Fin.last 0 = (0 : Fin 1) from rfl, uhtnnForward_zero,
        uhtnn_firstLayer_apply]
      have harg : (((1 : Matrix (Fin 1) (Fin 1) ℝ) - P.α 0 • P.Q₁ 0) *ᵥ u₀ -
          P.α 0 • (P.Q₂ 0 *ᵥ (x₀ + ε))) 0 = -10 := by simp [P, H, u₀, x₀, ε, Matrix.smul_mulVec]
      simp only [Sum.elim_inr, vecHardTanh_apply, harg]
      exact hardTanh_of_mem (by norm_num : (-10 : ℝ) ∈ Icc (-100 : ℝ) 100)
    have hv0 : uhtnnEval P u₀ x₀ 0 = 0 := by
      rw [uhtnnEval_apply, show Fin.last 0 = (0 : Fin 1) from rfl, uhtnnForward_zero,
        uhtnn_firstLayer_apply]
      have harg : (((1 : Matrix (Fin 1) (Fin 1) ℝ) - P.α 0 • P.Q₁ 0) *ᵥ u₀ -
          P.α 0 • (P.Q₂ 0 *ᵥ x₀)) 0 = 0 := by simp [P, H, u₀, x₀]
      simp only [Sum.elim_inr, vecHardTanh_apply, harg]
      exact hardTanh_of_mem (by norm_num : (0 : ℝ) ∈ Icc (-100 : ℝ) 100)
    have hsq : eucNorm (uhtnnEval P u₀ (x₀ + ε) - uhtnnEval P u₀ x₀) ^ 2 = 100 := by
      rw [eucNorm_sq, Fin.sum_univ_one]; simp only [Pi.sub_apply, hv1, hv0]; norm_num
    nlinarith [eucNorm_nonneg (uhtnnEval P u₀ (x₀ + ε) - uhtnnEval P u₀ x₀)]
  have hW : uhtnnWeightLipProd P (Fin.last 0) = 1 := by
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, uhtnnWeightLipProd_zero]
    set W := uhtnnFirstWeight (P.α 0) (P.Q₁ 0)
    have hWtW : Wᴴ * W = Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [W, P, H, Matrix.mul_apply, Fintype.sum_sum_type]
    have hsq : ‖W‖ * ‖W‖ = 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self W, hWtW, Matrix.l2_opNorm_diagonal]
      exact norm_one
    nlinarith [norm_nonneg W]
  exact ⟨Matrix.PosDef.one, hdiff, by rw [hW, heps, one_mul], by rw [hW, heps, one_mul]; linarith⟩

end Robustness

end Papers.arxiv_2401_05076
