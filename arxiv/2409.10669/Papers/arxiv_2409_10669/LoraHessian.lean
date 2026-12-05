module

/- Source paper attribution (adapted work):
   Adapted from: Robert Dyro, Matthew Foutter, Ruolin Li, Luigi Di Lillo, Edward Schmerling,
   Xilin Zhou, and Marco Pavone, "Realistic Extreme Behavior Generation for Improved AV Testing",
   arXiv:2409.10669 (v1), https://arxiv.org/abs/2409.10669v1. Copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Low-Rank Adaptation Reparametrization and LoRA Hessian Calculus

This module formalizes the Low-Rank Adaptation (LoRA) weight-space reparametrization and its
first- and second-order Fréchet and Kronecker-vectorized Hessian calculus around initialization
($B = 0$) at a pretrained critical point ($\nabla_W \ell(W) = 0$):

1. **LoRA weight reparametrization (`loraWeight`, `loraLoss`, `loraLossA`, `loraLossB`)**:
   additive low-rank perturbation $\widetilde{W} = W + B A$ with $\mathrm{rank}(\widetilde{W} - W)
   \le k$, joint objective $(A, B) \mapsto \ell(W + B A)$, and coordinate slices in $A$ and $B$.
2. **First Fréchet derivatives, Frobenius matrix gradients, and criticality at $B = 0$**:
   exact Fréchet differential $(\Delta A, \Delta B) \mapsto B\,\Delta A + \Delta B\,A$ of
   $(A, B) \mapsto W + B A$, chain-rule directional derivatives of `loraLoss`, `loraLossA`, and
   `loraLossB`, Frobenius gradient representations $B^\top G$ and $G A^\top$ when $G$ represents
   $D\ell(W + B A)$, and vanishing of the joint and slice derivatives at $(A, 0)$ when
   $D\ell(W) = 0$.
3. **Second Fréchet derivatives and joint Hessian block collapse at $B = 0$**:
   unconditional vanishing of the pure $A$-Hessian block at $B = 0$, second-order chain rule for
   the pure $B$-Hessian block, full joint $(A, B)$ Hessian reduction at $(A, 0)$ under
   $D\ell(W) = 0$ (showing that both the pure $A$-block and the mixed $(A, B)$ cross-blocks vanish,
   justifying retaining only the $B$ factor), and nonvanishing and positive definiteness of the
   $B$-Hessian block when $D^2\ell(W)$ is positive definite.
4. **Row-major Kronecker vectorization (`loraRowVec`, `loraVecHessianA`, `loraVecHessianB`)**:
   row-major vectorization linear equivalence, exact Kronecker-vector identities for
   $\Delta A \mapsto B\,\Delta A$ and $\Delta B \mapsto \Delta B\,A$, congruent Kronecker Hessian
   formulas $(B^\top \otimes I_d) H (B \otimes I_d)$ and $(I_m \otimes A) H (I_m \otimes A^\top)$,
   quadratic-form agreement, symmetry, positive semidefiniteness preservation, quadratic Frobenius
   loss benchmark, and a concrete counterexample to the un-transposed Kronecker expression in the
   appendix.

## Main declarations

- `loraWeight`, `rank_sub_loraWeight_le`, `loraLoss`,
  `Papers.arxiv_2409_10669.loraLossA`, `Papers.arxiv_2409_10669.loraLossB`.
- `Papers.arxiv_2409_10669.loraMulLeftCLM`, `Papers.arxiv_2409_10669.loraMulRightCLM`,
  `loraWeightDerivCLM`, `hasFDerivAt_loraWeight_prod`,
  `Papers.arxiv_2409_10669.fderiv_loraLoss_apply`, `Papers.arxiv_2409_10669.fderiv_loraLossA_apply`,
  `Papers.arxiv_2409_10669.fderiv_loraLossB_apply`.
- `frobenius_grad_loraLossA`, `frobenius_grad_loraLossB`,
  `fderiv_loraLossA_zero`, `fderiv_loraLossB_at_zero`,
  `Papers.arxiv_2409_10669.fderiv_loraLoss_at_zero_right`.
- `sndFDeriv_loraLossA_zero`, `sndFDeriv_loraLossB_zero`,
  `sndFDeriv_loraLoss_at_zero_right`, `sndFDeriv_loraLossB_ne_zero`,
  `Papers.arxiv_2409_10669.sndFDeriv_loraLossB_pos_of_injective`.
- `Papers.arxiv_2409_10669.loraRowVec`, `Papers.arxiv_2409_10669.loraRowVecEquiv`,
  `Papers.arxiv_2409_10669.kronecker_one_mulVec_loraRowVec`,
  `Papers.arxiv_2409_10669.one_kronecker_transpose_mulVec_loraRowVec`,
  `Papers.arxiv_2409_10669.loraVecHessianA`, `Papers.arxiv_2409_10669.loraVecHessianB`,
  `dotProduct_loraVecHessianB_mulVec`, `isSymm_loraVecHessianB`,
  `posSemidef_loraVecHessianB`, `loraFrobeniusQuadLoss`,
  `Papers.arxiv_2409_10669.paperLoraHessianB_counterexample`.

## Source correspondence

Formalizes the Low-Rank Adaptation reparametrization and Hessian computation of
`arXiv:2409.10669v1`:
- `sections/04_approach.tex`, lines 148–160 (Section IV-G, *Low-Rank Adaptation in Efficient
  Sketching*): `loraWeight`, `rank_sub_loraWeight_le`,
  `Papers.arxiv_2409_10669.loraLoss`, `Papers.arxiv_2409_10669.loraLoss_zero_right`.
- `sections/20_appendix.tex`, lines 1–27 (Appendix subsection *LoRA Hessian Computation*):
  - Lines 11–16 (LoRA reparametrization $\widetilde{W}_i = W_i + B_i A_i$ with $B_i = 0$):
    `loraWeight`, `loraLoss`, `loraLossA`,
    `Papers.arxiv_2409_10669.loraLossB`.
  - Lines 17–22 (matrix gradient chain rule and criticality $\nabla_p \ell = 0$ at $B_i = 0$ and
    $\nabla_{\widetilde{W}_i} \ell(\widetilde{W}_i) = 0$):
    `hasFDerivAt_loraWeight_prod`, `fderiv_loraLoss_apply`,
    `frobenius_grad_loraLossA`, `frobenius_grad_loraLossB`,
    `Papers.arxiv_2409_10669.fderiv_loraLoss_at_zero_right`.
  - Lines 23–26 ($\nabla_A^2 \ell = 0$, $\nabla_B^2 \ell \ne 0$, and reduction of the joint
    $(A, B)$ Hessian at $(A, 0)$ to the $B$-block):
    `sndFDeriv_loraLossA_zero`, `sndFDeriv_loraLossB_zero`,
    `sndFDeriv_loraLoss_at_zero_right`, `sndFDeriv_loraLossB_ne_zero`,
    `Papers.arxiv_2409_10669.loraVecHessianA`, `Papers.arxiv_2409_10669.loraVecHessianB`.
-/

public section

open Matrix
open scoped ContDiff InnerProductSpace Kronecker Matrix.Norms.Frobenius

namespace Papers.arxiv_2409_10669

/-! ### 1. LoRA weight reparametrization and loss slices -/

section Reparametrization

/-- Low-rank adapted weight matrix $\widetilde{W} = W + B A$ formed from a frozen base weight
$W \in \mathbb{R}^{m \times d}$ and low-rank factors $B \in \mathbb{R}^{m \times k}$ and
$A \in \mathbb{R}^{k \times d}$. -/
def loraWeight {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  W + B * A

theorem loraWeight_def {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    loraWeight W B A = W + B * A := by rfl

@[simp, grind =]
theorem loraWeight_zero_left {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (A : Matrix (Fin k) (Fin d) ℝ) :
    loraWeight W (0 : Matrix (Fin m) (Fin k) ℝ) A = W := by
  simp [loraWeight]

@[simp, grind =]
theorem loraWeight_zero_right {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) :
    loraWeight W B (0 : Matrix (Fin k) (Fin d) ℝ) = W := by
  simp [loraWeight]

/-- The additive perturbation $\widetilde{W} - W = B A$ introduced by `loraWeight` has matrix rank
at most $k$. -/
theorem rank_sub_loraWeight_le {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    (loraWeight W B A - W).rank ≤ k := by
  rw [loraWeight_def, add_sub_cancel_left]
  exact (B.rank_mul_le_left A).trans B.rank_le_width

/-- Joint LoRA-reparametrized loss $(A, B) \mapsto \ell(W + B A)$ on
$\mathbb{R}^{k \times d} \times \mathbb{R}^{m \times k}$. -/
def loraLoss {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ)
    (p : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ℓ (loraWeight W p.2 p.1)

theorem loraLoss_def {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ)
    (p : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin m) (Fin k) ℝ) :
    loraLoss ℓ W p = ℓ (loraWeight W p.2 p.1) := by rfl

@[simp, grind =]
theorem loraLoss_zero_right {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    loraLoss ℓ W (A, 0) = ℓ W := by
  simp [loraLoss]

@[simp, grind =]
theorem loraLoss_zero_left {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    loraLoss ℓ W (0, B) = ℓ W := by
  simp [loraLoss]

/-- Coordinate slice $A \mapsto \ell(W + B A)$ of the LoRA objective at fixed factor $B$. -/
def loraLossA {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (A : Matrix (Fin k) (Fin d) ℝ) : ℝ :=
  ℓ (loraWeight W B A)

theorem loraLossA_def {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin m) (Fin k) ℝ)
    (A : Matrix (Fin k) (Fin d) ℝ) :
    loraLossA ℓ W B A = ℓ (loraWeight W B A) := by rfl

@[simp, grind =]
theorem loraLossA_zero_left {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    loraLossA ℓ W (0 : Matrix (Fin m) (Fin k) ℝ) A = ℓ W := by
  simp [loraLossA]

@[simp, grind =]
theorem loraLossA_zero_right {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    loraLossA ℓ W B 0 = ℓ W := by
  simp [loraLossA]

/-- Coordinate slice $B \mapsto \ell(W + B A)$ of the LoRA objective at fixed factor $A$. -/
def loraLossB {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin k) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ℓ (loraWeight W B A)

theorem loraLossB_def {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin k) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) :
    loraLossB ℓ W A B = ℓ (loraWeight W B A) := by rfl

@[simp, grind =]
theorem loraLossB_zero_right {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    loraLossB ℓ W A 0 = ℓ W := by
  simp [loraLossB]

@[simp, grind =]
theorem loraLossB_zero_left {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    loraLossB ℓ W (0 : Matrix (Fin k) (Fin d) ℝ) B = ℓ W := by
  simp [loraLossB]

end Reparametrization

/-! ### 2. First Fréchet derivatives, Frobenius gradients, and criticality at $B = 0$ -/

section FirstOrder

private lemma frobenius_real_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : ⟪X, Y⟫_ℝ = (Xᵀ * Y).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

private lemma isBoundedBilinearMap_loraMul {m k d : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin m) (Fin k) ℝ ↦ p.2 * p.1) where
  add_left A₁ A₂ B := Matrix.mul_add B A₁ A₂
  smul_left c A B := Matrix.mul_smul B c A
  add_right A B₁ B₂ := Matrix.add_mul B₁ B₂ A
  smul_right c A B := Matrix.smul_mul c B A
  bound := ⟨1, one_pos, fun A B ↦ by
    rw [one_mul, mul_comm ‖A‖ ‖B‖]
    exact Matrix.frobenius_norm_mul B A⟩

/-- Continuous linear left-multiplication operator $\Delta A \mapsto B\,\Delta A$ under the
Frobenius norm. -/
noncomputable def loraMulLeftCLM {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin k) (Fin d) ℝ →L[ℝ] Matrix (Fin m) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ΔA ↦ B * ΔA
      map_add' := fun X Y ↦ Matrix.mul_add B X Y
      map_smul' := fun c X ↦ Matrix.mul_smul B c X }
    ‖B‖ (fun ΔA ↦ Matrix.frobenius_norm_mul B ΔA)

theorem loraMulLeftCLM_def {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (ΔA : Matrix (Fin k) (Fin d) ℝ) :
    loraMulLeftCLM B ΔA = B * ΔA := by rfl

@[simp, grind =]
theorem loraMulLeftCLM_apply {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (ΔA : Matrix (Fin k) (Fin d) ℝ) :
    loraMulLeftCLM B ΔA = B * ΔA := by rfl

/-- Continuous linear right-multiplication operator $\Delta B \mapsto \Delta B\,A$ under the
Frobenius norm. -/
noncomputable def loraMulRightCLM {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    Matrix (Fin m) (Fin k) ℝ →L[ℝ] Matrix (Fin m) (Fin d) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun ΔB ↦ ΔB * A
      map_add' := fun X Y ↦ Matrix.add_mul X Y A
      map_smul' := fun c X ↦ Matrix.smul_mul c X A }
    ‖A‖ (fun ΔB ↦ (Matrix.frobenius_norm_mul ΔB A).trans_eq (mul_comm ‖ΔB‖ ‖A‖))

theorem loraMulRightCLM_def {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (ΔB : Matrix (Fin m) (Fin k) ℝ) :
    loraMulRightCLM A ΔB = ΔB * A := by rfl

@[simp, grind =]
theorem loraMulRightCLM_apply {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (ΔB : Matrix (Fin m) (Fin k) ℝ) :
    loraMulRightCLM A ΔB = ΔB * A := by rfl

/-- Bundled Fréchet derivative $(\Delta A, \Delta B) \mapsto B\,\Delta A + \Delta B\,A$ of the
LoRA weight map $(A, B) \mapsto W + B A$ at $(A, B)$. -/
noncomputable def loraWeightDerivCLM {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) :
    (Matrix (Fin k) (Fin d) ℝ × Matrix (Fin m) (Fin k) ℝ) →L[ℝ] Matrix (Fin m) (Fin d) ℝ :=
  (loraMulLeftCLM B).coprod (loraMulRightCLM A)

theorem loraWeightDerivCLM_def {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) :
    loraWeightDerivCLM A B = (loraMulLeftCLM B).coprod (loraMulRightCLM A) := by rfl

@[simp, grind =]
theorem loraWeightDerivCLM_apply {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ)
    (v : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin m) (Fin k) ℝ) :
    loraWeightDerivCLM A B v = B * v.1 + v.2 * A := by rfl

/-- Exact Fréchet derivative of $(A, B) \mapsto W + B A$ at $(A, B)$: its differential is
$(\Delta A, \Delta B) \mapsto B\,\Delta A + \Delta B\,A$. -/
theorem hasFDerivAt_loraWeight_prod {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (A : Matrix (Fin k) (Fin d) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    HasFDerivAt
      (fun p : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin m) (Fin k) ℝ ↦ loraWeight W p.2 p.1)
      (loraWeightDerivCLM A B) (A, B) := by
  have hmul := (isBoundedBilinearMap_loraMul.hasFDerivAt (A, B)).const_add W
  refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [IsBoundedBilinearMap.deriv_apply]
  exact add_comm (v.2 * A) (B * v.1)

/-- Directional formula for the Fréchet derivative of $(A, B) \mapsto W + B A$. -/
theorem fderiv_loraWeight_prod_apply {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (A ΔA : Matrix (Fin k) (Fin d) ℝ) (B ΔB : Matrix (Fin m) (Fin k) ℝ) :
    fderiv ℝ
      (fun p : Matrix (Fin k) (Fin d) ℝ × Matrix (Fin m) (Fin k) ℝ ↦ loraWeight W p.2 p.1)
      (A, B) (ΔA, ΔB) = B * ΔA + ΔB * A := by
  rw [(hasFDerivAt_loraWeight_prod W A B).fderiv]
  rfl

private lemma hasFDerivAt_loraWeight_left {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (B : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    HasFDerivAt (fun A' ↦ loraWeight W B A') (loraMulLeftCLM B) A :=
  (loraMulLeftCLM B).hasFDerivAt.const_add W

private lemma hasFDerivAt_loraWeight_right {m k d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (A : Matrix (Fin k) (Fin d) ℝ) (B : Matrix (Fin m) (Fin k) ℝ) :
    HasFDerivAt (fun B' ↦ loraWeight W B' A) (loraMulRightCLM A) B :=
  (loraMulRightCLM A).hasFDerivAt.const_add W

/-- Chain-rule Fréchet derivative of the joint LoRA objective `loraLoss ℓ W` at `(A, B)`. -/
theorem fderiv_loraLoss_apply {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {A : Matrix (Fin k) (Fin d) ℝ}
    {B : Matrix (Fin m) (Fin k) ℝ} (hℓ : DifferentiableAt ℝ ℓ (loraWeight W B A))
    (ΔA : Matrix (Fin k) (Fin d) ℝ) (ΔB : Matrix (Fin m) (Fin k) ℝ) :
    fderiv ℝ (loraLoss ℓ W) (A, B) (ΔA, ΔB) =
      fderiv ℝ ℓ (loraWeight W B A) (B * ΔA) + fderiv ℝ ℓ (loraWeight W B A) (ΔB * A) := by
  have hcomp : HasFDerivAt (loraLoss ℓ W)
      ((fderiv ℝ ℓ (loraWeight W B A)).comp (loraWeightDerivCLM A B)) (A, B) :=
    hℓ.hasFDerivAt.comp (A, B) (hasFDerivAt_loraWeight_prod W A B)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, loraWeightDerivCLM_apply, map_add]

/-- Chain-rule Fréchet derivative of the $A$-slice `loraLossA ℓ W B` at `A`. -/
theorem fderiv_loraLossA_apply {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {B : Matrix (Fin m) (Fin k) ℝ}
    {A : Matrix (Fin k) (Fin d) ℝ} (hℓ : DifferentiableAt ℝ ℓ (loraWeight W B A))
    (ΔA : Matrix (Fin k) (Fin d) ℝ) :
    fderiv ℝ (loraLossA ℓ W B) A ΔA = fderiv ℝ ℓ (loraWeight W B A) (B * ΔA) := by
  have hcomp : HasFDerivAt (loraLossA ℓ W B)
      ((fderiv ℝ ℓ (loraWeight W B A)).comp (loraMulLeftCLM B)) A :=
    hℓ.hasFDerivAt.comp A (hasFDerivAt_loraWeight_left W B A)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, loraMulLeftCLM_apply]

/-- Chain-rule Fréchet derivative of the $B$-slice `loraLossB ℓ W A` at `B`. -/
theorem fderiv_loraLossB_apply {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} {A : Matrix (Fin k) (Fin d) ℝ}
    {B : Matrix (Fin m) (Fin k) ℝ} (hℓ : DifferentiableAt ℝ ℓ (loraWeight W B A))
    (ΔB : Matrix (Fin m) (Fin k) ℝ) :
    fderiv ℝ (loraLossB ℓ W A) B ΔB = fderiv ℝ ℓ (loraWeight W B A) (ΔB * A) := by
  have hcomp : HasFDerivAt (loraLossB ℓ W A)
      ((fderiv ℝ ℓ (loraWeight W B A)).comp (loraMulRightCLM A)) B :=
    hℓ.hasFDerivAt.comp B (hasFDerivAt_loraWeight_right W A B)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, loraMulRightCLM_apply]

/-- Frobenius matrix gradient chain rule with respect to $A$: if $G$ represents
$D\ell(W + B A)$ under the Frobenius inner product, then $B^\top G$ represents the derivative of
`loraLossA ℓ W B` at $A$. -/
theorem frobenius_grad_loraLossA {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {W G : Matrix (Fin m) (Fin d) ℝ} {B : Matrix (Fin m) (Fin k) ℝ}
    {A : Matrix (Fin k) (Fin d) ℝ} (hℓ : DifferentiableAt ℝ ℓ (loraWeight W B A))
    (hG : ∀ ΔW, ⟪G, ΔW⟫_ℝ = fderiv ℝ ℓ (loraWeight W B A) ΔW) :
    ∀ ΔA, ⟪Bᵀ * G, ΔA⟫_ℝ = fderiv ℝ (loraLossA ℓ W B) A ΔA := by
  intro ΔA
  rw [fderiv_loraLossA_apply hℓ ΔA, ← hG (B * ΔA),
    frobenius_real_inner_eq_trace_transpose_mul,
    frobenius_real_inner_eq_trace_transpose_mul]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Frobenius matrix gradient chain rule with respect to $B$: if $G$ represents
$D\ell(W + B A)$ under the Frobenius inner product, then $G A^\top$ represents the derivative of
`loraLossB ℓ W A` at $B$. -/
theorem frobenius_grad_loraLossB {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {W G : Matrix (Fin m) (Fin d) ℝ} {A : Matrix (Fin k) (Fin d) ℝ}
    {B : Matrix (Fin m) (Fin k) ℝ} (hℓ : DifferentiableAt ℝ ℓ (loraWeight W B A))
    (hG : ∀ ΔW, ⟪G, ΔW⟫_ℝ = fderiv ℝ ℓ (loraWeight W B A) ΔW) :
    ∀ ΔB, ⟪G * Aᵀ, ΔB⟫_ℝ = fderiv ℝ (loraLossB ℓ W A) B ΔB := by
  intro ΔB
  rw [fderiv_loraLossB_apply hℓ ΔB, ← hG (ΔB * A),
    frobenius_real_inner_eq_trace_transpose_mul,
    frobenius_real_inner_eq_trace_transpose_mul]
  simp only [transpose_mul, transpose_transpose]
  rw [Matrix.mul_assoc A Gᵀ ΔB, Matrix.trace_mul_comm A (Gᵀ * ΔB), Matrix.mul_assoc]

/-- At $B = 0$, the $A$-slice `loraLossA ℓ W 0` is constant with value $\ell(W)$, so its Fréchet
derivative vanishes identically without regularity assumptions on $\ell$. -/
@[simp, grind =]
theorem fderiv_loraLossA_zero {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    fderiv ℝ (loraLossA ℓ W (0 : Matrix (Fin m) (Fin k) ℝ)) A = 0 := by
  have hconst : loraLossA ℓ W (0 : Matrix (Fin m) (Fin k) ℝ) = fun _ ↦ ℓ W := by
    ext A'
    simp
  rw [hconst, fderiv_const_apply]

/-- Criticality of the $B$-slice at $B = 0$ when the base weight $W$ is a critical point of $\ell$
($D\ell(W) = 0$). -/
theorem fderiv_loraLossB_at_zero {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} (hℓ : DifferentiableAt ℝ ℓ W)
    (hcrit : fderiv ℝ ℓ W = 0) (A : Matrix (Fin k) (Fin d) ℝ) :
    fderiv ℝ (loraLossB ℓ W A) 0 = 0 := by
  ext ΔB
  have hℓ' : DifferentiableAt ℝ ℓ (loraWeight W 0 A) := by simpa using hℓ
  simp [fderiv_loraLossB_apply hℓ', hcrit]

/-- Criticality of the joint LoRA objective at $(A, 0)$ when the base weight $W$ is a critical
point of $\ell$ ($D\ell(W) = 0$). -/
theorem fderiv_loraLoss_at_zero_right {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} (hℓ : DifferentiableAt ℝ ℓ W)
    (hcrit : fderiv ℝ ℓ W = 0) (A : Matrix (Fin k) (Fin d) ℝ) :
    fderiv ℝ (loraLoss ℓ W) (A, 0) = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hℓ' : DifferentiableAt ℝ ℓ (loraWeight W 0 A) := by simpa using hℓ
  simpa [hcrit] using fderiv_loraLoss_apply hℓ' v.1 v.2

end FirstOrder

/-! ### 3. Second Fréchet derivatives and joint Hessian reduction at $B = 0$ -/

section SecondOrder

/-- Unconditional vanishing of the pure $A$-block second Fréchet derivative at $B = 0$
($\nabla_A^2 \ell = 0$). -/
@[simp, grind =]
theorem sndFDeriv_loraLossA_zero {m k d : ℕ} (ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (A : Matrix (Fin k) (Fin d) ℝ) :
    fderiv ℝ (fderiv ℝ (loraLossA ℓ W (0 : Matrix (Fin m) (Fin k) ℝ))) A = 0 := by
  have hzero : fderiv ℝ (loraLossA ℓ W (0 : Matrix (Fin m) (Fin k) ℝ)) = fun _ ↦ 0 := by
    ext A' ΔA
    simp
  rw [hzero, fderiv_const_apply]

private lemma differentiable_and_fderiv_of_contDiff_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) := by
  have h2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) f := hf
  obtain ⟨hf_diff, _, hf1⟩ := contDiff_succ_iff_fderiv.mp h2
  exact ⟨hf_diff, (contDiff_one_iff_fderiv.mp hf1).1⟩

private lemma isBoundedBilinearMap_clmComp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    IsBoundedBilinearMap ℝ (fun p : (F →L[ℝ] G) × (E →L[ℝ] F) ↦ p.1.comp p.2) where
  add_left _ _ _ := ContinuousLinearMap.ext fun _ ↦ rfl
  smul_left _ _ _ := ContinuousLinearMap.ext fun _ ↦ rfl
  add_right _ _ _ := ContinuousLinearMap.ext fun x ↦ by simp
  smul_right _ _ _ := ContinuousLinearMap.ext fun x ↦ by simp
  bound := ⟨1, one_pos, fun L T ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_comp_le L T⟩

private lemma sndFDeriv_comp_const_add_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (W : F) (L : E →L[ℝ] F) (x u₁ u₂ : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f (W + L y))) x u₁ u₂ =
      fderiv ℝ (fderiv ℝ f) (W + L x) (L u₁) (L u₂) := by
  obtain ⟨hf_diff, hf'_diff⟩ := differentiable_and_fderiv_of_contDiff_two hf
  let postCLM : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ φ.comp L
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ‖L‖ (fun φ ↦ (ContinuousLinearMap.opNorm_comp_le φ L).trans_eq (mul_comm ‖φ‖ ‖L‖))
  have hfun : fderiv ℝ (fun y ↦ f (W + L y)) = fun y ↦ postCLM (fderiv ℝ f (W + L y)) := by
    ext y v
    have hc : HasFDerivAt (fun y' ↦ f (W + L y')) ((fderiv ℝ f (W + L y)).comp L) y :=
      (hf_diff (W + L y)).hasFDerivAt.comp y (L.hasFDerivAt.const_add W)
    rw [hc.fderiv]
    rfl
  have hinner : HasFDerivAt (fun y ↦ fderiv ℝ f (W + L y))
      ((fderiv ℝ (fderiv ℝ f) (W + L x)).comp L) x :=
    (hf'_diff (W + L x)).hasFDerivAt.comp x (L.hasFDerivAt.const_add W)
  have houter : HasFDerivAt (fun y ↦ postCLM (fderiv ℝ f (W + L y)))
      (postCLM.comp ((fderiv ℝ (fderiv ℝ f) (W + L x)).comp L)) x :=
    postCLM.hasFDerivAt.comp x hinner
  rw [hfun, houter.fderiv]
  rfl

private lemma sndFDeriv_comp_const_add_bilin {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {b : E₁ × E₂ → F} (hb : IsBoundedBilinearMap ℝ b)
    {f : F → ℝ} (hf : ContDiff ℝ 2 f) (W : F) (p u₁ u₂ : E₁ × E₂) :
    fderiv ℝ (fderiv ℝ (fun q ↦ f (W + b q))) p u₁ u₂ =
      fderiv ℝ f (W + b p) (b (u₁.1, u₂.2) + b (u₂.1, u₁.2)) +
        fderiv ℝ (fderiv ℝ f) (W + b p) (hb.deriv p u₁) (hb.deriv p u₂) := by
  obtain ⟨hf_diff, hf'_diff⟩ := differentiable_and_fderiv_of_contDiff_two hf
  let D₂ : (E₁ × E₂) →L[ℝ] (E₁ × E₂) →L[ℝ] F := hb.toContinuousLinearMap.deriv₂
  have hfun : fderiv ℝ (fun q ↦ f (W + b q)) =
      ((fun r : (F →L[ℝ] ℝ) × ((E₁ × E₂) →L[ℝ] F) ↦ r.1.comp r.2) ∘
        fun q ↦ (fderiv ℝ f (W + b q), D₂ q)) := by
    ext q : 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hc : HasFDerivAt (fun q' ↦ f (W + b q'))
        ((fderiv ℝ f (W + b q)).comp (hb.deriv q)) q :=
      (hf_diff (W + b q)).hasFDerivAt.comp q ((hb.hasFDerivAt q).const_add W)
    rw [hc.fderiv]
    rfl
  have hg : HasFDerivAt (fun q ↦ fderiv ℝ f (W + b q))
      ((fderiv ℝ (fderiv ℝ f) (W + b p)).comp (hb.deriv p)) p :=
    (hf'_diff (W + b p)).hasFDerivAt.comp p ((hb.hasFDerivAt p).const_add W)
  have ht : HasFDerivAt D₂ D₂ p := D₂.hasFDerivAt
  have hprod := (isBoundedBilinearMap_clmComp.hasFDerivAt
    (fderiv ℝ f (W + b p), D₂ p)).comp p (hg.prodMk ht)
  rw [hfun, hprod.fderiv]
  rfl

/-- Second-order Fréchet chain rule for the $B$-slice `loraLossB ℓ W A` at any factor $B$. -/
theorem sndFDeriv_loraLossB_apply {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 ℓ) (W : Matrix (Fin m) (Fin d) ℝ)
    (A : Matrix (Fin k) (Fin d) ℝ) (B ΔB₁ ΔB₂ : Matrix (Fin m) (Fin k) ℝ) :
    fderiv ℝ (fderiv ℝ (loraLossB ℓ W A)) B ΔB₁ ΔB₂ =
      fderiv ℝ (fderiv ℝ ℓ) (loraWeight W B A) (ΔB₁ * A) (ΔB₂ * A) :=
  sndFDeriv_comp_const_add_clm hℓ W (loraMulRightCLM A) B ΔB₁ ΔB₂

/-- Pure $B$-block second Fréchet derivative at initialization $B = 0$. -/
theorem sndFDeriv_loraLossB_zero {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 ℓ) (W : Matrix (Fin m) (Fin d) ℝ)
    (A : Matrix (Fin k) (Fin d) ℝ) (ΔB₁ ΔB₂ : Matrix (Fin m) (Fin k) ℝ) :
    fderiv ℝ (fderiv ℝ (loraLossB ℓ W A)) 0 ΔB₁ ΔB₂ =
      fderiv ℝ (fderiv ℝ ℓ) W (ΔB₁ * A) (ΔB₂ * A) := by
  simpa using sndFDeriv_loraLossB_apply hℓ W A 0 ΔB₁ ΔB₂

/-- Exact second Fréchet derivative of the joint LoRA objective `loraLoss ℓ W` at any pair
`(A, B)`, exhibiting both the Gauss–Newton pull-back term and the bilinear cross-term
`fderiv ℝ ℓ (W + B * A) (ΔB₁ * ΔA₂ + ΔB₂ * ΔA₁)`. -/
theorem sndFDeriv_loraLoss_apply {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    (hℓ : ContDiff ℝ 2 ℓ) (W : Matrix (Fin m) (Fin d) ℝ)
    (A ΔA₁ ΔA₂ : Matrix (Fin k) (Fin d) ℝ) (B ΔB₁ ΔB₂ : Matrix (Fin m) (Fin k) ℝ) :
    fderiv ℝ (fderiv ℝ (loraLoss ℓ W)) (A, B) (ΔA₁, ΔB₁) (ΔA₂, ΔB₂) =
      fderiv ℝ ℓ (loraWeight W B A) (ΔB₁ * ΔA₂ + ΔB₂ * ΔA₁) +
        fderiv ℝ (fderiv ℝ ℓ) (loraWeight W B A)
          (B * ΔA₁ + ΔB₁ * A) (B * ΔA₂ + ΔB₂ * A) := by
  refine (sndFDeriv_comp_const_add_bilin isBoundedBilinearMap_loraMul hℓ W
    (A, B) (ΔA₁, ΔB₁) (ΔA₂, ΔB₂)).trans ?_
  simp only [loraWeight, IsBoundedBilinearMap.deriv_apply,
    add_comm (ΔB₂ * ΔA₁) (ΔB₁ * ΔA₂), add_comm (ΔB₁ * A) (B * ΔA₁),
    add_comm (ΔB₂ * A) (B * ΔA₂)]
  rfl

/-- Full joint $(A, B)$ Hessian reduction at $(A, 0)$ when $W$ is a critical point of $\ell$:
both the pure $A$-block and the mixed $(A, B)$ cross-blocks vanish, leaving only the pure $B$-block
$D^2\ell(W)(\Delta B_1\,A, \Delta B_2\,A)$. -/
theorem sndFDeriv_loraLoss_at_zero_right {m k d : ℕ} {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ}
    {W : Matrix (Fin m) (Fin d) ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hcrit : fderiv ℝ ℓ W = 0)
    (A ΔA₁ ΔA₂ : Matrix (Fin k) (Fin d) ℝ) (ΔB₁ ΔB₂ : Matrix (Fin m) (Fin k) ℝ) :
    fderiv ℝ (fderiv ℝ (loraLoss ℓ W)) (A, 0) (ΔA₁, ΔB₁) (ΔA₂, ΔB₂) =
      fderiv ℝ (fderiv ℝ ℓ) W (ΔB₁ * A) (ΔB₂ * A) := by
  rw [sndFDeriv_loraLoss_apply hℓ W A ΔA₁ ΔA₂ 0 ΔB₁ ΔB₂]
  simp [hcrit]

/-- Nonvanishing of the $B$-Hessian block $\nabla_B^2 \ell$ at $B = 0$ whenever $m \ge 1$,
$A \ne 0$, and the base Hessian $D^2\ell(W)$ is strictly positive on nonzero directions. -/
theorem sndFDeriv_loraLossB_ne_zero {m k d : ℕ} [NeZero m]
    {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ} {W : Matrix (Fin m) (Fin d) ℝ}
    {A : Matrix (Fin k) (Fin d) ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (hpos : ∀ ΔW ≠ 0, 0 < fderiv ℝ (fderiv ℝ ℓ) W ΔW ΔW) (hA : A ≠ 0) :
    fderiv ℝ (fderiv ℝ (loraLossB ℓ W A)) 0 ≠ 0 := by
  obtain ⟨r, j, hrj⟩ : ∃ r j, A r j ≠ 0 := by
    by_contra! hzero
    exact hA (Matrix.ext hzero)
  let ΔB : Matrix (Fin m) (Fin k) ℝ := Matrix.single 0 r 1
  have hΔBA : ΔB * A ≠ 0 := by
    intro hmul
    have hentry : (ΔB * A) 0 j = 0 := by simp [hmul]
    have hval : (ΔB * A) 0 j = A r j := by
      simp [ΔB, Matrix.mul_apply, Matrix.single_apply]
    exact hrj (hval.symm.trans hentry)
  have hquad : 0 < fderiv ℝ (fderiv ℝ (loraLossB ℓ W A)) 0 ΔB ΔB := by
    rw [sndFDeriv_loraLossB_zero hℓ W A ΔB ΔB]
    exact hpos (ΔB * A) hΔBA
  intro hzero
  rw [hzero] at hquad
  exact lt_irrefl (0 : ℝ) hquad

/-- Positive definiteness of the $B$-Hessian block at $B = 0$ when right multiplication
$\Delta B \mapsto \Delta B\,A$ is injective (e.g., when the rows of $A$ are linearly independent)
and $D^2\ell(W)$ is positive definite. -/
theorem sndFDeriv_loraLossB_pos_of_injective {m k d : ℕ}
    {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ} {W : Matrix (Fin m) (Fin d) ℝ}
    {A : Matrix (Fin k) (Fin d) ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (hpos : ∀ ΔW ≠ 0, 0 < fderiv ℝ (fderiv ℝ ℓ) W ΔW ΔW)
    (hinj : Function.Injective (fun ΔB : Matrix (Fin m) (Fin k) ℝ ↦ ΔB * A)) :
    ∀ ΔB ≠ 0, 0 < fderiv ℝ (fderiv ℝ (loraLossB ℓ W A)) 0 ΔB ΔB := by
  intro ΔB hΔB
  rw [sndFDeriv_loraLossB_zero hℓ W A ΔB ΔB]
  refine hpos (ΔB * A) fun hmul ↦ hΔB (hinj ?_)
  simpa using hmul

end SecondOrder

/-! ### 4. Row-major Kronecker vectorization and vectorized Hessian congruence -/

section KroneckerVectorization

/-- Row-major vectorization of an $m \times d$ real matrix, indexed by
$\mathrm{Fin}\, m \times \mathrm{Fin}\, d$. -/
def loraRowVec {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) : Fin m × Fin d → ℝ :=
  fun p ↦ M p.1 p.2

theorem loraRowVec_def {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    loraRowVec M = fun p ↦ M p.1 p.2 := by rfl

@[simp, grind =]
theorem loraRowVec_apply {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin m × Fin d) :
    loraRowVec M p = M p.1 p.2 := by rfl

private lemma loraRowVec_eq_vec_transpose {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    loraRowVec M = Matrix.vec Mᵀ := rfl

/-- Linear equivalence between $m \times d$ real matrices and row-major vectors indexed by
$\mathrm{Fin}\, m \times \mathrm{Fin}\, d$. -/
def loraRowVecEquiv (m d : ℕ) : Matrix (Fin m) (Fin d) ℝ ≃ₗ[ℝ] (Fin m × Fin d → ℝ) where
  toFun := loraRowVec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v i j := v (i, j)
  left_inv _ := rfl
  right_inv v := by
    ext ⟨i, j⟩
    rfl

theorem loraRowVecEquiv_def (m d : ℕ) (M : Matrix (Fin m) (Fin d) ℝ) :
    loraRowVecEquiv m d M = loraRowVec M := by rfl

@[simp, grind =]
theorem loraRowVecEquiv_apply {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    loraRowVecEquiv m d M = loraRowVec M := by rfl

@[simp, grind =]
theorem loraRowVecEquiv_symm_apply {m d : ℕ} (v : Fin m × Fin d → ℝ) (i : Fin m) (j : Fin d) :
    (loraRowVecEquiv m d).symm v i j = v (i, j) := by rfl

/-- Row-major vectorization preserves the Frobenius inner product as the Euclidean `dotProduct`. -/
theorem dotProduct_loraRowVec_eq_inner {m d : ℕ} (M N : Matrix (Fin m) (Fin d) ℝ) :
    dotProduct (loraRowVec M) (loraRowVec N) = ⟪M, N⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, dotProduct, Fintype.sum_prod_type]
  rfl

/-- Exact Kronecker-vectorization identity for left multiplication:
$(B \otimes I_d)\,\mathrm{vec}_{\mathrm{row}}(\Delta A) =
\mathrm{vec}_{\mathrm{row}}(B\,\Delta A)$. -/
theorem kronecker_one_mulVec_loraRowVec {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (ΔA : Matrix (Fin k) (Fin d) ℝ) :
    (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ loraRowVec ΔA = loraRowVec (B * ΔA) := by
  rw [loraRowVec_eq_vec_transpose, Matrix.kronecker_mulVec_vec, Matrix.one_mul,
    ← transpose_mul, loraRowVec_eq_vec_transpose]

/-- Exact Kronecker-vectorization identity for right multiplication:
$(I_m \otimes A^\top)\,\mathrm{vec}_{\mathrm{row}}(\Delta B) =
\mathrm{vec}_{\mathrm{row}}(\Delta B\,A)$. -/
theorem one_kronecker_transpose_mulVec_loraRowVec {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (ΔB : Matrix (Fin m) (Fin k) ℝ) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Aᵀ : Matrix (Fin d) (Fin k) ℝ)) *ᵥ loraRowVec ΔB =
      loraRowVec (ΔB * A) := by
  rw [loraRowVec_eq_vec_transpose, Matrix.kronecker_mulVec_vec, transpose_one, Matrix.mul_one,
    ← transpose_mul, loraRowVec_eq_vec_transpose]

/-- Row-major vectorized $A$-Hessian matrix $(B^\top \otimes I_d) H (B \otimes I_d)$ associated to
a base weight-space Hessian $H$. -/
def loraVecHessianA {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ :=
  (Bᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * H * (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))

theorem loraVecHessianA_def {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) :
    loraVecHessianA B H =
      (Bᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) * H *
        (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

@[simp, grind =]
theorem loraVecHessianA_zero {m k d : ℕ}
    (H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) :
    loraVecHessianA (0 : Matrix (Fin m) (Fin k) ℝ) H = 0 := by
  simp [loraVecHessianA]

/-- Row-major vectorized $B$-Hessian matrix $(I_m \otimes A) H (I_m \otimes A^\top)$ associated to
a base weight-space Hessian $H$. -/
def loraVecHessianB {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ :=
  ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) * H * ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Aᵀ)

theorem loraVecHessianB_def {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) :
    loraVecHessianB A H =
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A) * H *
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Aᵀ) := by rfl

@[simp, grind =]
theorem loraVecHessianB_zero {m k d : ℕ}
    (H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ) :
    loraVecHessianB (0 : Matrix (Fin k) (Fin d) ℝ) H = 0 := by
  simp [loraVecHessianB]

/-- Bilinear quadratic-form agreement for `loraVecHessianA`: its bilinear pairing on row-major
vectors equals that of $H$ on $(B\,\Delta A_1, B\,\Delta A_2)$. -/
theorem dotProduct_loraVecHessianA_mulVec {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    (H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (ΔA₁ ΔA₂ : Matrix (Fin k) (Fin d) ℝ) :
    dotProduct (loraRowVec ΔA₁) (loraVecHessianA B H *ᵥ loraRowVec ΔA₂) =
      dotProduct (loraRowVec (B * ΔA₁)) (H *ᵥ loraRowVec (B * ΔA₂)) := by
  have htr : (Bᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᵀ =
      B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← kroneckerMap_transpose, transpose_transpose, transpose_one]
  rw [loraVecHessianA_def, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, kronecker_one_mulVec_loraRowVec, dotProduct_mulVec,
    ← mulVec_transpose, htr, kronecker_one_mulVec_loraRowVec]

/-- Bilinear quadratic-form agreement for `loraVecHessianB`: its bilinear pairing on row-major
vectors equals that of $H$ on $(\Delta B_1\,A, \Delta B_2\,A)$. -/
theorem dotProduct_loraVecHessianB_mulVec {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    (H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ)
    (ΔB₁ ΔB₂ : Matrix (Fin m) (Fin k) ℝ) :
    dotProduct (loraRowVec ΔB₁) (loraVecHessianB A H *ᵥ loraRowVec ΔB₂) =
      dotProduct (loraRowVec (ΔB₁ * A)) (H *ᵥ loraRowVec (ΔB₂ * A)) := by
  have htr : ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A)ᵀ =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Aᵀ := by
    rw [← kroneckerMap_transpose, transpose_one]
  rw [loraVecHessianB_def, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, one_kronecker_transpose_mulVec_loraRowVec, dotProduct_mulVec,
    ← mulVec_transpose, htr, one_kronecker_transpose_mulVec_loraRowVec]

/-- When $H$ represents the base second Fréchet derivative $D^2\ell(W)$ in row-major coordinates,
`loraVecHessianB A H` represents the exact $B$-slice second Fréchet derivative at $B = 0$. -/
theorem dotProduct_loraVecHessianB_eq_sndFDeriv {m k d : ℕ}
    {ℓ : Matrix (Fin m) (Fin d) ℝ → ℝ} {W : Matrix (Fin m) (Fin d) ℝ}
    {H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    (hH : ∀ ΔW₁ ΔW₂, dotProduct (loraRowVec ΔW₁) (H *ᵥ loraRowVec ΔW₂) =
      fderiv ℝ (fderiv ℝ ℓ) W ΔW₁ ΔW₂)
    (A : Matrix (Fin k) (Fin d) ℝ) (ΔB₁ ΔB₂ : Matrix (Fin m) (Fin k) ℝ) :
    dotProduct (loraRowVec ΔB₁) (loraVecHessianB A H *ᵥ loraRowVec ΔB₂) =
      fderiv ℝ (fderiv ℝ (loraLossB ℓ W A)) 0 ΔB₁ ΔB₂ := by
  rw [dotProduct_loraVecHessianB_mulVec, hH, sndFDeriv_loraLossB_zero hℓ W A ΔB₁ ΔB₂]

/-- Symmetry preservation for `loraVecHessianA`: if $H$ is symmetric, so is
`loraVecHessianA B H`. -/
theorem isSymm_loraVecHessianA {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    {H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} (hH : H.IsSymm) :
    (loraVecHessianA B H).IsSymm := by
  rw [IsSymm, loraVecHessianA_def, transpose_mul, transpose_mul,
    ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_transpose, transpose_one,
    hH.eq, Matrix.mul_assoc]

/-- Symmetry preservation for `loraVecHessianB`: if $H$ is symmetric, so is
`loraVecHessianB A H`. -/
theorem isSymm_loraVecHessianB {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    {H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} (hH : H.IsSymm) :
    (loraVecHessianB A H).IsSymm := by
  rw [IsSymm, loraVecHessianB_def, transpose_mul, transpose_mul,
    ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_transpose, transpose_one,
    hH.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness preservation for `loraVecHessianA`. -/
theorem posSemidef_loraVecHessianA {m k d : ℕ} (B : Matrix (Fin m) (Fin k) ℝ)
    {H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} (hH : H.PosSemidef) :
    (loraVecHessianA B H).PosSemidef := by
  have hconj : (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))ᴴ =
      Bᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.one_apply, eq_comm]
  rw [loraVecHessianA_def, ← hconj]
  exact hH.conjTranspose_mul_mul_same (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Positive semidefiniteness preservation for `loraVecHessianB`. -/
theorem posSemidef_loraVecHessianB {m k d : ℕ} (A : Matrix (Fin k) (Fin d) ℝ)
    {H : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ} (hH : H.PosSemidef) :
    (loraVecHessianB A H).PosSemidef := by
  have hconj : ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A)ᴴ =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Aᵀ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.one_apply, eq_comm]
  rw [loraVecHessianB_def, ← hconj]
  exact hH.mul_mul_conjTranspose_same ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ A)

/-! ### 5. Quadratic Frobenius loss benchmark and un-transposed Kronecker counterexample -/

private lemma isBoundedBilinearMap_traceTransposeMul {m d : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin m) (Fin d) ℝ ↦ (p.1ᵀ * p.2).trace) where
  add_left X₁ X₂ Y := by simp [transpose_add, Matrix.add_mul, trace_add]
  smul_left c X Y := by simp [transpose_smul, Matrix.smul_mul, trace_smul]
  add_right X Y₁ Y₂ := by simp [Matrix.mul_add, trace_add]
  smul_right c X Y := by simp [Matrix.mul_smul, trace_smul]
  bound := ⟨1, one_pos, fun X Y ↦ by
    rw [one_mul, Real.norm_eq_abs, ← frobenius_real_inner_eq_trace_transpose_mul]
    exact abs_real_inner_le_norm X Y⟩

private lemma half_symmBilin_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E × E → ℝ} (hb : IsBoundedBilinearMap ℝ b) (hsym : ∀ x y, b (x, y) = b (y, x))
    (W₀ W : E) :
    HasFDerivAt (fun X ↦ (1 / 2 : ℝ) * b (X - W₀, X - W₀))
      (hb.toContinuousLinearMap (W - W₀)) W := by
  have hsub : HasFDerivAt (fun X : E ↦ X - W₀) (ContinuousLinearMap.id ℝ E) W :=
    (hasFDerivAt_id W).sub_const W₀
  have hbil : HasFDerivAt (fun X : E ↦ b (X - W₀, X - W₀))
      ((hb.deriv (W - W₀, W - W₀)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) W :=
    (hb.hasFDerivAt (W - W₀, W - W₀)).comp W (hsub.prodMk hsub)
  refine (hbil.const_smul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun ΔW ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
    IsBoundedBilinearMap.toContinuousLinearMap_apply, smul_eq_mul, hsym ΔW (W - W₀)]
  ring

private lemma half_symmBilin_sndFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E × E → ℝ} (hb : IsBoundedBilinearMap ℝ b) (hsym : ∀ x y, b (x, y) = b (y, x))
    (W₀ W u₁ u₂ : E) :
    fderiv ℝ (fderiv ℝ (fun X ↦ (1 / 2 : ℝ) * b (X - W₀, X - W₀))) W u₁ u₂ = b (u₁, u₂) := by
  have hfun : fderiv ℝ (fun X ↦ (1 / 2 : ℝ) * b (X - W₀, X - W₀)) =
      fun X ↦ hb.toContinuousLinearMap (X - W₀) := by
    ext X v
    rw [(half_symmBilin_fderiv hb hsym W₀ X).fderiv]
  have hsub : HasFDerivAt (fun X : E ↦ X - W₀) (ContinuousLinearMap.id ℝ E) W :=
    (hasFDerivAt_id W).sub_const W₀
  have hderiv : HasFDerivAt (fun X ↦ hb.toContinuousLinearMap (X - W₀))
      (hb.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ E)) W :=
    hb.toContinuousLinearMap.hasFDerivAt.comp W hsub
  rw [hfun, hderiv.fderiv]
  rfl

/-- Canonical quadratic Frobenius loss $\ell(W) = \frac{1}{2} \langle W - W_0, W - W_0 \rangle_F$
attaining its strict global minimum at $W_0$ with identity vectorized Hessian $H = I$. -/
noncomputable def loraFrobeniusQuadLoss {m d : ℕ} (W₀ W : Matrix (Fin m) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ⟪W - W₀, W - W₀⟫_ℝ

theorem loraFrobeniusQuadLoss_def {m d : ℕ} (W₀ W : Matrix (Fin m) (Fin d) ℝ) :
    loraFrobeniusQuadLoss W₀ W = (1 / 2 : ℝ) * ⟪W - W₀, W - W₀⟫_ℝ := by rfl

private lemma loraFrobeniusQuadLoss_eq_trace {m d : ℕ} (W₀ : Matrix (Fin m) (Fin d) ℝ) :
    loraFrobeniusQuadLoss W₀ =
      fun X ↦ (1 / 2 : ℝ) * ((X - W₀, X - W₀).1ᵀ * (X - W₀, X - W₀).2).trace := by
  ext W
  rw [loraFrobeniusQuadLoss_def, frobenius_real_inner_eq_trace_transpose_mul]

private lemma traceTransposeMul_symm {m d : ℕ} (X Y : Matrix (Fin m) (Fin d) ℝ) :
    (Xᵀ * Y).trace = (Yᵀ * X).trace := by
  rw [← frobenius_real_inner_eq_trace_transpose_mul,
    ← frobenius_real_inner_eq_trace_transpose_mul, real_inner_comm]

/-- Smoothness ($C^2$) of `loraFrobeniusQuadLoss W₀`. -/
theorem contDiff_loraFrobeniusQuadLoss {m d : ℕ} (W₀ : Matrix (Fin m) (Fin d) ℝ) :
    ContDiff ℝ 2 (loraFrobeniusQuadLoss W₀) := by
  rw [loraFrobeniusQuadLoss_eq_trace W₀]
  have hsub : ContDiff ℝ 2 (fun W : Matrix (Fin m) (Fin d) ℝ ↦ W - W₀) :=
    contDiff_id.sub contDiff_const
  exact contDiff_const.mul (isBoundedBilinearMap_traceTransposeMul.contDiff.comp (hsub.prodMk hsub))

@[simp, grind =]
theorem fderiv_loraFrobeniusQuadLoss_apply {m d : ℕ} (W₀ W ΔW : Matrix (Fin m) (Fin d) ℝ) :
    fderiv ℝ (loraFrobeniusQuadLoss W₀) W ΔW = ⟪W - W₀, ΔW⟫_ℝ := by
  rw [loraFrobeniusQuadLoss_eq_trace W₀]
  exact (DFunLike.congr_fun
    (half_symmBilin_fderiv isBoundedBilinearMap_traceTransposeMul
      traceTransposeMul_symm W₀ W).fderiv
    ΔW).trans (frobenius_real_inner_eq_trace_transpose_mul (W - W₀) ΔW).symm

@[simp, grind =]
theorem fderiv_loraFrobeniusQuadLoss_self {m d : ℕ} (W₀ : Matrix (Fin m) (Fin d) ℝ) :
    fderiv ℝ (loraFrobeniusQuadLoss W₀) W₀ = 0 := by
  ext ΔW
  simp

/-- The second Fréchet derivative of `loraFrobeniusQuadLoss W₀` is the Frobenius inner product,
which corresponds to the identity matrix $I$ under `loraRowVec` and is positive definite. -/
theorem sndFDeriv_loraFrobeniusQuadLoss_apply {m d : ℕ}
    (W₀ W ΔW₁ ΔW₂ : Matrix (Fin m) (Fin d) ℝ) :
    fderiv ℝ (fderiv ℝ (loraFrobeniusQuadLoss W₀)) W ΔW₁ ΔW₂ = ⟪ΔW₁, ΔW₂⟫_ℝ := by
  rw [loraFrobeniusQuadLoss_eq_trace W₀]
  exact (half_symmBilin_sndFDeriv isBoundedBilinearMap_traceTransposeMul
    traceTransposeMul_symm W₀ W ΔW₁ ΔW₂).trans
    (frobenius_real_inner_eq_trace_transpose_mul ΔW₁ ΔW₂).symm

/-- Concrete counterexample to the un-transposed Kronecker expression
$(I_m \otimes A^\top) H (I_m \otimes A^\top)$: for $m = 1$, $k = 2$, $d = 2$, $H = I$ (the exact
vectorized Hessian of `loraFrobeniusQuadLoss W₀` at $W_0$), and upper-triangular invertible
$A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, `loraVecHessianB A H` is symmetric whereas
$(I_1 \otimes A^\top) H (I_1 \otimes A^\top)$ is neither symmetric nor equal to
`loraVecHessianB A H`. -/
theorem paperLoraHessianB_counterexample :
    let H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
    let H_paper : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Aᵀ) * H * ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Aᵀ)
    (loraVecHessianB A H).IsSymm ∧ ¬ H_paper.IsSymm ∧ H_paper ≠ loraVecHessianB A H := by
  dsimp only
  set H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ := 1
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  set H_paper : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Aᵀ) * H * ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ Aᵀ)
  have hsymm : (loraVecHessianB A H).IsSymm :=
    isSymm_loraVecHessianB A isSymm_one
  have hp01 : H_paper (0, 0) (0, 1) = 0 := by
    simp [H_paper, H, A, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hp10 : H_paper (0, 1) (0, 0) = 2 := by
    simp [H_paper, H, A, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hnsymm : ¬ H_paper.IsSymm := by
    intro hs
    have heq : H_paper (0, 1) (0, 0) = H_paper (0, 0) (0, 1) := by
      simpa [transpose_apply] using congr_fun₂ hs.eq (0, 0) (0, 1)
    linarith
  refine ⟨hsymm, hnsymm, ?_⟩
  intro heq
  exact hnsymm (heq ▸ hsymm)

end KroneckerVectorization

end Papers.arxiv_2409_10669
