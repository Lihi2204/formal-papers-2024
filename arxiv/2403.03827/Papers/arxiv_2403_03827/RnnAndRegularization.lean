module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03827.StateSpace
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.Statistics.HighDimensional.SparseRegression
public import Mathlib.Analysis.Convex.Function

/-!
# Recurrent Neural Networks, Elastic-Net, and Linear Group-Lasso Regularization

This module formalizes recurrent neural networks in residual and pure form, weighted $\ell_2$-,
$\ell_1$-, and elastic-net regularization, and linear state-order reduction and input-channel
selection group-Lasso penalties from Sections 2.1.2–2.1.4 of Alberto Bemporad, "An L-BFGS-B
approach for linear and nonlinear system identification under $\ell_1$ and group-Lasso
regularization" (`arXiv:2403.03827v3`). All proofs rely only on standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2403_03827`:

- `ResidualRnnModel`, `PureRnnModel`, `ResidualRnnModel.evalFx`, `ResidualRnnModel.evalFy`,
  `ResidualRnnModel.toResidualModel`, `ResidualRnnModel.nnParamCount`,
  `ResidualRnnModel.IsPureRnn`, `ResidualRnnModel.stepState_toResidualModel_of_isPureRnn`,
  `ResidualRnnModel.readout_toResidualModel_of_isPureRnn`, `PureRnnModel.toResidualRnnModel`,
  `ResidualRnnModel.exists_pureRnnModel_iff_isPureRnn`.
- `weightedL2Reg`, `weightedL1Reg`, `elasticNetModelReg`, `convexOn_elasticNetModelReg`.
- `stateGroupNormSq`, `stateGroupNorm`, `stateOrderGroupLasso`, `stateGroupNorm_eq_zero_iff`,
  `stateTrajectory_apply_eq_zero_of_stateGroupNorm_eq_zero`,
  `stepState_congr_of_stateGroupNorm_eq_zero`, `readout_congr_of_stateGroupNorm_eq_zero`,
  `stateTrajectory_eq_of_stateGroupNorm_eq_zero`, `outputTrajectory_eq_of_stateGroupNorm_eq_zero`.
- `inputGroupNormSq`, `inputGroupNorm`, `inputChannelGroupLasso`, `inputGroupNorm_eq_zero_iff`,
  `stateTrajectory_congr_of_inputGroupNorm_eq_zero`,
  `outputTrajectory_congr_of_inputGroupNorm_eq_zero`.

## Source correspondence

In `main.tex` (`arXiv:2403.03827v3`, Sections 2.1.2–2.1.4,
lines 202–252):
- Section 2.1.2 (lines 202–212): `ResidualRnnModel`, `PureRnnModel`, `evalFx`, `evalFy`,
  `toResidualModel`, `nnParamCount`, `IsPureRnn`, `PureRnnModel.toResidualRnnModel`,
  `exists_pureRnnModel_iff_isPureRnn`.
- Section 2.1.3 (lines 214–223), `\label{eq:l2-l1-regularization}` (lines 217–220):
  `weightedL2Reg`, `weightedL1Reg`, `elasticNetModelReg`, `convexOn_elasticNetModelReg`.
- Section 2.1.4 (lines 225–252), `\label{eq:group-Lasso-x}` (lines 229–235) and
  `\label{eq:group-Lasso-u}` (lines 238–247): `stateGroupNormSq`, `stateGroupNorm`,
  `stateOrderGroupLasso`, `inputGroupNormSq`, `inputGroupNorm`, `inputChannelGroupLasso`.
-/

public section

namespace Papers.arxiv_2403_03827

open Matrix PaperLib
open scoped BigOperators

/-! ### Recurrent neural networks in residual and pure form -/

section RecurrentNeuralNetworks

/-- Recurrent neural network in residual form, combining linear state-space matrices
$(A, B, C, D)$ with multi-layer feedforward neural networks `fxNet : NeuralNetwork.ANN` and
`fyNet : NeuralNetwork.ANN` taking the stacked vector $(x_k, u_k) \in \mathbb{R}^{n_x + n_u}$ as
input. The state network `fxNet` has a linear output layer (`ANN.realizeAt` applies `actX` only on
hidden layers), whereas `fyNet` is followed by a coordinatewise output activation `outActY`. -/
@[ext]
structure ResidualRnnModel (nx nu ny : ℕ) where
  /-- Linear state-transition matrix $A \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Matrix (Fin nx) (Fin nx) ℝ
  /-- Linear input-to-state matrix $B \in \mathbb{R}^{n_x \times n_u}$. -/
  B : Matrix (Fin nx) (Fin nu) ℝ
  /-- Linear state-to-output matrix $C \in \mathbb{R}^{n_y \times n_x}$. -/
  C : Matrix (Fin ny) (Fin nx) ℝ
  /-- Linear feedthrough matrix $D \in \mathbb{R}^{n_y \times n_u}$. -/
  D : Matrix (Fin ny) (Fin nu) ℝ
  /-- Feedforward neural network $f_x$ for the state-update residual. -/
  fxNet : NeuralNetwork.ANN
  /-- Feedforward neural network $f_y$ for the output residual. -/
  fyNet : NeuralNetwork.ANN
  /-- Hidden-layer scalar activation function for `fxNet`. -/
  actX : ℝ → ℝ
  /-- Hidden-layer scalar activation function for `fyNet`. -/
  actY : ℝ → ℝ
  /-- Output-layer scalar activation function $f_{L_y}^y$ applied to the output of `fyNet`. -/
  outActY : ℝ → ℝ
  /-- Input dimension compatibility `fxNet.inDim = nx + nu`. -/
  hInX : fxNet.inDim = nx + nu
  /-- Output dimension compatibility `fxNet.outDim = nx`. -/
  hOutX : fxNet.outDim = nx
  /-- Input dimension compatibility `fyNet.inDim = nx + nu`. -/
  hInY : fyNet.inDim = nx + nu
  /-- Output dimension compatibility `fyNet.outDim = ny`. -/
  hOutY : fyNet.outDim = ny

/-- Pure recurrent neural network model ($A = 0, B = 0, C = 0, D = 0$) parameterized solely by the
feedforward neural networks `fxNet` and `fyNet`. -/
@[ext]
structure PureRnnModel (nx nu ny : ℕ) where
  /-- Feedforward neural network $f_x$ defining the state transition. -/
  fxNet : NeuralNetwork.ANN
  /-- Feedforward neural network $f_y$ defining the output map. -/
  fyNet : NeuralNetwork.ANN
  /-- Hidden-layer scalar activation function for `fxNet`. -/
  actX : ℝ → ℝ
  /-- Hidden-layer scalar activation function for `fyNet`. -/
  actY : ℝ → ℝ
  /-- Output-layer scalar activation function $f_{L_y}^y$ applied to the output of `fyNet`. -/
  outActY : ℝ → ℝ
  /-- Input dimension compatibility `fxNet.inDim = nx + nu`. -/
  hInX : fxNet.inDim = nx + nu
  /-- Output dimension compatibility `fxNet.outDim = nx`. -/
  hOutX : fxNet.outDim = nx
  /-- Input dimension compatibility `fyNet.inDim = nx + nu`. -/
  hInY : fyNet.inDim = nx + nu
  /-- Output dimension compatibility `fyNet.outDim = ny`. -/
  hOutY : fyNet.outDim = ny

namespace ResidualRnnModel

variable {nx nu ny : ℕ}

/-- Linear state-space part `(A, B, C, D)` of a `ResidualRnnModel`. -/
def linearPart (R : ResidualRnnModel nx nu ny) : LinearStateSpaceModel nx nu ny where
  A := R.A
  B := R.B
  C := R.C
  D := R.D

/-- Definitional expansion of `ResidualRnnModel.linearPart`. -/
theorem linearPart_def (R : ResidualRnnModel nx nu ny) :
    R.linearPart = ⟨R.A, R.B, R.C, R.D⟩ := by rfl

@[simp, grind =] lemma linearPart_A (R : ResidualRnnModel nx nu ny) : R.linearPart.A = R.A := by rfl
@[simp, grind =] lemma linearPart_B (R : ResidualRnnModel nx nu ny) : R.linearPart.B = R.B := by rfl
@[simp, grind =] lemma linearPart_C (R : ResidualRnnModel nx nu ny) : R.linearPart.C = R.C := by rfl
@[simp, grind =] lemma linearPart_D (R : ResidualRnnModel nx nu ny) : R.linearPart.D = R.D := by rfl

/-- Evaluation of the state-residual FNN $f_x(x, u)$ on the concatenated state-input vector
`Fin.append x u`. -/
def evalFx (R : ResidualRnnModel nx nu ny) (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin nx → ℝ :=
  R.fxNet.realizeAt R.actX R.hInX R.hOutX (Fin.append x u)

/-- Definitional expansion of `ResidualRnnModel.evalFx`. -/
theorem evalFx_def (R : ResidualRnnModel nx nu ny) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    R.evalFx x u = R.fxNet.realizeAt R.actX R.hInX R.hOutX (Fin.append x u) := by rfl

/-- Coordinatewise formula for `ResidualRnnModel.evalFx`. -/
@[simp, grind =]
lemma evalFx_apply (R : ResidualRnnModel nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin nx) :
    R.evalFx x u i = R.fxNet.realizeAt R.actX R.hInX R.hOutX (Fin.append x u) i := by rfl

/-- Evaluation of the output-residual FNN $f_y(x, u)$ followed by coordinatewise output activation
`R.outActY` on the concatenated state-input vector `Fin.append x u`. -/
def evalFy (R : ResidualRnnModel nx nu ny) (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin ny → ℝ :=
  NeuralNetwork.multidimAct R.outActY
    (R.fyNet.realizeAt R.actY R.hInY R.hOutY (Fin.append x u))

/-- Definitional expansion of `ResidualRnnModel.evalFy`. -/
theorem evalFy_def (R : ResidualRnnModel nx nu ny) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    R.evalFy x u =
      NeuralNetwork.multidimAct R.outActY
        (R.fyNet.realizeAt R.actY R.hInY R.hOutY (Fin.append x u)) := by rfl

/-- Coordinatewise formula for `ResidualRnnModel.evalFy`. -/
@[simp, grind =]
lemma evalFy_apply (R : ResidualRnnModel nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (i : Fin ny) :
    R.evalFy x u i =
      R.outActY (R.fyNet.realizeAt R.actY R.hInY R.hOutY (Fin.append x u) i) := by rfl

/-- Conversion of a `ResidualRnnModel` into a `ResidualStateSpaceModel` (with network weights
bundled inside `fxNet` and `fyNet`). -/
def toResidualModel (R : ResidualRnnModel nx nu ny) :
    ResidualStateSpaceModel nx nu ny 0 0 where
  A := R.A
  B := R.B
  C := R.C
  D := R.D
  fx := fun x u _ ↦ R.evalFx x u
  fy := fun x u _ ↦ R.evalFy x u
  θx := 0
  θy := 0

/-- Definitional expansion of `ResidualRnnModel.toResidualModel`. -/
theorem toResidualModel_def (R : ResidualRnnModel nx nu ny) :
    R.toResidualModel =
      { A := R.A, B := R.B, C := R.C, D := R.D,
        fx := fun x u _ ↦ R.evalFx x u, fy := fun x u _ ↦ R.evalFy x u,
        θx := 0, θy := 0 } := by rfl

@[simp, grind =] lemma toResidualModel_A (R : ResidualRnnModel nx nu ny) :
    R.toResidualModel.A = R.A := by rfl
@[simp, grind =] lemma toResidualModel_B (R : ResidualRnnModel nx nu ny) :
    R.toResidualModel.B = R.B := by rfl
@[simp, grind =] lemma toResidualModel_C (R : ResidualRnnModel nx nu ny) :
    R.toResidualModel.C = R.C := by rfl
@[simp, grind =] lemma toResidualModel_D (R : ResidualRnnModel nx nu ny) :
    R.toResidualModel.D = R.D := by rfl
@[simp, grind =] lemma toResidualModel_fx (R : ResidualRnnModel nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (θ : Fin 0 → ℝ) :
    R.toResidualModel.fx x u θ = R.evalFx x u := by rfl
@[simp, grind =] lemma toResidualModel_fy (R : ResidualRnnModel nx nu ny)
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (θ : Fin 0 → ℝ) :
    R.toResidualModel.fy x u θ = R.evalFy x u := by rfl

/-- Total number of neural-network weight and bias parameters $n_{\theta x} + n_{\theta y}$ in
`R.fxNet` and `R.fyNet`. -/
def nnParamCount (R : ResidualRnnModel nx nu ny) : ℕ :=
  R.fxNet.paramCount + R.fyNet.paramCount

/-- Definitional expansion of `ResidualRnnModel.nnParamCount`. -/
theorem nnParamCount_def (R : ResidualRnnModel nx nu ny) :
    R.nnParamCount = R.fxNet.paramCount + R.fyNet.paramCount := by rfl

/-- Predicate characterizing a pure RNN inside `ResidualRnnModel` by $A = 0$, $B = 0$, $C = 0$, and
$D = 0$. -/
def IsPureRnn (R : ResidualRnnModel nx nu ny) : Prop :=
  R.A = 0 ∧ R.B = 0 ∧ R.C = 0 ∧ R.D = 0

/-- Characterization of `ResidualRnnModel.IsPureRnn`. -/
@[simp, grind =]
theorem isPureRnn_iff (R : ResidualRnnModel nx nu ny) :
    R.IsPureRnn ↔ R.A = 0 ∧ R.B = 0 ∧ R.C = 0 ∧ R.D = 0 := Iff.rfl

/-- For a pure RNN ($A = 0, B = 0, C = 0, D = 0$), the one-step state transition reduces purely to
the state neural network `R.evalFx x u`. -/
theorem stepState_toResidualModel_of_isPureRnn {R : ResidualRnnModel nx nu ny}
    (hR : R.IsPureRnn) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    R.toResidualModel.stepState x u = R.evalFx x u := by
  rcases hR with ⟨hA, hB, _, _⟩
  ext i
  simp [ResidualStateSpaceModel.stepState_apply, hA, hB]

/-- For a pure RNN ($A = 0, B = 0, C = 0, D = 0$), the output readout reduces purely to the output
neural network `R.evalFy x u`. -/
theorem readout_toResidualModel_of_isPureRnn {R : ResidualRnnModel nx nu ny}
    (hR : R.IsPureRnn) (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    R.toResidualModel.readout x u = R.evalFy x u := by
  rcases hR with ⟨_, _, hC, hD⟩
  ext i
  simp [ResidualStateSpaceModel.readout_apply, hC, hD]

end ResidualRnnModel

namespace PureRnnModel

variable {nx nu ny : ℕ}

/-- Embed a `PureRnnModel` into `ResidualRnnModel` by setting $A = 0, B = 0, C = 0, D = 0$. -/
def toResidualRnnModel (P : PureRnnModel nx nu ny) : ResidualRnnModel nx nu ny where
  A := 0
  B := 0
  C := 0
  D := 0
  fxNet := P.fxNet
  fyNet := P.fyNet
  actX := P.actX
  actY := P.actY
  outActY := P.outActY
  hInX := P.hInX
  hOutX := P.hOutX
  hInY := P.hInY
  hOutY := P.hOutY

/-- Definitional expansion of `PureRnnModel.toResidualRnnModel`. -/
theorem toResidualRnnModel_def (P : PureRnnModel nx nu ny) :
    P.toResidualRnnModel =
      { A := 0, B := 0, C := 0, D := 0,
        fxNet := P.fxNet, fyNet := P.fyNet, actX := P.actX, actY := P.actY,
        outActY := P.outActY, hInX := P.hInX, hOutX := P.hOutX,
        hInY := P.hInY, hOutY := P.hOutY } := by rfl

/-- The image of a `PureRnnModel` under `PureRnnModel.toResidualRnnModel` satisfies `IsPureRnn`. -/
lemma isPureRnn_toResidualRnnModel (P : PureRnnModel nx nu ny) :
    P.toResidualRnnModel.IsPureRnn :=
  ⟨rfl, rfl, rfl, rfl⟩

end PureRnnModel

namespace ResidualRnnModel

variable {nx nu ny : ℕ}

/-- A `ResidualRnnModel` arises from a `PureRnnModel` via `PureRnnModel.toResidualRnnModel` if and
only if its linear state-space matrices vanish (`R.IsPureRnn`). -/
theorem exists_pureRnnModel_iff_isPureRnn (R : ResidualRnnModel nx nu ny) :
    (∃ P : PureRnnModel nx nu ny, P.toResidualRnnModel = R) ↔ R.IsPureRnn := by
  constructor
  · rintro ⟨P, rfl⟩; exact P.isPureRnn_toResidualRnnModel
  · rintro ⟨hA, hB, hC, hD⟩
    refine ⟨⟨R.fxNet, R.fyNet, R.actX, R.actY, R.outActY,
      R.hInX, R.hOutX, R.hInY, R.hOutY⟩, ?_⟩
    rw [PureRnnModel.toResidualRnnModel_def]
    ext <;> simp [hA, hB, hC, hD]

end ResidualRnnModel

end RecurrentNeuralNetworks

/-! ### Weighted $\ell_2$-, $\ell_1$-, and elastic-net regularization -/

section Regularization

/-- Weighted $\ell_2$-regularization penalty $r(z) = \frac{1}{2} \|W_2 z\|_2^2$. -/
noncomputable def weightedL2Reg {m n : ℕ} (W₂ : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.vecL2NormSq (W₂ *ᵥ z)

/-- Definitional expansion of `weightedL2Reg`. -/
theorem weightedL2Reg_def {m n : ℕ} (W₂ : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) :
    weightedL2Reg W₂ z = (1 / 2 : ℝ) * Matrix.vecL2NormSq (W₂ *ᵥ z) := by rfl

/-- `weightedL2Reg` is nonnegative for every weight matrix `W₂` and parameter vector `z`. -/
theorem weightedL2Reg_nonneg {m n : ℕ} (W₂ : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) :
    0 ≤ weightedL2Reg W₂ z :=
  mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _)

/-- `weightedL2Reg` vanishes at the zero parameter vector. -/
@[simp, grind =]
lemma weightedL2Reg_zero {m n : ℕ} (W₂ : Matrix (Fin m) (Fin n) ℝ) :
    weightedL2Reg W₂ 0 = 0 := by
  rw [weightedL2Reg_def, Matrix.mulVec_zero, Matrix.vecL2NormSq_zero, mul_zero]

/-- Weighted $\ell_1$-regularization penalty $r(z) = \|W_1 z\|_1$. -/
noncomputable def weightedL1Reg {m n : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  Matrix.vecL1Norm (W₁ *ᵥ z)

/-- Definitional expansion of `weightedL1Reg`. -/
theorem weightedL1Reg_def {m n : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) :
    weightedL1Reg W₁ z = Matrix.vecL1Norm (W₁ *ᵥ z) := by rfl

/-- `weightedL1Reg` is nonnegative for every weight matrix `W₁` and parameter vector `z`. -/
theorem weightedL1Reg_nonneg {m n : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ) (z : Fin n → ℝ) :
    0 ≤ weightedL1Reg W₁ z :=
  Matrix.vecL1Norm_nonneg _

/-- `weightedL1Reg` vanishes at the zero parameter vector. -/
@[simp, grind =]
lemma weightedL1Reg_zero {m n : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ) :
    weightedL1Reg W₁ 0 = 0 := by
  rw [weightedL1Reg_def, Matrix.mulVec_zero, Matrix.vecL1Norm_zero]

/-- Elastic-net regularization penalty
$r(z) = \frac{1}{2}\left(\rho_\theta \|\Theta\|_2^2 + \rho_x \|x_0\|_2^2\right) + \tau \|\Theta\|_1$
on model parameters $\Theta \in \mathbb{R}^{n_\Theta}$ and initial state
$x_0 \in \mathbb{R}^{n_x}$. -/
noncomputable def elasticNetModelReg {nΘ nx : ℕ} (ρθ ρx τ : ℝ)
    (Θ : Fin nΘ → ℝ) (x₀ : Fin nx → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ρθ * Matrix.vecL2NormSq Θ + ρx * Matrix.vecL2NormSq x₀) +
    τ * Matrix.vecL1Norm Θ

/-- Definitional expansion of `elasticNetModelReg`. -/
theorem elasticNetModelReg_def {nΘ nx : ℕ} (ρθ ρx τ : ℝ)
    (Θ : Fin nΘ → ℝ) (x₀ : Fin nx → ℝ) :
    elasticNetModelReg ρθ ρx τ Θ x₀ =
      (1 / 2 : ℝ) * (ρθ * Matrix.vecL2NormSq Θ + ρx * Matrix.vecL2NormSq x₀) +
        τ * Matrix.vecL1Norm Θ := by rfl

/-- When the regularization weights satisfy $\rho_\theta \ge 0$, $\rho_x \ge 0$, and $\tau \ge 0$,
`elasticNetModelReg` is everywhere nonnegative. -/
theorem elasticNetModelReg_nonneg {nΘ nx : ℕ} {ρθ ρx τ : ℝ}
    (hρθ : 0 ≤ ρθ) (hρx : 0 ≤ ρx) (hτ : 0 ≤ τ)
    (Θ : Fin nΘ → ℝ) (x₀ : Fin nx → ℝ) :
    0 ≤ elasticNetModelReg ρθ ρx τ Θ x₀ := by
  rw [elasticNetModelReg_def]
  have h1 := Matrix.vecL2NormSq_nonneg Θ
  have h2 := Matrix.vecL2NormSq_nonneg x₀
  have h3 := Matrix.vecL1Norm_nonneg Θ
  positivity

/-- `elasticNetModelReg` vanishes at the origin $(\Theta, x_0) = (0, 0)$. -/
@[simp, grind =]
lemma elasticNetModelReg_zero {nΘ nx : ℕ} (ρθ ρx τ : ℝ) :
    elasticNetModelReg ρθ ρx τ (0 : Fin nΘ → ℝ) (0 : Fin nx → ℝ) = 0 := by
  rw [elasticNetModelReg_def, Matrix.vecL2NormSq_zero, Matrix.vecL2NormSq_zero,
    Matrix.vecL1Norm_zero]
  ring

private lemma sq_convex_comb {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
  have h0 : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  nlinarith

private lemma vecL2NormSq_convex_comb {n : ℕ} {u v : Fin n → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Matrix.vecL2NormSq (a • u + b • v) ≤ a * Matrix.vecL2NormSq u + b * Matrix.vecL2NormSq v := by
  rw [Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ sq_convex_comb ha hb hab

/-- **Joint convexity of elastic-net regularization**: for $\rho_\theta \ge 0$, $\rho_x \ge 0$, and
$\tau \ge 0$, the penalty $(\Theta, x_0) \mapsto \mathrm{elasticNetModelReg}(\rho_\theta, \rho_x,
\tau, \Theta, x_0)$ is convex on $\mathbb{R}^{n_\Theta} \times \mathbb{R}^{n_x}$. -/
theorem convexOn_elasticNetModelReg {nΘ nx : ℕ} {ρθ ρx τ : ℝ}
    (hρθ : 0 ≤ ρθ) (hρx : 0 ≤ ρx) (hτ : 0 ≤ τ) :
    ConvexOn ℝ Set.univ
      (fun p : (Fin nΘ → ℝ) × (Fin nx → ℝ) ↦ elasticNetModelReg ρθ ρx τ p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  have hΘ2 : Matrix.vecL2NormSq (a • p.1 + b • q.1) ≤
      a * Matrix.vecL2NormSq p.1 + b * Matrix.vecL2NormSq q.1 :=
    vecL2NormSq_convex_comb ha hb hab
  have hx2 : Matrix.vecL2NormSq (a • p.2 + b • q.2) ≤
      a * Matrix.vecL2NormSq p.2 + b * Matrix.vecL2NormSq q.2 :=
    vecL2NormSq_convex_comb ha hb hab
  have hΘ1 : Matrix.vecL1Norm (a • p.1 + b • q.1) ≤
      a * Matrix.vecL1Norm p.1 + b * Matrix.vecL1Norm q.1 := by
    calc Matrix.vecL1Norm (a • p.1 + b • q.1)
        ≤ Matrix.vecL1Norm (a • p.1) + Matrix.vecL1Norm (b • q.1) := Matrix.vecL1Norm_add_le _ _
      _ = a * Matrix.vecL1Norm p.1 + b * Matrix.vecL1Norm q.1 := by
        rw [Matrix.vecL1Norm_smul, Matrix.vecL1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  simp only [elasticNetModelReg_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left hΘ2 hρθ
  have h2 := mul_le_mul_of_nonneg_left hx2 hρx
  have h3 := mul_le_mul_of_nonneg_left hΘ1 hτ
  linarith

end Regularization

/-! ### Group-Lasso regularization for linear state-space models -/

section LinearGroupLasso

variable {nx nu ny : ℕ}

private lemma sum_sq_eq_zero_iff {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ j ∈ s, f j ^ 2) = 0 ↔ ∀ j ∈ s, f j = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (f j))]
  simp

private lemma mulVec_eq_of_col_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {i : Fin n}
    (hcol : ∀ j : Fin m, M j i = 0) {v₁ v₂ : Fin n → ℝ} (hv : ∀ l ≠ i, v₁ l = v₂ l) :
    M *ᵥ v₁ = M *ᵥ v₂ := by
  ext j
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hli : l = i
  · subst hli; simp [hcol j]
  · rw [hv l hli]

/-- Squared Euclidean norm $\|I_i z\|_2^2$ of the $i$-th state parameter group of a linear
state-space model, collecting $x_{0i}$, the $i$-th row of $A$, the off-diagonal entries of the
$i$-th column of $A$ (so the diagonal entry $A_{ii}$ is counted once), the $i$-th row of $B$, and
the $i$-th column of $C$. -/
def stateGroupNormSq (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) : ℝ :=
  x₀ i ^ 2 + (∑ j : Fin nx, L.A i j ^ 2) + (∑ j ∈ Finset.univ.erase i, L.A j i ^ 2) +
    (∑ j : Fin nu, L.B i j ^ 2) + (∑ j : Fin ny, L.C j i ^ 2)

/-- Definitional expansion of `stateGroupNormSq`. -/
theorem stateGroupNormSq_def (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    stateGroupNormSq L x₀ i =
      x₀ i ^ 2 + (∑ j : Fin nx, L.A i j ^ 2) + (∑ j ∈ Finset.univ.erase i, L.A j i ^ 2) +
        (∑ j : Fin nu, L.B i j ^ 2) + (∑ j : Fin ny, L.C j i ^ 2) := by rfl

/-- `stateGroupNormSq` is always nonnegative. -/
theorem stateGroupNormSq_nonneg (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    0 ≤ stateGroupNormSq L x₀ i := by
  rw [stateGroupNormSq_def]
  have h1 : 0 ≤ x₀ i ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin nx, L.A i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ j ∈ Finset.univ.erase i, L.A j i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ j : Fin nu, L.B i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 : 0 ≤ ∑ j : Fin ny, L.C j i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Euclidean norm $\|I_i z\|_2$ of the $i$-th state parameter group for state-order reduction. -/
noncomputable def stateGroupNorm (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) : ℝ :=
  √(stateGroupNormSq L x₀ i)

/-- Definitional expansion of `stateGroupNorm`. -/
theorem stateGroupNorm_def (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    stateGroupNorm L x₀ i = √(stateGroupNormSq L x₀ i) := by rfl

/-- `stateGroupNorm` is always nonnegative. -/
theorem stateGroupNorm_nonneg (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    0 ≤ stateGroupNorm L x₀ i :=
  Real.sqrt_nonneg _

/-- State-order reduction group-Lasso penalty $r_g(z) = \tau_g \sum_{i=1}^{n_x} \|I_i z\|_2$. -/
noncomputable def stateOrderGroupLasso (τg : ℝ) (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) : ℝ :=
  τg * ∑ i : Fin nx, stateGroupNorm L x₀ i

/-- Definitional expansion of `stateOrderGroupLasso`. -/
theorem stateOrderGroupLasso_def (τg : ℝ) (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) :
    stateOrderGroupLasso τg L x₀ = τg * ∑ i : Fin nx, stateGroupNorm L x₀ i := by rfl

/-- When $\tau_g \ge 0$, `stateOrderGroupLasso` is nonnegative. -/
theorem stateOrderGroupLasso_nonneg {τg : ℝ} (hτg : 0 ≤ τg)
    (L : LinearStateSpaceModel nx nu ny) (x₀ : Fin nx → ℝ) :
    0 ≤ stateOrderGroupLasso τg L x₀ :=
  mul_nonneg hτg (Finset.sum_nonneg fun i _ ↦ stateGroupNorm_nonneg L x₀ i)

/-- The $i$-th state group norm `stateGroupNorm L x₀ i` vanishes if and only if the initial state
component $x_{0i}$, the $i$-th row and $i$-th column of $A$, the $i$-th row of $B$, and the $i$-th
column of $C$ all vanish. -/
theorem stateGroupNorm_eq_zero_iff (L : LinearStateSpaceModel nx nu ny)
    (x₀ : Fin nx → ℝ) (i : Fin nx) :
    stateGroupNorm L x₀ i = 0 ↔
      x₀ i = 0 ∧ (∀ j, L.A i j = 0) ∧ (∀ j, L.A j i = 0) ∧
        (∀ j, L.B i j = 0) ∧ (∀ j, L.C j i = 0) := by
  rw [stateGroupNorm_def, Real.sqrt_eq_zero (stateGroupNormSq_nonneg L x₀ i),
    stateGroupNormSq_def]
  have h1 : 0 ≤ x₀ i ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin nx, L.A i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∑ j ∈ Finset.univ.erase i, L.A j i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h4 : 0 ≤ ∑ j : Fin nu, L.B i j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h5 : 0 ≤ ∑ j : Fin ny, L.C j i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro h
    have hx : x₀ i = 0 := sq_eq_zero_iff.mp (by linarith)
    have hArow : ∀ j, L.A i j = 0 := fun j ↦
      (sum_sq_eq_zero_iff Finset.univ (fun j ↦ L.A i j)).mp (by linarith) j (Finset.mem_univ j)
    have hAcolOff : ∀ j ∈ Finset.univ.erase i, L.A j i = 0 :=
      (sum_sq_eq_zero_iff (Finset.univ.erase i) (fun j ↦ L.A j i)).mp (by linarith)
    have hAcol : ∀ j, L.A j i = 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; exact hArow j
      · exact hAcolOff j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hBrow : ∀ j, L.B i j = 0 := fun j ↦
      (sum_sq_eq_zero_iff Finset.univ (fun j ↦ L.B i j)).mp (by linarith) j (Finset.mem_univ j)
    have hCcol : ∀ j, L.C j i = 0 := fun j ↦
      (sum_sq_eq_zero_iff Finset.univ (fun j ↦ L.C j i)).mp (by linarith) j (Finset.mem_univ j)
    exact ⟨hx, hArow, hAcol, hBrow, hCcol⟩
  · rintro ⟨hx, hArow, hAcol, hBrow, hCcol⟩
    simp [hx, hArow, hAcol, hBrow, hCcol]

/-- **State-order reduction theorem**: if the $i$-th state group norm `stateGroupNorm L x₀ i` is
zero, then the $i$-th state component of the trajectory is identically zero for every control
sequence `u` and every time step `k : ℕ`. -/
theorem stateTrajectory_apply_eq_zero_of_stateGroupNorm_eq_zero
    {L : LinearStateSpaceModel nx nu ny} {x₀ : Fin nx → ℝ} {i : Fin nx}
    (h : stateGroupNorm L x₀ i = 0) (u : ℕ → Fin nu → ℝ) (k : ℕ) :
    L.toResidualModel.stateTrajectory x₀ u k i = 0 := by
  rcases (stateGroupNorm_eq_zero_iff L x₀ i).mp h with ⟨hx₀, hArow, _, hBrow, _⟩
  induction k with
  | zero => rw [ResidualStateSpaceModel.stateTrajectory_zero]; exact hx₀
  | succ k _ =>
    rw [ResidualStateSpaceModel.stateTrajectory_succ,
      LinearStateSpaceModel.stepState_toResidualModel, Pi.add_apply, mulVec, dotProduct, mulVec,
      dotProduct]
    simp [hArow, hBrow]

/-- When `stateGroupNorm L x₀ i = 0`, the linear state update `stepState` is invariant under
perturbing the $i$-th state coordinate. -/
theorem stepState_congr_of_stateGroupNorm_eq_zero
    {L : LinearStateSpaceModel nx nu ny} {x₀ : Fin nx → ℝ} {i : Fin nx}
    (h : stateGroupNorm L x₀ i = 0) {x₁ x₂ : Fin nx → ℝ} (hx : ∀ j ≠ i, x₁ j = x₂ j)
    (u : Fin nu → ℝ) :
    L.toResidualModel.stepState x₁ u = L.toResidualModel.stepState x₂ u := by
  rcases (stateGroupNorm_eq_zero_iff L x₀ i).mp h with ⟨_, _, hAcol, _, _⟩
  rw [LinearStateSpaceModel.stepState_toResidualModel,
    LinearStateSpaceModel.stepState_toResidualModel, mulVec_eq_of_col_zero hAcol hx]

/-- When `stateGroupNorm L x₀ i = 0`, the linear output readout `readout` is invariant under
perturbing the $i$-th state coordinate. -/
theorem readout_congr_of_stateGroupNorm_eq_zero
    {L : LinearStateSpaceModel nx nu ny} {x₀ : Fin nx → ℝ} {i : Fin nx}
    (h : stateGroupNorm L x₀ i = 0) {x₁ x₂ : Fin nx → ℝ} (hx : ∀ j ≠ i, x₁ j = x₂ j)
    (u : Fin nu → ℝ) :
    L.toResidualModel.readout x₁ u = L.toResidualModel.readout x₂ u := by
  rcases (stateGroupNorm_eq_zero_iff L x₀ i).mp h with ⟨_, _, _, _, hCcol⟩
  rw [LinearStateSpaceModel.readout_toResidualModel,
    LinearStateSpaceModel.readout_toResidualModel, mulVec_eq_of_col_zero hCcol hx]

/-- **State decoupling equivalence (state trajectory)**: if two linear models agree on all entries
outside the $i$-th state and both have vanishing $i$-th state group norm, then they generate the
exact same state trajectory for every input sequence `u`. -/
theorem stateTrajectory_eq_of_stateGroupNorm_eq_zero
    {L₁ L₂ : LinearStateSpaceModel nx nu ny} {x₀₁ x₀₂ : Fin nx → ℝ} {i : Fin nx}
    (h₁ : stateGroupNorm L₁ x₀₁ i = 0) (h₂ : stateGroupNorm L₂ x₀₂ i = 0)
    (hx₀ : ∀ j ≠ i, x₀₁ j = x₀₂ j)
    (hA : ∀ r ≠ i, ∀ c ≠ i, L₁.A r c = L₂.A r c)
    (hB : ∀ r ≠ i, ∀ c, L₁.B r c = L₂.B r c) (u : ℕ → Fin nu → ℝ) :
    L₁.toResidualModel.stateTrajectory x₀₁ u = L₂.toResidualModel.stateTrajectory x₀₂ u := by
  rcases (stateGroupNorm_eq_zero_iff L₁ x₀₁ i).mp h₁ with ⟨hx1, hA1r, hA1c, hB1r, _⟩
  rcases (stateGroupNorm_eq_zero_iff L₂ x₀₂ i).mp h₂ with ⟨hx2, hA2r, hA2c, hB2r, _⟩
  funext k
  induction k with
  | zero =>
    rw [ResidualStateSpaceModel.stateTrajectory_zero, ResidualStateSpaceModel.stateTrajectory_zero]
    ext r
    by_cases hri : r = i
    · subst hri; simp [hx1, hx2]
    · exact hx₀ r hri
  | succ k ih =>
    ext r
    simp only [ResidualStateSpaceModel.stateTrajectory_succ,
      LinearStateSpaceModel.stepState_toResidualModel, Pi.add_apply, mulVec, dotProduct, ih]
    by_cases hri : r = i
    · subst hri; simp [hA1r, hA2r, hB1r, hB2r]
    · congr 1
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hci : c = i
        · subst hci; simp [hA1c, hA2c]
        · rw [hA r hri c hci]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hB r hri c]

/-- **State decoupling equivalence (output trajectory)**: if two linear models agree on all entries
outside the $i$-th state and both have vanishing $i$-th state group norm, then they generate the
exact same output trajectory for every input sequence `u`. -/
theorem outputTrajectory_eq_of_stateGroupNorm_eq_zero
    {L₁ L₂ : LinearStateSpaceModel nx nu ny} {x₀₁ x₀₂ : Fin nx → ℝ} {i : Fin nx}
    (h₁ : stateGroupNorm L₁ x₀₁ i = 0) (h₂ : stateGroupNorm L₂ x₀₂ i = 0)
    (hx₀ : ∀ j ≠ i, x₀₁ j = x₀₂ j)
    (hA : ∀ r ≠ i, ∀ c ≠ i, L₁.A r c = L₂.A r c)
    (hB : ∀ r ≠ i, ∀ c, L₁.B r c = L₂.B r c)
    (hC : ∀ r, ∀ c ≠ i, L₁.C r c = L₂.C r c) (hD : L₁.D = L₂.D)
    (u : ℕ → Fin nu → ℝ) :
    L₁.toResidualModel.outputTrajectory x₀₁ u = L₂.toResidualModel.outputTrajectory x₀₂ u := by
  have hst := stateTrajectory_eq_of_stateGroupNorm_eq_zero h₁ h₂ hx₀ hA hB u
  rcases (stateGroupNorm_eq_zero_iff L₁ x₀₁ i).mp h₁ with ⟨_, _, _, _, hC1c⟩
  rcases (stateGroupNorm_eq_zero_iff L₂ x₀₂ i).mp h₂ with ⟨_, _, _, _, hC2c⟩
  funext k; ext r
  simp only [ResidualStateSpaceModel.outputTrajectory_apply,
    LinearStateSpaceModel.readout_toResidualModel, Pi.add_apply, mulVec, dotProduct,
    congrFun hst k, hD]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hci : c = i
  · subst hci; simp [hC1c, hC2c]
  · rw [hC r c hci]

/-- Squared Euclidean norm $\|I_i z\|_2^2$ of the $i$-th input-channel parameter group of a linear
state-space model, collecting the $i$-th column of $B$ and the $i$-th column of $D$. -/
def inputGroupNormSq (L : LinearStateSpaceModel nx nu ny) (i : Fin nu) : ℝ :=
  (∑ j : Fin nx, L.B j i ^ 2) + (∑ j : Fin ny, L.D j i ^ 2)

/-- Definitional expansion of `inputGroupNormSq`. -/
theorem inputGroupNormSq_def (L : LinearStateSpaceModel nx nu ny) (i : Fin nu) :
    inputGroupNormSq L i = (∑ j : Fin nx, L.B j i ^ 2) + (∑ j : Fin ny, L.D j i ^ 2) := by rfl

/-- `inputGroupNormSq` is always nonnegative. -/
theorem inputGroupNormSq_nonneg (L : LinearStateSpaceModel nx nu ny) (i : Fin nu) :
    0 ≤ inputGroupNormSq L i :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Euclidean norm $\|I_i z\|_2$ of the $i$-th input-channel parameter group for input selection. -/
noncomputable def inputGroupNorm (L : LinearStateSpaceModel nx nu ny) (i : Fin nu) : ℝ :=
  √(inputGroupNormSq L i)

/-- Definitional expansion of `inputGroupNorm`. -/
theorem inputGroupNorm_def (L : LinearStateSpaceModel nx nu ny) (i : Fin nu) :
    inputGroupNorm L i = √(inputGroupNormSq L i) := by rfl

/-- `inputGroupNorm` is always nonnegative. -/
theorem inputGroupNorm_nonneg (L : LinearStateSpaceModel nx nu ny) (i : Fin nu) :
    0 ≤ inputGroupNorm L i :=
  Real.sqrt_nonneg _

/-- Input-channel selection group-Lasso penalty $r_g(z) = \tau_g \sum_{i=1}^{n_u} \|I_i z\|_2$. -/
noncomputable def inputChannelGroupLasso (τg : ℝ) (L : LinearStateSpaceModel nx nu ny) : ℝ :=
  τg * ∑ i : Fin nu, inputGroupNorm L i

/-- Definitional expansion of `inputChannelGroupLasso`. -/
theorem inputChannelGroupLasso_def (τg : ℝ) (L : LinearStateSpaceModel nx nu ny) :
    inputChannelGroupLasso τg L = τg * ∑ i : Fin nu, inputGroupNorm L i := by rfl

/-- When $\tau_g \ge 0$, `inputChannelGroupLasso` is nonnegative. -/
theorem inputChannelGroupLasso_nonneg {τg : ℝ} (hτg : 0 ≤ τg)
    (L : LinearStateSpaceModel nx nu ny) :
    0 ≤ inputChannelGroupLasso τg L :=
  mul_nonneg hτg (Finset.sum_nonneg fun i _ ↦ inputGroupNorm_nonneg L i)

/-- The $i$-th input-channel group norm `inputGroupNorm L i` vanishes if and only if the $i$-th
column of $B$ and the $i$-th column of $D$ both vanish. -/
theorem inputGroupNorm_eq_zero_iff (L : LinearStateSpaceModel nx nu ny) (i : Fin nu) :
    inputGroupNorm L i = 0 ↔ (∀ j, L.B j i = 0) ∧ (∀ j, L.D j i = 0) := by
  rw [inputGroupNorm_def, Real.sqrt_eq_zero (inputGroupNormSq_nonneg L i), inputGroupNormSq_def]
  have h1 : 0 ≤ ∑ j : Fin nx, L.B j i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ j : Fin ny, L.D j i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro h
    exact ⟨fun j ↦ (sum_sq_eq_zero_iff Finset.univ (fun j ↦ L.B j i)).mp (by linarith) j
        (Finset.mem_univ j),
      fun j ↦ (sum_sq_eq_zero_iff Finset.univ (fun j ↦ L.D j i)).mp (by linarith) j
        (Finset.mem_univ j)⟩
  · rintro ⟨hB, hD⟩
    simp [hB, hD]

/-- **Input-channel state invariance theorem**: if `inputGroupNorm L i = 0`, then any two input
sequences `u₁` and `u₂` that agree on all channels `j ≠ i` generate identical state trajectories
from any initial state `x₀`. -/
theorem stateTrajectory_congr_of_inputGroupNorm_eq_zero
    {L : LinearStateSpaceModel nx nu ny} {i : Fin nu} (h : inputGroupNorm L i = 0)
    (x₀ : Fin nx → ℝ) {u₁ u₂ : ℕ → Fin nu → ℝ}
    (hu : ∀ k, ∀ j ≠ i, u₁ k j = u₂ k j) :
    L.toResidualModel.stateTrajectory x₀ u₁ = L.toResidualModel.stateTrajectory x₀ u₂ := by
  rcases (inputGroupNorm_eq_zero_iff L i).mp h with ⟨hB, _⟩
  funext k
  induction k with
  | zero => simp [ResidualStateSpaceModel.stateTrajectory_zero]
  | succ k ih =>
    rw [ResidualStateSpaceModel.stateTrajectory_succ,
      ResidualStateSpaceModel.stateTrajectory_succ,
      LinearStateSpaceModel.stepState_toResidualModel,
      LinearStateSpaceModel.stepState_toResidualModel, ih,
      mulVec_eq_of_col_zero hB (hu k)]

/-- **Input-channel output invariance theorem**: if `inputGroupNorm L i = 0`, then any two input
sequences `u₁` and `u₂` that agree on all channels `j ≠ i` generate identical output trajectories
from any initial state `x₀`. -/
theorem outputTrajectory_congr_of_inputGroupNorm_eq_zero
    {L : LinearStateSpaceModel nx nu ny} {i : Fin nu} (h : inputGroupNorm L i = 0)
    (x₀ : Fin nx → ℝ) {u₁ u₂ : ℕ → Fin nu → ℝ}
    (hu : ∀ k, ∀ j ≠ i, u₁ k j = u₂ k j) :
    L.toResidualModel.outputTrajectory x₀ u₁ = L.toResidualModel.outputTrajectory x₀ u₂ := by
  rcases (inputGroupNorm_eq_zero_iff L i).mp h with ⟨_, hD⟩
  have hstate := stateTrajectory_congr_of_inputGroupNorm_eq_zero h x₀ hu
  funext k
  rw [ResidualStateSpaceModel.outputTrajectory_apply,
    ResidualStateSpaceModel.outputTrajectory_apply,
    LinearStateSpaceModel.readout_toResidualModel,
    LinearStateSpaceModel.readout_toResidualModel,
    congrFun hstate k, mulVec_eq_of_col_zero hD (hu k)]

end LinearGroupLasso

end Papers.arxiv_2403_03827
