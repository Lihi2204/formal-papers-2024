module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sajad Faramarzi, Farzan Haddadi,
Sajjad Amini, Masoud Ahookhosh, and Symeon Chatzinotas, "Over-fitting Control in Deep
Nonlinear Matrix Completion via Gradual Nonsmooth Regularization" (compiled TeX title:
"Matrix Completion via Nonsmooth Regularization of Fully Connected Neural Networks"),
arXiv:2403.10232 (v1), https://arxiv.org/abs/2403.10232. Original paper copyright (c)
2026 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement
by the original authors is implied. See Papers/arxiv_2403_10232/README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Multi-Layer FCNN Matrix Completion Architecture, Losses, and Recovery Metrics

This module formalizes the multi-layer fully connected neural network (FCNN) parameter space and
forward pass, continuity and $C^m$ smoothness of layerwise network outputs and Frobenius-regularized
partial-observation losses, missing-entry matrix completion, synthetic nonlinear matrix generation,
and experimental recovery metrics (PSNR, relative unobserved MSE, SSIM, and NMAE) from Sections III
and V of Faramarzi, Haddadi, Amini, Ahookhosh, and Chatzinotas (`arXiv:2403.10232v1`) under
standard Lean axioms.

## Source correspondence

Read against `main.tex`:

- Section III, `\label{eq_9}`–`\label{eq_10}` (lines 292–310) and `\label{eq_20_prime}` (line 357):
  `LayerWeight`, `LayerBias`, `LayerWeightSpace`, `WeightSpace`, `LayerParam`, `FCNNParams`,
  `paramWeight`, `paramBias`, `matrixToLayerWeightSpace`, `mkFCNNParams`, `norm_sq_fcnnParams`,
  `layerForward`, `layerOutput`, `hiddenOutput`, `fcnnOutput`, `colVec`, `reconstructMatrix`,
  `reconstructMatrixCast`, `continuous_layerOutput`, `contDiff_layerOutput`,
  `continuous_hiddenOutput`, `contDiff_hiddenOutput`, `continuous_fcnnOutput`,
  `contDiff_fcnnOutput`.
- Section III, `\label{eq_11}`–`\label{eq17}` (lines 311–343) and `\label{eq48}` (line 667):
  `obsMaskMatrix`, `obsMaskMatrix_sq_eq_self`, `unmaskedMSE`, `maskedColMSE`, `colRegLoss`,
  `matrixRegLoss`, `matrixRegLoss_eq_frobenius_norm_sq`, `matrixRegLoss_nonneg`,
  `mul_colRegLoss_eq_matrixRegLoss`, `continuous_matrixRegLoss`, `contDiff_matrixRegLoss`,
  `completeMatrix`.
- Section V, `\label{eq102}`–`\label{eq104}` (lines 968–985), SSIM (line 1017), and NMAE
  (line 1100):
  `syntheticActivation`, `contDiff_syntheticActivation`, `contDiff_two_syntheticActivation`,
  `syntheticMatrix`, `psnr`, `psnr_strictMono_of_mse`, `relUnobservedMSE`, `ssim`, `nmae`.
-/

public section

open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_10232

/-! ### 1. Section III Multi-Layer Fully Connected Neural Network (FCNN) Architecture -/

section FCNNArchitecture

/-- Weight matrix type at layer `j` of an `(l + 1)`-layer FCNN with widths `d`. -/
abbrev LayerWeight (l : ℕ) (d : Fin (l + 2) → ℕ) (j : Fin (l + 1)) : Type :=
  Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ

/-- Bias vector type at layer `j` of an `(l + 1)`-layer FCNN with widths `d`. -/
abbrev LayerBias (l : ℕ) (d : Fin (l + 2) → ℕ) (j : Fin (l + 1)) : Type :=
  EuclideanSpace ℝ (Fin (d j.succ))

/-- Euclidean row-space representation of the weight matrix at layer `j` in `L²`. -/
abbrev LayerWeightSpace (l : ℕ) (d : Fin (l + 2) → ℕ) (j : Fin (l + 1)) : Type :=
  PiLp 2 (fun _ : Fin (d j.succ) ↦ EuclideanSpace ℝ (Fin (d j.castSucc)))

/-- Joint Euclidean weight space across all `l + 1` layers of an FCNN. -/
abbrev WeightSpace (l : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  PiLp 2 (LayerWeightSpace l d)

/-- Parameter space at layer `j`, pairing the layer weight rows and bias vector in `L²`. -/
abbrev LayerParam (l : ℕ) (d : Fin (l + 2) → ℕ) (j : Fin (l + 1)) : Type :=
  WithLp 2 (LayerWeightSpace l d j × LayerBias l d j)

/-- Full network parameter space `θ = (W^{(1)}, …, W^{(l+1)}, b^{(1)}, …, b^{(l+1)})` in `L²`. -/
abbrev FCNNParams (l : ℕ) (d : Fin (l + 2) → ℕ) : Type :=
  PiLp 2 (LayerParam l d)

variable {l : ℕ} {d : Fin (l + 2) → ℕ}

/-- Extract the weight matrix `W^{(j)}` at layer `j` from a network parameter vector `θ`. -/
def paramWeight (θ : FCNNParams l d) (j : Fin (l + 1)) :
    Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ :=
  Matrix.of (fun r c ↦ (θ j).fst r c)
theorem paramWeight_def (θ : FCNNParams l d) (j : Fin (l + 1)) :
    paramWeight θ j = Matrix.of (fun r c ↦ (θ j).fst r c) := by rfl
@[simp, grind =] theorem paramWeight_apply (θ : FCNNParams l d) (j : Fin (l + 1))
    (r : Fin (d j.succ)) (c : Fin (d j.castSucc)) :
    paramWeight θ j r c = (θ j).fst r c := by rfl

/-- Extract the bias vector `b^{(j)}` at layer `j` from a network parameter vector `θ`. -/
def paramBias (θ : FCNNParams l d) (j : Fin (l + 1)) : EuclideanSpace ℝ (Fin (d j.succ)) :=
  (θ j).snd
theorem paramBias_def (θ : FCNNParams l d) (j : Fin (l + 1)) :
    paramBias θ j = (θ j).snd := by rfl
@[simp, grind =] theorem paramBias_apply (θ : FCNNParams l d) (j : Fin (l + 1))
    (r : Fin (d j.succ)) : paramBias θ j r = (θ j).snd r := by rfl

/-- Convert a `Fin m_out × Fin m_in` real matrix into its `L²` row-space representation. -/
def matrixToLayerWeightSpace {m_out m_in : ℕ} (W : Matrix (Fin m_out) (Fin m_in) ℝ) :
    PiLp 2 (fun _ : Fin m_out ↦ EuclideanSpace ℝ (Fin m_in)) :=
  WithLp.toLp 2 (fun r ↦ WithLp.toLp 2 (fun c ↦ W r c))
theorem matrixToLayerWeightSpace_def {m_out m_in : ℕ} (W : Matrix (Fin m_out) (Fin m_in) ℝ) :
    matrixToLayerWeightSpace W = WithLp.toLp 2 (fun r ↦ WithLp.toLp 2 (fun c ↦ W r c)) := by rfl
@[simp, grind =] theorem matrixToLayerWeightSpace_apply {m_out m_in : ℕ}
    (W : Matrix (Fin m_out) (Fin m_in) ℝ) (r : Fin m_out) (c : Fin m_in) :
    matrixToLayerWeightSpace W r c = W r c := by rfl

/-- Construct an `FCNNParams l d` vector from families of weight matrices and bias vectors. -/
def mkFCNNParams
    (W : ∀ j : Fin (l + 1), Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ)
    (b : ∀ j : Fin (l + 1), EuclideanSpace ℝ (Fin (d j.succ))) : FCNNParams l d :=
  WithLp.toLp 2 (fun j ↦ WithLp.toLp 2 (matrixToLayerWeightSpace (W j), b j))
theorem mkFCNNParams_def
    (W : ∀ j : Fin (l + 1), Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ)
    (b : ∀ j : Fin (l + 1), EuclideanSpace ℝ (Fin (d j.succ))) :
    mkFCNNParams W b =
      WithLp.toLp 2 (fun j ↦ WithLp.toLp 2 (matrixToLayerWeightSpace (W j), b j)) := by rfl
@[simp, grind =] theorem paramWeight_mkFCNNParams
    (W : ∀ j : Fin (l + 1), Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ)
    (b : ∀ j : Fin (l + 1), EuclideanSpace ℝ (Fin (d j.succ))) (j : Fin (l + 1)) :
    paramWeight (mkFCNNParams W b) j = W j := by ext r c; simp [mkFCNNParams_def]
@[simp, grind =] theorem paramBias_mkFCNNParams
    (W : ∀ j : Fin (l + 1), Matrix (Fin (d j.succ)) (Fin (d j.castSucc)) ℝ)
    (b : ∀ j : Fin (l + 1), EuclideanSpace ℝ (Fin (d j.succ))) (j : Fin (l + 1)) :
    paramBias (mkFCNNParams W b) j = b j := by ext r; simp [mkFCNNParams_def]

@[simp, grind =] theorem paramWeight_zero (j : Fin (l + 1)) :
    paramWeight (0 : FCNNParams l d) j = 0 := by ext r c; simp
@[simp, grind =] theorem paramBias_zero (j : Fin (l + 1)) :
    paramBias (0 : FCNNParams l d) j = 0 := by ext r; simp
@[simp, grind =] theorem paramWeight_add (θ₁ θ₂ : FCNNParams l d) (j : Fin (l + 1)) :
    paramWeight (θ₁ + θ₂) j = paramWeight θ₁ j + paramWeight θ₂ j := by ext r c; simp
@[simp, grind =] theorem paramBias_add (θ₁ θ₂ : FCNNParams l d) (j : Fin (l + 1)) :
    paramBias (θ₁ + θ₂) j = paramBias θ₁ j + paramBias θ₂ j := by ext r; simp
@[simp, grind =] theorem paramWeight_neg (θ : FCNNParams l d) (j : Fin (l + 1)) :
    paramWeight (-θ) j = -paramWeight θ j := by ext r c; simp
@[simp, grind =] theorem paramBias_neg (θ : FCNNParams l d) (j : Fin (l + 1)) :
    paramBias (-θ) j = -paramBias θ j := by ext r; simp
@[simp, grind =] theorem paramWeight_sub (θ₁ θ₂ : FCNNParams l d) (j : Fin (l + 1)) :
    paramWeight (θ₁ - θ₂) j = paramWeight θ₁ j - paramWeight θ₂ j := by ext r c; simp
@[simp, grind =] theorem paramBias_sub (θ₁ θ₂ : FCNNParams l d) (j : Fin (l + 1)) :
    paramBias (θ₁ - θ₂) j = paramBias θ₁ j - paramBias θ₂ j := by ext r; simp
@[simp, grind =] theorem paramWeight_smul (a : ℝ) (θ : FCNNParams l d) (j : Fin (l + 1)) :
    paramWeight (a • θ) j = a • paramWeight θ j := by ext r c; simp
@[simp, grind =] theorem paramBias_smul (a : ℝ) (θ : FCNNParams l d) (j : Fin (l + 1)) :
    paramBias (a • θ) j = a • paramBias θ j := by ext r; simp

/-- Squared `L²` norm of `(θ j).fst` equals the sum of squared entries of `paramWeight θ j`. -/
theorem norm_sq_layerWeightSpace (θ : FCNNParams l d) (j : Fin (l + 1)) :
    ‖(θ j).fst‖ ^ 2 =
      ∑ r : Fin (d j.succ), ∑ c : Fin (d j.castSucc), (paramWeight θ j r c) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun c _ ↦ by simp [Real.norm_eq_abs, sq_abs]

/-- Squared `L²` norm `‖θ‖ ^ 2` decomposes into layerwise squared Frobenius and bias norms. -/
theorem norm_sq_fcnnParams (θ : FCNNParams l d) :
    ‖θ‖ ^ 2 = ∑ j : Fin (l + 1),
      ((∑ r : Fin (d j.succ), ∑ c : Fin (d j.castSucc), (paramWeight θ j r c) ^ 2) +
        ‖paramBias θ j‖ ^ 2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_sq_layerWeightSpace, paramBias_def]

/-- Single-layer forward map `z ↦ act (W z + b)` from `Fin m_in` to `Fin m_out`. -/
def layerForward {m_out m_in : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ)
    (b : EuclideanSpace ℝ (Fin m_out)) (z : EuclideanSpace ℝ (Fin m_in)) :
    EuclideanSpace ℝ (Fin m_out) :=
  WithLp.toLp 2 (fun r ↦ act ((∑ c : Fin m_in, W r c * z c) + b r))
theorem layerForward_def {m_out m_in : ℕ} (act : ℝ → ℝ) (W : Matrix (Fin m_out) (Fin m_in) ℝ)
    (b : EuclideanSpace ℝ (Fin m_out)) (z : EuclideanSpace ℝ (Fin m_in)) :
    layerForward act W b z =
      WithLp.toLp 2 (fun r ↦ act ((∑ c : Fin m_in, W r c * z c) + b r)) := by rfl
@[simp, grind =] theorem layerForward_apply {m_out m_in : ℕ} (act : ℝ → ℝ)
    (W : Matrix (Fin m_out) (Fin m_in) ℝ) (b : EuclideanSpace ℝ (Fin m_out))
    (z : EuclideanSpace ℝ (Fin m_in)) (r : Fin m_out) :
    layerForward act W b z r = act ((∑ c : Fin m_in, W r c * z c) + b r) := by rfl

/-- Recursive evaluation of the representation at layer `i : Fin (l + 2)` of an FCNN on `x`. -/
def layerOutput (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ∀ i : Fin (l + 2), EuclideanSpace ℝ (Fin (d i)) :=
  Fin.induction x (fun j prev ↦ layerForward (act j) (paramWeight θ j) (paramBias θ j) prev)
theorem layerOutput_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    layerOutput l d act θ x =
      Fin.induction x
        (fun j prev ↦ layerForward (act j) (paramWeight θ j) (paramBias θ j) prev) := by rfl
@[simp, grind =] theorem layerOutput_zero (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    layerOutput l d act θ x 0 = x := by exact Fin.induction_zero _ _
@[simp, grind =] theorem layerOutput_succ (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (j : Fin (l + 1)) :
    layerOutput l d act θ x j.succ =
      layerForward (act j) (paramWeight θ j) (paramBias θ j)
        (layerOutput l d act θ x j.castSucc) := by exact Fin.induction_succ _ _ j

/-- Output representation `z^{(i)}` of the `i`-th hidden layer (`i : Fin l`) for input `x`. -/
def hiddenOutput (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0))) (i : Fin l) :
    EuclideanSpace ℝ (Fin (d i.castSucc.succ)) :=
  layerOutput l d act θ x i.castSucc.succ
theorem hiddenOutput_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0))) (i : Fin l) :
    hiddenOutput l d act θ x i = layerOutput l d act θ x i.castSucc.succ := by rfl
@[simp, grind =] theorem hiddenOutput_eq_layerForward (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (i : Fin l) :
    hiddenOutput l d act θ x i =
      layerForward (act i.castSucc) (paramWeight θ i.castSucc) (paramBias θ i.castSucc)
        (layerOutput l d act θ x i.castSucc.castSucc) := by rw [hiddenOutput_def, layerOutput_succ]

/-- Final output vector `x̂ = F₁(θ; x)` of the `(l + 1)`-layer FCNN at `Fin.last (l + 1)`. -/
def fcnnOutput (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    EuclideanSpace ℝ (Fin (d (Fin.last (l + 1)))) :=
  layerOutput l d act θ x (Fin.last (l + 1))
theorem fcnnOutput_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    fcnnOutput l d act θ x = layerOutput l d act θ x (Fin.last (l + 1)) := by rfl
theorem fcnnOutput_eq_layerForward (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    fcnnOutput l d act θ x =
      layerForward (act (Fin.last l)) (paramWeight θ (Fin.last l)) (paramBias θ (Fin.last l))
        (layerOutput l d act θ x (Fin.last l).castSucc) := by
  simpa [fcnnOutput_def, Fin.succ_last] using layerOutput_succ l d act θ x (Fin.last l)

/-- The `q`-th column of a matrix `X : Matrix m n ℝ` viewed as a vector in `EuclideanSpace ℝ m`. -/
def colVec {m n : Type*} (X : Matrix m n ℝ) (q : n) : EuclideanSpace ℝ m :=
  WithLp.toLp 2 (fun r ↦ X r q)
theorem colVec_def {m n : Type*} (X : Matrix m n ℝ) (q : n) :
    colVec X q = WithLp.toLp 2 (fun r ↦ X r q) := by rfl
@[simp, grind =] theorem colVec_apply {m n : Type*} (X : Matrix m n ℝ) (q : n) (r : m) :
    colVec X q r = X r q := by rfl
@[simp, grind =] theorem colVec_sub {m n : Type*} (X Y : Matrix m n ℝ) (q : n) :
    colVec (X - Y) q = colVec X q - colVec Y q := by rfl

/-- Reconstructed output matrix `X̂ = [x̂₁, …, x̂_n]` produced columnwise by the FCNN. -/
def reconstructMatrix (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) :
    Matrix (Fin (d (Fin.last (l + 1)))) (Fin n) ℝ :=
  Matrix.of (fun r q ↦ fcnnOutput l d act θ (colVec X q) r)
theorem reconstructMatrix_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ) :
    reconstructMatrix l d act θ X =
      Matrix.of (fun r q ↦ fcnnOutput l d act θ (colVec X q) r) := by rfl
@[simp, grind =] theorem reconstructMatrix_apply (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) (θ : FCNNParams l d) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (r : Fin (d (Fin.last (l + 1)))) (q : Fin n) :
    reconstructMatrix l d act θ X r q = fcnnOutput l d act θ (colVec X q) r := by rfl

/-- Autoencoder reconstructed matrix cast to row dimension `Fin (d 0)` via `hdim`. -/
def reconstructMatrixCast (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) : Matrix (Fin (d 0)) (Fin n) ℝ :=
  Matrix.of (fun r q ↦ reconstructMatrix l d act θ X (r.cast hdim.symm) q)
theorem reconstructMatrixCast_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    (θ : FCNNParams l d) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) :
    reconstructMatrixCast l d act θ X hdim =
      Matrix.of (fun r q ↦ reconstructMatrix l d act θ X (r.cast hdim.symm) q) := by rfl
@[simp, grind =] theorem reconstructMatrixCast_apply (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) (θ : FCNNParams l d) {n : ℕ} (X : Matrix (Fin (d 0)) (Fin n) ℝ)
    (hdim : d (Fin.last (l + 1)) = d 0) (r : Fin (d 0)) (q : Fin n) :
    reconstructMatrixCast l d act θ X hdim r q =
      fcnnOutput l d act θ (colVec X q) (r.cast hdim.symm) := by rfl

/-- Every weight matrix entry `θ ↦ paramWeight θ j r c` is `C^m` smooth and continuous. -/
theorem contDiff_paramWeight_entry {m : WithTop ℕ∞} (j : Fin (l + 1)) (r : Fin (d j.succ))
    (c : Fin (d j.castSucc)) :
    ContDiff ℝ m (fun θ : FCNNParams l d ↦ paramWeight θ j r c) := by
  simp only [paramWeight_apply]
  have hj : ContDiff ℝ m (fun θ : FCNNParams l d ↦ θ j) := contDiff_piLp_apply 2
  exact (contDiff_piLp_apply 2).comp ((contDiff_piLp_apply 2).comp
    (WithLp.contDiff_ofLp.comp hj).fst)
theorem continuous_paramWeight_entry (j : Fin (l + 1)) (r : Fin (d j.succ))
    (c : Fin (d j.castSucc)) :
    Continuous (fun θ : FCNNParams l d ↦ paramWeight θ j r c) :=
  contDiff_zero.mp (contDiff_paramWeight_entry j r c)

/-- Every bias coordinate `θ ↦ paramBias θ j r` is `C^m` smooth and continuous. -/
theorem contDiff_paramBias_entry {m : WithTop ℕ∞} (j : Fin (l + 1)) (r : Fin (d j.succ)) :
    ContDiff ℝ m (fun θ : FCNNParams l d ↦ paramBias θ j r) := by
  simp only [paramBias_apply]
  have hj : ContDiff ℝ m (fun θ : FCNNParams l d ↦ θ j) := contDiff_piLp_apply 2
  exact (contDiff_piLp_apply 2).comp (WithLp.contDiff_ofLp.comp hj).snd
theorem continuous_paramBias_entry (j : Fin (l + 1)) (r : Fin (d j.succ)) :
    Continuous (fun θ : FCNNParams l d ↦ paramBias θ j r) :=
  contDiff_zero.mp (contDiff_paramBias_entry j r)

/-- If every layer activation `act j` is `C^m` smooth (resp. continuous), then `layerOutput` is
`C^m` smooth (resp. continuous) on `FCNNParams l d`. -/
theorem contDiff_layerOutput {act : Fin (l + 1) → ℝ → ℝ} {m : WithTop ℕ∞}
    (hact : ∀ j, ContDiff ℝ m (act j)) {x : EuclideanSpace ℝ (Fin (d 0))} {i : Fin (l + 2)} :
    ContDiff ℝ m (fun θ : FCNNParams l d ↦ layerOutput l d act θ x i) := by
  induction i using Fin.induction with
  | zero => simpa only [layerOutput_zero] using contDiff_const
  | succ j ih =>
    simp only [layerOutput_succ]
    refine contDiff_piLp' 2 fun r ↦ ?_
    simp only [layerForward_apply]
    refine (hact j).comp (ContDiff.add ?_ (contDiff_paramBias_entry j r))
    exact ContDiff.sum fun c _ ↦
      (contDiff_paramWeight_entry j r c).mul ((contDiff_piLp 2).mp ih c)
theorem continuous_layerOutput {act : Fin (l + 1) → ℝ → ℝ}
    (hact : ∀ j, Continuous (act j)) {x : EuclideanSpace ℝ (Fin (d 0))} {i : Fin (l + 2)} :
    Continuous (fun θ : FCNNParams l d ↦ layerOutput l d act θ x i) :=
  contDiff_zero.mp (contDiff_layerOutput (fun j ↦ contDiff_zero.mpr (hact j)))

/-- Smoothness and continuity of `hiddenOutput` in `θ`. -/
theorem contDiff_hiddenOutput {act : Fin (l + 1) → ℝ → ℝ} {m : WithTop ℕ∞}
    (hact : ∀ j, ContDiff ℝ m (act j)) {x : EuclideanSpace ℝ (Fin (d 0))} {i : Fin l} :
    ContDiff ℝ m (fun θ : FCNNParams l d ↦ hiddenOutput l d act θ x i) := by
  simpa only [hiddenOutput_def] using contDiff_layerOutput hact
theorem continuous_hiddenOutput {act : Fin (l + 1) → ℝ → ℝ}
    (hact : ∀ j, Continuous (act j)) {x : EuclideanSpace ℝ (Fin (d 0))} {i : Fin l} :
    Continuous (fun θ : FCNNParams l d ↦ hiddenOutput l d act θ x i) := by
  simpa only [hiddenOutput_def] using continuous_layerOutput hact

/-- Smoothness and continuity of `fcnnOutput` in `θ`. -/
theorem contDiff_fcnnOutput {act : Fin (l + 1) → ℝ → ℝ} {m : WithTop ℕ∞}
    (hact : ∀ j, ContDiff ℝ m (act j)) {x : EuclideanSpace ℝ (Fin (d 0))} :
    ContDiff ℝ m (fun θ : FCNNParams l d ↦ fcnnOutput l d act θ x) := by
  simpa only [fcnnOutput_def] using contDiff_layerOutput hact
theorem continuous_fcnnOutput {act : Fin (l + 1) → ℝ → ℝ}
    (hact : ∀ j, Continuous (act j)) {x : EuclideanSpace ℝ (Fin (d 0))} :
    Continuous (fun θ : FCNNParams l d ↦ fcnnOutput l d act θ x) := by
  simpa only [fcnnOutput_def] using continuous_layerOutput hact

end FCNNArchitecture

/-! ### 2. Section III Observation Mask, Regularized Matrix Completion Losses & Completion -/

section MaskedCompletionLosses

/-- Binary observation mask matrix `N ∈ {0, 1}^{m × n}` for observed index set `Ω ⊆ m × n`. -/
def obsMaskMatrix {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] : Matrix m n ℝ :=
  Matrix.of (fun i j ↦ if (i, j) ∈ Ω then 1 else 0)
theorem obsMaskMatrix_def {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)] :
    obsMaskMatrix Ω = Matrix.of (fun i j ↦ if (i, j) ∈ Ω then 1 else 0) := by rfl
@[simp, grind =] theorem obsMaskMatrix_apply {m n : Type*} (Ω : Set (m × n))
    [DecidablePred (· ∈ Ω)] (i : m) (j : n) :
    obsMaskMatrix Ω i j = if (i, j) ∈ Ω then 1 else 0 := by rfl
theorem obsMaskMatrix_apply_of_mem {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    {i : m} {j : n} (h : (i, j) ∈ Ω) : obsMaskMatrix Ω i j = 1 := by
  rw [obsMaskMatrix_apply]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
theorem obsMaskMatrix_apply_of_notMem {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    {i : m} {j : n} (h : (i, j) ∉ Ω) : obsMaskMatrix Ω i j = 0 := by
  rw [obsMaskMatrix_apply]; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm h

/-- Every entry of `obsMaskMatrix Ω` is idempotent under squaring. -/
theorem obsMaskMatrix_sq_eq_self {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (i : m) (j : n) : (obsMaskMatrix Ω i j) ^ 2 = obsMaskMatrix Ω i j := by
  rw [obsMaskMatrix_apply]; split_ifs <;> norm_num

/-- Every entry of `obsMaskMatrix Ω` is nonnegative. -/
theorem obsMaskMatrix_nonneg {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (i : m) (j : n) : 0 ≤ obsMaskMatrix Ω i j := by
  rw [obsMaskMatrix_apply]; split_ifs <;> norm_num

/-- Unmasked columnwise mean square error `(1 / n) ∑_{q=1}^n ‖x_q - x̂_q‖²`. -/
noncomputable def unmaskedMSE {m : Type*} [Fintype m] {n : ℕ}
    (X X_hat : Matrix m (Fin n) ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ q : Fin n, ‖colVec X q - colVec X_hat q‖ ^ 2
theorem unmaskedMSE_def {m : Type*} [Fintype m] {n : ℕ} (X X_hat : Matrix m (Fin n) ℝ) :
    unmaskedMSE X X_hat = (1 / (n : ℝ)) * ∑ q : Fin n, ‖colVec X q - colVec X_hat q‖ ^ 2 := by
  rfl
theorem unmaskedMSE_nonneg {m : Type*} [Fintype m] {n : ℕ} (X X_hat : Matrix m (Fin n) ℝ) :
    0 ≤ unmaskedMSE X X_hat := by
  rw [unmaskedMSE_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Masked columnwise mean square error `(1 / n) ∑_{q=1}^n ‖n_q ⊙ (x_q - x̂_q)‖²` on `Ω`. -/
noncomputable def maskedColMSE {m : Type*} [Fintype m] {n : ℕ}
    (Ω : Set (m × Fin n)) [DecidablePred (· ∈ Ω)] (X X_hat : Matrix m (Fin n) ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ q : Fin n, ‖WithLp.toLp 2 (fun i : m ↦ obsMaskMatrix Ω i q * (X i q - X_hat i q))‖ ^ 2
theorem maskedColMSE_def {m : Type*} [Fintype m] {n : ℕ}
    (Ω : Set (m × Fin n)) [DecidablePred (· ∈ Ω)] (X X_hat : Matrix m (Fin n) ℝ) :
    maskedColMSE Ω X X_hat =
      (1 / (n : ℝ)) *
        ∑ q : Fin n,
          ‖WithLp.toLp 2 (fun i : m ↦ obsMaskMatrix Ω i q * (X i q - X_hat i q))‖ ^ 2 := by rfl

/-- Coordinate sum formula for `maskedColMSE`. -/
theorem maskedColMSE_eq_sum {m : Type*} [Fintype m] {n : ℕ}
    (Ω : Set (m × Fin n)) [DecidablePred (· ∈ Ω)] (X X_hat : Matrix m (Fin n) ℝ) :
    maskedColMSE Ω X X_hat =
      (1 / (n : ℝ)) * ∑ i : m, ∑ q : Fin n, ((obsMaskMatrix Ω ⊙ (X - X_hat)) i q) ^ 2 := by
  rw [maskedColMSE_def, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.hadamard_apply, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `maskedColMSE`. -/
theorem maskedColMSE_nonneg {m : Type*} [Fintype m] {n : ℕ}
    (Ω : Set (m × Fin n)) [DecidablePred (· ∈ Ω)] (X X_hat : Matrix m (Fin n) ℝ) :
    0 ≤ maskedColMSE Ω X X_hat := by
  rw [maskedColMSE_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Column-form Frobenius-regularized FCNN loss `ℓ(θ)`. -/
noncomputable def colRegLoss (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (θ : FCNNParams l d) : ℝ :=
  maskedColMSE Ω X (reconstructMatrixCast l d act θ X hdim) +
    lam * ∑ j : Fin (l + 1), ∑ r : Fin (d j.succ), ∑ c : Fin (d j.castSucc),
      (paramWeight θ j r c) ^ 2
theorem colRegLoss_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (θ : FCNNParams l d) :
    colRegLoss l d act Ω X hdim lam θ =
      maskedColMSE Ω X (reconstructMatrixCast l d act θ X hdim) +
        lam * ∑ j : Fin (l + 1), ∑ r : Fin (d j.succ), ∑ c : Fin (d j.castSucc),
          (paramWeight θ j r c) ^ 2 := by rfl

/-- Matrix-form Frobenius-regularized FCNN loss `𝓛(θ)` over observed entries `Ω`. -/
noncomputable def matrixRegLoss (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (θ : FCNNParams l d) : ℝ :=
  (∑ i : Fin (d 0), ∑ q : Fin n,
    ((obsMaskMatrix Ω ⊙ (X - reconstructMatrixCast l d act θ X hdim)) i q) ^ 2) +
    lam * ∑ j : Fin (l + 1), ∑ r : Fin (d j.succ), ∑ c : Fin (d j.castSucc),
      (paramWeight θ j r c) ^ 2
theorem matrixRegLoss_def (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (θ : FCNNParams l d) :
    matrixRegLoss l d act Ω X hdim lam θ =
      (∑ i : Fin (d 0), ∑ q : Fin n,
        ((obsMaskMatrix Ω ⊙ (X - reconstructMatrixCast l d act θ X hdim)) i q) ^ 2) +
        lam * ∑ j : Fin (l + 1), ∑ r : Fin (d j.succ), ∑ c : Fin (d j.castSucc),
          (paramWeight θ j r c) ^ 2 := by rfl

open scoped Matrix.Norms.Frobenius in
/-- `matrixRegLoss` expressed directly via the matrix Frobenius norm. -/
theorem matrixRegLoss_eq_frobenius_norm_sq (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (θ : FCNNParams l d) :
    matrixRegLoss l d act Ω X hdim lam θ =
      ‖obsMaskMatrix Ω ⊙ (X - reconstructMatrixCast l d act θ X hdim)‖ ^ 2 +
        lam * ∑ j : Fin (l + 1), ‖paramWeight θ j‖ ^ 2 := by
  have hsq : ∀ {p q : Type} [Fintype p] [Fintype q] (A : Matrix p q ℝ),
      (∑ i : p, ∑ k : q, (A i k) ^ 2) = ‖A‖ ^ 2 := by
    intro p q _ _ A
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ sq (A i k)
  rw [matrixRegLoss_def, hsq (obsMaskMatrix Ω ⊙ (X - reconstructMatrixCast l d act θ X hdim))]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ hsq (paramWeight θ j)

/-- For `0 ≤ lam`, the regularized matrix completion loss `matrixRegLoss` is nonnegative. -/
theorem matrixRegLoss_nonneg (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    {lam : ℝ} (hlam : 0 ≤ lam) (θ : FCNNParams l d) :
    0 ≤ matrixRegLoss l d act Ω X hdim lam θ := by
  rw [matrixRegLoss_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  exact mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 ≤ lam`, the column-form regularized loss `colRegLoss` is nonnegative. -/
theorem colRegLoss_nonneg (l : ℕ) (d : Fin (l + 2) → ℕ) (act : Fin (l + 1) → ℝ → ℝ)
    {n : ℕ} (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    {lam : ℝ} (hlam : 0 ≤ lam) (θ : FCNNParams l d) :
    0 ≤ colRegLoss l d act Ω X hdim lam θ := by
  rw [colRegLoss_def]
  refine add_nonneg (maskedColMSE_nonneg _ _ _) ?_
  exact mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Scaling relation between `colRegLoss` and `matrixRegLoss` when `n ≠ 0`. -/
theorem mul_colRegLoss_eq_matrixRegLoss (l : ℕ) (d : Fin (l + 2) → ℕ)
    (act : Fin (l + 1) → ℝ → ℝ) {n : ℕ} (hn : n ≠ 0)
    (Ω : Set (Fin (d 0) × Fin n)) [DecidablePred (· ∈ Ω)]
    (X : Matrix (Fin (d 0)) (Fin n) ℝ) (hdim : d (Fin.last (l + 1)) = d 0)
    (lam : ℝ) (θ : FCNNParams l d) :
    (n : ℝ) * colRegLoss l d act Ω X hdim lam θ =
      matrixRegLoss l d act Ω X hdim ((n : ℝ) * lam) θ := by
  have hn_cast : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [colRegLoss_def, maskedColMSE_eq_sum, matrixRegLoss_def, mul_add, ← mul_assoc,
    mul_one_div_cancel hn_cast, one_mul, mul_assoc]

/-- If every layer activation `act j` is `C^m` smooth, then `matrixRegLoss` is `C^m` smooth. -/
theorem contDiff_matrixRegLoss {l : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {n : ℕ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0} {lam : ℝ}
    {m : WithTop ℕ∞} (hact : ∀ j, ContDiff ℝ m (act j)) :
    ContDiff ℝ m (matrixRegLoss l d act Ω X hdim lam) := by
  change ContDiff ℝ m (fun θ : FCNNParams l d ↦ matrixRegLoss l d act Ω X hdim lam θ)
  simp only [matrixRegLoss_def, Matrix.hadamard_apply, Matrix.sub_apply,
    reconstructMatrixCast_apply]
  refine ContDiff.add ?_ ?_
  · refine ContDiff.sum fun i _ ↦ ContDiff.sum fun q _ ↦ ?_
    have hout : ContDiff ℝ m
        (fun θ : FCNNParams l d ↦ fcnnOutput l d act θ (colVec X q) (i.cast hdim.symm)) :=
      (contDiff_piLp 2).mp (contDiff_fcnnOutput hact) (i.cast hdim.symm)
    exact (contDiff_const.mul (contDiff_const.sub hout)).pow 2
  · refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun r _ ↦ ?_)
    exact ContDiff.sum fun c _ ↦ (contDiff_paramWeight_entry j r c).pow 2

/-- If every layer activation `act j` is continuous, then `matrixRegLoss` is continuous. -/
theorem continuous_matrixRegLoss {l : ℕ} {d : Fin (l + 2) → ℕ} {act : Fin (l + 1) → ℝ → ℝ}
    {n : ℕ} {Ω : Set (Fin (d 0) × Fin n)} [DecidablePred (· ∈ Ω)]
    {X : Matrix (Fin (d 0)) (Fin n) ℝ} {hdim : d (Fin.last (l + 1)) = d 0} {lam : ℝ}
    (hact : ∀ j, Continuous (act j)) :
    Continuous (matrixRegLoss l d act Ω X hdim lam) :=
  contDiff_zero.mp (contDiff_matrixRegLoss (fun j ↦ contDiff_zero.mpr (hact j)))

/-- Missing-entry matrix completion retaining `X` on `Ω` and filling `Ωᶜ` with `X_hat`. -/
def completeMatrix {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (X X_hat : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of (fun i j ↦ if (i, j) ∈ Ω then X i j else X_hat i j)
theorem completeMatrix_def {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (X X_hat : Matrix m n ℝ) :
    completeMatrix Ω X X_hat = Matrix.of (fun i j ↦ if (i, j) ∈ Ω then X i j else X_hat i j) := by
  rfl
@[simp, grind =] theorem completeMatrix_apply {m n : Type*} (Ω : Set (m × n))
    [DecidablePred (· ∈ Ω)] (X X_hat : Matrix m n ℝ) (i : m) (j : n) :
    completeMatrix Ω X X_hat i j = if (i, j) ∈ Ω then X i j else X_hat i j := by rfl
theorem completeMatrix_apply_of_mem {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (X X_hat : Matrix m n ℝ) {i : m} {j : n} (h : (i, j) ∈ Ω) :
    completeMatrix Ω X X_hat i j = X i j := by
  rw [completeMatrix_apply]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn
theorem completeMatrix_apply_of_notMem {m n : Type*} (Ω : Set (m × n)) [DecidablePred (· ∈ Ω)]
    (X X_hat : Matrix m n ℝ) {i : m} {j : n} (h : (i, j) ∉ Ω) :
    completeMatrix Ω X X_hat i j = X_hat i j := by
  rw [completeMatrix_apply]; exact ite_eq_right_iff.mpr fun hm ↦ absurd hm h

/-- Convex-combination decomposition of `completeMatrix` in terms of `obsMaskMatrix`. -/
theorem completeMatrix_apply_eq_obsMaskMatrix {m n : Type*} (Ω : Set (m × n))
    [DecidablePred (· ∈ Ω)] (X X_hat : Matrix m n ℝ) (i : m) (j : n) :
    completeMatrix Ω X X_hat i j =
      obsMaskMatrix Ω i j * X i j + (1 - obsMaskMatrix Ω i j) * X_hat i j := by
  rw [completeMatrix_apply, obsMaskMatrix_apply]; split_ifs <;> ring

end MaskedCompletionLosses

/-! ### 3. Section V Synthetic Nonlinear Matrix Generation & Evaluation Metrics -/

section SyntheticAndMetrics

/-- Synthetic nonlinear activation function `g(x) = 1.71 tanh((2/3) x)`. -/
noncomputable def syntheticActivation (x : ℝ) : ℝ :=
  (171 / 100 : ℝ) * Real.tanh ((2 / 3 : ℝ) * x)
theorem syntheticActivation_def (x : ℝ) :
    syntheticActivation x = (171 / 100 : ℝ) * Real.tanh ((2 / 3 : ℝ) * x) := by rfl
@[simp, grind =] theorem syntheticActivation_zero : syntheticActivation 0 = 0 := by
  simp [syntheticActivation_def]
@[simp, grind =] theorem syntheticActivation_neg (x : ℝ) :
    syntheticActivation (-x) = -syntheticActivation x := by
  rw [syntheticActivation_def, syntheticActivation_def, mul_neg, Real.tanh_neg, mul_neg]

/-- `syntheticActivation` is `C^∞` (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_syntheticActivation : ContDiff ℝ ⊤ syntheticActivation := by
  change ContDiff ℝ ⊤ (fun x : ℝ ↦ (171 / 100 : ℝ) * Real.tanh ((2 / 3 : ℝ) * x))
  have htanh : ContDiff ℝ ⊤ Real.tanh := by
    rw [show Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    exact ContDiff.div Real.contDiff_sinh Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'
  exact contDiff_const.mul (htanh.comp (contDiff_const.mul contDiff_id))

/-- `syntheticActivation` is twice continuously differentiable (`ContDiff ℝ 2`) on `ℝ`. -/
theorem contDiff_two_syntheticActivation : ContDiff ℝ 2 syntheticActivation :=
  contDiff_syntheticActivation.of_le le_top

/-- Synthetic nonlinear data matrix generated from low-rank factor matrices `A` and `B`. -/
noncomputable def syntheticMatrix {m n r : Type*} [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦
    let u := (A * B) i j
    syntheticActivation
      ((6 / 5 : ℝ) * ((1 / 2 : ℝ) * (syntheticActivation u) ^ 2 - syntheticActivation u - 1)) + u
theorem syntheticMatrix_def {m n r : Type*} [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) :
    syntheticMatrix A B =
      Matrix.of fun i j ↦
        let u := (A * B) i j
        syntheticActivation
          ((6 / 5 : ℝ) *
            ((1 / 2 : ℝ) * (syntheticActivation u) ^ 2 - syntheticActivation u - 1)) + u := by rfl
@[simp, grind =] theorem syntheticMatrix_apply {m n r : Type*} [Fintype r]
    (A : Matrix m r ℝ) (B : Matrix r n ℝ) (i : m) (j : n) :
    syntheticMatrix A B i j =
      syntheticActivation
        ((6 / 5 : ℝ) *
          ((1 / 2 : ℝ) * (syntheticActivation ((A * B) i j)) ^ 2 -
            syntheticActivation ((A * B) i j) - 1)) + (A * B) i j := by rfl

/-- Peak signal-to-noise ratio (PSNR) in decibels: `10 log₁₀ (m n maxX² / ‖X̂ - X‖_F²)`. -/
noncomputable def psnr {m n : Type*} [Fintype m] [Fintype n]
    (maxX : ℝ) (X X_hat : Matrix m n ℝ) : ℝ :=
  10 * Real.logb 10
    (((Fintype.card m * Fintype.card n : ℝ) * maxX ^ 2) /
      (∑ i : m, ∑ j : n, (X_hat i j - X i j) ^ 2))
theorem psnr_def {m n : Type*} [Fintype m] [Fintype n]
    (maxX : ℝ) (X X_hat : Matrix m n ℝ) :
    psnr maxX X X_hat =
      10 * Real.logb 10
        (((Fintype.card m * Fintype.card n : ℝ) * maxX ^ 2) /
          (∑ i : m, ∑ j : n, (X_hat i j - X i j) ^ 2)) := by rfl

/-- Strictly smaller positive squared Frobenius error yields strictly larger PSNR. -/
theorem psnr_strictMono_of_mse {m n : Type*} [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {maxX : ℝ} (hmax : maxX ≠ 0) (X X_hat₁ X_hat₂ : Matrix m n ℝ)
    (herr₁ : 0 < ∑ i : m, ∑ j : n, (X_hat₁ i j - X i j) ^ 2)
    (hlt : (∑ i : m, ∑ j : n, (X_hat₁ i j - X i j) ^ 2) <
      ∑ i : m, ∑ j : n, (X_hat₂ i j - X i j) ^ 2) :
    psnr maxX X X_hat₂ < psnr maxX X X_hat₁ := by
  rw [psnr_def, psnr_def]
  have hnum_pos : 0 < (Fintype.card m * Fintype.card n : ℝ) * maxX ^ 2 :=
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))
      (sq_pos_of_ne_zero hmax)
  have hdiv_pos : 0 < ((Fintype.card m * Fintype.card n : ℝ) * maxX ^ 2) /
      (∑ i : m, ∑ j : n, (X_hat₂ i j - X i j) ^ 2) := div_pos hnum_pos (herr₁.trans hlt)
  have hdiv_lt := div_lt_div_of_pos_left hnum_pos herr₁ hlt
  have hlog := (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10))
    hdiv_pos (hdiv_pos.trans hdiv_lt) hdiv_lt
  exact mul_lt_mul_of_pos_left hlog (by norm_num)

/-- Relative mean square error on the unobserved entries `Ω_bar`. -/
noncomputable def relUnobservedMSE {m n : Type*} (Ω_bar : Finset (m × n))
    (X X_hat : Matrix m n ℝ) : ℝ :=
  (∑ p ∈ Ω_bar, (X_hat p.1 p.2 - X p.1 p.2) ^ 2) / (∑ p ∈ Ω_bar, (X p.1 p.2) ^ 2)
theorem relUnobservedMSE_def {m n : Type*} (Ω_bar : Finset (m × n))
    (X X_hat : Matrix m n ℝ) :
    relUnobservedMSE Ω_bar X X_hat =
      (∑ p ∈ Ω_bar, (X_hat p.1 p.2 - X p.1 p.2) ^ 2) / (∑ p ∈ Ω_bar, (X p.1 p.2) ^ 2) := by rfl
theorem relUnobservedMSE_nonneg {m n : Type*} (Ω_bar : Finset (m × n))
    (X X_hat : Matrix m n ℝ) : 0 ≤ relUnobservedMSE Ω_bar X X_hat := by
  rw [relUnobservedMSE_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- When unobserved ground-truth energy is positive, `relUnobservedMSE = 0` iff `X_hat = X`. -/
theorem relUnobservedMSE_eq_zero_iff {m n : Type*} (Ω_bar : Finset (m × n))
    (X X_hat : Matrix m n ℝ) (hX : 0 < ∑ p ∈ Ω_bar, (X p.1 p.2) ^ 2) :
    relUnobservedMSE Ω_bar X X_hat = 0 ↔ ∀ p ∈ Ω_bar, X_hat p.1 p.2 = X p.1 p.2 := by
  rw [relUnobservedMSE_def, div_eq_zero_iff, or_iff_left hX.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]

/-- Structural similarity index (SSIM) between `X̂` and `X` with stabilizing constants `C₁, C₂`. -/
noncomputable def ssim (μ_Xhat μ_X σ_Xhat_sq σ_X_sq σ_Xhat_X C₁ C₂ : ℝ) : ℝ :=
  ((2 * μ_Xhat * μ_X + C₁) * (2 * σ_Xhat_X + C₂)) /
    ((μ_Xhat ^ 2 + μ_X ^ 2 + C₁) * (σ_Xhat_sq + σ_X_sq + C₂))
theorem ssim_def (μ_Xhat μ_X σ_Xhat_sq σ_X_sq σ_Xhat_X C₁ C₂ : ℝ) :
    ssim μ_Xhat μ_X σ_Xhat_sq σ_X_sq σ_Xhat_X C₁ C₂ =
      ((2 * μ_Xhat * μ_X + C₁) * (2 * σ_Xhat_X + C₂)) /
        ((μ_Xhat ^ 2 + μ_X ^ 2 + C₁) * (σ_Xhat_sq + σ_X_sq + C₂)) := by rfl

/-- Under the Cauchy–Schwarz covariance bound and `C₁, C₂ > 0`, `ssim ≤ 1`. -/
theorem ssim_le_one {μ_Xhat μ_X σ_Xhat_sq σ_X_sq σ_Xhat_X C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hσ₁ : 0 ≤ σ_Xhat_sq) (hσ₂ : 0 ≤ σ_X_sq)
    (hcov : |σ_Xhat_X| ≤ Real.sqrt σ_Xhat_sq * Real.sqrt σ_X_sq) :
    ssim μ_Xhat μ_X σ_Xhat_sq σ_X_sq σ_Xhat_X C₁ C₂ ≤ 1 := by
  rw [ssim_def]
  have hden₁ : 0 < μ_Xhat ^ 2 + μ_X ^ 2 + C₁ := by positivity
  have hden₂ : 0 < σ_Xhat_sq + σ_X_sq + C₂ := by positivity
  rw [div_le_one (mul_pos hden₁ hden₂)]
  have h1_upper : 2 * μ_Xhat * μ_X + C₁ ≤ μ_Xhat ^ 2 + μ_X ^ 2 + C₁ := by
    nlinarith [sq_nonneg (μ_Xhat - μ_X)]
  have h1_lower : -(μ_Xhat ^ 2 + μ_X ^ 2 + C₁) ≤ 2 * μ_Xhat * μ_X + C₁ := by
    nlinarith [sq_nonneg (μ_Xhat + μ_X)]
  have h2_bound : 2 * |σ_Xhat_X| ≤ σ_Xhat_sq + σ_X_sq := by
    have hsq : 2 * (Real.sqrt σ_Xhat_sq * Real.sqrt σ_X_sq) ≤ σ_Xhat_sq + σ_X_sq := by
      nlinarith [sq_nonneg (Real.sqrt σ_Xhat_sq - Real.sqrt σ_X_sq),
        Real.sq_sqrt hσ₁, Real.sq_sqrt hσ₂]
    linarith
  have habs : |(2 * μ_Xhat * μ_X + C₁) * (2 * σ_Xhat_X + C₂)| ≤
      (μ_Xhat ^ 2 + μ_X ^ 2 + C₁) * (σ_Xhat_sq + σ_X_sq + C₂) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨h1_lower, h1_upper⟩)
      (abs_le.mpr ⟨by linarith [neg_le_abs σ_Xhat_X], by linarith [le_abs_self σ_Xhat_X]⟩)
      (abs_nonneg _) hden₁.le
  exact (le_abs_self _).trans habs

/-- Self-similarity identity: when means and variances match, `ssim` equals `1`. -/
@[simp, grind =] theorem ssim_self_eq_one {μ_X σ_X_sq C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hσ : 0 ≤ σ_X_sq) :
    ssim μ_X μ_X σ_X_sq σ_X_sq σ_X_sq C₁ C₂ = 1 := by
  rw [ssim_def]
  have hden₁ : μ_X ^ 2 + μ_X ^ 2 + C₁ ≠ 0 := by positivity
  have hden₂ : σ_X_sq + σ_X_sq + C₂ ≠ 0 := by positivity
  rw [show 2 * μ_X * μ_X + C₁ = μ_X ^ 2 + μ_X ^ 2 + C₁ by ring,
    show 2 * σ_X_sq + C₂ = σ_X_sq + σ_X_sq + C₂ by ring,
    div_self (mul_ne_zero hden₁ hden₂)]

/-- Normalized mean absolute error (NMAE) on missing entries `Ω_bar` for range `[x_min, x_max]`. -/
noncomputable def nmae {m n : Type*} (Ω_bar : Finset (m × n)) (x_min x_max : ℝ)
    (X X_hat : Matrix m n ℝ) : ℝ :=
  (1 / ((x_max - x_min) * (Ω_bar.card : ℝ))) * ∑ p ∈ Ω_bar, |X_hat p.1 p.2 - X p.1 p.2|
theorem nmae_def {m n : Type*} (Ω_bar : Finset (m × n)) (x_min x_max : ℝ)
    (X X_hat : Matrix m n ℝ) :
    nmae Ω_bar x_min x_max X X_hat =
      (1 / ((x_max - x_min) * (Ω_bar.card : ℝ))) * ∑ p ∈ Ω_bar, |X_hat p.1 p.2 - X p.1 p.2| := by
  rfl
theorem nmae_nonneg {m n : Type*} (Ω_bar : Finset (m × n)) {x_min x_max : ℝ}
    (hrange : x_min < x_max) (X X_hat : Matrix m n ℝ) : 0 ≤ nmae Ω_bar x_min x_max X X_hat := by
  rw [nmae_def]
  refine mul_nonneg (one_div_nonneg.mpr (mul_nonneg (sub_nonneg.mpr hrange.le)
    (Nat.cast_nonneg _))) ?_
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- For `x_min < x_max` and nonempty `Ω_bar`, `nmae = 0` iff `X_hat = X` on `Ω_bar`. -/
theorem nmae_eq_zero_iff {m n : Type*} {Ω_bar : Finset (m × n)} (hΩ : Ω_bar.Nonempty)
    {x_min x_max : ℝ} (hrange : x_min < x_max) (X X_hat : Matrix m n ℝ) :
    nmae Ω_bar x_min x_max X X_hat = 0 ↔ ∀ p ∈ Ω_bar, X_hat p.1 p.2 = X p.1 p.2 := by
  have hcoef : 1 / ((x_max - x_min) * (Ω_bar.card : ℝ)) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero (sub_pos.mpr hrange).ne' (Nat.cast_ne_zero.mpr hΩ.card_pos.ne'))
  rw [nmae_def, mul_eq_zero, or_iff_right hcoef,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  exact forall₂_congr fun _ _ ↦ by rw [abs_eq_zero, sub_eq_zero]

end SyntheticAndMetrics

end Papers.arxiv_2403_10232
