/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuwei Geng, Jasdeep Singh, Lili Ju, Boris
   Kramer, Zhu Wang, "Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models
   for Equations with Gradient Structure", arXiv:2401.12138, https://arxiv.org/abs/2401.12138,
   DOI: https://doi.org/10.1016/j.cma.2024.117033. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12138.AppendixBarrierCalculus

import PaperLib.Analysis.Matrix.SpectralStepsize
import TauCeti.Analysis.Matrix.PosDef

/-!
# Barrier Augmented Optimization and Gradient Descent for Dissipative GP-OpInf

Formalization of the Frobenius data-fit objective, the barrier-augmented optimization problem from
Section 3.3 (`\eqref{eq:sdp}`), and the Appendix A (`\label{app1}`) gradient descent scheme
(decaying barrier schedule, open negative-definite cone preservation, symmetrized iterates, and
strict objective descent) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang,
*Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with
Gradient Structure* (`arXiv:2401.12138`, `manuscript_R1.tex`).

## Main declarations

- **Frobenius data-fit objective (`FrobFitObj`)**: `Papers.«arxiv-2401.12138».frobFitObj`,
  `Papers.«arxiv-2401.12138».frobFitObj_def`, `Papers.«arxiv-2401.12138».frobFitObj_nonneg`,
  `Papers.«arxiv-2401.12138».frobFitObj_eq_trace_mul_transpose`,
  `Papers.«arxiv-2401.12138».frobFitObj_eq_trace_expand`,
  `Papers.«arxiv-2401.12138».hasGradientAt_frobFitObj`.
- **Augmented barrier objective (`AugmentedBarrierObj`)**:
  `Papers.«arxiv-2401.12138».augmentedBarrierObj`,
  `Papers.«arxiv-2401.12138».augmentedBarrierObj_def`,
  `Papers.«arxiv-2401.12138».augmentedBarrierObjEReal`,
  `Papers.«arxiv-2401.12138».augmentedBarrierObjEReal_def`,
  `Papers.«arxiv-2401.12138».barrierObjGrad`,
  `Papers.«arxiv-2401.12138».barrierObjGrad_def`,
  `Papers.«arxiv-2401.12138».hasGradientAt_augmentedBarrierObj_of_det_ne_zero`,
  `Papers.«arxiv-2401.12138».hasGradientAt_augmentedBarrierObj_of_neg_posDef`.
- **Gradient descent & decaying schedule (`BarrierGradientDescent`)**:
  `Papers.«arxiv-2401.12138».barrierGDStep`, `Papers.«arxiv-2401.12138».barrierGDStep_def`,
  `Papers.«arxiv-2401.12138».symBarrierGDStep`, `Papers.«arxiv-2401.12138».symBarrierGDStep_def`,
  `Papers.«arxiv-2401.12138».barrierDecayParam`,
  `Papers.«arxiv-2401.12138».barrierDecayParam_def`,
  `Papers.«arxiv-2401.12138».tendsto_barrierDecayParam_zero`,
  `Papers.«arxiv-2401.12138».barrierGDIterate`,
  `Papers.«arxiv-2401.12138».barrierGDIterate_def`,
  `Papers.«arxiv-2401.12138».det_pos_of_forall_dotProduct_mulVec_pos`,
  `Papers.«arxiv-2401.12138».exists_pos_forall_dotProduct_mulVec_pos_barrierGDStep`,
  `Papers.«arxiv-2401.12138».exists_pos_strict_descent_barrierGDStep`,
  `Papers.«arxiv-2401.12138».exists_pos_strict_descent_barrierGDStep_of_neg_posDef`,
  `Papers.«arxiv-2401.12138».exists_pos_neg_posDef_barrierGDStep_of_isSymm`,
  `Papers.«arxiv-2401.12138».exists_pos_strict_descent_neg_posDef_barrierGDStep_of_isSymm`,
  `Papers.«arxiv-2401.12138».exists_pos_neg_posDef_symBarrierGDStep`,
  `Papers.«arxiv-2401.12138».exists_pos_strict_descent_neg_posDef_symBarrierGDStep`.

## Source correspondence

- `manuscript_R1.tex`, strictly before `\end{document}`:
  - Section 3.3 (L724–740, `\eqref{eq:sdp}`): `frobFitObj`, `augmentedBarrierObj`,
    `augmentedBarrierObjEReal`.
  - Appendix A (`\label{app1}`, L1863–1875, `\eqref{eq:gradf}`): `frobFitObj_eq_trace_expand`,
    `hasGradientAt_frobFitObj`.
  - Appendix A (`\label{app1}`, L1876–1880): `barrierObjGrad`,
    `hasGradientAt_augmentedBarrierObj_*`.
  - Appendix A (`\label{app1}`, L1881–1898): `barrierGDStep`, `symBarrierGDStep`,
    `barrierDecayParam`, `barrierGDIterate`, cone-preservation and strict-descent theorems.

## Formalization notes

- **Non-symmetric gradient step (`manuscript_R1.tex`, L1883, `arXiv:2401.12138`)**: For general
  snapshot matrices `\dot{\mathbf{Y}}_r, \mathbf{F}_r`, `\nabla f_\beta(\mathbf{D}_r)` need not be
  symmetric, so `\mathbf{D}_r^{k+1} = \mathbf{D}_r^k - \tau^k \nabla f_\beta(\mathbf{D}_r^k)`
  breaks symmetry (see `Papers.«arxiv-2401.12138».fin3_barrierGDStep_nonsymm_witness`), while
  preserving strict quadratic-form dissipativity `v^\intercal (-X) v > 0` and `(-1)^r \det(X) > 0`
  for small `\tau^k > 0` (`exists_pos_strict_descent_barrierGDStep_of_neg_posDef`). Symmetrizing the
  update (`symBarrierGDStep`) preserves symmetric negative definiteness and yields strict descent
  (`exists_pos_strict_descent_neg_posDef_symBarrierGDStep`).
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2401_12138

/-! ### 1. Frobenius Data-Fit Objective and Gradient -/

section FrobFitObj

open scoped Matrix.Norms.Frobenius

variable {r s : Type*} [Fintype r] [Fintype s]

/-- Frobenius least-squares data-fit objective `f(X) = ‖Ydot - X * F‖_F ^ 2`. -/
def frobFitObj (Ydot F : Matrix r s ℝ) (X : Matrix r r ℝ) : ℝ :=
  ‖Ydot - X * F‖ ^ 2

/-- Definitional unfolding of `frobFitObj`. -/
theorem frobFitObj_def (Ydot F : Matrix r s ℝ) (X : Matrix r r ℝ) :
    frobFitObj Ydot F X = ‖Ydot - X * F‖ ^ 2 := by
  rfl

/-- Nonnegativity of `frobFitObj`. -/
theorem frobFitObj_nonneg (Ydot F : Matrix r s ℝ) (X : Matrix r r ℝ) :
    0 ≤ frobFitObj Ydot F X :=
  sq_nonneg _

/-- Trace representation `f(X) = tr((Ydot - X * F)(Ydot - X * F)ᵀ)`. -/
theorem frobFitObj_eq_trace_mul_transpose (Ydot F : Matrix r s ℝ) (X : Matrix r r ℝ) :
    frobFitObj Ydot F X = ((Ydot - X * F) * (Ydot - X * F)ᵀ).trace := by
  rw [frobFitObj_def, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.trace_mul_comm]

/-- Expanded trace representation of `f(X)`:
`tr(Ydot * Ydotᵀ - Ydot * Fᵀ * Xᵀ - X * F * Ydotᵀ + X * F * Fᵀ * Xᵀ)`. -/
theorem frobFitObj_eq_trace_expand (Ydot F : Matrix r s ℝ) (X : Matrix r r ℝ) :
    frobFitObj Ydot F X =
      (Ydot * Ydotᵀ - Ydot * Fᵀ * Xᵀ - X * F * Ydotᵀ + X * F * Fᵀ * Xᵀ).trace := by
  rw [frobFitObj_eq_trace_mul_transpose]
  congr 1
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]
  abel

/-- Exact Frobenius gradient of `f(X)`: `∇f(X) = -2 (Ydot - X * F) * Fᵀ`. -/
theorem hasGradientAt_frobFitObj (Ydot F : Matrix r s ℝ) (X : Matrix r r ℝ) :
    HasGradientAt (frobFitObj Ydot F) ((-2 : ℝ) • ((Ydot - X * F) * Fᵀ)) X := by
  have h := Matrix.hasGradientAt_frobenius_norm_sq_sub_mul_left Ydot X F
  have hgrad : (2 : ℝ) • ((X * F - Ydot) * Fᵀ) = (-2 : ℝ) • ((Ydot - X * F) * Fᵀ) := by
    rw [show X * F - Ydot = -(Ydot - X * F) by abel, Matrix.neg_mul, smul_neg, neg_smul]
  rw [hgrad] at h
  exact h

end FrobFitObj

/-! ### 2. Augmented Barrier Objective and Gradient -/

section AugmentedBarrierObj

open scoped Matrix.Norms.Frobenius

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r]

/-- Augmented logarithmic barrier objective `f_β(X) = f(X) - β g(X)`. -/
def augmentedBarrierObj (Ydot F : Matrix r s ℝ) (beta : ℝ) (X : Matrix r r ℝ) : ℝ :=
  frobFitObj Ydot F X - beta * logBarrier X

/-- Definitional unfolding of `augmentedBarrierObj`. -/
theorem augmentedBarrierObj_def (Ydot F : Matrix r s ℝ) (beta : ℝ) (X : Matrix r r ℝ) :
    augmentedBarrierObj Ydot F beta X = frobFitObj Ydot F X - beta * logBarrier X := by
  rfl

@[simp, grind =]
theorem augmentedBarrierObj_zero (Ydot F : Matrix r s ℝ) (X : Matrix r r ℝ) :
    augmentedBarrierObj Ydot F 0 X = frobFitObj Ydot F X := by
  simp [augmentedBarrierObj_def]

/-- Extended-real augmented logarithmic barrier objective `f_β(X) = f(X) - β g(X)`: finite
when `(-X).PosDef`, and `⊤` (`+∞`) outside the negative-definite cone when `0 < beta`. -/
def augmentedBarrierObjEReal (Ydot F : Matrix r s ℝ) (beta : ℝ) (X : Matrix r r ℝ) : EReal :=
  (frobFitObj Ydot F X : EReal) - (beta : EReal) * logBarrierEReal X

/-- Definitional unfolding of `augmentedBarrierObjEReal`. -/
theorem augmentedBarrierObjEReal_def (Ydot F : Matrix r s ℝ) (beta : ℝ) (X : Matrix r r ℝ) :
    augmentedBarrierObjEReal Ydot F beta X =
      (frobFitObj Ydot F X : EReal) - (beta : EReal) * logBarrierEReal X := by
  rfl

@[simp, grind =]
theorem augmentedBarrierObjEReal_of_neg_posDef (Ydot F : Matrix r s ℝ) (beta : ℝ)
    {X : Matrix r r ℝ} (hX : (-X).PosDef) :
    augmentedBarrierObjEReal Ydot F beta X = (augmentedBarrierObj Ydot F beta X : EReal) := by
  rw [augmentedBarrierObjEReal_def, logBarrierEReal_of_neg_posDef hX, ← EReal.coe_mul,
    ← EReal.coe_sub, augmentedBarrierObj_def]

@[simp, grind =]
theorem augmentedBarrierObjEReal_of_not_neg_posDef (Ydot F : Matrix r s ℝ) {beta : ℝ}
    (hbeta : 0 < beta) {X : Matrix r r ℝ} (hX : ¬ (-X).PosDef) :
    augmentedBarrierObjEReal Ydot F beta X = ⊤ := by
  rw [augmentedBarrierObjEReal_def, logBarrierEReal_of_not_neg_posDef hX,
    EReal.coe_mul_bot_of_pos hbeta, sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top]

/-- Gradient formula `\nabla f_β(X) = -2 (Ydot - X * F) * Fᵀ - β X⁻¹ᵀ` for
`augmentedBarrierObj Ydot F beta`. -/
def barrierObjGrad (Ydot F : Matrix r s ℝ) (beta : ℝ) (X : Matrix r r ℝ) : Matrix r r ℝ :=
  (-2 : ℝ) • ((Ydot - X * F) * Fᵀ) - beta • X⁻¹ᵀ

/-- Definitional unfolding of `barrierObjGrad`. -/
theorem barrierObjGrad_def (Ydot F : Matrix r s ℝ) (beta : ℝ) (X : Matrix r r ℝ) :
    barrierObjGrad Ydot F beta X = (-2 : ℝ) • ((Ydot - X * F) * Fᵀ) - beta • X⁻¹ᵀ := by
  rfl

@[simp, grind =]
theorem barrierObjGrad_zero (Ydot F : Matrix r s ℝ) (X : Matrix r r ℝ) :
    barrierObjGrad Ydot F 0 X = (-2 : ℝ) • ((Ydot - X * F) * Fᵀ) := by
  simp [barrierObjGrad_def]

private lemma hasGradientAt_sub_const_mul_matrix {n : Type*} [Fintype n]
    {f g : Matrix n n ℝ → ℝ} {f' g' X : Matrix n n ℝ} (c : ℝ)
    (hf : HasGradientAt f f' X) (hg : HasGradientAt g g' X) :
    HasGradientAt (fun Y ↦ f Y - c * g Y) (f' - c • g') X := by
  rw [hasGradientAt_iff_isLittleO] at hf hg ⊢
  have hcmul := hg.const_smul_left c
  have hsub := hf.sub hcmul
  refine hsub.congr (fun Y ↦ ?_) (fun _ ↦ rfl)
  simp only [Pi.smul_apply, smul_eq_mul, inner_sub_left, Matrix.frobenius_inner_smul_left,
    conj_trivial]
  ring

/-- Exact Frobenius gradient of `augmentedBarrierObj` at any invertible matrix `X`:
`HasGradientAt (augmentedBarrierObj Ydot F beta) (barrierObjGrad Ydot F beta X) X`. -/
theorem hasGradientAt_augmentedBarrierObj_of_det_ne_zero (Ydot F : Matrix r s ℝ) (beta : ℝ)
    {X : Matrix r r ℝ} (hX : X.det ≠ 0) :
    HasGradientAt (augmentedBarrierObj Ydot F beta) (barrierObjGrad Ydot F beta X) X := by
  have h := hasGradientAt_sub_const_mul_matrix beta (hasGradientAt_frobFitObj Ydot F X)
    (hasGradientAt_logBarrier_of_det_ne_zero hX)
  have hfn : (fun Y ↦ frobFitObj Ydot F Y - beta * logBarrier Y) =
      augmentedBarrierObj Ydot F beta := by
    ext Y
    exact (augmentedBarrierObj_def Ydot F beta Y).symm
  rw [hfn, ← barrierObjGrad_def] at h
  exact h

/-- Exact Frobenius gradient of `augmentedBarrierObj` whenever `(-X).PosDef`. -/
theorem hasGradientAt_augmentedBarrierObj_of_neg_posDef (Ydot F : Matrix r s ℝ) (beta : ℝ)
    {X : Matrix r r ℝ} (hX : (-X).PosDef) :
    HasGradientAt (augmentedBarrierObj Ydot F beta) (barrierObjGrad Ydot F beta X) X := by
  have hdet : X.det ≠ 0 := by
    intro h0
    have hneg0 : (-X).det = 0 := by rw [Matrix.det_neg, h0, mul_zero]
    exact hX.det_pos.ne' hneg0
  exact hasGradientAt_augmentedBarrierObj_of_det_ne_zero Ydot F beta hdet

end AugmentedBarrierObj

/-! ### 3. Gradient Descent Step, Decaying Schedule, Cone Preservation, and Descent -/

section BarrierGradientDescent

open scoped Matrix.Norms.Frobenius

private lemma exists_pos_strict_descent_along_dir {r : Type*} [Fintype r]
    {obj : Matrix r r ℝ → ℝ} {X G dir : Matrix r r ℝ}
    (hgrad : HasGradientAt obj G X) (hdir : 0 < ⟪G, dir⟫_ℝ) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) τ₁, obj (X - τ • dir) < obj X := by
  have hdir_ne : dir ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at hdir
    exact lt_irrefl 0 hdir
  have hnorm_pos : 0 < ‖dir‖ := norm_pos_iff.mpr hdir_ne
  let c : ℝ := ⟪G, dir⟫_ℝ / (2 * ‖dir‖)
  have hc : 0 < c := div_pos hdir (mul_pos two_pos hnorm_pos)
  have hlo := (hasGradientAt_iff_isLittleO.mp hgrad)
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hlo hc)
  refine ⟨δ / ‖dir‖, div_pos hδ_pos hnorm_pos, fun τ hτ ↦ ?_⟩
  have hnorm_diff : ‖(X - τ • dir) - X‖ = τ * ‖dir‖ := by
    rw [show (X - τ • dir) - X = -(τ • dir) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hτ.1.le]
  have hmem : X - τ • dir ∈ Metric.ball X δ := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm_diff]
    exact (lt_div_iff₀ hnorm_pos).mp hτ.2
  have hbound : ‖obj (X - τ • dir) - obj X - ⟪G, (X - τ • dir) - X⟫_ℝ‖ ≤
      c * ‖(X - τ • dir) - X‖ := hball hmem
  have hlin : ⟪G, (X - τ • dir) - X⟫_ℝ = -(τ * ⟪G, dir⟫_ℝ) := by
    rw [show (X - τ • dir) - X = -(τ • dir) by abel, inner_neg_right, real_inner_comm,
      Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm]
  rw [hlin, hnorm_diff, Real.norm_eq_abs, abs_le] at hbound
  have hmul_c : c * (τ * ‖dir‖) = τ * ⟪G, dir⟫_ℝ / 2 := by
    dsimp [c]
    field_simp [hnorm_pos.ne']
  have hpos_prod : 0 < τ * ⟪G, dir⟫_ℝ := mul_pos hτ.1 hdir
  linarith [hbound.2]

variable {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r]

/-- Gradient descent step `X^{k+1} = X^k - τ ∇ f_β(X^k)` for `augmentedBarrierObj`. -/
def barrierGDStep (Ydot F : Matrix r s ℝ) (beta tau : ℝ) (X : Matrix r r ℝ) : Matrix r r ℝ :=
  X - tau • barrierObjGrad Ydot F beta X

/-- Definitional unfolding of `barrierGDStep`. -/
theorem barrierGDStep_def (Ydot F : Matrix r s ℝ) (beta tau : ℝ) (X : Matrix r r ℝ) :
    barrierGDStep Ydot F beta tau X = X - tau • barrierObjGrad Ydot F beta X := by
  rfl

@[simp, grind =]
theorem barrierGDStep_zero_step (Ydot F : Matrix r s ℝ) (beta : ℝ) (X : Matrix r r ℝ) :
    barrierGDStep Ydot F beta 0 X = X := by
  simp [barrierGDStep_def]

/-- Symmetrized gradient descent step `X - τ * (∇ f_β(X) + ∇ f_β(X)ᵀ) / 2`, preserving
symmetry as well as negative definiteness. -/
def symBarrierGDStep (Ydot F : Matrix r s ℝ) (beta tau : ℝ) (X : Matrix r r ℝ) :
    Matrix r r ℝ :=
  X - tau • ((1 / 2 : ℝ) • (barrierObjGrad Ydot F beta X + (barrierObjGrad Ydot F beta X)ᵀ))

/-- Definitional unfolding of `symBarrierGDStep`. -/
theorem symBarrierGDStep_def (Ydot F : Matrix r s ℝ) (beta tau : ℝ) (X : Matrix r r ℝ) :
    symBarrierGDStep Ydot F beta tau X =
      X - tau •
        ((1 / 2 : ℝ) • (barrierObjGrad Ydot F beta X + (barrierObjGrad Ydot F beta X)ᵀ)) := by
  rfl

@[simp, grind =]
theorem symBarrierGDStep_zero_step (Ydot F : Matrix r s ℝ) (beta : ℝ) (X : Matrix r r ℝ) :
    symBarrierGDStep Ydot F beta 0 X = X := by
  simp [symBarrierGDStep_def]

/-- Symmetrized gradient descent steps `symBarrierGDStep` preserve matrix symmetry. -/
theorem symBarrierGDStep_isSymm_of_isSymm (Ydot F : Matrix r s ℝ) (beta tau : ℝ)
    {X : Matrix r r ℝ} (hX : X.IsSymm) :
    (symBarrierGDStep Ydot F beta tau X).IsSymm := by
  simp only [symBarrierGDStep_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_transpose, hX.eq, add_comm]

/-- Exponentially decaying barrier parameter schedule `β^k = σ^k β_0`. -/
def barrierDecayParam (beta0 sigma : ℝ) (k : ℕ) : ℝ :=
  sigma ^ k * beta0

/-- Definitional unfolding of `barrierDecayParam`. -/
theorem barrierDecayParam_def (beta0 sigma : ℝ) (k : ℕ) :
    barrierDecayParam beta0 sigma k = sigma ^ k * beta0 := by
  rfl

@[simp, grind =]
theorem barrierDecayParam_zero (beta0 sigma : ℝ) :
    barrierDecayParam beta0 sigma 0 = beta0 := by
  simp [barrierDecayParam_def]

@[simp, grind =]
theorem barrierDecayParam_succ (beta0 sigma : ℝ) (k : ℕ) :
    barrierDecayParam beta0 sigma (k + 1) = sigma * barrierDecayParam beta0 sigma k := by
  rw [barrierDecayParam_def, barrierDecayParam_def, pow_succ', mul_assoc]

@[simp, grind =]
theorem barrierDecayParam_one_right (beta0 : ℝ) (k : ℕ) :
    barrierDecayParam beta0 1 k = beta0 := by
  simp [barrierDecayParam_def]

/-- Strict positivity of `barrierDecayParam beta0 sigma k` when `0 < beta0` and `0 < sigma`. -/
theorem barrierDecayParam_pos {beta0 sigma : ℝ} (hb : 0 < beta0) (hs : 0 < sigma) (k : ℕ) :
    0 < barrierDecayParam beta0 sigma k :=
  mul_pos (pow_pos hs k) hb

/-- Nonnegativity of `barrierDecayParam beta0 sigma k` when `0 ≤ beta0` and `0 ≤ sigma`. -/
theorem barrierDecayParam_nonneg {beta0 sigma : ℝ} (hb : 0 ≤ beta0) (hs : 0 ≤ sigma) (k : ℕ) :
    0 ≤ barrierDecayParam beta0 sigma k :=
  mul_nonneg (pow_nonneg hs k) hb

/-- Convergence `β^k → 0` as `k → ∞` whenever `0 ≤ σ < 1`. -/
theorem tendsto_barrierDecayParam_zero (beta0 : ℝ) {sigma : ℝ} (hs0 : 0 ≤ sigma) (hs1 : sigma < 1) :
    Tendsto (barrierDecayParam beta0 sigma) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ sigma ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
  have hmul : Tendsto (fun k : ℕ ↦ sigma ^ k * beta0) atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow.mul_const beta0
  simpa only [funext (barrierDecayParam_def beta0 sigma)] using hmul

/-- Gradient descent iterate sequence `D_r^{k+1} = D_r^k - τ^k ∇ f_{β^k}(D_r^k)`
with decaying barrier schedule `β^k`. -/
def barrierGDIterate (Ydot F : Matrix r s ℝ) (beta0 sigma : ℝ) (tau : ℕ → ℝ)
    (X₀ : Matrix r r ℝ) : ℕ → Matrix r r ℝ :=
  Nat.rec X₀ fun k X ↦ barrierGDStep Ydot F (barrierDecayParam beta0 sigma k) (tau k) X

/-- Definitional unfolding of `barrierGDIterate`. -/
theorem barrierGDIterate_def (Ydot F : Matrix r s ℝ) (beta0 sigma : ℝ) (tau : ℕ → ℝ)
    (X₀ : Matrix r r ℝ) :
    barrierGDIterate Ydot F beta0 sigma tau X₀ =
      Nat.rec X₀ fun k X ↦ barrierGDStep Ydot F (barrierDecayParam beta0 sigma k) (tau k) X := by
  rfl

@[simp, grind =]
theorem barrierGDIterate_zero (Ydot F : Matrix r s ℝ) (beta0 sigma : ℝ) (tau : ℕ → ℝ)
    (X₀ : Matrix r r ℝ) :
    barrierGDIterate Ydot F beta0 sigma tau X₀ 0 = X₀ := by
  rfl

@[simp, grind =]
theorem barrierGDIterate_succ (Ydot F : Matrix r s ℝ) (beta0 sigma : ℝ) (tau : ℕ → ℝ)
    (X₀ : Matrix r r ℝ) (k : ℕ) :
    barrierGDIterate Ydot F beta0 sigma tau X₀ (k + 1) =
      barrierGDStep Ydot F (barrierDecayParam beta0 sigma k) (tau k)
        (barrierGDIterate Ydot F beta0 sigma tau X₀ k) := by
  rfl

/-- Any real square matrix `M` (not necessarily symmetric) whose quadratic form `v ⬝ᵥ M *ᵥ v`
is strictly positive on nonzero vectors has strictly positive determinant `0 < M.det`. -/
theorem det_pos_of_forall_dotProduct_mulVec_pos {M : Matrix r r ℝ}
    (hM : ∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v) :
    0 < M.det := by
  let γ : ℝ → Matrix r r ℝ := fun t ↦ (1 - t) • (1 : Matrix r r ℝ) + t • M
  have hcont : ContinuousOn (fun t : ℝ ↦ (γ t).det) (Set.Icc 0 1) := by
    have hγ : Continuous γ := by fun_prop
    exact (continuous_id.matrix_det.comp hγ).continuousOn
  have hne_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).det ≠ 0 := by
    intro t ht hdet
    have hmulVec_ne : ¬ Function.Injective (γ t).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact not_not.mpr hdet
    obtain ⟨u, v, huv_eq, huv_ne⟩ := Function.not_injective_iff.mp hmulVec_ne
    have hw_ne : u - v ≠ 0 := sub_ne_zero.mpr huv_ne
    have hquad_pos : 0 < (u - v) ⬝ᵥ (γ t) *ᵥ (u - v) := by
      have hvv : 0 < (u - v) ⬝ᵥ (u - v) := by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
        exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      have hMpos := hM (u - v) hw_ne
      simp only [γ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hvv
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hvv.le)
          (mul_pos ht0 hMpos)
    have hzero : (γ t) *ᵥ (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv_eq, sub_self]
    rw [hzero, dotProduct_zero] at hquad_pos
    exact lt_irrefl 0 hquad_pos
  by_contra hle
  rw [not_lt] at hle
  have hmem0 : (0 : ℝ) ∈ Set.Icc ((γ 1).det) ((γ 0).det) := by
    refine ⟨?_, ?_⟩
    · simpa [γ] using hle
    · simp [γ]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont hmem0
  exact hne_zero t ht ht0

private lemma exists_pos_forall_dotProduct_mulVec_pos_sub_smul {X G : Matrix r r ℝ}
    (hX : ∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-X) *ᵥ v) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ico (0 : ℝ) τ₀,
      (∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-(X - τ • G)) *ᵥ v) ∧
      0 < (-(X - τ • G)).det := by
  have hopen : IsOpen {M : Matrix r r ℝ | ∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ M *ᵥ v} := by
    simpa only [star_trivial, RCLike.re_to_real] using
      (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := r) (𝕜 := ℝ))
  have hcont : Continuous (fun τ : ℝ ↦ -(X - τ • G)) := by fun_prop
  have hnhds : {τ : ℝ | ∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-(X - τ • G)) *ᵥ v} ∈ 𝓝 (0 : ℝ) :=
    (hopen.preimage hcont).mem_nhds (by simpa using hX)
  obtain ⟨τ₀, hτ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨τ₀, hτ₀_pos, fun τ hτ ↦ ?_⟩
  have hmem : τ ∈ Metric.ball (0 : ℝ) τ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    exact hτ.2
  have hpos := hball hmem
  exact ⟨hpos, det_pos_of_forall_dotProduct_mulVec_pos hpos⟩

/-- For any matrix `X` satisfying `∀ v ≠ 0, 0 < v ⬝ᵥ (-X) *ᵥ v` (in particular, whenever
`(-X).PosDef`), small nonnegative gradient descent steps `barrierGDStep Ydot F beta τ X`
preserve both strict quadratic-form dissipativity and `0 < det(-·)`. -/
theorem exists_pos_forall_dotProduct_mulVec_pos_barrierGDStep
    (Ydot F : Matrix r s ℝ) (beta : ℝ) {X : Matrix r r ℝ}
    (hX : ∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-X) *ᵥ v) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ico (0 : ℝ) τ₀,
      (∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-(barrierGDStep Ydot F beta τ X)) *ᵥ v) ∧
      0 < (-(barrierGDStep Ydot F beta τ X)).det := by
  simpa only [barrierGDStep_def] using
    exists_pos_forall_dotProduct_mulVec_pos_sub_smul (G := barrierObjGrad Ydot F beta X) hX

/-- Strict descent and open-cone preservation for `barrierGDStep`: if `X` is strictly
dissipative (`∀ v ≠ 0, 0 < v ⬝ᵥ (-X) *ᵥ v`) and `barrierObjGrad Ydot F beta X ≠ 0`, then for all
sufficiently small `τ > 0`, `barrierGDStep Ydot F beta τ X` stays strictly dissipative with
positive `det(-·)` and strictly decreases `augmentedBarrierObj`. -/
theorem exists_pos_strict_descent_barrierGDStep
    (Ydot F : Matrix r s ℝ) (beta : ℝ) {X : Matrix r r ℝ}
    (hX : ∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-X) *ᵥ v)
    (hgrad_ne : barrierObjGrad Ydot F beta X ≠ 0) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) τ₁,
      (∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-(barrierGDStep Ydot F beta τ X)) *ᵥ v) ∧
      0 < (-(barrierGDStep Ydot F beta τ X)).det ∧
      augmentedBarrierObj Ydot F beta (barrierGDStep Ydot F beta τ X) <
        augmentedBarrierObj Ydot F beta X := by
  have hdet_pos : 0 < (-X).det := det_pos_of_forall_dotProduct_mulVec_pos hX
  have hdet_ne : X.det ≠ 0 := by
    intro h0
    have hneg0 : (-X).det = 0 := by rw [Matrix.det_neg, h0, mul_zero]
    exact hdet_pos.ne' hneg0
  have hgrad := hasGradientAt_augmentedBarrierObj_of_det_ne_zero Ydot F beta hdet_ne
  have hnorm_pos : 0 < ⟪barrierObjGrad Ydot F beta X, barrierObjGrad Ydot F beta X⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
  obtain ⟨τ₀, hτ₀, hcone⟩ := exists_pos_forall_dotProduct_mulVec_pos_barrierGDStep Ydot F beta hX
  obtain ⟨τ₂, hτ₂, hdesc⟩ := exists_pos_strict_descent_along_dir hgrad hnorm_pos
  refine ⟨min τ₀ τ₂, lt_min hτ₀ hτ₂, fun τ hτ ↦ ?_⟩
  have hcone_τ := hcone τ ⟨hτ.1.le, hτ.2.trans_le (min_le_left _ _)⟩
  have hdesc_τ := hdesc τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
  rw [barrierGDStep_def]
  exact ⟨by simpa only [barrierGDStep_def] using hcone_τ.1,
    by simpa only [barrierGDStep_def] using hcone_τ.2, hdesc_τ⟩

/-- Specialization of `exists_pos_strict_descent_barrierGDStep` starting from `(-X).PosDef`. -/
theorem exists_pos_strict_descent_barrierGDStep_of_neg_posDef
    (Ydot F : Matrix r s ℝ) (beta : ℝ) {X : Matrix r r ℝ}
    (hX : (-X).PosDef) (hgrad_ne : barrierObjGrad Ydot F beta X ≠ 0) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) τ₁,
      (∀ v : r → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (-(barrierGDStep Ydot F beta τ X)) *ᵥ v) ∧
      0 < (-(barrierGDStep Ydot F beta τ X)).det ∧
      augmentedBarrierObj Ydot F beta (barrierGDStep Ydot F beta τ X) <
        augmentedBarrierObj Ydot F beta X :=
  exists_pos_strict_descent_barrierGDStep Ydot F beta
    (fun v hv ↦ by simpa only [star_trivial] using hX.dotProduct_mulVec_pos hv) hgrad_ne

/-- When `(-X).PosDef` and `barrierObjGrad Ydot F beta X` is symmetric, small steps
`barrierGDStep Ydot F beta τ X` remain in the symmetric `PosDef` cone `{M | (-M).PosDef}`. -/
theorem exists_pos_neg_posDef_barrierGDStep_of_isSymm
    (Ydot F : Matrix r s ℝ) (beta : ℝ) {X : Matrix r r ℝ}
    (hX : (-X).PosDef) (hG : (barrierObjGrad Ydot F beta X).IsSymm) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ico (0 : ℝ) τ₀, (-(barrierGDStep Ydot F beta τ X)).PosDef := by
  obtain ⟨τ₀, hτ₀, hcone⟩ := exists_pos_forall_dotProduct_mulVec_pos_barrierGDStep Ydot F beta
    (fun v hv ↦ by simpa only [star_trivial] using hX.dotProduct_mulVec_pos hv)
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  have hsym_X : X.IsSymm := by
    have hnegX : (-X).IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
    rw [Matrix.IsSymm, Matrix.transpose_neg] at hnegX
    exact neg_inj.mp hnegX
  have hsym_step : (-(barrierGDStep Ydot F beta τ X)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, barrierGDStep_def, Matrix.IsSymm, Matrix.transpose_neg,
      Matrix.transpose_sub, Matrix.transpose_smul, hsym_X.eq, hG.eq]
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hsym_step fun v hv ↦ by
    simpa only [star_trivial] using (hcone τ hτ).1 v hv

/-- Symmetric-gradient strict descent and `PosDef` preservation for `barrierGDStep`. -/
theorem exists_pos_strict_descent_neg_posDef_barrierGDStep_of_isSymm
    (Ydot F : Matrix r s ℝ) (beta : ℝ) {X : Matrix r r ℝ}
    (hX : (-X).PosDef) (hG : (barrierObjGrad Ydot F beta X).IsSymm)
    (hgrad_ne : barrierObjGrad Ydot F beta X ≠ 0) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) τ₁,
      (-(barrierGDStep Ydot F beta τ X)).PosDef ∧
      augmentedBarrierObj Ydot F beta (barrierGDStep Ydot F beta τ X) <
        augmentedBarrierObj Ydot F beta X := by
  obtain ⟨τ₀, hτ₀, hpd⟩ := exists_pos_neg_posDef_barrierGDStep_of_isSymm Ydot F beta hX hG
  obtain ⟨τ₂, hτ₂, hdesc⟩ := exists_pos_strict_descent_barrierGDStep_of_neg_posDef
    Ydot F beta hX hgrad_ne
  refine ⟨min τ₀ τ₂, lt_min hτ₀ hτ₂, fun τ hτ ↦ ?_⟩
  exact ⟨hpd τ ⟨hτ.1.le, hτ.2.trans_le (min_le_left _ _)⟩,
    (hdesc τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩).2.2⟩

/-- For any `X` with `(-X).PosDef`, small symmetrized gradient steps `symBarrierGDStep` always
remain in the symmetric `PosDef` cone `{M | (-M).PosDef}`. -/
theorem exists_pos_neg_posDef_symBarrierGDStep
    (Ydot F : Matrix r s ℝ) (beta : ℝ) {X : Matrix r r ℝ} (hX : (-X).PosDef) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Set.Ico (0 : ℝ) τ₀,
      (-(symBarrierGDStep Ydot F beta τ X)).PosDef := by
  obtain ⟨τ₀, hτ₀, hcone⟩ := exists_pos_forall_dotProduct_mulVec_pos_sub_smul
    (G := (1 / 2 : ℝ) • (barrierObjGrad Ydot F beta X + (barrierObjGrad Ydot F beta X)ᵀ))
    (fun v hv ↦ by simpa only [star_trivial] using hX.dotProduct_mulVec_pos hv)
  refine ⟨τ₀, hτ₀, fun τ hτ ↦ ?_⟩
  have hsym_X : X.IsSymm := by
    have hnegX : (-X).IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.isHermitian
    rw [Matrix.IsSymm, Matrix.transpose_neg] at hnegX
    exact neg_inj.mp hnegX
  have hsym_step : (-(symBarrierGDStep Ydot F beta τ X)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact (symBarrierGDStep_isSymm_of_isSymm Ydot F beta τ hsym_X).neg
  exact Matrix.PosDef.of_dotProduct_mulVec_pos hsym_step fun v hv ↦ by
    simpa only [symBarrierGDStep_def, star_trivial] using (hcone τ hτ).1 v hv

/-- Strict descent and symmetric `PosDef` cone preservation for `symBarrierGDStep` whenever the
symmetric part `(1 / 2) • (G + Gᵀ)` of the gradient is nonzero. -/
theorem exists_pos_strict_descent_neg_posDef_symBarrierGDStep
    (Ydot F : Matrix r s ℝ) (beta : ℝ) {X : Matrix r r ℝ} (hX : (-X).PosDef)
    (hsym_ne : (1 / 2 : ℝ) • (barrierObjGrad Ydot F beta X +
      (barrierObjGrad Ydot F beta X)ᵀ) ≠ 0) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) τ₁,
      (-(symBarrierGDStep Ydot F beta τ X)).PosDef ∧
      augmentedBarrierObj Ydot F beta (symBarrierGDStep Ydot F beta τ X) <
        augmentedBarrierObj Ydot F beta X := by
  let G := barrierObjGrad Ydot F beta X
  let Gsym := (1 / 2 : ℝ) • (G + Gᵀ)
  let Gskew := (1 / 2 : ℝ) • (G - Gᵀ)
  have hG_split : G = Gsym + Gskew := by
    simp only [Gsym, Gskew]
    module
  have horth : ⟪Gskew, Gsym⟫_ℝ = 0 := by
    have hGt : Gskewᵀ = -Gskew := by
      simp only [Gskew, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
        ← smul_neg, neg_sub]
    have hHs : Gsymᵀ = Gsym := by
      simp only [Gsym, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
        add_comm]
    have h1 : ⟪Gskew, Gsym⟫_ℝ = -(Gskew * Gsym).trace := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, hGt, Matrix.neg_mul, Matrix.trace_neg]
    have h2 : ⟪Gskew, Gsym⟫_ℝ = (Gskew * Gsym).trace := by
      rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
        Matrix.conjTranspose_eq_transpose_of_trivial, hHs, Matrix.trace_mul_comm]
    linarith
  have hdir : 0 < ⟪G, Gsym⟫_ℝ := by
    have hsq : ⟪G, Gsym⟫_ℝ = ‖Gsym‖ ^ 2 := by
      rw [hG_split, inner_add_left, horth, add_zero, real_inner_self_eq_norm_sq]
    rw [hsq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hsym_ne)
  have hgrad := hasGradientAt_augmentedBarrierObj_of_neg_posDef Ydot F beta hX
  obtain ⟨τ₀, hτ₀, hpd⟩ := exists_pos_neg_posDef_symBarrierGDStep Ydot F beta hX
  obtain ⟨τ₂, hτ₂, hdesc⟩ := exists_pos_strict_descent_along_dir hgrad hdir
  refine ⟨min τ₀ τ₂, lt_min hτ₀ hτ₂, fun τ hτ ↦ ?_⟩
  have hstep_pd := hpd τ ⟨hτ.1.le, hτ.2.trans_le (min_le_left _ _)⟩
  rw [symBarrierGDStep_def] at hstep_pd ⊢
  exact ⟨hstep_pd, hdesc τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩⟩

end BarrierGradientDescent

end Papers.arxiv_2401_12138
