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

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Appendix A: Logarithmic Barrier Differential Calculus

Formalization of the logarithmic barrier `g(X) = \log(\det(-X))`, its extended-real form, spectral
characterization, and parity-free uniform differential calculus from Section 3.3 (`\eqref{eq:sdp}`)
and Appendix A (`\label{app1}`) of Yuwei Geng, Jasdeep Singh, Lili Ju, Boris Kramer, and Zhu Wang,
*Gradient Preserving Operator Inference: Data-Driven Reduced-Order Models for Equations with
Gradient Structure* (`arXiv:2401.12138`, `manuscript_R1.tex`).
The augmented barrier gradient descent scheme and `Fin 3` witnesses live in
`Papers.«arxiv-2401.12138».BarrierGradientDescent` and
`Papers.«arxiv-2401.12138».BarrierWitnesses`.

## Main declarations

- **Logarithmic barrier (`LogBarrier`)**: `Papers.«arxiv-2401.12138».logBarrier`,
  `Papers.«arxiv-2401.12138».logBarrier_def`,
  `Papers.«arxiv-2401.12138».logBarrier_eq_log_neg_one_pow_mul_det`,
  `Papers.«arxiv-2401.12138».neg_one_pow_mul_det_pos_of_neg_posDef`,
  `Papers.«arxiv-2401.12138».eigenvalues_neg_of_neg_posDef`,
  `Papers.«arxiv-2401.12138».neg_posDef_iff_eigenvalues_neg`,
  `Papers.«arxiv-2401.12138».logBarrier_eq_sum_log_neg_eigenvalues`,
  `Papers.«arxiv-2401.12138».logBarrier_eq_sum_log_neg_eig`,
  `Papers.«arxiv-2401.12138».strictConcaveOn_logBarrier_neg_posDef`,
  `Papers.«arxiv-2401.12138».logBarrierEReal`,
  `Papers.«arxiv-2401.12138».logBarrierEReal_def`,
  `Papers.«arxiv-2401.12138».logBarrierEReal_of_neg_posDef`,
  `Papers.«arxiv-2401.12138».logBarrierEReal_of_not_neg_posDef`,
  `Papers.«arxiv-2401.12138».logBarrierEReal_ne_top`,
  `Papers.«arxiv-2401.12138».logBarrierEReal_gt_bot_iff`,
  `Papers.«arxiv-2401.12138».logBarrierEReal_eq_bot_iff`,
  `Papers.«arxiv-2401.12138».upperSemicontinuous_logBarrierEReal`.
- **Parity-free differential calculus & erratum witness (`LogBarrierCalculus`)**:
  `Papers.«arxiv-2401.12138».det_neg_of_neg_posDef_of_odd`,
  `Papers.«arxiv-2401.12138».appendixA_odd_dim_det_neg_witness`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_logBarrier_op_of_det_ne_zero`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_logBarrier_op_of_neg_posDef`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_logBarrier_of_det_ne_zero`,
  `Papers.«arxiv-2401.12138».hasFDerivAt_logBarrier_of_neg_posDef`,
  `Papers.«arxiv-2401.12138».hasGradientAt_logBarrier_of_det_ne_zero`,
  `Papers.«arxiv-2401.12138».hasGradientAt_logBarrier_of_neg_posDef`,
  `Papers.«arxiv-2401.12138».hasGradientAt_log_neg_one_pow_mul_det_of_det_ne_zero`.

## Source correspondence

- `manuscript_R1.tex` (`arXiv:2401.12138`, strictly before
  `\end{document}`):
  - Section 3.3 (L724–740, `\eqref{eq:sdp}`): `logBarrier`, `logBarrierEReal`.
  - Appendix A (`\label{app1}`, L1833–1838): `logBarrier_eq_log_neg_one_pow_mul_det`,
    `neg_posDef_iff_eigenvalues_neg`, `logBarrier_eq_sum_log_neg_eigenvalues`,
    `logBarrier_eq_sum_log_neg_eig`.
  - Appendix A (`\label{app1}`, L1840–1861, `\eqref{eq:gradg}`): parity-free uniform calculus
    `hasFDerivAt_logBarrier*`, `hasGradientAt_logBarrier*`.

## Formalization notes

- **Odd-dimension logarithm domain (`manuscript_R1.tex`, L1840–1858, `arXiv:2401.12138`)**:
  Appendix A writes "Without loss of generality, we consider an even `r` here" at L1840 and
  differentiates `\log(\det(\mathbf{X}))` in L1843–1858. Whenever `r` is odd and `-X` is
  positive definite, `\det(X) < 0` lies outside the real logarithm domain `(0, \infty)` (see
  `Papers.«arxiv-2401.12138».det_neg_of_neg_posDef_of_odd` and
  `Papers.«arxiv-2401.12138».appendixA_odd_dim_det_neg_witness`). The gradient
  `\nabla g(X) = X^{-\intercal}` nonetheless holds uniformly for all `r` (even and odd) by
  differentiating `\log(\det(-X)) = \log((-1)^r \det(X))` directly
  (`Papers.«arxiv-2401.12138».hasGradientAt_logBarrier_of_det_ne_zero`).
- **Cofactor-expansion index typos (`manuscript_R1.tex`, L1849 and L1852, `arXiv:2401.12138`)**:
  L1849 writes `\det(\mathbf{X}) = \sum_{k=1}^s \mathbf{X}_{ik}\mathbf{C}_{ik}` and L1852 writes
  `\sum_{k=1}^s (\frac{\partial \mathbf{X}_{ik}}{\mathbf{X}_{ij}}\mathbf{C}_{ik} + ...)`, using
  `s` instead of the matrix dimension `r` and omitting `\partial` in the denominator of
  `\frac{\partial \mathbf{X}_{ik}}{\partial \mathbf{X}_{ij}}`.
-/

public section

noncomputable section

open Filter Topology
open scoped Matrix NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2401_12138

/-! ### 1. Logarithmic Barrier and Extended-Real Form -/

section LogBarrier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real logarithmic barrier `g(X) = \log(\det(-X))` for negative-definite matrices `X`,
evaluated via `Real.log (-X).det`. For valid domain guarantees, pair with `(-X).PosDef` or
`(-X).det ≠ 0`. -/
def logBarrier (X : Matrix ι ι ℝ) : ℝ :=
  Real.log (-X).det

/-- Definitional unfolding of `logBarrier`. -/
theorem logBarrier_def (X : Matrix ι ι ℝ) :
    logBarrier X = Real.log (-X).det := by
  rfl

/-- Determinant-sign form of the logarithmic barrier:
`logBarrier X = Real.log ((-1) ^ card ι * X.det)`. -/
theorem logBarrier_eq_log_neg_one_pow_mul_det (X : Matrix ι ι ℝ) :
    logBarrier X = Real.log ((-1 : ℝ) ^ Fintype.card ι * X.det) := by
  rw [logBarrier_def, Matrix.det_neg]

/-- Whenever `(-X).PosDef`, the signed determinant `(-1) ^ card ι * X.det` is strictly positive
for every finite dimension `card ι` (even or odd). -/
theorem neg_one_pow_mul_det_pos_of_neg_posDef {X : Matrix ι ι ℝ} (hX : (-X).PosDef) :
    0 < (-1 : ℝ) ^ Fintype.card ι * X.det := by
  rw [← Matrix.det_neg]
  exact hX.det_pos

/-- Every eigenvalue of a Hermitian matrix `X` with `(-X).PosDef` is strictly negative. -/
theorem eigenvalues_neg_of_neg_posDef {X : Matrix ι ι ℝ} (hX : (-X).PosDef)
    (hXherm : X.IsHermitian) (i : ι) :
    hXherm.eigenvalues i < 0 := by
  have hvec : (hXherm.eigenvectorBasis i : ι → ℝ) ≠ 0 := by
    intro h0
    have hnorm := hXherm.eigenvectorBasis.orthonormal.1 i
    have hzero : hXherm.eigenvectorBasis i = 0 := by
      ext j
      exact congrFun h0 j
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hpos := hX.dotProduct_mulVec_pos hvec
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg, neg_pos] at hpos
  have heig := hXherm.eigenvalues_eq i
  rw [RCLike.re_to_real, star_trivial] at heig
  linarith

/-- Spectral characterization of negative definiteness for Hermitian real matrices:
`(-X).PosDef` if and only if every eigenvalue of `X` is strictly negative. -/
theorem neg_posDef_iff_eigenvalues_neg {X : Matrix ι ι ℝ} (hXherm : X.IsHermitian) :
    (-X).PosDef ↔ ∀ i : ι, hXherm.eigenvalues i < 0 := by
  refine ⟨fun hX i ↦ eigenvalues_neg_of_neg_posDef hX hXherm i, fun hneg ↦ ?_⟩
  have hspec : X = (hXherm.eigenvectorUnitary : Matrix ι ι ℝ) *
      Matrix.diagonal (RCLike.ofReal ∘ hXherm.eigenvalues) *
      star (hXherm.eigenvectorUnitary : Matrix ι ι ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hXherm.spectral_theorem
  have hneg_eq : -X =
      (hXherm.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun i ↦ -hXherm.eigenvalues i) *
        star (hXherm.eigenvectorUnitary : Matrix ι ι ℝ) := by
    conv_lhs => rw [hspec, ← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 1
    rw [Matrix.diagonal_neg]
    rfl
  rw [hneg_eq,
    Matrix.IsUnit.posDef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hXherm.eigenvectorUnitary)),
    Matrix.posDef_diagonal_iff]
  exact fun i ↦ neg_pos.mpr (hneg i)

/-- Spectral representation of `logBarrier X` in terms of the eigenvalues of `-X`:
`logBarrier X = ∑ i, Real.log ((-X).isHermitian.eigenvalues i)`. -/
theorem logBarrier_eq_sum_log_neg_eigenvalues {X : Matrix ι ι ℝ} (hX : (-X).PosDef) :
    logBarrier X = ∑ i : ι, Real.log (hX.isHermitian.eigenvalues i) := by
  have hdet : (-X).det = ∏ i : ι, hX.isHermitian.eigenvalues i := by
    simpa using hX.isHermitian.det_eq_prod_eigenvalues
  rw [logBarrier_def, hdet, Real.log_prod fun i _ ↦ (hX.eigenvalues_pos i).ne']

/-- Spectral representation of `logBarrier X` in terms of the negative eigenvalues of `X` itself:
`logBarrier X = ∑ i, Real.log (-hXherm.eigenvalues i)` and
`∏ i, (-hXherm.eigenvalues i) = (-1) ^ card ι * X.det`. -/
theorem logBarrier_eq_sum_log_neg_eig {X : Matrix ι ι ℝ} (hX : (-X).PosDef)
    (hXherm : X.IsHermitian) :
    logBarrier X = ∑ i : ι, Real.log (-hXherm.eigenvalues i) ∧
      ∏ i : ι, (-hXherm.eigenvalues i) = (-1 : ℝ) ^ Fintype.card ι * X.det := by
  have hprod : ∏ i : ι, (-hXherm.eigenvalues i) = (-1 : ℝ) ^ Fintype.card ι * X.det := by
    have hdetX : X.det = ∏ i : ι, hXherm.eigenvalues i := by
      simpa using hXherm.det_eq_prod_eigenvalues
    rw [hdetX, Finset.prod_neg, Finset.card_univ]
  refine ⟨?_, hprod⟩
  have hne : ∀ i ∈ (Finset.univ : Finset ι), -hXherm.eigenvalues i ≠ 0 := fun i _ ↦
    (neg_pos.mpr (eigenvalues_neg_of_neg_posDef hX hXherm i)).ne'
  rw [logBarrier_eq_log_neg_one_pow_mul_det, ← hprod, Real.log_prod hne]

@[simp]
theorem logBarrier_neg_one : logBarrier (-(1 : Matrix ι ι ℝ)) = 0 := by
  simp [logBarrier_def]

/-- Logarithmic barrier value `∑ i, Real.log (d i)` on negative diagonal matrices
`Matrix.diagonal (-d)` with strictly positive entries `0 < d i`. -/
theorem logBarrier_neg_diagonal {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    logBarrier (Matrix.diagonal fun i ↦ -d i) = ∑ i : ι, Real.log (d i) := by
  rw [← Matrix.diagonal_neg, logBarrier_def, neg_neg, Matrix.det_diagonal,
    Real.log_prod fun i _ ↦ (hd i).ne']

@[simp, grind =]
theorem logBarrier_diagonal_of_neg {d : ι → ℝ} (hd : ∀ i, d i < 0) :
    logBarrier (Matrix.diagonal d) = ∑ i : ι, Real.log (-d i) := by
  rw [logBarrier_def, Matrix.diagonal_neg, Matrix.det_diagonal,
    Real.log_prod fun i _ ↦ (neg_pos.mpr (hd i)).ne']

/-- `logBarrier` is strictly concave on `{X : Matrix ι ι ℝ | (-X).PosDef}`. -/
theorem strictConcaveOn_logBarrier_neg_posDef :
    StrictConcaveOn ℝ {X : Matrix ι ι ℝ | (-X).PosDef} logBarrier := by
  have hconv : Convex ℝ {X : Matrix ι ι ℝ | (-X).PosDef} := by
    rw [convex_iff_forall_pos]
    intro A hA B hB a b ha hb _
    have hneg : -(a • A + b • B) = a • (-A) + b • (-B) := by module
    rw [Set.mem_ofPred_eq, hneg]
    exact (hA.smul ha).add (hB.smul hb)
  refine ⟨hconv, ?_⟩
  intro A hA B hB hne a b ha hb hab
  have hne_neg : (-A) ≠ (-B) := fun h ↦ hne (neg_inj.mp h)
  have hlt := Matrix.log_det_convex_combination_gt hA hB hne_neg ha hb hab
  have hcomb : -(a • A + b • B) = a • (-A) + b • (-B) := by module
  simpa only [logBarrier_def, smul_eq_mul, hcomb] using hlt

/-- Extended-real logarithmic barrier: equals `(logBarrier X : EReal)` when `(-X).PosDef`,
and `⊥` (`-∞`) otherwise. -/
def logBarrierEReal (X : Matrix ι ι ℝ) : EReal :=
  -Matrix.negLogDetEReal (-X)

/-- Definitional unfolding of `logBarrierEReal`. -/
theorem logBarrierEReal_def (X : Matrix ι ι ℝ) :
    logBarrierEReal X = -Matrix.negLogDetEReal (-X) := by
  rfl

@[simp, grind =]
theorem logBarrierEReal_of_neg_posDef {X : Matrix ι ι ℝ} (hX : (-X).PosDef) :
    logBarrierEReal X = (logBarrier X : EReal) := by
  rw [logBarrierEReal_def, Matrix.negLogDetEReal_of_posDef hX, ← EReal.coe_neg, neg_neg,
    logBarrier_def]

@[simp, grind =]
theorem logBarrierEReal_of_not_neg_posDef {X : Matrix ι ι ℝ} (hX : ¬ (-X).PosDef) :
    logBarrierEReal X = ⊥ := by
  rw [logBarrierEReal_def, Matrix.negLogDetEReal_of_not_posDef hX, EReal.neg_top]

@[simp]
theorem logBarrierEReal_ne_top (X : Matrix ι ι ℝ) : logBarrierEReal X ≠ ⊤ := by
  by_cases hX : (-X).PosDef
  · rw [logBarrierEReal_of_neg_posDef hX]
    exact EReal.coe_ne_top _
  · rw [logBarrierEReal_of_not_neg_posDef hX]
    exact bot_ne_top

theorem logBarrierEReal_gt_bot_iff (X : Matrix ι ι ℝ) :
    ⊥ < logBarrierEReal X ↔ (-X).PosDef := by
  by_cases hX : (-X).PosDef
  · rw [logBarrierEReal_of_neg_posDef hX]
    exact ⟨fun _ ↦ hX, fun _ ↦ EReal.bot_lt_coe _⟩
  · simp [hX]

theorem logBarrierEReal_eq_bot_iff (X : Matrix ι ι ℝ) :
    logBarrierEReal X = ⊥ ↔ ¬ (-X).PosDef := by
  by_cases hX : (-X).PosDef
  · rw [logBarrierEReal_of_neg_posDef hX]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_bot _), fun h ↦ absurd hX h⟩
  · simp [hX]

@[simp]
theorem logBarrierEReal_neg_one : logBarrierEReal (-(1 : Matrix ι ι ℝ)) = 0 := by
  have h1 : (-(-(1 : Matrix ι ι ℝ))).PosDef := by
    rw [neg_neg]
    exact (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  rw [logBarrierEReal_of_neg_posDef h1, logBarrier_neg_one, EReal.coe_zero]

/-- `logBarrierEReal` is globally upper semicontinuous on `Matrix ι ι ℝ`. -/
theorem upperSemicontinuous_logBarrierEReal :
    UpperSemicontinuous (logBarrierEReal : Matrix ι ι ℝ → EReal) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro y
  have hpre : (logBarrierEReal ⁻¹' Set.Ici y) =
      Neg.neg ⁻¹' ((Matrix.negLogDetEReal : Matrix ι ι ℝ → EReal) ⁻¹' Set.Iic (-y)) := by
    ext X
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic, logBarrierEReal_def]
    exact ⟨fun h ↦ by simpa using EReal.le_neg_of_le_neg h,
      fun h ↦ EReal.le_neg_of_le_neg h⟩
  rw [hpre]
  exact (Matrix.lowerSemicontinuous_negLogDetEReal.isClosed_preimage (-y)).preimage continuous_neg

end LogBarrier

/-! ### 2. Determinant Sign in Odd Dimensions and Uniform Gradient Calculus -/

section LogBarrierCalculus

private lemma matrix_inv_neg {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    (-X)⁻¹ = -X⁻¹ := by
  by_cases hX : IsUnit X.det
  · have hneg : IsUnit (-X).det := by
      rw [Matrix.det_neg]
      exact (IsUnit.pow _ (isUnit_one.neg)).mul hX
    refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv X hX]
  · have hneg : ¬ IsUnit (-X).det := by
      intro h
      apply hX
      rw [Matrix.det_neg] at h
      exact IsUnit.of_mul_eq_one ((-1 : ℝ) ^ Fintype.card ι * (h.unit⁻¹ : ℝ))
        (by
          have hu := h.unit.mul_inv
          have hu' : ((-1 : ℝ) ^ Fintype.card ι * X.det) * (h.unit⁻¹ : ℝ) = 1 := by
            simpa [h.unit_spec] using hu
          linear_combination hu')
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hneg, Matrix.nonsing_inv_apply_not_isUnit _ hX,
      neg_zero]

section FrobNormHelper

open scoped Matrix.Norms.Frobenius

private def frobNorm {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) : ℝ := ‖H‖

private lemma frobNorm_nonneg {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) : 0 ≤ frobNorm H :=
  norm_nonneg H

private lemma norm_apply_le_frobNorm {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (i j : ι) :
    ‖H i j‖ ≤ frobNorm H :=
  Matrix.norm_apply_le_frobenius_norm H i j

end FrobNormHelper

section OpNormHelper

open scoped Matrix.Norms.Operator

private def opNorm {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) : ℝ := ‖H‖

private lemma opNorm_le_card_mul_frobNorm {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) :
    opNorm H ≤ (Fintype.card ι : ℝ) * frobNorm H := by
  rw [opNorm, Matrix.linfty_opNorm_def]
  have hfnn : 0 ≤ (Fintype.card ι : ℝ) * frobNorm H :=
    mul_nonneg (Nat.cast_nonneg _) (frobNorm_nonneg H)
  have hsup : ((Finset.univ : Finset ι).sup fun i : ι ↦ ∑ j : ι, ‖H i j‖₊) ≤
      Real.toNNReal ((Fintype.card ι : ℝ) * frobNorm H) := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hfnn, NNReal.coe_sum]
    calc ∑ j : ι, (‖H i j‖₊ : ℝ) = ∑ j : ι, ‖H i j‖ := rfl
      _ ≤ ∑ _j : ι, frobNorm H := Finset.sum_le_sum fun j _ ↦ norm_apply_le_frobNorm H i j
      _ = (Fintype.card ι : ℝ) * frobNorm H := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsup_real : (((Finset.univ : Finset ι).sup fun i : ι ↦ ∑ j : ι, ‖H i j‖₊ : ℝ≥0) : ℝ) ≤
      (Real.toNNReal ((Fintype.card ι : ℝ) * frobNorm H) : ℝ) := by
    exact_mod_cast hsup
  rwa [Real.coe_toNNReal _ hfnn] at hsup_real

end OpNormHelper

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In any odd finite dimension, if `(-X).PosDef`, then `X.det < 0`, so `X.det ∉ Set.Ioi (0 : ℝ)`
(the domain of the real logarithm). -/
theorem det_neg_of_neg_posDef_of_odd (hodd : Odd (Fintype.card ι)) {X : Matrix ι ι ℝ}
    (hX : (-X).PosDef) :
    X.det < 0 ∧ X.det ∉ Set.Ioi (0 : ℝ) := by
  have hdet : (-X).det = -X.det := by
    rw [Matrix.det_neg, hodd.neg_one_pow, neg_one_mul]
  have hneg : X.det < 0 := by linarith [hX.det_pos]
  exact ⟨hneg, fun hmem ↦ (not_lt.mpr hmem.le) hneg⟩

/-- Concrete `Fin 3` odd-dimension witness: `X = Matrix.diagonal ![(-1 : ℝ), -2, -3]` satisfies
`(-X).PosDef` and `X.det = -6 < 0` (outside `Set.Ioi 0`), while `(-X).det = (-1)^3 * X.det = 6`
is strictly positive. -/
theorem appendixA_odd_dim_det_neg_witness :
    ∃ X : Matrix (Fin 3) (Fin 3) ℝ,
      Odd (Fintype.card (Fin 3)) ∧
      (-X).PosDef ∧
      X.det < 0 ∧
      X.det ∉ Set.Ioi (0 : ℝ) ∧
      0 < (-X).det ∧
      0 < (-1 : ℝ) ^ Fintype.card (Fin 3) * X.det := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(-1 : ℝ), -2, -3]
  have hXneg : -X = Matrix.diagonal ![(1 : ℝ), 2, 3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hpd : (-X).PosDef := by
    rw [hXneg, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hodd : Odd (Fintype.card (Fin 3)) := by
    rw [Fintype.card_fin]
    exact ⟨1, rfl⟩
  obtain ⟨hdet_neg, hnot_pos⟩ := det_neg_of_neg_posDef_of_odd hodd hpd
  exact ⟨X, hodd, hpd, hdet_neg, hnot_pos, hpd.det_pos, neg_one_pow_mul_det_pos_of_neg_posDef hpd⟩

section OperatorNorm

open scoped Matrix.Norms.Operator

/-- Uniform Fréchet derivative of `logBarrier` under `Matrix.Norms.Operator` at any invertible
matrix `X` (for all dimensions `ι`, even and odd). -/
theorem hasFDerivAt_logBarrier_op_of_det_ne_zero {X : Matrix ι ι ℝ} (hX : X.det ≠ 0) :
    HasFDerivAt (logBarrier : Matrix ι ι ℝ → ℝ)
      ((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) X⁻¹)) X := by
  have hneg_det : (-X).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hX
  have hlog := Matrix.hasFDerivAt_log_det_of_det_ne_zero hneg_det
  have hneg : HasFDerivAt (fun M : Matrix ι ι ℝ ↦ -M)
      (-ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) X := (hasFDerivAt_id X).neg
  refine (hlog.comp X hneg).congr_fderiv ?_
  ext H
  change (Matrix.traceLinearMap ι ℝ ℝ) ((-X)⁻¹ * (-H)) = (Matrix.traceLinearMap ι ℝ ℝ) (X⁻¹ * H)
  rw [matrix_inv_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- Uniform Fréchet derivative of `logBarrier` under `Matrix.Norms.Operator` whenever
`(-X).PosDef` (for all dimensions `ι`, even and odd). -/
theorem hasFDerivAt_logBarrier_op_of_neg_posDef {X : Matrix ι ι ℝ} (hX : (-X).PosDef) :
    HasFDerivAt (logBarrier : Matrix ι ι ℝ → ℝ)
      ((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) X⁻¹)) X := by
  have hdet : X.det ≠ 0 := by
    intro h0
    have hneg0 : (-X).det = 0 := by rw [Matrix.det_neg, h0, mul_zero]
    exact hX.det_pos.ne' hneg0
  exact hasFDerivAt_logBarrier_op_of_det_ne_zero hdet

private lemma logBarrier_isLittleO_ball_op {X : Matrix ι ι ℝ} (hX : X.det ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ M : Matrix ι ι ℝ, opNorm (M - X) < δ →
      ‖logBarrier M - logBarrier X - (X⁻¹ * (M - X)).trace‖ ≤ c * opNorm (M - X) := by
  have hiff := hasFDerivAt_iff_isLittleO.mp (hasFDerivAt_logBarrier_op_of_det_ne_zero hX)
  rw [Asymptotics.isLittleO_iff] at hiff
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hiff hc)
  refine ⟨δ, hδ_pos, fun M hM ↦ ?_⟩
  have hmem : M ∈ Metric.ball X δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hM
  have hbound : ‖logBarrier M - logBarrier X -
      ((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) X⁻¹)) (M - X)‖ ≤ c * ‖M - X‖ := hball hmem
  change ‖logBarrier M - logBarrier X - (X⁻¹ * (M - X)).trace‖ ≤ c * opNorm (M - X) at hbound
  exact hbound

end OperatorNorm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius

private lemma frobenius_real_inner_transpose_inv_eq_trace (X H : Matrix ι ι ℝ) :
    ⟪X⁻¹ᵀ, H⟫_ℝ = (X⁻¹ * H).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

private lemma logBarrier_bound_of_frob_ball {X : Matrix ι ι ℝ} (hX : X.det ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ ε > 0, ∀ M : Matrix ι ι ℝ, frobNorm (M - X) < ε →
      |logBarrier M - logBarrier X - (X⁻¹ * (M - X)).trace| ≤ c * frobNorm (M - X) := by
  let K : ℝ := max (Fintype.card ι : ℝ) 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcard_le : (Fintype.card ι : ℝ) ≤ K := le_max_left _ _
  obtain ⟨δ, hδ_pos, hball⟩ := logBarrier_isLittleO_ball_op hX (div_pos hc hKpos)
  refine ⟨δ / K, div_pos hδ_pos hKpos, fun M hM ↦ ?_⟩
  have hM_op : opNorm (M - X) < δ := by
    calc opNorm (M - X) ≤ (Fintype.card ι : ℝ) * frobNorm (M - X) :=
          opNorm_le_card_mul_frobNorm (M - X)
      _ ≤ K * frobNorm (M - X) := by gcongr; exact frobNorm_nonneg _
      _ < K * (δ / K) := mul_lt_mul_of_pos_left hM hKpos
      _ = δ := mul_div_cancel₀ _ hKpos.ne'
  calc |logBarrier M - logBarrier X - (X⁻¹ * (M - X)).trace|
      = ‖logBarrier M - logBarrier X - (X⁻¹ * (M - X)).trace‖ := (Real.norm_eq_abs _).symm
    _ ≤ (c / K) * opNorm (M - X) := hball M hM_op
    _ ≤ (c / K) * ((Fintype.card ι : ℝ) * frobNorm (M - X)) := by
        gcongr; exact opNorm_le_card_mul_frobNorm (M - X)
    _ ≤ (c / K) * (K * frobNorm (M - X)) := by gcongr; exact frobNorm_nonneg _
    _ = c * frobNorm (M - X) := by field_simp

/-- Uniform Fréchet derivative of `logBarrier` under `Matrix.Norms.Frobenius` at any invertible
matrix `X` (for all dimensions `ι`, even and odd). -/
theorem hasFDerivAt_logBarrier_of_det_ne_zero {X : Matrix ι ι ℝ} (hX : X.det ≠ 0) :
    HasFDerivAt (logBarrier : Matrix ι ι ℝ → ℝ)
      ((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) X⁻¹)) X := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨ε, hε, hbound⟩ := logBarrier_bound_of_frob_ball hX hc
  filter_upwards [Metric.ball_mem_nhds X hε] with M hM
  rw [Metric.mem_ball, dist_eq_norm] at hM
  change ‖logBarrier M - logBarrier X - (X⁻¹ * (M - X)).trace‖ ≤ c * ‖M - X‖
  rw [Real.norm_eq_abs]
  exact hbound M hM

/-- Uniform Fréchet derivative of `logBarrier` under `Matrix.Norms.Frobenius` whenever
`(-X).PosDef` (for all dimensions `ι`, even and odd). -/
theorem hasFDerivAt_logBarrier_of_neg_posDef {X : Matrix ι ι ℝ} (hX : (-X).PosDef) :
    HasFDerivAt (logBarrier : Matrix ι ι ℝ → ℝ)
      ((⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix ι ι ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) X⁻¹)) X := by
  have hdet : X.det ≠ 0 := by
    intro h0
    have hneg0 : (-X).det = 0 := by rw [Matrix.det_neg, h0, mul_zero]
    exact hX.det_pos.ne' hneg0
  exact hasFDerivAt_logBarrier_of_det_ne_zero hdet

/-- Uniform Frobenius gradient of `X ↦ Real.log (-X).det` at any invertible matrix `X`, equal to
`X⁻¹ᵀ` for all finite dimensions `ι` (even and odd). -/
theorem hasGradientAt_logBarrier_of_det_ne_zero {X : Matrix ι ι ℝ} (hX : X.det ≠ 0) :
    HasGradientAt (logBarrier : Matrix ι ι ℝ → ℝ) X⁻¹ᵀ X := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨ε, hε, hbound⟩ := logBarrier_bound_of_frob_ball hX hc
  filter_upwards [Metric.ball_mem_nhds X hε] with M hM
  rw [Metric.mem_ball, dist_eq_norm] at hM
  rw [frobenius_real_inner_transpose_inv_eq_trace, Real.norm_eq_abs]
  exact hbound M hM

/-- Uniform Frobenius gradient of `logBarrier` whenever `(-X).PosDef`, equal to `X⁻¹ᵀ` for all
finite dimensions `ι` (even and odd). -/
theorem hasGradientAt_logBarrier_of_neg_posDef {X : Matrix ι ι ℝ} (hX : (-X).PosDef) :
    HasGradientAt (logBarrier : Matrix ι ι ℝ → ℝ) X⁻¹ᵀ X := by
  have hdet : X.det ≠ 0 := by
    intro h0
    have hneg0 : (-X).det = 0 := by rw [Matrix.det_neg, h0, mul_zero]
    exact hX.det_pos.ne' hneg0
  exact hasGradientAt_logBarrier_of_det_ne_zero hdet

/-- Uniform Frobenius gradient of `M ↦ Real.log ((-1) ^ card ι * M.det)` at any invertible
matrix `X`, equal to `X⁻¹ᵀ` for both even and odd dimensions `card ι`. -/
theorem hasGradientAt_log_neg_one_pow_mul_det_of_det_ne_zero {X : Matrix ι ι ℝ}
    (hX : X.det ≠ 0) :
    HasGradientAt (fun M : Matrix ι ι ℝ ↦ Real.log ((-1 : ℝ) ^ Fintype.card ι * M.det))
      X⁻¹ᵀ X := by
  have heq : (fun M : Matrix ι ι ℝ ↦ Real.log ((-1 : ℝ) ^ Fintype.card ι * M.det)) =
      logBarrier := by
    funext M
    exact (logBarrier_eq_log_neg_one_pow_mul_det M).symm
  rw [heq]
  exact hasGradientAt_logBarrier_of_det_ne_zero hX

end FrobeniusNorm

end LogBarrierCalculus

end Papers.arxiv_2401_12138
