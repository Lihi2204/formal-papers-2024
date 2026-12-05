module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Statistics.Clustering.Standardization
public import Papers.arxiv_2402_10936.LeastSquaresHat

import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Sherman–Morrison Leave-One-Out Downdate and PCE PRESS Identity (`arXiv:2402.10936v1`)

Formalizes the closed-form leave-one-out (LOO) cross-validation error and Allen's PRESS identity
from Section 3.1 of J. C. García-Merino, C. Calvo-Jurado,
and E. García-Macías, *Sparse Polynomial Chaos Expansion for Universal Stochastic Kriging*
(`arXiv:2402.10936v1`, `aa_R_manuscript_clean.tex`, lines 232–240):

1. **Sherman–Morrison LOO downdate and Allen's PRESS identity**:
   `leaveOneOutDesign`, `leaveOneOutResponse`, rank-one Gram downdate, invertibility equivalence
   $\det(X_{-i}^{\mathsf{T}} X_{-i}) \ne 0 \iff h_i \ne 1$, Sherman–Morrison parameter downdate,
   Allen's PRESS residual identity $y_i - x_i^{\mathsf{T}} \hat{\beta}_{-i} = e_i / (1 - h_i)$,
   and exact agreement between `naiveLooError`, `looError`, `pceLooError`, and refit
   `pceOlsSurrogate` errors.
2. **Concrete $M = 2, k = 4$ Legendre witness**: full-column-rank design on the four corners
   `{±1}^2` with linear total-degree basis $\mathcal{A}^{2, 1}$ (`card = 3`), diagonal Gram matrix
   `(4, 12, 12)`, `trace(H) = 3`, uniform leverages `h_i = 3 / 4 < 1`, and exact LOO error
   `16 / 3 > 0` for `y = ![0, 0, 0, 1]`.

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* **Sherman–Morrison LOO & PRESS**: `leaveOneOutDesign`, `leaveOneOutDesign_def`,
  `leaveOneOutDesign_apply`, `leaveOneOutResponse`, `leaveOneOutResponse_def`,
  `leaveOneOutResponse_apply`, `gramMatrix_leaveOneOutDesign`,
  `transpose_leaveOneOutDesign_mulVec`, `isUnit_det_gramMatrix_leaveOneOutDesign_iff`,
  `multipleOlsEstimate_leaveOneOutDesign`, `looResidual_eq_div`,
  `totalSumSq`, `totalSumSq_def`, `totalSumSq_apply`, `totalSumSq_nonneg`,
  `totalSumSq_eq_centeredL2Norm_sq`, `totalSumSq_pos_iff`,
  `looError`, `looError_def`, `looError_apply`, `looError_nonneg`, `looError_eq_zero_iff`,
  `looError_eq_zero_iff_exists_mulVec`, `naiveLooError`, `naiveLooError_def`,
  `naiveLooError_apply`, `naiveLooError_nonneg`, `naiveLooError_eq_looError`, `pceLooError`,
  `pceLooError_def`, `pceLooError_apply`, `pceLooError_eq_looError`, `pceLooError_eq_naive`,
  `pceOlsSurrogate_succAbove_at_site`, `pceLooError_eq_surrogate_loo`.
* **Concrete witness**: `pceLoo_two_four_legendre_witness`.

## Source correspondence

* `aa_R_manuscript_clean.tex`, Section 3.1 (`\label{PCE_sec}`, lines 232–240):
  `leaveOneOutDesign`, `leaveOneOutResponse`, `gramMatrix_leaveOneOutDesign`,
  `isUnit_det_gramMatrix_leaveOneOutDesign_iff`, `multipleOlsEstimate_leaveOneOutDesign`,
  `looResidual_eq_div`, `naiveLooError_eq_looError`, `pceLooError`, `pceLooError_eq_naive`,
  `pceLooError_eq_surrogate_loo`, `pceLoo_two_four_legendre_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2402_10936

/-! ### 1. Sherman–Morrison Leave-One-Out Downdate and Allen's PRESS Identity -/

section LeaveOneOut

/-- Leave-one-out design matrix $X_{-i}$ obtained by deleting row `i` from `X`. -/
def leaveOneOutDesign {ι κ : Type*} (X : Matrix ι κ ℝ) (i : ι) :
    Matrix {j : ι // j ≠ i} κ ℝ :=
  X.submatrix Subtype.val id

/-- Definitional formula for `leaveOneOutDesign`. -/
theorem leaveOneOutDesign_def {ι κ : Type*} (X : Matrix ι κ ℝ) (i : ι) :
    leaveOneOutDesign X i = X.submatrix Subtype.val id := rfl

/-- Entrywise evaluation of `leaveOneOutDesign`. -/
@[simp, grind =]
theorem leaveOneOutDesign_apply {ι κ : Type*} (X : Matrix ι κ ℝ) (i : ι)
    (j : {j : ι // j ≠ i}) (k : κ) :
    leaveOneOutDesign X i j k = X j.1 k := rfl

/-- Leave-one-out response vector $y_{-i}$ obtained by removing the `i`-th observation. -/
def leaveOneOutResponse {ι : Type*} (y : ι → ℝ) (i : ι) : {j : ι // j ≠ i} → ℝ :=
  fun j ↦ y j.1

/-- Definitional formula for `leaveOneOutResponse`. -/
theorem leaveOneOutResponse_def {ι : Type*} (y : ι → ℝ) (i : ι) :
    leaveOneOutResponse y i = fun j ↦ y j.1 := rfl

/-- Pointwise evaluation of `leaveOneOutResponse`. -/
@[simp, grind =]
theorem leaveOneOutResponse_apply {ι : Type*} (y : ι → ℝ) (i : ι) (j : {j : ι // j ≠ i}) :
    leaveOneOutResponse y i j = y j.1 := rfl

section DowndateBasic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Rank-one Gram downdate identity:
$X_{-i}^{\mathsf{T}} X_{-i} = X^{\mathsf{T}} X - x_i x_i^{\mathsf{T}}$. -/
theorem gramMatrix_leaveOneOutDesign (X : Matrix ι κ ℝ) (i : ι) :
    gramMatrix (leaveOneOutDesign X i) =
      gramMatrix X + Matrix.vecMulVec (-(X.row i)) (X.row i) := by
  ext k l
  rw [gramMatrix_apply, Matrix.add_apply, gramMatrix_apply, Matrix.vecMulVec_apply,
    Pi.neg_apply, Matrix.row_apply, Matrix.row_apply]
  have hsub :
      (∑ j : {j : ι // j ≠ i}, leaveOneOutDesign X i j k * leaveOneOutDesign X i j l) =
        ∑ j ∈ Finset.univ.erase i, X j k * X j l := by
    have hcoe := Finset.sum_coe_sort (Finset.univ.erase i) (fun j ↦ X j k * X j l)
    let e : {j : ι // j ≠ i} ≃ {j : ι // j ∈ Finset.univ.erase i} :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
        invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← hcoe]
    exact Fintype.sum_equiv e _ _ fun j ↦ rfl
  rw [hsub, ← Finset.add_sum_erase Finset.univ (fun j : ι ↦ X j k * X j l) (Finset.mem_univ i)]
  ring

/-- Right-hand-side normal-equation downdate:
$X_{-i}^{\mathsf{T}} y_{-i} = X^{\mathsf{T}} y - y_i x_i$. -/
theorem transpose_leaveOneOutDesign_mulVec (X : Matrix ι κ ℝ) (y : ι → ℝ) (i : ι) :
    (leaveOneOutDesign X i)ᵀ *ᵥ leaveOneOutResponse y i = Xᵀ *ᵥ y - y i • X.row i := by
  ext k
  rw [Matrix.mulVec, dotProduct, Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Matrix.row_apply]
  have hsub :
      (∑ j : {j : ι // j ≠ i},
          (leaveOneOutDesign X i)ᵀ k j * leaveOneOutResponse y i j) =
        ∑ j ∈ Finset.univ.erase i, X j k * y j := by
    have hcoe := Finset.sum_coe_sort (Finset.univ.erase i) (fun j ↦ X j k * y j)
    let e : {j : ι // j ≠ i} ≃ {j : ι // j ∈ Finset.univ.erase i} :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
        invFun := fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← hcoe]
    exact Fintype.sum_equiv e _ _ fun j ↦ rfl
  rw [hsub, ← Finset.add_sum_erase Finset.univ (fun j : ι ↦ (Xᵀ) k j * y j) (Finset.mem_univ i)]
  simp only [Matrix.transpose_apply]
  ring

end DowndateBasic

section DowndateShermanMorrison

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Sherman–Morrison invertibility equivalence for the leave-one-out Gram matrix:
when `IsUnit (gramMatrix X).det`, `IsUnit (gramMatrix (leaveOneOutDesign X i)).det` holds if
and only if `leverage X i ≠ 1`. -/
theorem isUnit_det_gramMatrix_leaveOneOutDesign_iff {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (i : ι) :
    IsUnit (gramMatrix (leaveOneOutDesign X i)).det ↔ leverage X i ≠ 1 := by
  have hG : IsUnit (gramMatrix X) := (Matrix.isUnit_iff_isUnit_det _).mpr hX
  rw [← Matrix.isUnit_iff_isUnit_det, gramMatrix_leaveOneOutDesign,
    Matrix.isUnit_add_vecMulVec_iff (gramMatrix X) hG (-(X.row i)) (X.row i)]
  rw [Matrix.mulVec_neg, dotProduct_neg, ← sub_eq_add_neg, ← leverage_eq_quadForm,
    isUnit_iff_ne_zero, sub_ne_zero, ne_comm]

/-- **Sherman–Morrison LOO parameter downdate**: when `IsUnit (gramMatrix X).det` and
`leverage X i ≠ 1`, deleting observation `i` shifts `ProbabilityTheory.multipleOlsEstimate` by
$-\frac{e_i}{1 - h_i} (X^{\mathsf{T}} X)^{-1} x_i$. -/
theorem multipleOlsEstimate_leaveOneOutDesign {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) (y : ι → ℝ) {i : ι} (hle : leverage X i ≠ 1) :
    multipleOlsEstimate (leaveOneOutDesign X i) (leaveOneOutResponse y i) =
      multipleOlsEstimate X y -
        (multipleOlsResidual X y i / (1 - leverage X i)) • ((gramMatrix X)⁻¹ *ᵥ X.row i) := by
  have hG : IsUnit (gramMatrix X) := (Matrix.isUnit_iff_isUnit_det _).mpr hX
  have hdenom_ne : 1 - leverage X i ≠ 0 := sub_ne_zero.mpr hle.symm
  have hdenom : IsUnit (1 + X.row i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ (-(X.row i)))) := by
    rw [Matrix.mulVec_neg, dotProduct_neg, ← sub_eq_add_neg, ← leverage_eq_quadForm]
    exact isUnit_iff_ne_zero.mpr hdenom_ne
  have hinv := Matrix.inv_add_vecMulVec (gramMatrix X) hG (-(X.row i)) (X.row i) hdenom
  have hdenom_eq : 1 + X.row i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ (-(X.row i))) = 1 - leverage X i := by
    rw [Matrix.mulVec_neg, dotProduct_neg, ← sub_eq_add_neg, ← leverage_eq_quadForm]
  have hsym_inv : ((gramMatrix X)⁻¹)ᵀ = (gramMatrix X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  have hvecMul : X.row i ᵥ* (gramMatrix X)⁻¹ = (gramMatrix X)⁻¹ *ᵥ X.row i := by
    rw [← Matrix.mulVec_transpose, hsym_inv]
  set g : κ → ℝ := (gramMatrix X)⁻¹ *ᵥ X.row i
  have hinv' : (gramMatrix (leaveOneOutDesign X i))⁻¹ =
      (gramMatrix X)⁻¹ + (1 - leverage X i)⁻¹ • Matrix.vecMulVec g g := by
    rw [gramMatrix_leaveOneOutDesign, hinv, hdenom_eq, Ring.inverse_eq_inv', Matrix.mulVec_neg,
      hvecMul, Matrix.neg_vecMulVec, smul_neg, sub_neg_eq_add]
  have hgb : g ⬝ᵥ (Xᵀ *ᵥ y) = (X *ᵥ multipleOlsEstimate X y) i := by
    have hmul : g ⬝ᵥ (Xᵀ *ᵥ y) = X.row i ⬝ᵥ ((gramMatrix X)⁻¹ *ᵥ (Xᵀ *ᵥ y)) := by
      rw [show g = X.row i ᵥ* (gramMatrix X)⁻¹ from hvecMul.symm, ← Matrix.dotProduct_mulVec]
    rw [hmul, ← multipleOlsEstimate_def]
    rfl
  have hgr : g ⬝ᵥ X.row i = leverage X i := by
    rw [dotProduct_comm, leverage_eq_quadForm]
  have hdot : g ⬝ᵥ (Xᵀ *ᵥ y - y i • X.row i) =
      y i * (1 - leverage X i) - multipleOlsResidual X y i := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hgb, hgr, multipleOlsResidual_apply]
    ring
  rw [multipleOlsEstimate_def, hinv', transpose_leaveOneOutDesign_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, ← multipleOlsEstimate_def,
    Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot, op_smul_eq_smul, smul_smul]
  have hcoef : (1 - leverage X i)⁻¹ * (y i * (1 - leverage X i) - multipleOlsResidual X y i) =
      y i - multipleOlsResidual X y i / (1 - leverage X i) := by
    field_simp [hdenom_ne]
  rw [hcoef]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Allen's PRESS identity**: under `IsUnit (gramMatrix X).det` and `leverage X i ≠ 1`,
$y_i - x_i^{\mathsf{T}} \hat{\beta}_{-i} = \frac{e_i}{1 - h_i}$. -/
theorem looResidual_eq_div {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : ι → ℝ) {i : ι} (hle : leverage X i ≠ 1) :
    y i - X.row i ⬝ᵥ multipleOlsEstimate (leaveOneOutDesign X i) (leaveOneOutResponse y i) =
      multipleOlsResidual X y i / (1 - leverage X i) := by
  have hdenom_ne : 1 - leverage X i ≠ 0 := sub_ne_zero.mpr hle.symm
  rw [multipleOlsEstimate_leaveOneOutDesign hX y hle, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, ← leverage_eq_quadForm]
  have hfit : X.row i ⬝ᵥ multipleOlsEstimate X y = (X *ᵥ multipleOlsEstimate X y) i := rfl
  rw [hfit, ← sub_add, ← multipleOlsResidual_apply]
  field_simp [hdenom_ne]
  ring

end DowndateShermanMorrison

section LOOErrorDefs

variable {ι κ : Type*} [Fintype ι]

/-- Empirical total sum of squares $\sum_{i \in \iota} (y_i - \bar{y})^2$. -/
noncomputable def totalSumSq (y : ι → ℝ) : ℝ :=
  ∑ i : ι, (y i - sampleMean y) ^ 2

/-- Definitional formula for `totalSumSq`. -/
theorem totalSumSq_def (y : ι → ℝ) :
    totalSumSq y = ∑ i : ι, (y i - sampleMean y) ^ 2 := rfl

/-- Pointwise evaluation of `totalSumSq`. -/
@[simp, grind =]
theorem totalSumSq_apply (y : ι → ℝ) :
    totalSumSq y = ∑ i : ι, (y i - sampleMean y) ^ 2 := rfl

/-- Nonnegativity of `totalSumSq`. -/
theorem totalSumSq_nonneg (y : ι → ℝ) : 0 ≤ totalSumSq y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Bridge expressing `totalSumSq y` as `ProbabilityTheory.centeredL2Norm y ^ 2`. -/
theorem totalSumSq_eq_centeredL2Norm_sq (y : ι → ℝ) :
    totalSumSq y = centeredL2Norm y ^ 2 := by
  rw [totalSumSq_def, ← sum_sq_centerVec]
  rfl

/-- `0 < totalSumSq y` holds if and only if `y` takes at least two distinct values. -/
theorem totalSumSq_pos_iff (y : ι → ℝ) :
    0 < totalSumSq y ↔ ∃ i j : ι, y i ≠ y j := by
  rw [totalSumSq_eq_centeredL2Norm_sq, sq_pos_iff, centeredL2Norm_ne_zero_iff_exists_ne]

section LOOErrorFormula

variable [Fintype κ] [DecidableEq κ]

/-- Closed-form leave-one-out cross-validation error
$\epsilon_{\mathrm{LOO}} = \frac{\sum_{i \in \iota} (e_i / (1 - h_i))^2}{\sum_{i \in \iota}
(y_i - \bar{y})^2}$. -/
noncomputable def looError (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i : ι, (multipleOlsResidual X y i / (1 - leverage X i)) ^ 2) / totalSumSq y

/-- Definitional formula for `looError`. -/
theorem looError_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    looError X y =
      (∑ i : ι, (multipleOlsResidual X y i / (1 - leverage X i)) ^ 2) / totalSumSq y := rfl

/-- Pointwise evaluation of `looError`. -/
@[simp, grind =]
theorem looError_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    looError X y =
      (∑ i : ι, (multipleOlsResidual X y i / (1 - leverage X i)) ^ 2) / totalSumSq y := rfl

/-- Nonnegativity of `looError`. -/
theorem looError_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) : 0 ≤ looError X y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (totalSumSq_nonneg y)

/-- Vanishing criterion for `looError`: when `0 < totalSumSq y` and `∀ i, leverage X i ≠ 1`,
`looError X y = 0 ↔ ProbabilityTheory.multipleOlsResidual X y = 0`. -/
theorem looError_eq_zero_iff {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hy : 0 < totalSumSq y) (hle : ∀ i : ι, leverage X i ≠ 1) :
    looError X y = 0 ↔ multipleOlsResidual X y = 0 := by
  rw [looError_def, div_eq_zero_iff, or_iff_left hy.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, div_eq_zero_iff]
  constructor
  · intro h
    ext i
    exact (h i).resolve_right (sub_ne_zero.mpr (hle i).symm)
  · intro h i
    left
    exact congrFun h i

/-- Under full column rank `IsUnit (gramMatrix X).det`, `0 < totalSumSq y`, and
`∀ i, leverage X i ≠ 1`, `looError X y = 0` if and only if `y` lies in the column space of
`X`. -/
theorem looError_eq_zero_iff_exists_mulVec {X : Matrix ι κ ℝ}
    (hX : IsUnit (gramMatrix X).det) {y : ι → ℝ} (hy : 0 < totalSumSq y)
    (hle : ∀ i : ι, leverage X i ≠ 1) :
    looError X y = 0 ↔ ∃ a : κ → ℝ, X *ᵥ a = y := by
  rw [looError_eq_zero_iff hy hle]
  refine ⟨fun hres ↦ ⟨multipleOlsEstimate X y, ?_⟩, ?_⟩
  · ext i
    have hi := congrFun hres i
    rw [multipleOlsResidual_apply, Pi.zero_apply, sub_eq_zero] at hi
    exact hi.symm
  · rintro ⟨a, rfl⟩
    ext i
    rw [multipleOlsResidual_apply, multipleOlsEstimate_mulVec hX a, sub_self, Pi.zero_apply]

end LOOErrorFormula

section NaiveLOO

variable [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Naive (refit-$k$-times) leave-one-out empirical error
$\frac{\sum_{i \in \iota} (y_i - x_i^{\mathsf{T}} \hat{\beta}_{-i})^2}
{\sum_{i \in \iota} (y_i - \bar{y})^2}$. -/
noncomputable def naiveLooError (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  (∑ i : ι,
    (y i - X.row i ⬝ᵥ multipleOlsEstimate (leaveOneOutDesign X i) (leaveOneOutResponse y i)) ^ 2) /
    totalSumSq y

/-- Definitional formula for `naiveLooError`. -/
theorem naiveLooError_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    naiveLooError X y =
      (∑ i : ι,
        (y i -
          X.row i ⬝ᵥ multipleOlsEstimate (leaveOneOutDesign X i) (leaveOneOutResponse y i)) ^ 2) /
        totalSumSq y := rfl

/-- Pointwise evaluation of `naiveLooError`. -/
@[simp, grind =]
theorem naiveLooError_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    naiveLooError X y =
      (∑ i : ι,
        (y i -
          X.row i ⬝ᵥ multipleOlsEstimate (leaveOneOutDesign X i) (leaveOneOutResponse y i)) ^ 2) /
        totalSumSq y := rfl

/-- Nonnegativity of `naiveLooError`. -/
theorem naiveLooError_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) : 0 ≤ naiveLooError X y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (totalSumSq_nonneg y)

/-- **Exact equivalence between naive LOO refits and closed-form LOO error**: under
`IsUnit (gramMatrix X).det` and `∀ i, leverage X i ≠ 1`, `naiveLooError X y = looError X y`. -/
theorem naiveLooError_eq_looError {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : ι → ℝ) (hle : ∀ i : ι, leverage X i ≠ 1) :
    naiveLooError X y = looError X y := by
  rw [naiveLooError_def, looError_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [looResidual_eq_div hX y (hle i)]

end NaiveLOO

end LOOErrorDefs

section PCELOOBridge

/-- Closed-form PCE leave-one-out cross-validation error:
$$\epsilon_{\mathrm{LOO}} =
\frac{\sum_{i=1}^k \left(\frac{y_i - \mathcal{M}^{PC}(x^{(i)})}{1 - h_i}\right)^2}
{\sum_{i=1}^k (y_i - \hat{\mu}_y)^2}.$$ -/
noncomputable def pceLooError {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) : ℝ :=
  (∑ i : Fin k,
    ((y i - pceOlsSurrogate A Ψ pts y (pts i)) /
      (1 - leverage (pceInfoMatrix A Ψ pts) i)) ^ 2) / totalSumSq y

/-- Definitional formula for `pceLooError`. -/
theorem pceLooError_def {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) :
    pceLooError A Ψ pts y =
      (∑ i : Fin k,
        ((y i - pceOlsSurrogate A Ψ pts y (pts i)) /
          (1 - leverage (pceInfoMatrix A Ψ pts) i)) ^ 2) / totalSumSq y := rfl

/-- Pointwise evaluation of `pceLooError`. -/
@[simp, grind =]
theorem pceLooError_apply {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) :
    pceLooError A Ψ pts y =
      (∑ i : Fin k,
        ((y i - pceOlsSurrogate A Ψ pts y (pts i)) /
          (1 - leverage (pceInfoMatrix A Ψ pts) i)) ^ 2) / totalSumSq y := rfl

/-- `pceLooError` agrees unconditionally with `looError (pceInfoMatrix A Ψ pts) y`. -/
theorem pceLooError_eq_looError {M k : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin k → Fin M → ℝ)
    (y : Fin k → ℝ) :
    pceLooError A Ψ pts y = looError (pceInfoMatrix A Ψ pts) y := by
  rw [pceLooError_def, looError_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pceOlsSurrogate_at_site, ← multipleOlsResidual_apply]

/-- Direct bridge between closed-form PCE LOO error `pceLooError` and leave-one-out OLS refits
`naiveLooError (pceInfoMatrix A Ψ pts) y`. -/
theorem pceLooError_eq_naive {M k : ℕ} {A : Finset (Fin M → ℕ)}
    {Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ} {pts : Fin k → Fin M → ℝ}
    (hΨ : IsUnit (gramMatrix (pceInfoMatrix A Ψ pts)).det)
    (y : Fin k → ℝ) (hle : ∀ i : Fin k, leverage (pceInfoMatrix A Ψ pts) i ≠ 1) :
    pceLooError A Ψ pts y = naiveLooError (pceInfoMatrix A Ψ pts) y := by
  rw [pceLooError_eq_looError, naiveLooError_eq_looError hΨ y hle]

private theorem multipleOlsEstimate_submatrix_equiv {ι ι' κ : Type*} [Fintype ι] [Fintype ι']
    [Fintype κ] [DecidableEq κ] (e : ι' ≃ ι) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    multipleOlsEstimate (X.submatrix e id) (y ∘ e) = multipleOlsEstimate X y := by
  have hgram : gramMatrix (X.submatrix e id) = gramMatrix X := by
    ext k l
    simp only [gramMatrix_apply, Matrix.submatrix_apply, id_eq]
    exact e.sum_comp fun j ↦ X j k * X j l
  have hrhs : (X.submatrix e id)ᵀ *ᵥ (y ∘ e) = Xᵀ *ᵥ y := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Function.comp_apply]
    exact e.sum_comp fun j ↦ X j k * y j
  rw [multipleOlsEstimate_def, multipleOlsEstimate_def, hgram, hrhs]

/-- For `k = n + 1`, the leave-one-out PCE surrogate built on the remaining `n` design points
`pts ∘ i.succAbove` evaluated at the omitted site `pts i` equals the `i`-th leave-one-out
OLS linear prediction. -/
theorem pceOlsSurrogate_succAbove_at_site {M n : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (pts : Fin (n + 1) → Fin M → ℝ)
    (y : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    pceOlsSurrogate A Ψ (pts ∘ i.succAbove) (y ∘ i.succAbove) (pts i) =
      (pceInfoMatrix A Ψ pts).row i ⬝ᵥ
        multipleOlsEstimate (leaveOneOutDesign (pceInfoMatrix A Ψ pts) i)
          (leaveOneOutResponse y i) := by
  let f : Fin n → {j : Fin (n + 1) // j ≠ i} := fun j ↦ ⟨i.succAbove j, Fin.succAbove_ne i j⟩
  have hinj : Function.Injective f := fun a b h ↦
    Fin.succAbove_right_injective (congrArg Subtype.val h)
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp [Fintype.card_subtype_compl]⟩
  let e : Fin n ≃ {j : Fin (n + 1) // j ≠ i} := Equiv.ofBijective f hbij
  have hsub : pceInfoMatrix A Ψ (pts ∘ i.succAbove) =
      (leaveOneOutDesign (pceInfoMatrix A Ψ pts) i).submatrix e id := by
    ext j α
    rfl
  have hy : y ∘ i.succAbove = leaveOneOutResponse y i ∘ e := rfl
  rw [pceOlsSurrogate_def, hsub, hy, multipleOlsEstimate_submatrix_equiv e]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.row_apply, pceInfoMatrix_apply, mul_comm]

/-- Direct equality between `pceLooError` and the empirical leave-one-out error of the
leave-one-out PCE surrogates `pceOlsSurrogate A Ψ (pts ∘ i.succAbove) (y ∘ i.succAbove)`. -/
theorem pceLooError_eq_surrogate_loo {M n : ℕ} {A : Finset (Fin M → ℕ)}
    {Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ} {pts : Fin (n + 1) → Fin M → ℝ}
    (hΨ : IsUnit (gramMatrix (pceInfoMatrix A Ψ pts)).det)
    (y : Fin (n + 1) → ℝ) (hle : ∀ i : Fin (n + 1), leverage (pceInfoMatrix A Ψ pts) i ≠ 1) :
    pceLooError A Ψ pts y =
      (∑ i : Fin (n + 1),
        (y i - pceOlsSurrogate A Ψ (pts ∘ i.succAbove) (y ∘ i.succAbove) (pts i)) ^ 2) /
        totalSumSq y := by
  rw [pceLooError_eq_naive hΨ y hle, naiveLooError_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pceOlsSurrogate_succAbove_at_site]

end PCELOOBridge

end LeaveOneOut

/-! ### 2. Concrete `M = 2, k = 4` Legendre Witness -/

section ConcreteWitness

private lemma totalDegreeIndexSet_two_one_mem_iff (α : Fin 2 → ℕ) :
    α ∈ totalDegreeIndexSet 2 1 ↔
      α = ![0, 0] ∨ α = ![1, 0] ∨ α = ![0, 1] := by
  rw [mem_totalDegreeIndexSet_iff, multiDeg_def, Fin.sum_univ_two]
  constructor
  · intro h
    have h01 : α 0 = 0 ∨ α 0 = 1 := by omega
    rcases h01 with h0 | h0
    · have h1 : α 1 = 0 ∨ α 1 = 1 := by omega
      rcases h1 with h1 | h1
      · left; ext j; fin_cases j <;> simp [h0, h1]
      · right; right; ext j; fin_cases j <;> simp [h0, h1]
    · have h1 : α 1 = 0 := by omega
      right; left; ext j; fin_cases j <;> simp [h0, h1]
  · rintro (rfl | rfl | rfl) <;> norm_num

private noncomputable def twoOneEquiv :
    Fin 3 ≃ {α : Fin 2 → ℕ // α ∈ totalDegreeIndexSet 2 1} where
  toFun j := match j with
    | 0 => ⟨![0, 0], (totalDegreeIndexSet_two_one_mem_iff _).mpr (Or.inl rfl)⟩
    | 1 => ⟨![1, 0], (totalDegreeIndexSet_two_one_mem_iff _).mpr (Or.inr (Or.inl rfl))⟩
    | 2 => ⟨![0, 1], (totalDegreeIndexSet_two_one_mem_iff _).mpr (Or.inr (Or.inr rfl))⟩
  invFun α := if α.1 = ![0, 0] then 0 else if α.1 = ![1, 0] then 1 else 2
  left_inv j := by fin_cases j <;> simp [funext_iff]
  right_inv α := by
    have hmem := (totalDegreeIndexSet_two_one_mem_iff α.1).mp α.2
    rcases hmem with h | h | h <;> ext <;> simp [h, funext_iff]

private lemma pceInfoMatrix_two_four_eval (i : Fin 4) (j : Fin 3) :
    pceInfoMatrix (totalDegreeIndexSet 2 1) legendrePCEBasis
        ![![-1, -1], ![1, -1], ![-1, 1], ![1, 1]] i (twoOneEquiv j) =
      ![![1, -Real.sqrt 3, -Real.sqrt 3],
        ![1, Real.sqrt 3, -Real.sqrt 3],
        ![1, -Real.sqrt 3, Real.sqrt 3],
        ![1, Real.sqrt 3, Real.sqrt 3]] i j := by
  rw [pceInfoMatrix_apply, legendrePCEBasis_def, Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> simp [twoOneEquiv] <;> norm_num

/-- **Concrete $M = 2, k = 4$ Legendre PCE and LOO witness**:
on the four corners `![![-1, -1], ![1, -1], ![-1, 1], ![1, 1]]` of `[-1, 1]^2` with linear
total-degree index set `A = totalDegreeIndexSet 2 1` (`card = 3`) and `legendrePCEBasis`, the
information matrix `Ψ` has diagonal Gram matrix `(4, 12, 12)` and full column rank,
`Matrix.trace (hatMatrix Ψ) = 3`, every leverage equals `3 / 4 < 1`, and for `y = ![0, 0, 0, 1]`
we have exact `pceLooError = 16 / 3 > 0` matching `naiveLooError Ψ y`. -/
theorem pceLoo_two_four_legendre_witness :
    let pts : Fin 4 → Fin 2 → ℝ := ![![-1, -1], ![1, -1], ![-1, 1], ![1, 1]]
    let A : Finset (Fin 2 → ℕ) := totalDegreeIndexSet 2 1
    let Ψ := pceInfoMatrix A legendrePCEBasis pts
    let y : Fin 4 → ℝ := ![0, 0, 0, 1]
    A.card = 3 ∧
      gramMatrix Ψ = Matrix.diagonal (fun α : {α : Fin 2 → ℕ // α ∈ A} ↦
        if α.1 = ![0, 0] then (4 : ℝ) else 12) ∧
      IsUnit (gramMatrix Ψ).det ∧
      Function.Injective Ψ.mulVec ∧
      Matrix.trace (hatMatrix Ψ) = 3 ∧
      (∀ i : Fin 4, leverage Ψ i = 3 / 4 ∧ leverage Ψ i < 1) ∧
      pceLooError A legendrePCEBasis pts y = 16 / 3 ∧
      0 < pceLooError A legendrePCEBasis pts y ∧
      pceLooError A legendrePCEBasis pts y = naiveLooError Ψ y := by
  intro pts A Ψ y
  have hcard : A.card = 3 := by
    dsimp [A]; rw [card_totalDegreeIndexSet]; decide
  let d : {α : Fin 2 → ℕ // α ∈ A} → ℝ := fun α ↦ if α.1 = ![0, 0] then 4 else 12
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hgram : gramMatrix Ψ = Matrix.diagonal d := by
    ext α β
    obtain ⟨j₁, rfl⟩ := twoOneEquiv.surjective α
    obtain ⟨j₂, rfl⟩ := twoOneEquiv.surjective β
    rw [gramMatrix_apply, Fin.sum_univ_four]
    simp only [Ψ, A, pts, pceInfoMatrix_two_four_eval, Matrix.diagonal_apply,
      twoOneEquiv.apply_eq_iff_eq]
    fin_cases j₁ <;> fin_cases j₂ <;> simp [d, twoOneEquiv, funext_iff] <;> nlinarith [hsq3]
  have hd_ne : ∀ α, d α ≠ 0 := fun α ↦ by
    dsimp [d]; split_ifs <;> norm_num
  have hunit : IsUnit (gramMatrix Ψ).det := by
    rw [hgram, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun α _ ↦ hd_ne α
  have hinj : Function.Injective Ψ.mulVec :=
    (isUnit_det_gramMatrix_iff_injective Ψ).mp hunit
  have htrace : Matrix.trace (hatMatrix Ψ) = 3 := by
    rw [trace_hatMatrix hunit, Fintype.card_coe, hcard]; norm_num
  have hinv : (gramMatrix Ψ)⁻¹ = Matrix.diagonal (fun α ↦ (d α)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hgram, Matrix.diagonal_mul_diagonal]
    have h1 : (fun α ↦ d α * (d α)⁻¹) = fun _ ↦ (1 : ℝ) :=
      funext fun α ↦ mul_inv_cancel₀ (hd_ne α)
    rw [h1, Matrix.diagonal_one]
  have hlev : ∀ i : Fin 4, leverage Ψ i = 3 / 4 ∧ leverage Ψ i < 1 := by
    intro i
    have hval : leverage Ψ i = 3 / 4 := by
      rw [leverage_eq_quadForm, hinv, dotProduct]
      simp_rw [Matrix.mulVec_diagonal, Matrix.row_apply]
      rw [← twoOneEquiv.sum_comp (fun α ↦ Ψ i α * ((d α)⁻¹ * Ψ i α)), Fin.sum_univ_three]
      simp_rw [Ψ, A, pts, pceInfoMatrix_two_four_eval]
      fin_cases i <;> simp [d, twoOneEquiv, funext_iff] <;> nlinarith [hsq3]
    exact ⟨hval, by linarith⟩
  have hle_ne : ∀ i : Fin 4, leverage Ψ i ≠ 1 := fun i ↦ (hlev i).2.ne
  have hmean : sampleMean y = 1 / 4 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [y]
  have htss : totalSumSq y = 3 / 4 := by
    rw [totalSumSq_def, Fin.sum_univ_four, hmean]
    norm_num [y]
  have hest : ∀ j : Fin 3,
      multipleOlsEstimate Ψ y (twoOneEquiv j) =
        (d (twoOneEquiv j))⁻¹ * Ψ 3 (twoOneEquiv j) := fun j ↦ by
    rw [multipleOlsEstimate_apply, hinv, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    simp [Matrix.transpose_apply, y]
  have hfit : ∀ i : Fin 4,
      (Ψ *ᵥ multipleOlsEstimate Ψ y) i =
        (if i = 0 then -1 / 4 else if i = 1 then 1 / 4 else if i = 2 then 1 / 4 else 3 / 4) := by
    intro i
    rw [Matrix.mulVec, dotProduct,
      ← twoOneEquiv.sum_comp (fun α ↦ Ψ i α * multipleOlsEstimate Ψ y α), Fin.sum_univ_three]
    simp_rw [hest, Ψ, A, pts, pceInfoMatrix_two_four_eval]
    fin_cases i <;> simp [d, twoOneEquiv, funext_iff] <;> nlinarith [hsq3]
  have hloo_val : pceLooError A legendrePCEBasis pts y = 16 / 3 := by
    rw [pceLooError_eq_looError, looError_def, htss, Fin.sum_univ_four]
    have h0 := (hlev 0).1
    have h1 := (hlev 1).1
    have h2 := (hlev 2).1
    have h3 := (hlev 3).1
    have hf0 := hfit 0
    have hf1 := hfit 1
    have hf2 := hfit 2
    have hf3 := hfit 3
    simp only [multipleOlsResidual_apply]
    rw [show leverage Ψ 0 = 3 / 4 from h0, show leverage Ψ 1 = 3 / 4 from h1,
      show leverage Ψ 2 = 3 / 4 from h2, show leverage Ψ 3 = 3 / 4 from h3,
      hf0, hf1, hf2, hf3]
    norm_num [y]
  refine ⟨hcard, hgram, hunit, hinj, htrace, hlev, hloo_val, ?_, ?_⟩
  · rw [hloo_val]; norm_num
  · exact pceLooError_eq_naive hunit y hle_ne

end ConcreteWitness

end Papers.arxiv_2402_10936
