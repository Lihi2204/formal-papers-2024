module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-juan Tian, Abdselam Silem, "Cauchy
   matrix approach to novel extended semi-discrete KP-type systems", arXiv:2406.18101 (v1),
   https://arxiv.org/abs/2406.18101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ZPow

import PaperLib.LinearAlgebra.Charpoly.SylvesterResultant.Operator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Discrete Shifts, Matrix Calculus, and Sylvester–Cauchy Kernel Infrastructure

Foundational operators and lemmas for the generalized Cauchy matrix approach to semi-discrete
KP-type systems:

1. **Discrete lattice shifts** (`shiftN`, `shiftM`, `shiftNM`, `unshiftN`, `unshiftM`, `unshiftNM`)
   in the two discrete directions `(n, m) ∈ ℤ × ℤ`.
2. **Entrywise matrix and vector calculus** over `ℝ → ℂ` (matrix multiplication, vector-matrix
   products, outer products, matrix inverse, and determinant via Jacobi's formula), with public
   signatures free of matrix-norm typeclass instances.
3. **Matrix integer powers and `(1 + M)⁻¹` identities** alongside rank-one Sherman–Morrison
   vector/row-vector factorizations.
4. **Sylvester operator uniqueness and differentiation** for `K * M + M * L = r * sᵀ`, including
   equivalence of `IsCoprime K.charpoly (-L).charpoly` with disjointness of eigenvalues over `ℂ`
   and automatic differentiability of `M(x)` from differentiability of `r(x)` and `s(x)`.
5. **Auxiliary Cauchy vectors and scalar matrix** `cauchyAuxU` (`u^{(i)}`), `cauchyAuxW`
   (`w^{(j)}`), and `cauchyScalar` (`S^{(i,j)}`).

## Main declarations

* `shiftN`, `shiftM`, `shiftNM`, `unshiftN`, `unshiftM`, `unshiftNM`: lattice shift operators.
* `hasDerivAt_mulVec_entry`, `hasDerivAt_vecMul_entry`, `hasDerivAt_dotProduct`,
  `hasDerivAt_matrix_mul_entry`, `hasDerivAt_vecMulVec_entry`, `hasDerivAt_matrix_inv_entry`,
  `hasDerivAt_matrix_det`, `hasDerivAt_matrix_det_of_isUnit`: entrywise differentiation lemmas.
* `zpow_add_one_of_nonneg_or_isUnit`, `zpow_one_add_of_nonneg_or_isUnit`,
  `inv_one_add_mul_self_eq`, `trace_inv_one_add_mul_eq`, `rankOne_inv_mulVec_factor`,
  `rankOne_vecMul_inv_mul`, `inv_sub_inv_add_vecMulVec`: matrix `zpow` and rank-one identities.
* `sylvester_eq_zero`, `sylvester_unique`, `isCoprime_charpoly_neg_iff_disjoint_eigenvalues`,
  `sylvester_hasDerivAt`: Sylvester kernel lemmas.
* `cauchyAuxU`, `cauchyAuxW`, `cauchyScalar`: auxiliary vectors and scalar matrix entries.

## Source correspondence

Corresponds to Section 1 (Eq. (1.1) shift conventions) and Section 2
(Eq. (2.1), Eq. (2.3), Eq. (2.4)) of `arXiv:2406.18101v1`.
-/

public section

namespace Papers.arxiv_2406_18101

open Matrix

/-! ### 1. Discrete lattice shift operators -/

section LatticeShifts

variable {α : Type*}

/-- Forward shift in the first discrete variable `n ↦ n + 1` (denoted `\widetilde{f}`). -/
@[expose]
def shiftN (f : ℤ → ℤ → α) (n m : ℤ) : α :=
  f (n + 1) m

/-- Definitional expansion of `shiftN`. -/
theorem shiftN_def (f : ℤ → ℤ → α) : shiftN f = fun n m ↦ f (n + 1) m :=
  rfl

/-- Evaluation of `shiftN f` at `(n, m)`. -/
@[simp, grind =]
theorem shiftN_apply (f : ℤ → ℤ → α) (n m : ℤ) : shiftN f n m = f (n + 1) m :=
  rfl

/-- Forward shift in the second discrete variable `m ↦ m + 1` (denoted `\widehat{f}`). -/
@[expose]
def shiftM (f : ℤ → ℤ → α) (n m : ℤ) : α :=
  f n (m + 1)

/-- Definitional expansion of `shiftM`. -/
theorem shiftM_def (f : ℤ → ℤ → α) : shiftM f = fun n m ↦ f n (m + 1) :=
  rfl

/-- Evaluation of `shiftM f` at `(n, m)`. -/
@[simp, grind =]
theorem shiftM_apply (f : ℤ → ℤ → α) (n m : ℤ) : shiftM f n m = f n (m + 1) :=
  rfl

/-- Simultaneous forward shift `(n, m) ↦ (n + 1, m + 1)` (denoted `\widehat{\widetilde{f}}`). -/
@[expose]
def shiftNM (f : ℤ → ℤ → α) (n m : ℤ) : α :=
  f (n + 1) (m + 1)

/-- Definitional expansion of `shiftNM`. -/
theorem shiftNM_def (f : ℤ → ℤ → α) : shiftNM f = fun n m ↦ f (n + 1) (m + 1) :=
  rfl

/-- Evaluation of `shiftNM f` at `(n, m)`. -/
@[simp, grind =]
theorem shiftNM_apply (f : ℤ → ℤ → α) (n m : ℤ) : shiftNM f n m = f (n + 1) (m + 1) :=
  rfl

/-- Backward shift in the first discrete variable `n ↦ n - 1`. -/
@[expose]
def unshiftN (f : ℤ → ℤ → α) (n m : ℤ) : α :=
  f (n - 1) m

/-- Definitional expansion of `unshiftN`. -/
theorem unshiftN_def (f : ℤ → ℤ → α) : unshiftN f = fun n m ↦ f (n - 1) m :=
  rfl

/-- Evaluation of `unshiftN f` at `(n, m)`. -/
@[simp, grind =]
theorem unshiftN_apply (f : ℤ → ℤ → α) (n m : ℤ) : unshiftN f n m = f (n - 1) m :=
  rfl

/-- Backward shift in the second discrete variable `m ↦ m - 1`. -/
@[expose]
def unshiftM (f : ℤ → ℤ → α) (n m : ℤ) : α :=
  f n (m - 1)

/-- Definitional expansion of `unshiftM`. -/
theorem unshiftM_def (f : ℤ → ℤ → α) : unshiftM f = fun n m ↦ f n (m - 1) :=
  rfl

/-- Evaluation of `unshiftM f` at `(n, m)`. -/
@[simp, grind =]
theorem unshiftM_apply (f : ℤ → ℤ → α) (n m : ℤ) : unshiftM f n m = f n (m - 1) :=
  rfl

/-- Simultaneous backward shift `(n, m) ↦ (n - 1, m - 1)`. -/
@[expose]
def unshiftNM (f : ℤ → ℤ → α) (n m : ℤ) : α :=
  f (n - 1) (m - 1)

/-- Definitional expansion of `unshiftNM`. -/
theorem unshiftNM_def (f : ℤ → ℤ → α) : unshiftNM f = fun n m ↦ f (n - 1) (m - 1) :=
  rfl

/-- Evaluation of `unshiftNM f` at `(n, m)`. -/
@[simp, grind =]
theorem unshiftNM_apply (f : ℤ → ℤ → α) (n m : ℤ) : unshiftNM f n m = f (n - 1) (m - 1) :=
  rfl

/-- Commutativity of `shiftN` and `shiftM`. -/
theorem shiftN_shiftM (f : ℤ → ℤ → α) : shiftN (shiftM f) = shiftM (shiftN f) :=
  rfl

/-- Expressing `shiftNM` as `shiftM (shiftN f)`. -/
theorem shiftNM_eq_shiftM_shiftN (f : ℤ → ℤ → α) : shiftNM f = shiftM (shiftN f) :=
  rfl

/-- Expressing `shiftNM` as `shiftN (shiftM f)`. -/
theorem shiftNM_eq_shiftN_shiftM (f : ℤ → ℤ → α) : shiftNM f = shiftN (shiftM f) :=
  rfl

/-- `unshiftN` is a left inverse to `shiftN`. -/
@[simp]
theorem unshiftN_shiftN (f : ℤ → ℤ → α) : unshiftN (shiftN f) = f := by
  ext n m; simp [sub_add_cancel]

/-- `shiftN` is a left inverse to `unshiftN`. -/
@[simp]
theorem shiftN_unshiftN (f : ℤ → ℤ → α) : shiftN (unshiftN f) = f := by
  ext n m; simp

/-- `unshiftM` is a left inverse to `shiftM`. -/
@[simp]
theorem unshiftM_shiftM (f : ℤ → ℤ → α) : unshiftM (shiftM f) = f := by
  ext n m; simp [sub_add_cancel]

/-- `shiftM` is a left inverse to `unshiftM`. -/
@[simp]
theorem shiftM_unshiftM (f : ℤ → ℤ → α) : shiftM (unshiftM f) = f := by
  ext n m; simp

/-- `unshiftNM` is a left inverse to `shiftNM`. -/
@[simp]
theorem unshiftNM_shiftNM (f : ℤ → ℤ → α) : unshiftNM (shiftNM f) = f := by
  ext n m; simp [sub_add_cancel]

/-- `shiftNM` is a left inverse to `unshiftNM`. -/
@[simp]
theorem shiftNM_unshiftNM (f : ℤ → ℤ → α) : shiftNM (unshiftNM f) = f := by
  ext n m; simp

end LatticeShifts

/-! ### 2. Entrywise matrix and vector calculus over `ℝ → ℂ` -/

section EntrywiseCalculus

private theorem hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {f' : ι → ℂ} {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hf
    simp_rw [Finset.sum_insert ha]
    exact hf.1.add (ih hf.2)

/-- Product rule for dot products of differentiable vector curves `u, v : ℝ → (Fin N → ℂ)`. -/
theorem hasDerivAt_dotProduct {N : ℕ} {u u' : ℝ → Fin N → ℂ} {x : ℝ}
    (hu : ∀ i, HasDerivAt (fun t ↦ u t i) (u' x i) x)
    {v v' : ℝ → Fin N → ℂ} (hv : ∀ i, HasDerivAt (fun t ↦ v t i) (v' x i) x) :
    HasDerivAt (fun t ↦ u t ⬝ᵥ v t) (u' x ⬝ᵥ v x + u x ⬝ᵥ v' x) x := by
  simp_rw [dotProduct, ← Finset.sum_add_distrib]
  exact hasDerivAt_finset_sum Finset.univ fun i _ ↦ (hu i).mul (hv i)

/-- Product rule for matrix-vector products `(A t *ᵥ v t) i`. -/
theorem hasDerivAt_mulVec_entry {M N : ℕ} {A A' : ℝ → Matrix (Fin M) (Fin N) ℂ}
    {v v' : ℝ → Fin N → ℂ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' x i j) x)
    (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v' x j) x) (i : Fin M) :
    HasDerivAt (fun t ↦ (A t *ᵥ v t) i) ((A' x *ᵥ v x + A x *ᵥ v' x) i) x := by
  simp_rw [Pi.add_apply, mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact hasDerivAt_finset_sum Finset.univ fun j _ ↦ (hA i j).mul (hv j)

/-- Product rule for row-vector-matrix products `(w t ᵥ* A t) j`. -/
theorem hasDerivAt_vecMul_entry {M N : ℕ} {w w' : ℝ → Fin M → ℂ}
    {A A' : ℝ → Matrix (Fin M) (Fin N) ℂ} {x : ℝ}
    (hw : ∀ i, HasDerivAt (fun t ↦ w t i) (w' x i) x)
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' x i j) x) (j : Fin N) :
    HasDerivAt (fun t ↦ (w t ᵥ* A t) j) ((w' x ᵥ* A x + w x ᵥ* A' x) j) x := by
  simp_rw [Pi.add_apply, vecMul, dotProduct, ← Finset.sum_add_distrib]
  exact hasDerivAt_finset_sum Finset.univ fun i _ ↦ (hw i).mul (hA i j)

/-- Product rule for matrix products `(A t * B t) i j`. -/
theorem hasDerivAt_matrix_mul_entry {L M N : ℕ}
    {A A' : ℝ → Matrix (Fin L) (Fin M) ℂ} {B B' : ℝ → Matrix (Fin M) (Fin N) ℂ} {x : ℝ}
    (hA : ∀ i k, HasDerivAt (fun t ↦ A t i k) (A' x i k) x)
    (hB : ∀ k j, HasDerivAt (fun t ↦ B t k j) (B' x k j) x) (i : Fin L) (j : Fin N) :
    HasDerivAt (fun t ↦ (A t * B t) i j) ((A' x * B x + A x * B' x) i j) x := by
  simp_rw [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact hasDerivAt_finset_sum Finset.univ fun k _ ↦ (hA i k).mul (hB k j)

/-- Product rule for rank-one outer products `vecMulVec (u t) (v t) i j`. -/
theorem hasDerivAt_vecMulVec_entry {M N : ℕ} {u u' : ℝ → Fin M → ℂ}
    {v v' : ℝ → Fin N → ℂ} {x : ℝ}
    (hu : ∀ i, HasDerivAt (fun t ↦ u t i) (u' x i) x)
    (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v' x j) x) (i : Fin M) (j : Fin N) :
    HasDerivAt (fun t ↦ vecMulVec (u t) (v t) i j)
      (vecMulVec (u' x) (v x) i j + vecMulVec (u x) (v' x) i j) x := by
  simp_rw [vecMulVec_apply]
  exact (hu i).mul (hv j)

section NormedMatrixAux

open scoped Matrix.Norms.Operator

private noncomputable def rowsToMatrixCLM (N : ℕ) :
    (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  { (Matrix.ofLinearEquiv ℝ).toLinearMap with cont := continuous_id.matrixOf }

private theorem rowsToMatrixCLM_apply (N : ℕ) (M : Fin N → Fin N → ℂ) :
    rowsToMatrixCLM N M = Matrix.of M :=
  (congrFun (ContinuousLinearMap.coe_mk' (Matrix.ofLinearEquiv ℝ).toLinearMap
    continuous_id.matrixOf) M).trans rfl

private noncomputable def entryCLM {N : ℕ} (i j : Fin N) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨1, fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact norm_apply_le_linfty_opNorm A i j⟩

private theorem hasDerivAt_matrix_of_entrywise {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {M' : Matrix (Fin N) (Fin N) ℂ} {x : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) x) :
    HasDerivAt M M' x := by
  have hpi : HasDerivAt (fun t i j ↦ M t i j) (fun i j ↦ M' i j) x := by
    refine (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦
      (hM i j).hasFDerivAt).hasDerivAt.congr_deriv ?_
    ext i j; simp
  have hcomp := (rowsToMatrixCLM N).hasFDerivAt.comp_hasDerivAt x hpi
  have hfun : (⇑(rowsToMatrixCLM N) ∘ fun t i j ↦ M t i j) = M := by
    funext t; ext i j; rw [Function.comp_apply, rowsToMatrixCLM_apply, Matrix.of_apply]
  rw [hfun] at hcomp
  refine hcomp.congr_deriv ?_
  ext i j
  change (rowsToMatrixCLM N (fun a b ↦ M' a b)) i j = M' i j
  rw [rowsToMatrixCLM_apply, Matrix.of_apply]

/-- Derivative of the matrix inverse `(M t)⁻¹` entrywise at an invertible matrix `M x`:
`((M t)⁻¹)' = -(M x)⁻¹ * M' * (M x)⁻¹`. -/
theorem hasDerivAt_matrix_inv_entry {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {M' : Matrix (Fin N) (Fin N) ℂ} {x : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) x) (hU : IsUnit (M x))
    (i j : Fin N) :
    HasDerivAt (fun t ↦ (M t)⁻¹ i j) ((-(M x)⁻¹ * M' * (M x)⁻¹) i j) x := by
  have hMat := hasDerivAt_matrix_of_entrywise hM
  have hInv : HasDerivAt (fun t ↦ (M t)⁻¹) (-(M x)⁻¹ * M' * (M x)⁻¹) x := by
    have hri := (hasFDerivAt_ringInverse (𝕜 := ℝ) hU.unit).comp_hasDerivAt x hMat
    change HasDerivAt (fun t ↦ Ring.inverse (M t)) _ x at hri
    have hfun : (fun t ↦ Ring.inverse (M t)) = fun t ↦ (M t)⁻¹ := by
      funext t; exact (Matrix.nonsing_inv_eq_ringInverse (M t)).symm
    rw [hfun] at hri
    refine hri.congr_deriv ?_
    simp [Matrix.nonsing_inv_eq_ringInverse, ContinuousLinearMap.mulLeftRight_apply,
      Matrix.mul_assoc]
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt x hInv

/-- Jacobi's formula for the derivative of `(M t).det` at any matrix `M x`:
`((M t).det)' = ((M x).adjugate * M').trace`. -/
theorem hasDerivAt_matrix_det {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {M' : Matrix (Fin N) (Fin N) ℂ} {x : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) x) :
    HasDerivAt (fun t ↦ (M t).det) ((M x).adjugate * M').trace x := by
  have hMat := hasDerivAt_matrix_of_entrywise hM
  have hDet := (Matrix.differentiable_det (𝕜 := ℂ) (M x)).hasFDerivAt.restrictScalars ℝ
  have hComp := hDet.comp_hasDerivAt x hMat
  refine hComp.congr_deriv ?_
  change ((fderiv ℂ Matrix.det (M x)).restrictScalars ℝ) M' = ((M x).adjugate * M').trace
  exact Matrix.fderiv_det_apply_adjugate (M x) M'

/-- Jacobi's formula for the derivative of `(M t).det` at an invertible matrix `M x`:
`((M t).det)' = (M x).det * ((M x)⁻¹ * M').trace`. -/
theorem hasDerivAt_matrix_det_of_isUnit {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {M' : Matrix (Fin N) (Fin N) ℂ} {x : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) x) (hU : IsUnit (M x)) :
    HasDerivAt (fun t ↦ (M t).det) ((M x).det * ((M x)⁻¹ * M').trace) x := by
  have h := hasDerivAt_matrix_det hM
  rwa [Matrix.adjugate_eq_det_smul_of_mul_eq_one
    (Matrix.mul_nonsing_inv (M x) ((Matrix.isUnit_iff_isUnit_det (M x)).mp hU)),
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h

end NormedMatrixAux

end EntrywiseCalculus

/-! ### 3. Matrix `zpow`, `(1 + M)⁻¹`, and rank-one identities -/

section MatrixZPowAndRankOne

private theorem mulVec_vecMulVec_eq {M N : ℕ} (r : Fin M → ℂ) (s v : Fin N → ℂ) :
    vecMulVec r s *ᵥ v = (s ⬝ᵥ v) • r := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem vecMul_vecMulVec_eq {M N : ℕ} (w r : Fin M → ℂ) (s : Fin N → ℂ) :
    w ᵥ* vecMulVec r s = (w ⬝ᵥ r) • s := by
  ext j
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem dotProduct_smul_right {N : ℕ} (u : Fin N → ℂ) (c : ℂ) (v : Fin N → ℂ) :
    u ⬝ᵥ (c • v) = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For `i ≥ 0` or `IsUnit A`, `A ^ (i + 1) = A ^ i * A`. -/
theorem zpow_add_one_of_nonneg_or_isUnit {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {i : ℤ}
    (hi : 0 ≤ i ∨ IsUnit A) : A ^ (i + 1) = A ^ i * A := by
  rcases hi with hi | hA
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [← Int.natCast_succ, zpow_natCast, zpow_natCast, pow_succ]
  · exact Matrix.zpow_add_one ((Matrix.isUnit_iff_isUnit_det A).mp hA) i

/-- For `i ≥ 0` or `IsUnit A`, `A ^ (i + 1) = A * A ^ i`. -/
theorem zpow_one_add_of_nonneg_or_isUnit {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {i : ℤ}
    (hi : 0 ≤ i ∨ IsUnit A) : A ^ (i + 1) = A * A ^ i := by
  rw [zpow_add_one_of_nonneg_or_isUnit hi, (Matrix.Commute.zpow_self A i).eq]

/-- Commutation `(1 + M)⁻¹ * M = M * (1 + M)⁻¹` for invertible `1 + M`. -/
theorem inv_one_add_mul_self_eq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsUnit (1 + M)) : (1 + M)⁻¹ * M = M * (1 + M)⁻¹ := by
  have hcomm : Commute (1 + M) M := by simp [Commute, SemiconjBy, add_mul, mul_add]
  have hdet : IsUnit (1 + M).det := (Matrix.isUnit_iff_isUnit_det (1 + M)).mp hM
  calc (1 + M)⁻¹ * M
      = (1 + M)⁻¹ * (M * ((1 + M) * (1 + M)⁻¹)) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (1 + M)⁻¹ * (((1 + M) * M) * (1 + M)⁻¹) := by
        rw [← Matrix.mul_assoc M, ← hcomm.eq, Matrix.mul_assoc]
    _ = ((1 + M)⁻¹ * (1 + M)) * M * (1 + M)⁻¹ := by
        rw [← Matrix.mul_assoc (1 + M)⁻¹, ← Matrix.mul_assoc (1 + M)⁻¹]
    _ = M * (1 + M)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Trace identity `((1 + M)⁻¹ * C * M).trace = C.trace - (C * (1 + M)⁻¹).trace` when `1 + M`
is invertible. -/
theorem trace_inv_one_add_mul_eq {N : ℕ} {M C : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsUnit (1 + M)) :
    ((1 + M)⁻¹ * C * M).trace = C.trace - (C * (1 + M)⁻¹).trace := by
  have hdet : IsUnit (1 + M).det := (Matrix.isUnit_iff_isUnit_det (1 + M)).mp hM
  have h1 : M * (1 + M)⁻¹ = 1 - (1 + M)⁻¹ := by
    calc M * (1 + M)⁻¹
        = ((1 + M) - 1) * (1 + M)⁻¹ := by simp
      _ = (1 + M) * (1 + M)⁻¹ - 1 * (1 + M)⁻¹ := Matrix.sub_mul _ _ _
      _ = 1 - (1 + M)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  calc ((1 + M)⁻¹ * C * M).trace
      = (M * ((1 + M)⁻¹ * C)).trace := Matrix.trace_mul_comm ((1 + M)⁻¹ * C) M
    _ = ((M * (1 + M)⁻¹) * C).trace := by rw [Matrix.mul_assoc]
    _ = ((1 - (1 + M)⁻¹) * C).trace := by rw [h1]
    _ = (C - (1 + M)⁻¹ * C).trace := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = C.trace - ((1 + M)⁻¹ * C).trace := Matrix.trace_sub _ _
    _ = C.trace - (C * (1 + M)⁻¹).trace := by rw [Matrix.trace_mul_comm (1 + M)⁻¹ C]

/-- Rank-one inverse action on the update column vector `r`:
`(A + vecMulVec r s')⁻¹ *ᵥ r = (1 - (s' ᵥ* (A + vecMulVec r s')⁻¹) ⬝ᵥ r) • (A⁻¹ *ᵥ r)`. -/
theorem rankOne_inv_mulVec_factor {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {r s' : Fin N → ℂ}
    (hA : IsUnit A) (hB : IsUnit (A + vecMulVec r s')) :
    (A + vecMulVec r s')⁻¹ *ᵥ r =
      (1 - (s' ᵥ* (A + vecMulVec r s')⁻¹) ⬝ᵥ r) • (A⁻¹ *ᵥ r) := by
  let B := A + vecMulVec r s'
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hBr : B *ᵥ (A⁻¹ *ᵥ r) = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) • r := by
    calc B *ᵥ (A⁻¹ *ᵥ r)
        = A *ᵥ (A⁻¹ *ᵥ r) + vecMulVec r s' *ᵥ (A⁻¹ *ᵥ r) := Matrix.add_mulVec _ _ _
      _ = r + (s' ⬝ᵥ (A⁻¹ *ᵥ r)) • r := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mulVec,
          mulVec_vecMulVec_eq]
      _ = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) • r := by rw [add_smul, one_smul]
  have hAr : A⁻¹ *ᵥ r = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) • (B⁻¹ *ᵥ r) := by
    calc A⁻¹ *ᵥ r
        = B⁻¹ *ᵥ (B *ᵥ (A⁻¹ *ᵥ r)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hBdet, Matrix.one_mulVec]
      _ = B⁻¹ *ᵥ ((1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) • r) := by rw [hBr]
      _ = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) • (B⁻¹ *ᵥ r) := Matrix.mulVec_smul _ _ _
  have hdot : s' ⬝ᵥ (A⁻¹ *ᵥ r) = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) * ((s' ᵥ* B⁻¹) ⬝ᵥ r) := by
    calc s' ⬝ᵥ (A⁻¹ *ᵥ r)
        = s' ⬝ᵥ ((1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) • (B⁻¹ *ᵥ r)) := by
          conv_lhs => rw [hAr]
      _ = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) * (s' ⬝ᵥ (B⁻¹ *ᵥ r)) := dotProduct_smul_right _ _ _
      _ = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) * ((s' ᵥ* B⁻¹) ⬝ᵥ r) := by
        rw [Matrix.dotProduct_mulVec s' B⁻¹ r]
  have hprod : (1 - (s' ᵥ* B⁻¹) ⬝ᵥ r) * (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) = 1 := by
    calc (1 - (s' ᵥ* B⁻¹) ⬝ᵥ r) * (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r))
        = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) - (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) * ((s' ᵥ* B⁻¹) ⬝ᵥ r) := by ring
      _ = (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) - s' ⬝ᵥ (A⁻¹ *ᵥ r) := by rw [← hdot]
      _ = 1 := by ring
  calc B⁻¹ *ᵥ r
      = ((1 - (s' ᵥ* B⁻¹) ⬝ᵥ r) * (1 + s' ⬝ᵥ (A⁻¹ *ᵥ r))) • (B⁻¹ *ᵥ r) := by
        rw [hprod, one_smul]
    _ = (1 - (s' ᵥ* B⁻¹) ⬝ᵥ r) • ((1 + s' ⬝ᵥ (A⁻¹ *ᵥ r)) • (B⁻¹ *ᵥ r)) :=
        (smul_smul _ _ _).symm
    _ = (1 - (s' ᵥ* B⁻¹) ⬝ᵥ r) • (A⁻¹ *ᵥ r) := by rw [← hAr]

/-- Rank-one inverse action on the right by `A`:
`(s' ᵥ* (A + vecMulVec r s')⁻¹) ᵥ* A = (1 - (s' ᵥ* (A + vecMulVec r s')⁻¹) ⬝ᵥ r) • s'`. -/
theorem rankOne_vecMul_inv_mul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {r s' : Fin N → ℂ}
    (hB : IsUnit (A + vecMulVec r s')) :
    ((s' ᵥ* (A + vecMulVec r s')⁻¹) ᵥ* A) =
      (1 - (s' ᵥ* (A + vecMulVec r s')⁻¹) ⬝ᵥ r) • s' := by
  let B := A + vecMulVec r s'
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hAeq : A = B - vecMulVec r s' := (add_sub_cancel_right A (vecMulVec r s')).symm
  calc (s' ᵥ* B⁻¹) ᵥ* A
      = (s' ᵥ* B⁻¹) ᵥ* (B - vecMulVec r s') := by rw [hAeq]
    _ = (s' ᵥ* B⁻¹) ᵥ* B - (s' ᵥ* B⁻¹) ᵥ* vecMulVec r s' := Matrix.vecMul_sub _ _ _
    _ = s' - ((s' ᵥ* B⁻¹) ⬝ᵥ r) • s' := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hBdet, Matrix.vecMul_one,
        vecMul_vecMulVec_eq]
    _ = (1 - (s' ᵥ* B⁻¹) ⬝ᵥ r) • s' := by rw [sub_smul, one_smul]

/-- Rank-one inverse difference formula for `B = A + vecMulVec r s'`:
`A⁻¹ - B⁻¹ = vecMulVec (A⁻¹ *ᵥ r) (s' ᵥ* B⁻¹)`. -/
theorem inv_sub_inv_add_vecMulVec {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {r s' : Fin N → ℂ}
    (hA : IsUnit A) (hB : IsUnit (A + vecMulVec r s')) :
    A⁻¹ - (A + vecMulVec r s')⁻¹ = vecMulVec (A⁻¹ *ᵥ r) (s' ᵥ* (A + vecMulVec r s')⁻¹) := by
  let B := A + vecMulVec r s'
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  calc A⁻¹ - B⁻¹
      = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hBdet, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = A⁻¹ * vecMulVec r s' * B⁻¹ := by
        rw [show B - A = vecMulVec r s' from add_sub_cancel_left A (vecMulVec r s')]
    _ = vecMulVec (A⁻¹ *ᵥ r) (s' ᵥ* B⁻¹) := by
        rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

end MatrixZPowAndRankOne

/-! ### 4. Sylvester operator uniqueness and differentiation -/

section Sylvester

/-- If `IsCoprime K.charpoly (-L).charpoly`, then `K * X + X * L = 0` implies `X = 0`. -/
theorem sylvester_eq_zero {N : ℕ} {K L X : Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hX : K * X + X * L = 0) : X = 0 := by
  have hbij := (Matrix.bijective_sylvesterMap_iff_isCoprime_charpoly K (-L)).mpr hKL
  apply hbij.injective
  rw [Matrix.sylvesterMap_apply, Matrix.mul_neg, sub_neg_eq_add, hX, map_zero]

/-- If `IsCoprime K.charpoly (-L).charpoly` and `K * X + X * L = K * Y + Y * L`, then `X = Y`. -/
theorem sylvester_unique {N : ℕ} {K L X Y : Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hXY : K * X + X * L = K * Y + Y * L) :
    X = Y := by
  refine sub_eq_zero.mp (sylvester_eq_zero hKL ?_)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, hXY, sub_self]

/-- Over `ℂ`, `IsCoprime K.charpoly (-L).charpoly` holds if and only if `K` and `-L` share no
eigenvalues (`\mathcal{E}(K) \cap \mathcal{E}(-L) = \varnothing`). -/
theorem isCoprime_charpoly_neg_iff_disjoint_eigenvalues {N : ℕ}
    (K L : Matrix (Fin N) (Fin N) ℂ) :
    IsCoprime K.charpoly (-L).charpoly ↔
      ∀ μ : ℂ, ¬ (Module.End.HasEigenvalue K.mulVecLin μ ∧
        Module.End.HasEigenvalue (-L).mulVecLin μ) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ K.charpoly (-L).charpoly]
  refine forall_congr' fun μ ↦ ?_
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    Matrix.charpoly_mulVecLin, Matrix.charpoly_mulVecLin, Polynomial.IsRoot.def,
    Polynomial.IsRoot.def]
  simp only [Polynomial.coe_aeval_eq_eval]
  tauto

private noncomputable def sylvesterLinearEquiv {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (hKL : IsCoprime K.charpoly (-L).charpoly) :
    Matrix (Fin N) (Fin N) ℂ ≃ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (LinearEquiv.ofBijective (K.sylvesterMap (-L))
    ((Matrix.bijective_sylvesterMap_iff_isCoprime_charpoly K (-L)).mpr hKL)).restrictScalars ℝ

/-- **Sylvester differentiation theorem**: if `K, L` have disjoint spectra (`IsCoprime K.charpoly
(-L).charpoly`), `M : ℝ → Matrix (Fin N) (Fin N) ℂ` satisfies `K * M t + M t * L = R t` for all `t`,
and `R` has entrywise derivative `R'` at `x`, then `M` is entrywise differentiable at `x` with
derivative `M'` solving `K * M' + M' * L = R'`. -/
theorem sylvester_hasDerivAt {N : ℕ} {K L M' : Matrix (Fin N) (Fin N) ℂ}
    {M R : ℝ → Matrix (Fin N) (Fin N) ℂ} {R' : Matrix (Fin N) (Fin N) ℂ} {x : ℝ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ t, K * M t + M t * L = R t)
    (hR : ∀ i j, HasDerivAt (fun t ↦ R t i j) (R' i j) x)
    (hM' : K * M' + M' * L = R') (i j : Fin N) :
    HasDerivAt (fun t ↦ M t i j) (M' i j) x := by
  open scoped Matrix.Norms.Operator in
  have hRmat : HasDerivAt R R' x := hasDerivAt_matrix_of_entrywise hR
  let e := sylvesterLinearEquiv K L hKL
  let eInv : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { e.symm.toLinearMap with
      cont := e.symm.toLinearMap.continuous_of_finiteDimensional }
  have hcomp : HasDerivAt (fun t ↦ eInv (R t)) (eInv R') x :=
    eInv.hasFDerivAt.comp_hasDerivAt x hRmat
  have he (X : Matrix (Fin N) (Fin N) ℂ) : e X = K * X + X * L := by
    change (K.sylvesterMap (-L)) X = K * X + X * L
    rw [Matrix.sylvesterMap_apply, Matrix.mul_neg, sub_neg_eq_add]
  have heqM : (fun t ↦ eInv (R t)) = M := by
    funext t
    apply e.injective
    change e (e.symm (R t)) = e (M t)
    rw [e.apply_symm_apply, he, hSylv t]
  have heqM' : eInv R' = M' := by
    apply e.injective
    change e (e.symm R') = e M'
    rw [e.apply_symm_apply, he, hM']
  rw [heqM, heqM'] at hcomp
  exact (entryCLM i j).hasFDerivAt.comp_hasDerivAt x hcomp

end Sylvester

/-! ### 5. Auxiliary Cauchy vectors and scalar matrix -/

section CauchyDefinitions

/-- Column auxiliary vector `u^{(i)} = (I + M)^{-1} K^i r`. -/
@[expose]
noncomputable def cauchyAuxU {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r : ℤ → ℤ → ℝ → Fin N → ℂ)
    (i n m : ℤ) (x : ℝ) : Fin N → ℂ :=
  (1 + M n m x)⁻¹ *ᵥ (K ^ i *ᵥ r n m x)

/-- Definitional expansion of `cauchyAuxU`. -/
theorem cauchyAuxU_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r : ℤ → ℤ → ℝ → Fin N → ℂ)
    (i n m : ℤ) (x : ℝ) :
    cauchyAuxU K M r i n m x = (1 + M n m x)⁻¹ *ᵥ (K ^ i *ᵥ r n m x) :=
  rfl

/-- Row auxiliary vector `w^{(j)} = s^T L^j (I + M)^{-1}`. -/
@[expose]
noncomputable def cauchyAuxW {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (j n m : ℤ) (x : ℝ) : Fin N → ℂ :=
  (s n m x ᵥ* L ^ j) ᵥ* (1 + M n m x)⁻¹

/-- Definitional expansion of `cauchyAuxW`. -/
theorem cauchyAuxW_def {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (j n m : ℤ) (x : ℝ) :
    cauchyAuxW L M s j n m x = (s n m x ᵥ* L ^ j) ᵥ* (1 + M n m x)⁻¹ :=
  rfl

/-- Scalar Cauchy matrix entry `S^{(i,j)} = s^T L^j (I + M)^{-1} K^i r`. -/
@[expose]
noncomputable def cauchyScalar {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (i j n m : ℤ) (x : ℝ) : ℂ :=
  (s n m x ᵥ* L ^ j) ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ (K ^ i *ᵥ r n m x))

/-- Definitional expansion of `cauchyScalar`. -/
theorem cauchyScalar_def {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (i j n m : ℤ) (x : ℝ) :
    cauchyScalar K L M r s i j n m x =
      (s n m x ᵥ* L ^ j) ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ (K ^ i *ᵥ r n m x)) :=
  rfl

/-- Expressing `S^{(i,j)}` via `u^{(i)}`: `S^{(i,j)} = s^T L^j u^{(i)}`. -/
theorem cauchyScalar_eq_dotProduct_auxU {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (i j n m : ℤ) (x : ℝ) :
    cauchyScalar K L M r s i j n m x = (s n m x ᵥ* L ^ j) ⬝ᵥ cauchyAuxU K M r i n m x :=
  rfl

/-- Expressing `S^{(i,j)}` via `w^{(j)}`: `S^{(i,j)} = w^{(j)} K^i r`. -/
theorem cauchyScalar_eq_auxW_dotProduct {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (i j n m : ℤ) (x : ℝ) :
    cauchyScalar K L M r s i j n m x = cauchyAuxW L M s j n m x ⬝ᵥ (K ^ i *ᵥ r n m x) := by
  rw [cauchyScalar_def, cauchyAuxW_def, Matrix.dotProduct_mulVec]

/-- For `i = 0`, `S^{(0,j)} = w^{(j)} r`. -/
theorem cauchyScalar_zero_left {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (j n m : ℤ) (x : ℝ) :
    cauchyScalar K L M r s 0 j n m x = cauchyAuxW L M s j n m x ⬝ᵥ r n m x := by
  rw [cauchyScalar_eq_auxW_dotProduct, zpow_zero, Matrix.one_mulVec]

/-- For `j = 0`, `S^{(i,0)} = s^T u^{(i)}`. -/
theorem cauchyScalar_zero_right {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (i n m : ℤ) (x : ℝ) :
    cauchyScalar K L M r s i 0 n m x = s n m x ⬝ᵥ cauchyAuxU K M r i n m x := by
  rw [cauchyScalar_eq_dotProduct_auxU, zpow_zero, Matrix.vecMul_one]

/-- Left multiplication of `u^{(i)}` by `1 + M` recovers `K^i r`. -/
theorem one_add_mulVec_auxU {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (r : ℤ → ℤ → ℝ → Fin N → ℂ)
    {i n m : ℤ} {x : ℝ} (hM : IsUnit (1 + M n m x)) :
    (1 + M n m x) *ᵥ cauchyAuxU K M r i n m x = K ^ i *ᵥ r n m x := by
  rw [cauchyAuxU_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.one_mulVec]

/-- Right multiplication of `w^{(j)}` by `1 + M` recovers `s^T L^j`. -/
theorem auxW_vecMul_one_add {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ)
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (s : ℤ → ℤ → ℝ → Fin N → ℂ)
    {j n m : ℤ} {x : ℝ} (hM : IsUnit (1 + M n m x)) :
    cauchyAuxW L M s j n m x ᵥ* (1 + M n m x) = s n m x ᵥ* L ^ j := by
  rw [cauchyAuxW_def, Matrix.vecMul_vecMul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM), Matrix.vecMul_one]

end CauchyDefinitions

end Papers.arxiv_2406_18101
