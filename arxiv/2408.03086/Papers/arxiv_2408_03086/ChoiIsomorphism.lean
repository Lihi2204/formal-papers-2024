/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v3, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2408_03086.Defs

import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Transposition Counterexample, Kraus Representation, and the Choi Isomorphism

Sections 2–3 of `GCI_8.tex`: the positivity and $N = 2$
non-$2$-positivity counterexample for transposition, the Kraus operator-sum characterization of
complete positivity and its Hilbert–Schmidt adjoint, the Choi isomorphism and its inverse, the
Choi characterization of Hermiticity-preserving, trace-preserving, and completely positive
superoperators, and the Choi matrix isomorphism with concrete $N = 2$ witnesses.

## Main declarations

- **Transposition counterexample**: `charpoly_transposeMat`,
  `transposeMat_posSemidef_iff`,
  `transposeOp_isPositive_iff`,
  `isHermitian_transposeCounterexampleX`,
  `charpoly_transposeCounterexampleX`,
  `eigenvalues_transposeCounterexampleX`,
  `isHermitian_transposeCounterexamplePhiX`,
  `charpoly_transposeCounterexamplePhiX`,
  `eigenvalues_transposeCounterexamplePhiX`,
  `tensorOpRightId_transposeOp_counterexample`,
  `not_isCompletelyPositive_transposeOp`,
  `isCompletelyPositive_transposeOp_of_finrank_le_one`.
- **Kraus representation and adjoints**: `krausSumOp`,
  `Papers.arxiv_2408_03086.superAdjoint_krausSumOp`,
  `isTracePreservingOp_krausSumOp_iff`,
  `isCompletelyPositive_krausSumOp`,
  `exists_orthogonal_kraus_of_isCompletelyPositive`,
  `IsCompletelyPositive.superAdjoint`.
- **The Choi isomorphism**: `choiInvOp_choiOp`,
  `choiOp_choiInvOp`, `choiEquiv`,
  `choiTensorEquiv`,
  `isHermiticityPreserving_iff_isSelfAdjoint_choiOp`,
  `isTracePreservingOp_iff_partialTraceTwo_choiOp`,
  `isCompletelyPositive_iff_isPositive_choiOp`.
- **Choi matrix and $N = 2$ witnesses**: `choiOp_eq_sum_choiMatrixOfOp`,
  `choiMatrixOfOp_eq_entry`,
  `choiMatrixOfOp_eq_opToMatrix_matrixUnitOp`,
  `choiMatrixEquiv`,
  `isHermiticityPreserving_iff_isHermitian_choiMatrixOfOp`,
  `isTracePreservingOp_iff_partialTraceRight_choiMatrixOfOp`,
  `isCompletelyPositive_iff_posSemidef_choiMatrixOfOp`,
  `exists_choi_cptp_and_non_cp_witnesses`.

## Source correspondence

Cites `GCI_8.tex`:  (`charpoly_transposeCounterexampleX`,
`eigenvalues_transposeCounterexampleX`),  (`charpoly_transposeCounterexamplePhiX`,
`eigenvalues_transposeCounterexamplePhiX`, `tensorOpRightId_transposeOp_counterexample`,
`not_isCompletelyPositive_transposeOp`),  (`krausSumOp`,
`isCompletelyPositive_krausSumOp`, `exists_orthogonal_kraus_of_isCompletelyPositive`,
`IsCompletelyPositive.superAdjoint`, `isTracePreservingOp_krausSumOp_iff`),  and
 (`choiInvOp_choiOp`, `choiOp_choiInvOp`, `choiEquiv`, `choiTensorEquiv`,
`isHermiticityPreserving_iff_isSelfAdjoint_choiOp`,
`isTracePreservingOp_iff_partialTraceTwo_choiOp`, `isCompletelyPositive_iff_isPositive_choiOp`),
 (`choiOp_eq_sum_choiMatrixOfOp`),  (`choiMatrixOfOp_eq_entry`,
`choiMatrixOfOp_eq_opToMatrix_matrixUnitOp`),  (`choiMatrixEquiv`,
`isHermiticityPreserving_iff_isHermitian_choiMatrixOfOp`,
`isTracePreservingOp_iff_partialTraceRight_choiMatrixOfOp`,
`isCompletelyPositive_iff_posSemidef_choiMatrixOfOp`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ComplexOrder CStarAlgebra InnerProductSpace Kronecker Matrix
  TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Transposition positivity and the $N = 2$ non-2-positivity counterexample -/

section TranspositionCounterexample

open Polynomial

/-- Transposition preserves the characteristic polynomial of a square complex matrix. -/
theorem charpoly_transposeMat {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    (transposeMat n A).charpoly = A.charpoly := by
  rw [transposeMat_apply, Matrix.charpoly_transpose]

/-- Matrix transposition preserves and reflects positive semidefiniteness. -/
theorem transposeMat_posSemidef_iff {n : Type*} (A : Matrix n n ℂ) :
    (transposeMat n A).PosSemidef ↔ A.PosSemidef := by
  rw [transposeMat_apply, Matrix.posSemidef_transpose_iff]

/-- Basis-dependent operator transposition preserves and reflects operator positivity. -/
@[simp] theorem transposeOp_isPositive_iff {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (X : H →ₗ[ℂ] H) :
    (transposeOp e X).IsPositive ↔ X.IsPositive := by
  classical
  rw [← posSemidef_opToMatrix_iff e, opToMatrix_transposeOp,
    Matrix.posSemidef_transpose_iff, posSemidef_opToMatrix_iff]

private def prodSwapEquiv : Fin 2 × Fin 2 ≃ Fin 2 ⊕ Fin 2 where
  toFun
    | (0, 0) => Sum.inl 0
    | (1, 1) => Sum.inl 1
    | (0, 1) => Sum.inr 0
    | (1, 0) => Sum.inr 1
  invFun
    | Sum.inl 0 => (0, 0)
    | Sum.inl 1 => (1, 1)
    | Sum.inr 0 => (0, 1)
    | Sum.inr 1 => (1, 0)
  left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by rintro (a | a) <;> fin_cases a <;> rfl

/-- The $N = 2$ counterexample matrix `transposeCounterexampleX` is Hermitian. -/
theorem isHermitian_transposeCounterexampleX : transposeCounterexampleX.IsHermitian := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [transposeCounterexampleX_apply, and_comm]

/-- The characteristic polynomial of `transposeCounterexampleX` is $X^3 (X - 2)$. -/
theorem charpoly_transposeCounterexampleX :
    transposeCounterexampleX.charpoly = X ^ 3 * (X - C 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  have hre : Matrix.reindex prodSwapEquiv prodSwapEquiv transposeCounterexampleX =
      Matrix.fromBlocks M 0 0 0 := by
    ext u v
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [M, prodSwapEquiv, transposeCounterexampleX_apply]
  have hM : M.charpoly = X * (X - C 2) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), M, Matrix.of_apply,
      map_one]
    have h2 : (C (2 : ℂ) : ℂ[X]) = 2 := map_ofNat C 2
    rw [h2]; ring
  rw [← Matrix.charpoly_reindex prodSwapEquiv, hre, Matrix.charpoly_fromBlocks_zero₁₂,
    hM, Matrix.charpoly_zero, Fintype.card_fin]
  ring

/-- The eigenvalue multiset of `transposeCounterexampleX` is $\{2, 0, 0, 0\}$. -/
theorem eigenvalues_transposeCounterexampleX :
    Finset.univ.val.map isHermitian_transposeCounterexampleX.eigenvalues = {2, 0, 0, 0} := by
  apply Multiset.map_injective Complex.ofReal_injective
  have hroots : transposeCounterexampleX.charpoly.roots = {(2 : ℂ), 0, 0, 0} := by
    rw [charpoly_transposeCounterexampleX,
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero)
        (Polynomial.X_sub_C_ne_zero 2)),
      Polynomial.roots_X_pow, Polynomial.roots_X_sub_C, add_comm]
    rfl
  have heig : Multiset.map (RCLike.ofReal ∘ isHermitian_transposeCounterexampleX.eigenvalues)
      Finset.univ.val = transposeCounterexampleX.charpoly.roots :=
    isHermitian_transposeCounterexampleX.roots_charpoly_eq_eigenvalues.symm
  rw [Multiset.map_map]
  change Multiset.map (RCLike.ofReal ∘ isHermitian_transposeCounterexampleX.eigenvalues)
      Finset.univ.val = _
  rw [heig, hroots]
  simp

/-- The transposed image `transposeCounterexamplePhiX` is Hermitian. -/
theorem isHermitian_transposeCounterexamplePhiX : transposeCounterexamplePhiX.IsHermitian := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [transposeCounterexamplePhiX_apply, and_comm, eq_comm]

/-- The characteristic polynomial of `transposeCounterexamplePhiX` is $(X + 1)(X - 1)^3$. -/
theorem charpoly_transposeCounterexamplePhiX :
    transposeCounterexamplePhiX.charpoly = (X + 1) * (X - 1) ^ 3 := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hre : Matrix.reindex prodSwapEquiv prodSwapEquiv transposeCounterexamplePhiX =
      Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 S := by
    ext u v
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [S, prodSwapEquiv, transposeCounterexamplePhiX_apply]
  have hS : S.charpoly = (X + 1) * (X - 1) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), S, Matrix.of_apply,
      ↓reduceIte, map_zero, sub_zero, Fin.isValue]
    simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      map_one]
    ring
  rw [← Matrix.charpoly_reindex prodSwapEquiv, hre, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_one, Fintype.card_fin, hS]
  ring

/-- The eigenvalue multiset of `transposeCounterexamplePhiX` is $\{-1, 1, 1, 1\}$. -/
theorem eigenvalues_transposeCounterexamplePhiX :
    Finset.univ.val.map isHermitian_transposeCounterexamplePhiX.eigenvalues = {-1, 1, 1, 1} := by
  apply Multiset.map_injective Complex.ofReal_injective
  have hX1 : (X + 1 : ℂ[X]) = X - C (-1) := by simp [sub_neg_eq_add]
  have hX2 : (X - 1 : ℂ[X]) = X - C 1 := by simp
  have hroots : transposeCounterexamplePhiX.charpoly.roots = {(-1 : ℂ), 1, 1, 1} := by
    rw [charpoly_transposeCounterexamplePhiX, hX1, hX2,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (-1))
        (pow_ne_zero 3 (Polynomial.X_sub_C_ne_zero 1))),
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
    ext z; by_cases h : z = 1 <;> simp [h, Multiset.count_cons]
  have heig : Multiset.map (RCLike.ofReal ∘ isHermitian_transposeCounterexamplePhiX.eigenvalues)
      Finset.univ.val = transposeCounterexamplePhiX.charpoly.roots :=
    isHermitian_transposeCounterexamplePhiX.roots_charpoly_eq_eigenvalues.symm
  rw [Multiset.map_map]
  change Multiset.map (RCLike.ofReal ∘ isHermitian_transposeCounterexamplePhiX.eigenvalues)
      Finset.univ.val = _
  rw [heig, hroots]
  simp

/-- Explicit $N = 2$ non-$2$-positivity witness for `transposeOp` on `EuclideanSpace ℂ (Fin 2)`:
`opX` is positive, while `(transposeOp e₂ ⊗ id₂)(opX)` corresponds to `transposeCounterexamplePhiX`
and is not positive. -/
theorem tensorOpRightId_transposeOp_counterexample :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    let opX := (opToMatrix (e₂.tensorProduct e₂)).symm transposeCounterexampleX
    opX.IsPositive ∧
      opToMatrix (e₂.tensorProduct e₂) (tensorOpRightId 2 (transposeOp e₂) opX) =
        transposeCounterexamplePhiX ∧
      ¬ (tensorOpRightId 2 (transposeOp e₂) opX).IsPositive := by
  intro e₂ opX
  have hopX_eq : opX = ∑ i : Fin 2, ∑ j : Fin 2,
      TensorProduct.map (matrixUnitOp e₂ i j) (matrixUnitOp e₂ i j) := by
    refine (opToMatrix (e₂.tensorProduct e₂)).injective ?_
    change opToMatrix (e₂.tensorProduct e₂) opX =
      opToMatrix (e₂.tensorProduct e₂)
        (∑ i : Fin 2, ∑ j : Fin 2, TensorProduct.map (matrixUnitOp e₂ i j) (matrixUnitOp e₂ i j))
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [show opToMatrix (e₂.tensorProduct e₂) opX = transposeCounterexampleX from
        StarAlgEquiv.apply_symm_apply _ _,
      transposeCounterexampleX_apply]
    simp only [map_sum, Matrix.sum_apply, opToMatrix_tensorMap, opToMatrix_matrixUnitOp,
      Matrix.kronecker_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single c]
    · by_cases hab : a = b <;> by_cases hcd : c = d <;> simp [hab, hcd]
    · intro j _ hjc; simp [hjc]
    · intro hc; exact False.elim (hc (Finset.mem_univ c))
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ ↦ by simp [hia]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have himg : opToMatrix (e₂.tensorProduct e₂) (tensorOpRightId 2 (transposeOp e₂) opX) =
      transposeCounterexamplePhiX := by
    rw [hopX_eq]
    simp only [map_sum, tensorOpRightId_tensorMap, transposeOp_matrixUnitOp,
      opToMatrix_tensorMap, opToMatrix_matrixUnitOp]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.single_apply,
      transposeCounterexamplePhiX_apply]
    rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
    · by_cases had : a = d <;> by_cases hbc : b = c <;> simp [had, hbc]
    · intro j _ hja; simp [hja]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
    · intro i _ hib; exact Finset.sum_eq_zero fun j _ ↦ by simp [hib]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  refine ⟨?_, himg, ?_⟩
  · rw [← posSemidef_opToMatrix_iff (e₂.tensorProduct e₂), StarAlgEquiv.apply_symm_apply]
    exact transposeCounterexampleX_posSemidef
  · intro hpos
    rw [← posSemidef_opToMatrix_iff (e₂.tensorProduct e₂), himg] at hpos
    exact not_posSemidef_transposeCounterexamplePhiX hpos

/-- For any finite-dimensional complex inner product space $\mathcal{H}$ with
$\dim \mathcal{H} \ge 2$ and any orthonormal basis $e$, basis-dependent transposition
`transposeOp e` is not completely positive. -/
theorem not_isCompletelyPositive_transposeOp {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι]
    (hdim : 2 ≤ Module.finrank ℂ H) (e : OrthonormalBasis ι ℂ H) :
    ¬ IsCompletelyPositive (transposeOp e) := by
  classical
  intro hcp
  have hcard : 1 < Fintype.card ι := by
    rw [← Module.finrank_eq_card_basis e.toBasis]
    omega
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
  have hchoi := (isCompletelyPositive_iff_choiMatrix_nonneg e e (transposeOp e)).mp hcp
  have hmap : (opToCStarMatrix e).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ transposeOp e ∘ₗ
      (opToCStarMatrix e).symm.toAlgEquiv.toLinearEquiv.toLinearMap =
      CStarMatrix.transposeLinearMap ι := by
    ext M i j
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
      CStarMatrix.transposeLinearMap_apply, CStarMatrix.transpose_apply]
    have hsymm : (opToCStarMatrix e).symm M =
        (opToMatrix e).symm (CStarMatrix.ofMatrixStarAlgEquiv.symm M) := by
      rw [opToCStarMatrix_def]; rfl
    rw [hsymm, opToCStarMatrix_def, StarAlgEquiv.trans_apply, opToMatrix_transposeOp,
      StarAlgEquiv.apply_symm_apply]
    rfl
  rw [hmap] at hchoi
  exact CStarMatrix.not_choiMatrix_transposeLinearMap_nonneg hchoi

end TranspositionCounterexample

/-! ### 2. Kraus operator-sum representation and Hilbert–Schmidt adjoint -/

section KrausRepresentation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The Kraus operator-sum superoperator $\mathcal{E}(X) = \sum_i A_i X A_i^*$ associated with a
finite family of linear operators $A_i \in L(\mathcal{H})$. -/
def krausSumOp {ι : Type*} [Fintype ι] (A : ι → H →ₗ[ℂ] H) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun X := ∑ i, A i ∘ₗ X ∘ₗ star (A i)
  map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp, Finset.smul_sum]

theorem krausSumOp_def {ι : Type*} [Fintype ι] (A : ι → H →ₗ[ℂ] H) :
    ⇑(krausSumOp A) = fun X ↦ ∑ i, A i ∘ₗ X ∘ₗ star (A i) := rfl

@[simp, grind =] theorem krausSumOp_apply {ι : Type*} [Fintype ι] (A : ι → H →ₗ[ℂ] H)
    (X : H →ₗ[ℂ] H) : krausSumOp A X = ∑ i, A i ∘ₗ X ∘ₗ star (A i) := rfl

/-- The Hilbert–Schmidt adjoint of `krausSumOp A` is `krausSumOp (fun i ↦ star (A i))`. -/
@[simp] theorem superAdjoint_krausSumOp {ι : Type*} [Fintype ι] (A : ι → H →ₗ[ℂ] H) :
    superAdjoint (krausSumOp A) = krausSumOp (fun i ↦ star (A i)) := by
  symm; rw [eq_superAdjoint_iff]; intro X Y
  simp only [krausSumOp_apply, hsInner_sum_left, hsInner_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsInner_comp_left, hsInner_comp_right, star_star, LinearMap.comp_assoc]

/-- Pointwise evaluation of the Hilbert–Schmidt adjoint of `krausSumOp A`. -/
theorem superAdjoint_krausSumOp_apply {ι : Type*} [Fintype ι] (A : ι → H →ₗ[ℂ] H)
    (Y : H →ₗ[ℂ] H) : superAdjoint (krausSumOp A) Y = ∑ i, star (A i) ∘ₗ Y ∘ₗ A i := by
  rw [superAdjoint_krausSumOp, krausSumOp_apply]
  simp only [star_star]

/-- A Kraus operator-sum superoperator `krausSumOp A` is trace-preserving iff
$\sum_i A_i^* A_i = 1$. -/
theorem isTracePreservingOp_krausSumOp_iff {ι : Type*} [Fintype ι] (A : ι → H →ₗ[ℂ] H) :
    IsTracePreservingOp (krausSumOp A) ↔ ∑ i, star (A i) ∘ₗ A i = 1 := by
  rw [isTracePreservingOp_iff_superAdjoint_one, superAdjoint_krausSumOp_apply]
  simp [Module.End.one_eq_id]

/-- Every finite Kraus operator-sum map `krausSumOp A` is completely positive. -/
theorem isCompletelyPositive_krausSumOp {ι : Type*} [Fintype ι] (A : ι → H →ₗ[ℂ] H) :
    IsCompletelyPositive (krausSumOp A) := by
  classical
  let e := stdOrthonormalBasis ℂ H
  let K : ι → CStarMatrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ :=
    fun i ↦ star (opToCStarMatrix e (A i))
  refine (isCompletelyPositive_iff_exists_completelyPositiveMap e e (krausSumOp A)).mpr
    ⟨CStarMatrix.krausMap K, ?_⟩
  ext M p q
  simp only [CStarMatrix.toLinearMap_krausMap, CStarMatrix.krausLinearMap_apply,
    LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
    krausSumOp_apply, map_sum, CStarMatrix.sum_apply, CStarMatrix.mul_apply,
    CStarMatrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : opToCStarMatrix e (A i ∘ₗ (opToCStarMatrix e).symm M ∘ₗ star (A i)) =
      (K i).conjTranspose * M * K i := by
    have h1 : (K i).conjTranspose = opToCStarMatrix e (A i) := by
      ext a b; simp [K, CStarMatrix.conjTranspose_apply, CStarMatrix.star_apply]
    rw [h1]
    conv_rhs => rw [← StarAlgEquiv.apply_symm_apply (opToCStarMatrix e) M]
    change opToCStarMatrix e (A i * (opToCStarMatrix e).symm M * star (A i)) =
      opToCStarMatrix e (A i) * opToCStarMatrix e ((opToCStarMatrix e).symm M) *
        star (opToCStarMatrix e (A i))
    rw [map_mul, map_mul, map_star]
  exact congrArg (fun Z ↦ Z p q) hcomp.symm

/-- Every completely positive superoperator $\mathcal{E} : L(\mathcal{H}) \to L(\mathcal{H})$
admits a Kraus representation $\mathcal{E}(X) = \sum_{i=1}^n A_i X A_i^*$ with
$n \le (\dim \mathcal{H})^2$, nonzero operators $A_i \ne 0$, and pairwise Hilbert–Schmidt
orthogonal Kraus operators $\langle A_i \mid A_j \rangle = 0$ ($i \ne j$). -/
theorem exists_orthogonal_kraus_of_isCompletelyPositive
    {ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (hℰ : IsCompletelyPositive ℰ) :
    ∃ (n : ℕ) (A : Fin n → H →ₗ[ℂ] H),
      n ≤ Module.finrank ℂ H ^ 2 ∧
      (∀ i, A i ≠ 0) ∧
      (Pairwise fun i j ↦ hsInner (A i) (A j) = 0) ∧
      ∀ X, ℰ X = krausSumOp A X := by
  classical
  let e := stdOrthonormalBasis ℂ H
  let ι := Fin (Module.finrank ℂ H)
  let C : Matrix (ι × ι) (ι × ι) ℂ := choiMatrixOfOp e ℰ
  have hC0 : 0 ≤ CStarMatrix.ofMatrix C := by
    dsimp only [C]
    rw [choiMatrixOfOp_eq_cstarChoiMatrix, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
    exact (isCompletelyPositive_iff_choiMatrix_nonneg e e ℰ).mp hℰ
  have hC : C.PosSemidef := by
    rw [CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply] at hC0
    exact hC0
  have hH : C.IsHermitian := hC.isHermitian
  let U : Matrix (ι × ι) (ι × ι) ℂ := (hH.eigenvectorUnitary : Matrix (ι × ι) (ι × ι) ℂ)
  let lam : ι × ι → ℝ := hH.eigenvalues
  let B : (ι × ι) → (H →ₗ[ℂ] H) := fun γ ↦
    ((Real.sqrt (lam γ) : ℝ) : ℂ) • ∑ i : ι, ∑ k : ι, U (i, k) γ • matrixUnitOp e k i
  have hB_entry (γ : ι × ι) (k i : ι) :
      opToMatrix e (B γ) k i = (Real.sqrt (lam γ) : ℂ) * U (i, k) γ := by
    simp only [B, map_smul, map_sum, opToMatrix_matrixUnitOp, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [hbk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by simp [hai]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hB_inner (γ₁ γ₂ : ι × ι) :
      hsInner (B γ₁) (B γ₂) = if γ₁ = γ₂ then (lam γ₁ : ℂ) else 0 := by
    rw [← frobenius_inner_opToMatrix e, Matrix.frobenius_inner_eq_sum_conj_mul]
    simp_rw [hB_entry, map_mul, Complex.conj_ofReal]
    have hsum : ∑ k : ι, ∑ i : ι,
        ((Real.sqrt (lam γ₁) : ℂ) * starRingEnd ℂ (U (i, k) γ₁)) *
          ((Real.sqrt (lam γ₂) : ℂ) * U (i, k) γ₂) =
        ((Real.sqrt (lam γ₁) * Real.sqrt (lam γ₂) : ℝ) : ℂ) *
          (star U * U) γ₁ γ₂ := by
      conv_rhs =>
        rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change _ = _ * (star (U (i, k) γ₁) * U (i, k) γ₂)
      rw [Complex.ofReal_mul, Complex.star_def]
      ring
    rw [hsum, show star U * U = 1 from Unitary.coe_star_mul_self hH.eigenvectorUnitary]
    by_cases h : γ₁ = γ₂
    · subst h
      simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
      exact_mod_cast Real.mul_self_sqrt (hC.eigenvalues_nonneg γ₁)
    · simp [h]
  have hE_unit (i j : ι) :
      ℰ (matrixUnitOp e i j) = ∑ γ : ι × ι, B γ ∘ₗ matrixUnitOp e i j ∘ₗ star (B γ) := by
    refine (opToMatrix e).injective ?_
    change opToMatrix e (ℰ (matrixUnitOp e i j)) =
      opToMatrix e (∑ γ : ι × ι, B γ ∘ₗ matrixUnitOp e i j ∘ₗ star (B γ))
    ext k l
    have hspec := hH.apply_eq_sum_eigenvalues (i, k) (j, l)
    have hCkl : opToMatrix e (ℰ (matrixUnitOp e i j)) k l = C (i, k) (j, l) := by
      dsimp only [C]
      rw [opToMatrix_apply, choiMatrixOfOp_apply]
    rw [hCkl, hspec, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    change _ = (opToMatrix e (B γ * matrixUnitOp e i j * star (B γ))) k l
    rw [map_mul, map_mul, map_star, opToMatrix_matrixUnitOp, Matrix.mul_apply,
      Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply,
      hB_entry]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [mul_one, mul_ite, mul_zero]
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
        have hsq : ((Real.sqrt (lam γ) : ℂ) * (Real.sqrt (lam γ) : ℂ)) = (lam γ : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hC.eigenvalues_nonneg γ)
        calc (lam γ : ℂ) * U (i, k) γ * star (U (j, l) γ)
            = ((Real.sqrt (lam γ) : ℂ) * (Real.sqrt (lam γ) : ℂ)) *
                U (i, k) γ * star (U (j, l) γ) := by rw [hsq]
          _ = (Real.sqrt (lam γ) : ℂ) * U (i, k) γ *
                (star (U (j, l) γ) * (Real.sqrt (lam γ) : ℂ)) := by ring
      · intro a _ hai
        simp [hai.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro b _ hbj
      have h0 : ∑ x : ι, (Real.sqrt (lam γ) : ℂ) * U (x, k) γ *
          (if i = x ∧ j = b then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [hbj.symm]
      rw [h0, zero_mul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hB_sum (X : H →ₗ[ℂ] H) :
      ℰ X = ∑ γ : ι × ι, B γ ∘ₗ X ∘ₗ star (B γ) := by
    conv_lhs => rw [op_eq_sum_matrixUnitOp e X]
    simp only [map_sum, map_smul, hE_unit, Finset.smul_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    conv_rhs => rw [op_eq_sum_matrixUnitOp e X]
    change _ = B γ * (∑ i, ∑ j, ⟪e i, X (e j)⟫_ℂ • matrixUnitOp e i j) * star (B γ)
    simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rfl
  let S : Finset (ι × ι) := Finset.univ.filter fun γ ↦ 0 < lam γ
  have hB_zero {γ : ι × ι} (hγ : γ ∉ S) : B γ = 0 := by
    have hle : lam γ ≤ 0 := by simpa [S] using hγ
    have heq : lam γ = 0 := le_antisymm hle (hC.eigenvalues_nonneg γ)
    simp [B, heq]
  let σ : Fin S.card ≃ S := S.equivFin.symm
  let A : Fin S.card → (H →ₗ[ℂ] H) := fun r ↦ B (σ r).1
  refine ⟨S.card, A, ?_, ?_, ?_, fun X ↦ ?_⟩
  · have hle : S.card ≤ Fintype.card (ι × ι) := Finset.card_le_univ S
    simpa [ι, Fintype.card_prod, sq] using hle
  · intro r hAr
    have hpos : 0 < lam (σ r).1 := (Finset.mem_filter.mp (σ r).2).2
    have h0 : hsInner (A r) (A r) = (lam (σ r).1 : ℂ) := by
      simp [A, hB_inner]
    rw [hAr, hsInner_zero_left] at h0
    exact hpos.ne' (Complex.ofReal_eq_zero.mp h0.symm)
  · intro r s hrs
    have hne : (σ r).1 ≠ (σ s).1 := fun heq ↦ hrs (σ.injective (Subtype.ext heq))
    simp [A, hB_inner, hne]
  · rw [hB_sum X, krausSumOp_apply]
    have hsub : ∑ γ : ι × ι, B γ ∘ₗ X ∘ₗ star (B γ) = ∑ γ ∈ S, B γ ∘ₗ X ∘ₗ star (B γ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      have hrest : ∑ γ ∈ Finset.univ.filter (· ∉ S), B γ ∘ₗ X ∘ₗ star (B γ) = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ by
          rw [hB_zero (Finset.mem_filter.mp hγ).2]; simp
      simp [hrest]
    rw [hsub, ← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv σ (fun r ↦ A r ∘ₗ X ∘ₗ star (A r))
      (fun γ ↦ B γ.1 ∘ₗ X ∘ₗ star (B γ.1)) fun _ ↦ rfl).symm

/-- For $\dim \mathcal{H} \le 1$, basis-dependent transposition `transposeOp e` is completely
positive (showing the $\dim \mathcal{H} \ge 2$ assumption in `not_isCompletelyPositive_transposeOp`
is sharp). -/
theorem isCompletelyPositive_transposeOp_of_finrank_le_one {ι : Type*} [Fintype ι]
    (hdim : Module.finrank ℂ H ≤ 1) (e : OrthonormalBasis ι ℂ H) :
    IsCompletelyPositive (transposeOp e) := by
  classical
  have hcard : Fintype.card ι ≤ 1 := by rwa [← Module.finrank_eq_card_basis e.toBasis]
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hid : transposeOp e = LinearMap.id := by
    ext X
    refine LinearMap.ext_iff.mp ((opToMatrix e).injective ?_) _
    change opToMatrix e (transposeOp e X) = opToMatrix e (LinearMap.id X)
    ext i j
    rw [opToMatrix_transposeOp, Matrix.transpose_apply, Subsingleton.elim i j, LinearMap.id_apply]
  have hkraus : (LinearMap.id : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) =
      krausSumOp (fun _ : Fin 1 ↦ (1 : H →ₗ[ℂ] H)) := by
    ext X v; simp
  rw [hid, hkraus]
  exact isCompletelyPositive_krausSumOp _

section DistinctSpaces
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- The Hilbert–Schmidt adjoint of a completely positive map is completely positive. -/
theorem IsCompletelyPositive.superAdjoint
    {ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)} (hℰ : IsCompletelyPositive ℰ) :
    IsCompletelyPositive (Papers.arxiv_2408_03086.superAdjoint ℰ) := by
  let e₁ := stdOrthonormalBasis ℂ H₁
  let e₂ := stdOrthonormalBasis ℂ H₂
  let ι₁ := Fin (Module.finrank ℂ H₁)
  let ι₂ := Fin (Module.finrank ℂ H₂)
  let Φ : CStarMatrix ι₁ ι₁ ℂ →ₗ[ℂ] CStarMatrix ι₂ ι₂ ℂ :=
    (opToCStarMatrix e₂).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ ℰ ∘ₗ
      (opToCStarMatrix e₁).symm.toAlgEquiv.toLinearEquiv.toLinearMap
  let Ψ : CStarMatrix ι₂ ι₂ ℂ →ₗ[ℂ] CStarMatrix ι₁ ι₁ ℂ :=
    (opToCStarMatrix e₁).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ
      Papers.arxiv_2408_03086.superAdjoint ℰ ∘ₗ
      (opToCStarMatrix e₂).symm.toAlgEquiv.toLinearEquiv.toLinearMap
  let M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
    CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ))
  let N : Matrix (ι₂ × ι₁) (ι₂ × ι₁) ℂ :=
    CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Ψ))
  have hM : M.PosSemidef := by
    dsimp only [M]
    rw [← CStarMatrix.nonneg_iff_posSemidef, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
    exact (isCompletelyPositive_iff_choiMatrix_nonneg e₁ e₂ ℰ).mp hℰ
  have hN_eq : N = Mᵀ.submatrix (Equiv.prodComm ι₂ ι₁) (Equiv.prodComm ι₂ ι₁) := by
    ext ⟨k, i⟩ ⟨l, j⟩
    have hM_entry : M (i, k) (j, l) = ⟪e₂ k, ℰ (matrixUnitOp e₁ i j) (e₂ l)⟫_ℂ := by
      change (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ)) (i, k) (j, l) = _
      simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply,
        Φ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
        ← opToCStarMatrix_matrixUnitOp e₁ i j, StarAlgEquiv.symm_apply_apply, opToCStarMatrix_apply]
    have hN_entry : N (k, i) (l, j) =
        ⟪e₁ i, Papers.arxiv_2408_03086.superAdjoint ℰ (matrixUnitOp e₂ k l) (e₁ j)⟫_ℂ := by
      change (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Ψ)) (k, i) (l, j) = _
      simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply,
        Ψ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
        ← opToCStarMatrix_matrixUnitOp e₂ k l, StarAlgEquiv.symm_apply_apply, opToCStarMatrix_apply]
    have hconj :
        ⟪e₁ i, Papers.arxiv_2408_03086.superAdjoint ℰ (matrixUnitOp e₂ k l) (e₁ j)⟫_ℂ =
          star (⟪e₂ k, ℰ (matrixUnitOp e₁ i j) (e₂ l)⟫_ℂ) := by
      rw [← hsInner_matrixUnitOp_left, hsInner_superAdjoint_right, ← hsInner_conj_symm,
        hsInner_matrixUnitOp_left]
    rw [hN_entry, hconj, ← hM_entry]
    have hH : M (j, l) (i, k) = star (M (i, k) (j, l)) := by
      simpa using (hM.isHermitian.apply (j, l) (i, k)).symm
    simp [Matrix.submatrix_apply, Matrix.transpose_apply, hH]
  have hN : N.PosSemidef := by
    rw [hN_eq]
    exact (Matrix.posSemidef_submatrix_equiv (Equiv.prodComm ι₂ ι₁)).mpr
      (Matrix.posSemidef_transpose_iff.mpr hM)
  rw [isCompletelyPositive_iff_choiMatrix_nonneg e₂ e₁
    (Papers.arxiv_2408_03086.superAdjoint ℰ)]
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
  exact hN

/-- A superoperator is completely positive iff its Hilbert–Schmidt adjoint is completely
positive. -/
theorem isCompletelyPositive_superAdjoint_iff (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCompletelyPositive (superAdjoint ℰ) ↔ IsCompletelyPositive ℰ :=
  ⟨fun h ↦ by simpa using h.superAdjoint, fun h ↦ h.superAdjoint⟩

end DistinctSpaces

end KrausRepresentation

/-! ### 3. The Choi isomorphism and its properties -/

section ChoiTheorem
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

private lemma trace_matrixUnitOp_comp_transposeOp {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (i j : ι) (a : H₁ →ₗ[ℂ] H₁) :
    (matrixUnitOp e i j ∘ₗ transposeOp e a).trace ℂ H₁ = ⟪e i, a (e j)⟫_ℂ := by
  rw [LinearMap.trace_eq_sum_inner _ e]
  simp only [LinearMap.comp_apply, matrixUnitOp_apply, inner_smul_right, transposeOp_apply,
    OrthonormalBasis.conjugation_basis, OrthonormalBasis.inner_conjugation]
  classical
  simp_rw [e.inner_eq_ite]
  rw [Finset.sum_eq_single i]
  · simp [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right, inner_conj_symm]
  · intro k _ hki; simp [hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma trace_comp_transposeOp_matrixUnitOp {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (A : H₁ →ₗ[ℂ] H₁) (i j : ι) :
    (A ∘ₗ transposeOp e (matrixUnitOp e i j)).trace ℂ H₁ = ⟪e i, A (e j)⟫_ℂ := by
  rw [transposeOp_matrixUnitOp, LinearMap.trace_eq_sum_inner _ e]
  simp only [LinearMap.comp_apply, matrixUnitOp_apply, map_smul, inner_smul_right]
  classical
  simp_rw [e.inner_eq_ite]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Left-inverse property of `choiInvOp`: $C^{-1}(C(\mathcal{E})) = \mathcal{E}$. -/
theorem choiInvOp_choiOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    choiInvOp e (choiOp e ℰ) = ℰ := by
  refine LinearMap.ext fun a ↦ ?_
  rw [choiInvOp_apply, choiOp_eq_sum]
  change partialTraceOne ((∑ i, ∑ j, TensorProduct.map (matrixUnitOp e i j)
      (ℰ (matrixUnitOp e i j))) * TensorProduct.map (transposeOp e a) 1) = ℰ a
  simp only [Finset.sum_mul]
  change partialTraceOne (∑ i, ∑ j, TensorProduct.map (matrixUnitOp e i j)
      (ℰ (matrixUnitOp e i j)) ∘ₗ TensorProduct.map (transposeOp e a) 1) = ℰ a
  simp only [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id, map_sum,
    partialTraceOne_tensorMap, trace_matrixUnitOp_comp_transposeOp]
  conv_rhs => rw [op_eq_sum_matrixUnitOp e a]
  simp only [map_sum, map_smul]

@[elab_as_elim]
private lemma bipartite_induction {P : ((H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) → Prop}
    (htmul : ∀ (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂), P (TensorProduct.map A B))
    (hadd : ∀ X Y, P X → P Y → P (X + Y))
    (X : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) : P X := by
  rw [← (tensorOpEquiv H₁ H₂).apply_symm_apply X]
  refine TensorProduct.inductionOn ((tensorOpEquiv H₁ H₂).symm X)
    (fun A B ↦ by simpa using htmul A B)
    (fun x y hx hy ↦ by simpa [map_add] using hadd _ _ hx hy)

/-- Right-inverse property of `choiInvOp`: $C(C^{-1}(\mathcal{X})) = \mathcal{X}$. -/
theorem choiOp_choiInvOp {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (𝒳 : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    choiOp e (choiInvOp e 𝒳) = 𝒳 := by
  induction 𝒳 using bipartite_induction with
  | htmul A B =>
    rw [choiOp_eq_sum]
    simp only [choiInvOp_apply, ← TensorProduct.map_comp, Module.End.one_eq_id,
      LinearMap.comp_id, partialTraceOne_tensorMap, trace_comp_transposeOp_matrixUnitOp]
    have hsum : ∑ i, ∑ j, TensorProduct.map (matrixUnitOp e i j) (⟪e i, A (e j)⟫_ℂ • B) =
        TensorProduct.map (∑ i, ∑ j, ⟪e i, A (e j)⟫_ℂ • matrixUnitOp e i j) B := by
      refine TensorProduct.ext' fun u v ↦ ?_
      simp [TensorProduct.sum_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
    rw [hsum, ← op_eq_sum_matrixUnitOp e A]
  | hadd X Y hX hY =>
    have hadd_inv : choiInvOp e (X + Y) = choiInvOp e X + choiInvOp e Y := by
      ext a; simp [choiInvOp_apply, LinearMap.add_comp, map_add]
    have hadd_fwd (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
        choiOp e (ℰ₁ + ℰ₂) = choiOp e ℰ₁ + choiOp e ℰ₂ := by
      simp [choiOp_eq_sum, TensorProduct.map_add_right, Finset.sum_add_distrib]
    rw [hadd_inv, hadd_fwd, hX, hY]

/-- The Choi isomorphism $C : L(L(\mathcal{H}_1), L(\mathcal{H}_2)) \simeq_{\mathbb{C}}
L(\mathcal{H}_1 \otimes \mathcal{H}_2)$ bundled as a linear equivalence with inverse
`choiInvOp e`. -/
def choiEquiv {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁) :
    ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ[ℂ] ((H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) where
  toFun := choiOp e
  invFun := choiInvOp e
  left_inv := choiInvOp_choiOp e
  right_inv := choiOp_choiInvOp e
  map_add' ℰ₁ ℰ₂ := by
    simp [choiOp_eq_sum, TensorProduct.map_add_right, Finset.sum_add_distrib]
  map_smul' c ℰ := by
    simp [choiOp_eq_sum, TensorProduct.map_smul_right, Finset.smul_sum]

theorem choiEquiv_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁) :
    ⇑(choiEquiv (H₂ := H₂) e) = choiOp e := rfl

@[simp, grind =] theorem choiEquiv_apply {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : choiEquiv e ℰ = choiOp e ℰ := rfl

@[simp, grind =] theorem choiEquiv_symm_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (𝒳 : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    (choiEquiv e).symm 𝒳 = choiInvOp e 𝒳 := rfl

/-- The Choi isomorphism into the operator tensor product
$L(L(\mathcal{H}_1), L(\mathcal{H}_2)) \simeq_{\mathbb{C}} L(\mathcal{H}_1) \otimes_{\mathbb{C}}
L(\mathcal{H}_2)$. -/
def choiTensorEquiv {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁) :
    ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ[ℂ] ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :=
  (choiEquiv e).trans (tensorOpEquiv H₁ H₂).symm.toAlgEquiv.toLinearEquiv

theorem choiTensorEquiv_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁) :
    choiTensorEquiv (H₂ := H₂) e =
      (choiEquiv e).trans (tensorOpEquiv H₁ H₂).symm.toAlgEquiv.toLinearEquiv := rfl

@[simp, grind =] theorem choiTensorEquiv_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    choiTensorEquiv e ℰ = (tensorOpEquiv H₁ H₂).symm (choiOp e ℰ) := rfl

/-- Sum formula for `choiTensorEquiv`:
$\sum_{i,j} |i\rangle\langle j| \otimes \mathcal{E}(|i\rangle\langle j|)$. -/
theorem choiTensorEquiv_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    choiTensorEquiv e ℰ = ∑ i, ∑ j, matrixUnitOp e i j ⊗ₜ[ℂ] ℰ (matrixUnitOp e i j) := by
  rw [choiTensorEquiv_apply, choiOp_eq_sum]
  simp only [map_sum, tensorOpEquiv_symm_tensorMap]

@[simp, grind =] theorem choiTensorEquiv_symm_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (x : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (choiTensorEquiv e).symm x = choiInvOp e (tensorOpEquiv H₁ H₂ x) := rfl

private lemma partialTraceOne_comp_tensorMap_one (T : H₁ →ₗ[ℂ] H₁)
    (𝒳 : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :
    partialTraceOne (TensorProduct.map T 1 ∘ₗ 𝒳) =
      partialTraceOne (𝒳 ∘ₗ TensorProduct.map T 1) := by
  induction 𝒳 using bipartite_induction with
  | htmul A B =>
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, Module.End.one_eq_id,
      LinearMap.id_comp, LinearMap.comp_id, partialTraceOne_tensorMap,
      partialTraceOne_tensorMap]
    change (LinearMap.trace ℂ H₁) (T * A) • B = (LinearMap.trace ℂ H₁) (A * T) • B
    rw [LinearMap.trace_mul_comm]
  | hadd X Y hX hY =>
    simp only [LinearMap.comp_add, LinearMap.add_comp, map_add, hX, hY]

private lemma choiInvOp_star {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (𝒳 : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) (a : H₁ →ₗ[ℂ] H₁) :
    star (choiInvOp e 𝒳 a) = choiInvOp e (star 𝒳) (star a) := by
  rw [choiInvOp_apply, ← partialTraceOne_star, choiInvOp_apply]
  have h1 : star (𝒳 ∘ₗ TensorProduct.map (transposeOp e a) (1 : H₂ →ₗ[ℂ] H₂)) =
      TensorProduct.map (transposeOp e (star a)) 1 ∘ₗ star 𝒳 := by
    change star (𝒳 * TensorProduct.map (transposeOp e a) (1 : H₂ →ₗ[ℂ] H₂)) =
      TensorProduct.map (transposeOp e (star a)) (1 : H₂ →ₗ[ℂ] H₂) * star 𝒳
    rw [star_mul, transposeOp_star]
    have hstar : star (TensorProduct.map (transposeOp e a) (1 : H₂ →ₗ[ℂ] H₂)) =
        TensorProduct.map (star (transposeOp e a)) 1 := by
      rw [← tensorOpEquiv_tmul, ← map_star, TensorProduct.star_tmul, star_one, tensorOpEquiv_tmul]
    rw [hstar]
  rw [h1]
  exact partialTraceOne_comp_tensorMap_one (H₂ := H₂) (transposeOp e (star a)) (star 𝒳)

/-- A superoperator $\mathcal{E}$ is Hermiticity-preserving iff its Choi operator $C(\mathcal{E})$
is self-adjoint. -/
theorem isHermiticityPreserving_iff_isSelfAdjoint_choiOp {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsHermiticityPreserving ℰ ↔ IsSelfAdjoint (choiOp e ℰ) := by
  rw [isHermiticityPreserving_iff_map_star]
  constructor
  · intro h
    rw [IsSelfAdjoint, choiOp_eq_sum]
    have hstar (i j : ι) : star (TensorProduct.map (matrixUnitOp e i j) (ℰ (matrixUnitOp e i j))) =
        TensorProduct.map (matrixUnitOp e j i) (ℰ (matrixUnitOp e j i)) := by
      rw [← tensorOpEquiv_tmul, ← map_star, TensorProduct.star_tmul, star_matrixUnitOp,
        ← h, star_matrixUnitOp, tensorOpEquiv_tmul]
    simp only [star_sum, hstar]
    exact Finset.sum_comm
  · intro h a
    have h' : star (choiOp e ℰ) = choiOp e ℰ := h.star_eq
    have heq := choiInvOp_star e (choiOp e ℰ) a
    rw [choiInvOp_choiOp, h', choiInvOp_choiOp] at heq
    exact heq.symm

/-- A superoperator $\mathcal{E}$ is trace-preserving iff
$\mathrm{Tr}_2(C(\mathcal{E})) = 1$. -/
theorem isTracePreservingOp_iff_partialTraceTwo_choiOp {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsTracePreservingOp ℰ ↔ partialTraceTwo (choiOp e ℰ) = 1 := by
  have htr_unit (i j : ι) : (matrixUnitOp e i j).trace ℂ H₁ = ⟪e j, e i⟫_ℂ := by
    rw [LinearMap.trace_eq_sum_inner _ e]
    simp only [matrixUnitOp_apply, inner_smul_right]
    classical
    simp_rw [e.inner_eq_ite]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hpt : partialTraceTwo (choiOp e ℰ) =
      ∑ i, ∑ j, (ℰ (matrixUnitOp e i j)).trace ℂ H₂ • matrixUnitOp e i j := by
    rw [choiOp_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ partialTraceTwo_tensorMap _ _
  rw [isTracePreservingOp_iff]
  constructor
  · intro h
    rw [hpt]
    simp_rw [h (matrixUnitOp e _ _), htr_unit]
    classical
    simp_rw [e.inner_eq_ite]
    trans ∑ i : ι, matrixUnitOp e i i
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · exact sum_matrixUnitOp_diag e
  · intro h X
    have hentry (i j : ι) : (ℰ (matrixUnitOp e i j)).trace ℂ H₂ = ⟪e j, e i⟫_ℂ := by
      have hhs := congrArg (hsInner (matrixUnitOp e i j)) h
      rw [hpt] at hhs
      simp only [hsInner_sum_right, hsInner_smul_right] at hhs
      classical
      have hL : ∑ a : ι, ∑ b : ι,
          (ℰ (matrixUnitOp e a b)).trace ℂ H₂ * hsInner (matrixUnitOp e i j) (matrixUnitOp e a b) =
          (ℰ (matrixUnitOp e i j)).trace ℂ H₂ := by
        simp_rw [hsInner_matrixUnitOp]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hbj; simp [hbj.symm]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · intro a _ hai
          exact Finset.sum_eq_zero fun b _ ↦ by simp [hai.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hR : hsInner (matrixUnitOp e i j) (1 : H₁ →ₗ[ℂ] H₁) = ⟪e j, e i⟫_ℂ := by
        rw [hsInner_matrixUnitOp_left, one_apply_eq_self]
        classical
        simp [e.inner_eq_ite, eq_comm]
      rw [hL, hR] at hhs
      exact hhs
    conv_lhs => rw [op_eq_sum_matrixUnitOp e X]
    simp only [map_sum, map_smul, hentry, ← htr_unit]
    simp_rw [← map_smul, ← map_sum]
    congr 1
    exact (op_eq_sum_matrixUnitOp e X).symm

/-- A superoperator $\mathcal{E}$ is completely positive iff its Choi operator $C(\mathcal{E})$
is positive. -/
theorem isCompletelyPositive_iff_isPositive_choiOp {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsCompletelyPositive ℰ ↔ (choiOp e ℰ).IsPositive := by
  classical
  let e₂ := stdOrthonormalBasis ℂ H₂
  let Φ : CStarMatrix ι ι ℂ →ₗ[ℂ] CStarMatrix (Fin (Module.finrank ℂ H₂))
      (Fin (Module.finrank ℂ H₂)) ℂ :=
    (opToCStarMatrix e₂).toAlgEquiv.toLinearEquiv.toLinearMap ∘ₗ ℰ ∘ₗ
      (opToCStarMatrix e).symm.toAlgEquiv.toLinearEquiv.toLinearMap
  have heq : opToCStarMatrix (e.tensorProduct e₂) (choiOp e ℰ) =
      CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix Φ) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply]
    simp only [Φ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, StarAlgEquiv.coe_toAlgEquiv,
      ← opToCStarMatrix_matrixUnitOp e i j, StarAlgEquiv.symm_apply_apply, opToCStarMatrix_apply,
      OrthonormalBasis.tensorProduct_apply, choiOp_eq_sum, LinearMap.sum_apply, inner_sum,
      TensorProduct.map_tmul, TensorProduct.inner_tmul, matrixUnitOp_apply, inner_smul_right]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [e.inner_eq_ite, hbj]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro a _ hai
      exact Finset.sum_eq_zero fun b _ ↦ by simp [e.inner_eq_ite, hai.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [isCompletelyPositive_iff_choiMatrix_nonneg e e₂ ℰ,
    ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, ← heq, nonneg_opToCStarMatrix_iff]

end ChoiTheorem

/-! ### 4. Choi matrix representation and concrete $N = 2$ witnesses -/

section ChoiMatrixRepresentation
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Expansion of $C(\mathcal{E})$ in the product matrix-unit basis with coefficients
`choiMatrixOfOp e ℰ (i, k) (j, l)`. -/
theorem choiOp_eq_sum_choiMatrixOfOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    choiOp e ℰ = ∑ i, ∑ k, ∑ j, ∑ l,
      choiMatrixOfOp e ℰ (i, k) (j, l) • matrixUnitOp (e.tensorProduct e) (i, k) (j, l) := by
  conv_lhs => rw [op_eq_sum_matrixUnitOp (e.tensorProduct e) (choiOp e ℰ)]
  simp only [Fintype.sum_prod_type, choiMatrixOfOp_def, opToMatrix_apply]

/-- Entry formula $c^{ik, j\ell} = \langle e_k, \mathcal{E}(|i\rangle\langle j|) e_\ell \rangle$
for `choiMatrixOfOp`. -/
theorem choiMatrixOfOp_eq_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (i k j l : ι) :
    choiMatrixOfOp e ℰ (i, k) (j, l) = ⟪e k, ℰ (matrixUnitOp e i j) (e l)⟫_ℂ :=
  choiMatrixOfOp_apply e ℰ i k j l

/-- Partial-transposition index relation $c^{ik, j\ell} = \mathcal{E}_{ij}^{k\ell}$ between the
Choi matrix and the matrix entries of $\mathcal{E}(|i\rangle\langle j|)$. -/
theorem choiMatrixOfOp_eq_opToMatrix_matrixUnitOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (i k j l : ι) :
    choiMatrixOfOp e ℰ (i, k) (j, l) = opToMatrix e (ℰ (matrixUnitOp e i j)) k l := by
  rw [choiMatrixOfOp_apply, opToMatrix_apply]

/-- The Choi matrix isomorphism $c : L(L(\mathcal{H})) \simeq_{\mathbb{C}}
M_{\iota \times \iota}(\mathbb{C})$ induced by an orthonormal basis $e$. -/
def choiMatrixEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) :
    ((H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) ≃ₗ[ℂ] Matrix (ι × ι) (ι × ι) ℂ :=
  (choiEquiv e).trans (opToMatrix (e.tensorProduct e)).toAlgEquiv.toLinearEquiv

theorem choiMatrixEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) :
    choiMatrixEquiv e =
      (choiEquiv e).trans (opToMatrix (e.tensorProduct e)).toAlgEquiv.toLinearEquiv := rfl

@[simp, grind =] theorem choiMatrixEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    choiMatrixEquiv e ℰ = choiMatrixOfOp e ℰ := rfl

@[simp, grind =] theorem choiMatrixEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (C : Matrix (ι × ι) (ι × ι) ℂ) :
    (choiMatrixEquiv e).symm C = choiInvOp e ((opToMatrix (e.tensorProduct e)).symm C) := rfl

/-- A superoperator $\mathcal{E}$ is Hermiticity-preserving iff its Choi matrix
`choiMatrixOfOp e ℰ` is Hermitian. -/
theorem isHermiticityPreserving_iff_isHermitian_choiMatrixOfOp {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsHermiticityPreserving ℰ ↔ (choiMatrixOfOp e ℰ).IsHermitian := by
  rw [isHermiticityPreserving_iff_isSelfAdjoint_choiOp e ℰ,
    Matrix.isHermitian_iff_isSelfAdjoint, choiMatrixOfOp_def]
  constructor
  · intro h
    rw [IsSelfAdjoint, ← map_star, h.star_eq]
  · intro h
    have hinj : Function.Injective (opToMatrix (e.tensorProduct e)) :=
      EquivLike.injective (opToMatrix (e.tensorProduct e))
    rw [IsSelfAdjoint, ← hinj.eq_iff, map_star]
    exact h.star_eq

/-- A superoperator $\mathcal{E}$ is trace-preserving iff the right partial trace of its Choi
matrix equals the identity matrix. -/
theorem isTracePreservingOp_iff_partialTraceRight_choiMatrixOfOp {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsTracePreservingOp ℰ ↔ (choiMatrixOfOp e ℰ).partialTraceRight = 1 := by
  have hinj : Function.Injective (opToMatrix e) := EquivLike.injective (opToMatrix e)
  rw [isTracePreservingOp_iff_partialTraceTwo_choiOp e ℰ, ← hinj.eq_iff,
    opToMatrix_partialTraceTwo e e, map_one, choiMatrixOfOp_def]

/-- A superoperator $\mathcal{E}$ is completely positive iff its Choi matrix
`choiMatrixOfOp e ℰ` is positive semidefinite. -/
theorem isCompletelyPositive_iff_posSemidef_choiMatrixOfOp {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : OrthonormalBasis ι ℂ H) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    IsCompletelyPositive ℰ ↔ (choiMatrixOfOp e ℰ).PosSemidef := by
  rw [isCompletelyPositive_iff_isPositive_choiOp e ℰ, choiMatrixOfOp_def,
    posSemidef_opToMatrix_iff]

/-- Concrete $N = 2$ non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`:
`LinearMap.id` is a CPTP superoperator (Hermitian, partial-trace-one, PSD Choi matrix), while
`transposeOp e₂` is Hermiticity-preserving, trace-preserving, and positivity-preserving yet not
completely positive (Hermitian, partial-trace-one, non-PSD Choi matrix). -/
theorem exists_choi_cptp_and_non_cp_witnesses :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    (∃ ℰ : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsHermiticityPreserving ℰ ∧ IsTracePreservingOp ℰ ∧ IsCompletelyPositive ℰ ∧
        (choiMatrixOfOp e₂ ℰ).IsHermitian ∧ (choiMatrixOfOp e₂ ℰ).partialTraceRight = 1 ∧
        (choiMatrixOfOp e₂ ℰ).PosSemidef) ∧
    (∃ ℰ : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsHermiticityPreserving ℰ ∧ IsTracePreservingOp ℰ ∧
        (∀ X, (ℰ X).IsPositive ↔ X.IsPositive) ∧ ¬ IsCompletelyPositive ℰ ∧
        (choiMatrixOfOp e₂ ℰ).IsHermitian ∧ (choiMatrixOfOp e₂ ℰ).partialTraceRight = 1 ∧
        ¬ (choiMatrixOfOp e₂ ℰ).PosSemidef) := by
  intro e₂
  have hid_hp : IsHermiticityPreserving
      (LinearMap.id : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ] _) :=
    fun _ h ↦ h
  have hid_tp : IsTracePreservingOp
      (LinearMap.id : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ] _) :=
    fun _ ↦ rfl
  have hid_cp : IsCompletelyPositive
      (LinearMap.id : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ] _) := by
    have h : (LinearMap.id : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ] _) =
        krausSumOp (fun _ : Fin 1 ↦ (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] _)) := by ext X v; simp
    rw [h]; exact isCompletelyPositive_krausSumOp _
  have htr_hp : IsHermiticityPreserving (transposeOp e₂) :=
    (isHermiticityPreserving_iff_map_star (transposeOp e₂)).mpr (transposeOp_star e₂)
  have htr_tp : IsTracePreservingOp (transposeOp e₂) := fun X ↦ by
    rw [← trace_opToMatrix e₂, opToMatrix_transposeOp, Matrix.trace_transpose, trace_opToMatrix e₂]
  have htr_ncp : ¬ IsCompletelyPositive (transposeOp e₂) :=
    not_isCompletelyPositive_transposeOp (by rw [finrank_euclideanSpace_fin]) e₂
  refine ⟨⟨LinearMap.id, hid_hp, hid_tp, hid_cp,
      (isHermiticityPreserving_iff_isHermitian_choiMatrixOfOp e₂ _).mp hid_hp,
      (isTracePreservingOp_iff_partialTraceRight_choiMatrixOfOp e₂ _).mp hid_tp,
      (isCompletelyPositive_iff_posSemidef_choiMatrixOfOp e₂ _).mp hid_cp⟩,
    ⟨transposeOp e₂, htr_hp, htr_tp, transposeOp_isPositive_iff e₂, htr_ncp,
      (isHermiticityPreserving_iff_isHermitian_choiMatrixOfOp e₂ _).mp htr_hp,
      (isTracePreservingOp_iff_partialTraceRight_choiMatrixOfOp e₂ _).mp htr_tp,
      mt (isCompletelyPositive_iff_posSemidef_choiMatrixOfOp e₂ _).mpr htr_ncp⟩⟩

end ChoiMatrixRepresentation

end Papers.arxiv_2408_03086
