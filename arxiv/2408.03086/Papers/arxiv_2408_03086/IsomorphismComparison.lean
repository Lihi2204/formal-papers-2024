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

public import Papers.arxiv_2408_03086.ChoiIsomorphism
public import Papers.arxiv_2408_03086.GKSIsomorphism

import Mathlib.Analysis.Matrix.PosDef

/-!
# Comparison with Other Generalized Choi Isomorphisms

Formalization of Section 5 of `GCI_8.tex`:
the $N = 2$ transposition benchmarks and matrix-entry permutation ( and Figure 1,
) for the Choi, standard-basis, and Pauli-basis GKS isomorphisms; the
de Pillis–Jamiołkowski isomorphism, its basis independence, and its $N = 2$ transposition
spectrum $(2, 0, 0, 0)$; the Paulsen–Shultz isomorphism (including disproof and repair of the
codomain dimension mismatch in ); the Paulsen–Shultz–Kye–Han (PSKH) isomorphism, its
coincidence with GKS on right-unitary transforms of matrix units, and its strict separation from
GKS on $N = 2$ transposition; and the Frembs–Cavalcanti isomorphism on
$L(\mathcal{H}_1)^{\mathrm{op}} \otimes L(\mathcal{H}_2)$ together with its matrix-conjugate
reformulation.

## Main declarations

- **$N = 2$ transposition benchmarks and Figure 1**: `finTwoProdEquivFinFour`,
  `stdN2Op`, `isHSOrthonormalBasis_stdN2Op`, `superOpMatrix_stdN2Op_transposeOp`,
  `choiMatrixOfOp_transposeOp_eq_transposeMatrixRep`, `not_posSemidef_transposeMatrixRep`,
  `choiReshufflePerm`, `choiReshufflePerm_involutive_and_cycles`,
  `reindex_choiMatrixOfOp_eq_superOpMatrix_choiReshufflePerm`,
  `transposeMatrixRep_choiReshufflePerm`, `gksMatrix_pauliOpONB_transposeOp`,
  `not_posSemidef_pauliGKSTransposeMat`.
- **de Pillis–Jamiołkowski isomorphism**: `dPJOp_eq_sum_matrixUnitOp`,
  `dPJOp_eq_of_isHSOrthonormalBasis`, `dPJInvOp`, `dPJEquiv`,
  `reindex_kronecker_dPJOp_transposeOp`, `charpoly_dPJTransposeMat`,
  `eigenvalues_dPJTransposeMat`, `posSemidef_dPJTransposeMat`,
  `isPositive_tensorOpEquiv_dPJOp_transposeOp`.
- **Paulsen–Shultz and PSKH isomorphisms**: `erratum_2_ps_dimension_mismatch`,
  `erratum_2_ps_dimension_mismatch_general`, `psInvOp`, `psEquiv`, `psOp_pauliOpONB_eq_dPJOp`,
  `psOp_matrixUnitOp_eq_choiTensorEquiv`, `isPositive_tensorOpEquiv_psOp_matrixUnitOp_iff`,
  `sandwichOp`, `pskhEquiv`, `isHSOrthonormalBasis_matrixUnitBasis_comp_unitary`,
  `apply_conj_unitary_eq_sum_gksMatrix`, `tensorOpEquiv_pskhOp_star_unitary`,
  `opToMatrix_tensorOpEquiv_pskhOp_star_unitary`,
  `opToMatrix_tensorOpEquiv_pskhOp_transposeOp_diag`, `pskhOp_transposeOp_ne_pauliGKSTransposeMat`.
- **Frembs–Cavalcanti isomorphism**: `jordanProd`, `lieBracketOp`, `jordanProd_add_lieBracketOp`,
  `jordanProd_sub_lieBracketOp`, `IsOppositeTensorPositive`,
  `isOppositeTensorPositive_iff_exists_sum`, `transposeIdTensorMap`,
  `isOppositeTensorPositive_iff_isPositive_tensorOpEquiv`, `fcOpOp_eq_of_isHSOrthonormalBasis`,
  `isOppositeTensorPositive_fcOpOp_iff`, `isOppositeTensorPositive_fcOpOp_superAdjoint_iff`,
  `fcOp_eq_of_isHSOrthonormalBasis`, `transposeIdTensorMap_fcOpOp`, `fcOp_eq_choiTensorEquiv`,
  `fcEquiv`, `isPositive_tensorOpEquiv_fcOp_iff`, `fcOp_transposeOp_separation_witness`.

## Source correspondence

Cites `GCI_8.tex`: Section 5,
 and Figure 1 (, `CE.eps`) (`choiReshufflePerm`,
`choiReshufflePerm_involutive_and_cycles`,
`reindex_choiMatrixOfOp_eq_superOpMatrix_choiReshufflePerm`,
`transposeMatrixRep_choiReshufflePerm`),  (`stdN2Op`,
`isHSOrthonormalBasis_stdN2Op`),  (`superOpMatrix_stdN2Op_transposeOp`,
`choiMatrixOfOp_transposeOp_eq_transposeMatrixRep`, `not_posSemidef_transposeMatrixRep`),
 (`gksMatrix_pauliOpONB_transposeOp`, `not_posSemidef_pauliGKSTransposeMat`),
Subsection 5.1,  (`dPJOp_eq_sum_matrixUnitOp`,
`dPJOp_eq_of_isHSOrthonormalBasis`, `dPJEquiv`),
(`reindex_kronecker_dPJOp_transposeOp`, `charpoly_dPJTransposeMat`,
`eigenvalues_dPJTransposeMat`, `posSemidef_dPJTransposeMat`,
`isPositive_tensorOpEquiv_dPJOp_transposeOp`),
Subsection 5.2,  (`erratum_2_ps_dimension_mismatch`,
`erratum_2_ps_dimension_mismatch_general`, `psEquiv`, `psOp_pauliOpONB_eq_dPJOp`,
`psOp_matrixUnitOp_eq_choiTensorEquiv`, `isPositive_tensorOpEquiv_psOp_matrixUnitOp_iff`),
 (`pskhEquiv`, `pskhOp_one_eq_choiTensorEquiv`),
 (`isHSOrthonormalBasis_matrixUnitBasis_comp_unitary`,
`apply_conj_unitary_eq_sum_gksMatrix`, `tensorOpEquiv_pskhOp_star_unitary`,
`opToMatrix_tensorOpEquiv_pskhOp_star_unitary`,
`opToMatrix_tensorOpEquiv_pskhOp_transposeOp_diag`,
`pskhOp_transposeOp_ne_pauliGKSTransposeMat`),
Subsection 5.3,  (`jordanProd_add_lieBracketOp`),
 (`jordanProd_sub_lieBracketOp`), –
(`IsOppositeTensorPositive`, `oppositeTensor_mul_star_eq_sum`,
`isOppositeTensorPositive_iff_exists_sum`),  (`transposeIdTensorMap`,
`isOppositeTensorPositive_iff_isPositive_tensorOpEquiv`),  and
(`fcOpOp_eq_of_isHSOrthonormalBasis`, `isOppositeTensorPositive_fcOpOp_iff`,
`isOppositeTensorPositive_fcOpOp_superAdjoint_iff`),  and
(`fcOp_eq_of_isHSOrthonormalBasis`, `transposeIdTensorMap_fcOpOp`, `fcOp_eq_choiTensorEquiv`,
`fcEquiv`, `isPositive_tensorOpEquiv_fcOp_iff`, `fcOp_transposeOp_separation_witness`).

## Formalization notes

- Equation  in `GCI_8.tex` prints the codomain of
  the Paulsen–Shultz isomorphism as `(\mathbb{C}^N) \otimes (\mathbb{C}^M)` instead of
  $L(\mathbb{C}^N) \otimes L(\mathbb{C}^M)$; `erratum_2_ps_dimension_mismatch` and
  `erratum_2_ps_dimension_mismatch_general` prove the resulting dimension mismatch, and `psEquiv`
  targets the repaired codomain $(H_1 \to_{\mathbb{C}} H_1) \otimes_{\mathbb{C}}
  (H_2 \to_{\mathbb{C}} H_2)$.
- After , the concluding summary sentence in `GCI_8.tex` writes
  $(E_\alpha U)_{0 \le \alpha < N}$ as a minor typographical index-bound slip for
  $(E_\alpha U)_{0 \le \alpha < N^2}$; the basis family
  `fun p : ι × ι ↦ matrixUnitBasis e p ∘ₗ U` has cardinality $N^2$.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. $N = 2$ transposition benchmarks -/

section BenchmarksN2

/-- Row-major reindexing equivalence `Fin 2 × Fin 2 ≃ Fin 4` matching `stdN2Mat`. -/
def finTwoProdEquivFinFour : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun
    | (0, 0) => 0 | (0, 1) => 1
    | (1, 0) => 2 | (1, 1) => 3
  invFun
    | 0 => (0, 0) | 1 => (0, 1)
    | 2 => (1, 0) | 3 => (1, 1)
  left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by intro k; fin_cases k <;> rfl

theorem finTwoProdEquivFinFour_def :
    (finTwoProdEquivFinFour : Fin 2 × Fin 2 ≃ Fin 4) = finProdFinEquiv := by
  ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

@[simp, grind =] theorem finTwoProdEquivFinFour_apply (p : Fin 2 × Fin 2) :
    (finTwoProdEquivFinFour p).val = p.2.val + 2 * p.1.val := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

@[simp, grind =] theorem finTwoProdEquivFinFour_symm_apply (k : Fin 4) :
    finTwoProdEquivFinFour.symm k = (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩) := by
  fin_cases k <;> rfl

/-- The standard $N = 2$ matrix-unit operators $(E_0, E_1, E_2, E_3)$ on
`EuclideanSpace ℂ (Fin 2)`. -/
def stdN2Op (α : Fin 4) : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (stdN2Mat α).toEuclideanLin

theorem stdN2Op_def (α : Fin 4) : stdN2Op α = (stdN2Mat α).toEuclideanLin := rfl

@[simp, grind =] theorem stdN2Op_apply (α : Fin 4) (x : EuclideanSpace ℂ (Fin 2)) :
    stdN2Op α x = (stdN2Mat α).toEuclideanLin x := rfl

/-- Under `finTwoProdEquivFinFour`, `stdN2Op` coincides with `matrixUnitOp` for the standard
basis `EuclideanSpace.basisFun (Fin 2) ℂ`. -/
theorem stdN2Op_finTwoProdEquivFinFour (p : Fin 2 × Fin 2) :
    stdN2Op (finTwoProdEquivFinFour p) =
      matrixUnitOp (EuclideanSpace.basisFun (Fin 2) ℂ) p.1 p.2 := by
  let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  refine (opToMatrix e₂).injective ?_
  change opToMatrix e₂ (stdN2Op (finTwoProdEquivFinFour p)) =
    opToMatrix e₂ (matrixUnitOp e₂ p.1 p.2)
  rw [stdN2Op_def, ← opToMatrix_basisFun_symm (stdN2Mat _), StarAlgEquiv.apply_symm_apply,
    opToMatrix_matrixUnitOp]
  rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

/-- The standard $N = 2$ operator family `stdN2Op` is a Hilbert–Schmidt orthonormal basis. -/
theorem isHSOrthonormalBasis_stdN2Op : IsHSOrthonormalBasis stdN2Op := by
  let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  have hunit : IsHSOrthonormalBasis (fun p : Fin 2 × Fin 2 ↦ matrixUnitOp e₂ p.1 p.2) :=
    isHSOrthonormalBasis_matrixUnitOp e₂
  have heq : stdN2Op = (fun p : Fin 2 × Fin 2 ↦ matrixUnitOp e₂ p.1 p.2) ∘
      finTwoProdEquivFinFour.symm := by
    funext α; refine LinearMap.ext fun x ↦ ?_
    change stdN2Op α x = matrixUnitOp e₂ (finTwoProdEquivFinFour.symm α).1
      (finTwoProdEquivFinFour.symm α).2 x
    rw [← stdN2Op_finTwoProdEquivFinFour, Equiv.apply_symm_apply]
  rw [heq]
  refine ⟨⟨fun a ↦ hunit.1.1 (finTwoProdEquivFinFour.symm a), fun a b hab ↦
    hunit.1.2 (finTwoProdEquivFinFour.symm.injective.ne hab)⟩, ?_⟩
  rw [Set.range_comp, finTwoProdEquivFinFour.symm.range_eq_univ, Set.image_univ]; exact hunit.2

/-- The superoperator matrix of $2 \times 2$ transposition in `stdN2Op` is `transposeMatrixRep`. -/
theorem superOpMatrix_stdN2Op_transposeOp :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    superOpMatrix stdN2Op (transposeOp e₂) = transposeMatrixRep := by
  intro e₂; ext i j
  rw [superOpMatrix_apply, transposeMatrixRep_apply]
  have hswap (k : Fin 4) : transposeOp e₂ (stdN2Op k) = stdN2Op (Equiv.swap (1 : Fin 4) 2 k) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := finTwoProdEquivFinFour.surjective k
    rw [stdN2Op_finTwoProdEquivFinFour, transposeOp_matrixUnitOp,
      ← stdN2Op_finTwoProdEquivFinFour (b, a)]
    fin_cases a <;> fin_cases b <;> rfl
  rw [hswap j]
  exact (isHSOrthonormal_iff_ite stdN2Op).mp isHSOrthonormalBasis_stdN2Op.1 i
    (Equiv.swap (1 : Fin 4) 2 j)

/-- Reindexed by `finTwoProdEquivFinFour`, `transposeMatrixRep` is the Choi matrix of
$2 \times 2$ transposition. -/
theorem choiMatrixOfOp_transposeOp_eq_transposeMatrixRep :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    choiMatrixOfOp e₂ (transposeOp e₂) =
      transposeMatrixRep.submatrix finTwoProdEquivFinFour finTwoProdEquivFinFour := by
  intro e₂; ext ⟨i, k⟩ ⟨j, l⟩
  rw [choiMatrixOfOp_apply, transposeOp_matrixUnitOp, matrixUnitOp_apply, inner_smul_right,
    Matrix.submatrix_apply, transposeMatrixRep_apply]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
    simp [Equiv.swap_apply_def, Fin.ext_iff]

/-- Reindexing `choiMatrixOfOp e₂ (transposeOp e₂)` by `finTwoProdEquivFinFour` yields
`transposeMatrixRep`. -/
theorem reindex_choiMatrixOfOp_transposeOp :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    Matrix.reindex finTwoProdEquivFinFour finTwoProdEquivFinFour
      (choiMatrixOfOp e₂ (transposeOp e₂)) = transposeMatrixRep := by
  intro e₂; rw [choiMatrixOfOp_transposeOp_eq_transposeMatrixRep]; ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply]

/-- The $N = 2$ transposition matrix `transposeMatrixRep` is not positive semidefinite. -/
theorem not_posSemidef_transposeMatrixRep : ¬ transposeMatrixRep.PosSemidef := by
  intro hpos; let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  have hchoi : (choiMatrixOfOp e₂ (transposeOp e₂)).PosSemidef := by
    rw [choiMatrixOfOp_transposeOp_eq_transposeMatrixRep]
    exact (Matrix.posSemidef_submatrix_equiv finTwoProdEquivFinFour).mpr hpos
  have hcp := (isCompletelyPositive_iff_posSemidef_choiMatrixOfOp e₂ (transposeOp e₂)).mpr hchoi
  exact not_isCompletelyPositive_transposeOp (by rw [finrank_euclideanSpace_fin]) e₂ hcp

/-- Index-reshuffling permutation on `Fin 4 × Fin 4` exchanging the inner indices
$k \leftrightarrow j$ under `finTwoProdEquivFinFour`:
$((i, k), (j, l)) \mapsto ((i, j), (k, l))$ ( and Figure 1, ,
`CE.eps`). -/
def choiReshufflePerm : Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 where
  toFun p :=
    (finTwoProdEquivFinFour
        ((finTwoProdEquivFinFour.symm p.1).1, (finTwoProdEquivFinFour.symm p.2).1),
      finTwoProdEquivFinFour
        ((finTwoProdEquivFinFour.symm p.1).2, (finTwoProdEquivFinFour.symm p.2).2))
  invFun p :=
    (finTwoProdEquivFinFour
        ((finTwoProdEquivFinFour.symm p.1).1, (finTwoProdEquivFinFour.symm p.2).1),
      finTwoProdEquivFinFour
        ((finTwoProdEquivFinFour.symm p.1).2, (finTwoProdEquivFinFour.symm p.2).2))
  left_inv := by rintro ⟨r, c⟩; fin_cases r <;> fin_cases c <;> rfl
  right_inv := by rintro ⟨r, c⟩; fin_cases r <;> fin_cases c <;> rfl
theorem choiReshufflePerm_def :
    ⇑choiReshufflePerm = fun p : Fin 4 × Fin 4 ↦
      (finTwoProdEquivFinFour
          ((finTwoProdEquivFinFour.symm p.1).1, (finTwoProdEquivFinFour.symm p.2).1),
        finTwoProdEquivFinFour
          ((finTwoProdEquivFinFour.symm p.1).2, (finTwoProdEquivFinFour.symm p.2).2)) := rfl
@[simp, grind =] theorem choiReshufflePerm_apply (p : Fin 4 × Fin 4) :
    choiReshufflePerm p =
      (finTwoProdEquivFinFour
          ((finTwoProdEquivFinFour.symm p.1).1, (finTwoProdEquivFinFour.symm p.2).1),
        finTwoProdEquivFinFour
          ((finTwoProdEquivFinFour.symm p.1).2, (finTwoProdEquivFinFour.symm p.2).2)) := rfl
@[simp, grind =] theorem choiReshufflePerm_symm_apply (p : Fin 4 × Fin 4) :
    choiReshufflePerm.symm p = choiReshufflePerm p := rfl

/-- `choiReshufflePerm` (depicted in Figure 1, `CE.eps`) is an involution fixing the $8$ gray
entries $(r, c)$ with $k = j$, namely
`{(0,0), (0,1), (1,2), (1,3), (2,0), (2,1), (3,2), (3,3)}`, and decomposing into the $4$ red
double-arrow transpositions `(0, 2) ↔ (1, 0)`, `(0, 3) ↔ (1, 1)`, `(2, 2) ↔ (3, 0)`, and
`(2, 3) ↔ (3, 1)`. -/
theorem choiReshufflePerm_involutive_and_cycles :
    Function.Involutive choiReshufflePerm ∧
      (∀ r c : Fin 4, choiReshufflePerm (r, c) = (r, c) ↔
        (finTwoProdEquivFinFour.symm r).2 = (finTwoProdEquivFinFour.symm c).1) ∧
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ choiReshufflePerm p = p) =
        {(0, 0), (0, 1), (1, 2), (1, 3), (2, 0), (2, 1), (3, 2), (3, 3)} ∧
      choiReshufflePerm =
        (Equiv.swap ((0 : Fin 4), (2 : Fin 4)) (1, 0)).trans
          ((Equiv.swap (0, 3) (1, 1)).trans
            ((Equiv.swap (2, 2) (3, 0)).trans (Equiv.swap (2, 3) (3, 1)))) := by
  refine ⟨fun ⟨r, c⟩ ↦ by fin_cases r <;> fin_cases c <;> rfl,
    fun r c ↦ by fin_cases r <;> fin_cases c <;> decide,
    by ext ⟨r, c⟩; fin_cases r <;> fin_cases c <;> decide,
    Equiv.ext fun ⟨r, c⟩ ↦ by fin_cases r <;> fin_cases c <;> rfl⟩

/-- For every superoperator $\mathcal{E}$ on `EuclideanSpace ℂ (Fin 2)`, the reindexed Choi matrix
entry at `(r, c)` equals the `(superOpMatrix stdN2Op ℰ)ᵀ` entry at `choiReshufflePerm (r, c)`. -/
theorem reindex_choiMatrixOfOp_eq_superOpMatrix_choiReshufflePerm
    (ℰ : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) (r c : Fin 4) :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    (Matrix.reindex finTwoProdEquivFinFour finTwoProdEquivFinFour (choiMatrixOfOp e₂ ℰ)) r c =
      (superOpMatrix stdN2Op ℰ)ᵀ (choiReshufflePerm (r, c)).1 (choiReshufflePerm (r, c)).2 := by
  intro e₂
  obtain ⟨⟨i, k⟩, rfl⟩ := finTwoProdEquivFinFour.surjective r
  obtain ⟨⟨j, l⟩, rfl⟩ := finTwoProdEquivFinFour.surjective c
  have hp : choiReshufflePerm (finTwoProdEquivFinFour (i, k), finTwoProdEquivFinFour (j, l)) =
      (finTwoProdEquivFinFour (i, j), finTwoProdEquivFinFour (k, l)) := by
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> rfl
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, hp, Matrix.transpose_apply, superOpMatrix_apply,
    stdN2Op_finTwoProdEquivFinFour, stdN2Op_finTwoProdEquivFinFour, choiMatrixOfOp_apply,
    hsInner_matrixUnitOp_left]

/-- Permuting the entries of `transposeMatrixRep` ($\widetilde{\tau}$) by `choiReshufflePerm`
fixes `transposeMatrixRep` ($c(\tau) = \widetilde{\tau}$). -/
theorem transposeMatrixRep_choiReshufflePerm :
    Matrix.of (fun r c ↦
      transposeMatrixRep (choiReshufflePerm (r, c)).1 (choiReshufflePerm (r, c)).2) =
      transposeMatrixRep := by
  ext r c; fin_cases r <;> fin_cases c <;>
    simp [transposeMatrixRep_apply, Equiv.swap_apply_def, Fin.ext_iff]

private lemma pauli_transpose_matrix_identity (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (2⁻¹ : ℂ) • (M + TauCeti.pauli ![1, 0, 0] * M * TauCeti.pauli ![1, 0, 0] -
      TauCeti.pauli ![0, 1, 0] * M * TauCeti.pauli ![0, 1, 0] +
      TauCeti.pauli ![0, 0, 1] * M * TauCeti.pauli ![0, 0, 1]) = Mᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, TauCeti.pauli_apply] <;>
    ring

/-- The Pauli-basis GKS matrix of $2 \times 2$ transposition is
`pauliGKSTransposeMat = diag(1, 1, -1, 1)`. -/
theorem gksMatrix_pauliOpONB_transposeOp :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    gksMatrix pauliOpONB (transposeOp e₂) = pauliGKSTransposeMat := by
  intro e₂; rw [gksMatrix_eq_iff isHSOrthonormalBasis_pauliOpONB]; intro X
  refine (opToMatrix e₂).injective ?_
  change opToMatrix e₂ (transposeOp e₂ X) =
    opToMatrix e₂ (∑ α, ∑ β, pauliGKSTransposeMat α β •
      (pauliOpONB α ∘ₗ X ∘ₗ star (pauliOpONB β)))
  rw [opToMatrix_transposeOp, map_sum]
  have hpauli_star (α : Fin 4) : star (pauliOpONB α) = pauliOpONB α := by
    rw [pauliOpONB_def, ← opToMatrix_basisFun_symm (pauliONBMat α), ← map_star]
    congr 1; exact (isHermitian_pauliONBMat α).eq
  have hterm (α β : Fin 4) :
      opToMatrix e₂ (pauliGKSTransposeMat α β • (pauliOpONB α ∘ₗ X ∘ₗ star (pauliOpONB β))) =
        pauliGKSTransposeMat α β • (pauliONBMat α * opToMatrix e₂ X * pauliONBMat β) := by
    rw [map_smul, hpauli_star]
    change _ • (opToMatrix e₂ (pauliOpONB α * X * pauliOpONB β)) = _
    rw [map_mul, map_mul, pauliOpONB_def, pauliOpONB_def,
      ← opToMatrix_basisFun_symm (pauliONBMat α), ← opToMatrix_basisFun_symm (pauliONBMat β),
      StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
  simp_rw [map_sum, hterm]
  have hs2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
    calc ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ)
        = ((Real.sqrt 2 : ℂ) * Real.sqrt 2)⁻¹ := (mul_inv _ _).symm
      _ = ((2 : ℝ) : ℂ)⁻¹ := by norm_cast; rw [Real.mul_self_sqrt (by norm_num)]
      _ = 2⁻¹ := by norm_num
  have hdiag (α : Fin 4) :
      (∑ β : Fin 4, pauliGKSTransposeMat α β •
        (pauliONBMat α * opToMatrix e₂ X * pauliONBMat β)) =
      pauliGKSTransposeMat α α • (pauliONBMat α * opToMatrix e₂ X * pauliONBMat α) := by
    rw [Finset.sum_eq_single α]
    · intro β _ hβα; simp [pauliGKSTransposeMat_apply, hβα.symm]
    · intro hα; exact False.elim (hα (Finset.mem_univ α))
  simp_rw [hdiag, Fin.sum_univ_four, pauliGKSTransposeMat_apply, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    pauliONBMat_zero, pauliONBMat_one, pauliONBMat_two, pauliONBMat_three]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2, one_mul, mul_one, neg_mul,
    neg_smul, ← sub_eq_add_neg]
  rw [← smul_add, ← smul_sub, ← smul_add, pauli_transpose_matrix_identity]

/-- The Pauli GKS matrix `pauliGKSTransposeMat = diag(1, 1, -1, 1)` is not positive
semidefinite. -/
theorem not_posSemidef_pauliGKSTransposeMat : ¬ pauliGKSTransposeMat.PosSemidef := by
  rw [pauliGKSTransposeMat_def, Matrix.posSemidef_diagonal_iff]
  intro h; have h2 := h 2; norm_num at h2

end BenchmarksN2

/-! ### 2. The de Pillis–Jamiołkowski isomorphism -/

section DePillisJamiolkowski

section BasisIndependence
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

private lemma hsInner_matrixUnitOp_parseval {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (e : OrthonormalBasis ι ℂ H₁) (i j k l : ι) :
    ∑ a, star (hsInner (matrixUnitOp e i j) (F a)) * hsInner (matrixUnitOp e k l) (F a) =
      if k = i ∧ l = j then (1 : ℂ) else 0 := by
  classical
  have h1 : matrixUnitOp e i j = ∑ a, hsInner (F a) (matrixUnitOp e i j) • F a :=
    (hs_sum_repr hF (matrixUnitOp e i j)).symm
  have h2 : matrixUnitOp e k l = ∑ a, hsInner (F a) (matrixUnitOp e k l) • F a :=
    (hs_sum_repr hF (matrixUnitOp e k l)).symm
  have hinner : hsInner (matrixUnitOp e i j) (matrixUnitOp e k l) =
      ∑ a, star (hsInner (F a) (matrixUnitOp e i j)) * hsInner (F a) (matrixUnitOp e k l) := by
    conv_lhs => rw [h1, h2]
    rw [hsInner_sum_left]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hsInner_sum_right]
    simp_rw [hsInner_smul_left, hsInner_smul_right, (isHSOrthonormal_iff_ite F).mp hF.1]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  have hstar := congrArg star hinner
  rw [hsInner_matrixUnitOp] at hstar
  have hlhs : star (if i = k ∧ j = l then (1 : ℂ) else 0) =
      if k = i ∧ l = j then (1 : ℂ) else 0 := by
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]
  rw [hlhs, star_sum] at hstar
  refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hstar.symm
  rw [star_mul, star_star, ← hsInner_conj_symm (F a) (matrixUnitOp e i j), star_star,
    ← hsInner_conj_symm (F a) (matrixUnitOp e k l), mul_comm]

/-- Matrix-unit expansion of the de Pillis–Jamiołkowski map: for any Hilbert–Schmidt orthonormal
basis `F` of $L(\mathcal{H}_1)$ and any orthonormal basis `e` of $\mathcal{H}_1$,
`dPJOp F ℰ = ∑ i, ∑ j, matrixUnitOp e j i ⊗ₜ[ℂ] ℰ (matrixUnitOp e i j)`. -/
theorem dPJOp_eq_sum_matrixUnitOp {α ι : Type*} [Fintype α] [Fintype ι]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    dPJOp F ℰ = ∑ i, ∑ j, matrixUnitOp e j i ⊗ₜ[ℂ] ℰ (matrixUnitOp e i j) := by
  classical
  let hMU := isHSOrthonormalBasis_matrixUnitOp e
  have hF_repr (a : α) :
      F a = ∑ i, ∑ j, hsInner (matrixUnitOp e i j) (F a) • matrixUnitOp e i j := by
    simpa [Fintype.sum_prod_type] using (hs_sum_repr hMU (F a)).symm
  rw [dPJOp_def]
  have hterm (a : α) :
      star (F a) ⊗ₜ[ℂ] ℰ (F a) = ∑ i, ∑ j, ∑ k, ∑ l,
        (star (hsInner (matrixUnitOp e i j) (F a)) * hsInner (matrixUnitOp e k l) (F a)) •
          (matrixUnitOp e j i ⊗ₜ[ℂ] ℰ (matrixUnitOp e k l)) := by
    conv_lhs => rw [hF_repr a]
    simp only [star_sum, star_smul, star_matrixUnitOp, map_sum, map_smul]
    rw [TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hswap :
      (∑ k, ∑ a, ∑ l,
        (star (hsInner (matrixUnitOp e i j) (F a)) * hsInner (matrixUnitOp e k l) (F a)) •
          (matrixUnitOp e j i ⊗ₜ[ℂ] ℰ (matrixUnitOp e k l))) =
        ∑ k, ∑ l,
          (∑ a, star (hsInner (matrixUnitOp e i j) (F a)) *
            hsInner (matrixUnitOp e k l) (F a)) •
            (matrixUnitOp e j i ⊗ₜ[ℂ] ℰ (matrixUnitOp e k l)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_smul]
  rw [hswap]; simp_rw [hsInner_matrixUnitOp_parseval hF e i j]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj; simp [hlj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro k _ hki; exact Finset.sum_eq_zero fun l _ ↦ by simp [hki]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- **Basis independence** of the de Pillis–Jamiołkowski isomorphism: `dPJOp F ℰ = dPJOp G ℰ`
for any two Hilbert–Schmidt orthonormal bases `F` and `G` of $L(\mathcal{H}_1)$, regardless of
their index types. -/
theorem dPJOp_eq_of_isHSOrthonormalBasis {α β : Type*} [Fintype α] [Fintype β]
    {F : α → H₁ →ₗ[ℂ] H₁} {G : β → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (hG : IsHSOrthonormalBasis G) (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    dPJOp F ℰ = dPJOp G ℰ := by
  let e := stdOrthonormalBasis ℂ H₁
  rw [dPJOp_eq_sum_matrixUnitOp hF e ℰ, dPJOp_eq_sum_matrixUnitOp hG e ℰ]

/-- Inverse linear map to the de Pillis–Jamiołkowski isomorphism `dPJOp F`, independent of `F`,
sending $M \otimes N \mapsto (A \mapsto \mathrm{Tr}(M A)\, N)$. -/
def dPJInvOp :
    ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) →ₗ[ℂ] ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :=
  TensorProduct.lift
    { toFun M :=
        { toFun N :=
            { toFun A := (M ∘ₗ A).trace ℂ H₁ • N
              map_add' _ _ := by simp [LinearMap.comp_add, add_smul]
              map_smul' _ _ := by simp [LinearMap.comp_smul, smul_smul] }
          map_add' _ _ := by ext A; simp [smul_add]
          map_smul' _ _ := by ext A; exact smul_comm _ _ _ }
      map_add' _ _ := by ext N A; simp [LinearMap.add_comp, add_smul]
      map_smul' _ _ := by ext N A; simp [LinearMap.smul_comp, smul_smul] }
omit [FiniteDimensional ℂ H₁] in
theorem dPJInvOp_def (M : H₁ →ₗ[ℂ] H₁) (N : H₂ →ₗ[ℂ] H₂) (A : H₁ →ₗ[ℂ] H₁) :
    dPJInvOp (M ⊗ₜ[ℂ] N) A = (M ∘ₗ A).trace ℂ H₁ • N := rfl
omit [FiniteDimensional ℂ H₁] in
@[simp, grind =] theorem dPJInvOp_tmul (M : H₁ →ₗ[ℂ] H₁) (N : H₂ →ₗ[ℂ] H₂)
    (A : H₁ →ₗ[ℂ] H₁) : dPJInvOp (M ⊗ₜ[ℂ] N) A = (M ∘ₗ A).trace ℂ H₁ • N := rfl

/-- The de Pillis–Jamiołkowski isomorphism bundled as a $\mathbb{C}$-linear equivalence
$L(L(\mathcal{H}_1), L(\mathcal{H}_2)) \simeq_{\mathbb{C}}
L(\mathcal{H}_1) \otimes_{\mathbb{C}} L(\mathcal{H}_2)$. -/
def dPJEquiv {α : Type*} [Fintype α] {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) :
    ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ[ℂ] ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) where
  toFun := dPJOp F
  invFun := dPJInvOp
  left_inv ℰ := by
    refine LinearMap.ext fun A ↦ ?_
    rw [dPJOp_def, map_sum]; simp only [LinearMap.sum_apply]
    have hterm (a : α) : dPJInvOp (star (F a) ⊗ₜ[ℂ] ℰ (F a)) A = hsInner (F a) A • ℰ (F a) := by
      simp [hsInner_def]
    simp_rw [hterm, ← map_smul, ← map_sum, hs_sum_repr hF A]
  right_inv x := by
    have hdPJ_add (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
        dPJOp F (ℰ₁ + ℰ₂) = dPJOp F ℰ₁ + dPJOp F ℰ₂ := by
      simp [dPJOp_def, TensorProduct.tmul_add, Finset.sum_add_distrib]
    refine TensorProduct.inductionOn x (fun M N ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add, hdPJ_add, hx, hy])
    rw [dPJOp_def]
    have hcoeff (a : α) : dPJInvOp (M ⊗ₜ[ℂ] N) (F a) = hsInner (star M) (F a) • N := by
      simp [hsInner_def]
    simp_rw [hcoeff, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]; congr 1
    have hstar : ∑ a, hsInner (star M) (F a) • star (F a) =
        star (∑ a, hsInner (F a) (star M) • F a) := by
      simp [star_sum, star_smul, hsInner_conj_symm]
    rw [hstar, hs_sum_repr hF (star M), star_star]
  map_add' ℰ₁ ℰ₂ := by simp [dPJOp_def, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c ℰ := by simp [dPJOp_def, TensorProduct.tmul_smul, Finset.smul_sum]
theorem dPJEquiv_def {α : Type*} [Fintype α] {F : α → H₁ →ₗ[ℂ] H₁}
    (hF : IsHSOrthonormalBasis F) : ⇑(dPJEquiv (H₂ := H₂) hF) = dPJOp F := rfl
@[simp, grind =] theorem dPJEquiv_apply {α : Type*} [Fintype α] {F : α → H₁ →ₗ[ℂ] H₁}
    (hF : IsHSOrthonormalBasis F) (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    dPJEquiv hF ℰ = dPJOp F ℰ := rfl
theorem dPJEquiv_symm_apply {α : Type*} [Fintype α] {F : α → H₁ →ₗ[ℂ] H₁}
    (hF : IsHSOrthonormalBasis F) (x : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (dPJEquiv hF).symm x = dPJInvOp x := rfl
@[simp, grind =] theorem dPJEquiv_symm_tmul {α : Type*} [Fintype α] {F : α → H₁ →ₗ[ℂ] H₁}
    (hF : IsHSOrthonormalBasis F) (M : H₁ →ₗ[ℂ] H₁) (N : H₂ →ₗ[ℂ] H₂) (A : H₁ →ₗ[ℂ] H₁) :
    (dPJEquiv hF).symm (M ⊗ₜ[ℂ] N) A = (M ∘ₗ A).trace ℂ H₁ • N := rfl

end BasisIndependence

section BenchmarksDPJ

open Polynomial

/-- For any Hilbert–Schmidt orthonormal basis `F`, the matrix representation of
`dPJOp F (transposeOp e₂)` under `opToMatrix e₂ ⊗ opToMatrix e₂`, `kroneckerStarAlgEquiv`,
and `finTwoProdEquivFinFour` is `dPJTransposeMat`. -/
theorem reindex_kronecker_dPJOp_transposeOp {α : Type*} [Fintype α]
    {F : α → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hF : IsHSOrthonormalBasis F) :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    Matrix.reindex finTwoProdEquivFinFour finTwoProdEquivFinFour
      (Matrix.kroneckerStarAlgEquiv (Fin 2) (Fin 2) ℂ
        (Algebra.TensorProduct.map
          (opToMatrix e₂).toAlgEquiv.toAlgHom (opToMatrix e₂).toAlgEquiv.toAlgHom
          (dPJOp F (transposeOp e₂)))) = dPJTransposeMat := by
  intro e₂
  rw [← opToMatrix_tensorOpEquiv e₂ e₂, dPJOp_eq_sum_matrixUnitOp hF e₂ (transposeOp e₂)]
  simp only [map_sum, tensorOpEquiv_tmul, transposeOp_matrixUnitOp, opToMatrix_tensorMap,
    opToMatrix_matrixUnitOp]
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, dPJTransposeMat_apply]
  fin_cases u <;> fin_cases v <;> simp [Fin.sum_univ_two]

/-- The matrix of `tensorOpEquiv _ _ (dPJOp F (transposeOp e₂))` in the product basis equals
`transposeCounterexampleX` (and `dPJTransposeMat.submatrix finTwoProdEquivFinFour ...`). -/
theorem opToMatrix_tensorOpEquiv_dPJOp_transposeOp {α : Type*} [Fintype α]
    {F : α → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hF : IsHSOrthonormalBasis F) :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    opToMatrix (e₂.tensorProduct e₂) (tensorOpEquiv _ _ (dPJOp F (transposeOp e₂))) =
      dPJTransposeMat.submatrix finTwoProdEquivFinFour finTwoProdEquivFinFour := by
  intro e₂; have hre := reindex_kronecker_dPJOp_transposeOp hF
  change Matrix.reindex finTwoProdEquivFinFour finTwoProdEquivFinFour
      (Matrix.kroneckerStarAlgEquiv (Fin 2) (Fin 2) ℂ
        (Algebra.TensorProduct.map
          (opToMatrix e₂).toAlgEquiv.toAlgHom (opToMatrix e₂).toAlgEquiv.toAlgHom
          (dPJOp F (transposeOp e₂)))) = dPJTransposeMat at hre
  rw [← opToMatrix_tensorOpEquiv e₂ e₂] at hre
  rw [← hre]; ext ⟨a, b⟩ ⟨c, d⟩; simp

/-- `dPJTransposeMat` equals `transposeCounterexampleX` reindexed by `finTwoProdEquivFinFour`. -/
theorem dPJTransposeMat_eq_reindex_transposeCounterexampleX :
    dPJTransposeMat =
      Matrix.reindex finTwoProdEquivFinFour finTwoProdEquivFinFour transposeCounterexampleX := by
  ext u v; simp only [dPJTransposeMat_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    transposeCounterexampleX_apply]
  fin_cases u <;> fin_cases v <;> simp

/-- `dPJTransposeMat` is Hermitian. -/
theorem isHermitian_dPJTransposeMat : dPJTransposeMat.IsHermitian := by
  ext i j; simp [dPJTransposeMat_apply, and_comm]

/-- The characteristic polynomial of `dPJTransposeMat` is $X^3 (X - 2)$. -/
theorem charpoly_dPJTransposeMat : dPJTransposeMat.charpoly = X ^ 3 * (X - C 2) := by
  rw [dPJTransposeMat_eq_reindex_transposeCounterexampleX,
    Matrix.charpoly_reindex finTwoProdEquivFinFour, charpoly_transposeCounterexampleX]

/-- The eigenvalue multiset of `dPJTransposeMat` is $\{2, 0, 0, 0\}$. -/
theorem eigenvalues_dPJTransposeMat :
    Finset.univ.val.map isHermitian_dPJTransposeMat.eigenvalues = {2, 0, 0, 0} := by
  apply Multiset.map_injective Complex.ofReal_injective
  have hroots : dPJTransposeMat.charpoly.roots = {(2 : ℂ), 0, 0, 0} := by
    rw [charpoly_dPJTransposeMat,
      Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero)
        (Polynomial.X_sub_C_ne_zero 2)),
      Polynomial.roots_X_pow, Polynomial.roots_X_sub_C, add_comm]; rfl
  have heig : Multiset.map (RCLike.ofReal ∘ isHermitian_dPJTransposeMat.eigenvalues)
      Finset.univ.val = dPJTransposeMat.charpoly.roots :=
    isHermitian_dPJTransposeMat.roots_charpoly_eq_eigenvalues.symm
  rw [Multiset.map_map]
  change Multiset.map (RCLike.ofReal ∘ isHermitian_dPJTransposeMat.eigenvalues)
      Finset.univ.val = _
  rw [heig, hroots]; simp

/-- `dPJTransposeMat` is positive semidefinite. -/
theorem posSemidef_dPJTransposeMat : dPJTransposeMat.PosSemidef := by
  rw [dPJTransposeMat_eq_reindex_transposeCounterexampleX, Matrix.reindex_apply]
  exact (Matrix.posSemidef_submatrix_equiv finTwoProdEquivFinFour.symm).mpr
    transposeCounterexampleX_posSemidef

/-- The de Pillis–Jamiołkowski operator of $2 \times 2$ transposition is positive even though
transposition is not completely positive. -/
theorem isPositive_tensorOpEquiv_dPJOp_transposeOp {α : Type*} [Fintype α]
    {F : α → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hF : IsHSOrthonormalBasis F) :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    (tensorOpEquiv _ _ (dPJOp F (transposeOp e₂))).IsPositive ∧
      ¬ IsCompletelyPositive (transposeOp e₂) := by
  intro e₂
  refine ⟨?_, not_isCompletelyPositive_transposeOp (by rw [finrank_euclideanSpace_fin]) e₂⟩
  rw [← posSemidef_opToMatrix_iff (e₂.tensorProduct e₂),
    opToMatrix_tensorOpEquiv_dPJOp_transposeOp hF]
  exact (Matrix.posSemidef_submatrix_equiv finTwoProdEquivFinFour).mpr posSemidef_dPJTransposeMat

end BenchmarksDPJ

end DePillisJamiolkowski

/-! ### 3. Paulsen–Shultz and Paulsen–Shultz–Kye–Han (PSKH) isomorphisms -/

section PaulsenShultzAndPSKH

section Erratum2AndPS
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Dimension mismatch for  ($N = M = 2$ case): the printed codomain
`EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)` has complex dimension $4$, whereas the
superoperator domain has complex dimension $16$, so no linear equivalence can exist between
them. -/
theorem erratum_2_ps_dimension_mismatch :
    Module.finrank ℂ
        ((EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) = 16 ∧
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) = 4 ∧
      Module.finrank ℂ
          ((EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
            (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) ≠
        Module.finrank ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  have hdom : Module.finrank ℂ
      ((EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) = 16 := by
    rw [Module.finrank_linearMap, Module.finrank_linearMap, finrank_euclideanSpace_fin]
  have hcod :
      Module.finrank ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) = 4 := by
    rw [Module.finrank_tensorProduct, finrank_euclideanSpace_fin]
  exact ⟨hdom, hcod, by rw [hdom, hcod]; decide⟩

/-- Dimension mismatch for  (general case): whenever $(\dim \mathcal{H}_1)(\dim
\mathcal{H}_2) > 1$, the superoperator space has dimension $(N M)^2 \ne N M =
\dim(\mathcal{H}_1 \otimes \mathcal{H}_2)$, so no linear equivalence exists to the printed
codomain. -/
theorem erratum_2_ps_dimension_mismatch_general
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    (hdim : 1 < Module.finrank ℂ H₁ * Module.finrank ℂ H₂) :
    Module.finrank ℂ ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≠
        Module.finrank ℂ (H₁ ⊗[ℂ] H₂) ∧
      IsEmpty (((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) := by
  have hdom : Module.finrank ℂ ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) =
      (Module.finrank ℂ H₁ * Module.finrank ℂ H₂) ^ 2 := by
    rw [Module.finrank_linearMap, Module.finrank_linearMap, Module.finrank_linearMap]; ring
  have hcod : Module.finrank ℂ (H₁ ⊗[ℂ] H₂) = Module.finrank ℂ H₁ * Module.finrank ℂ H₂ :=
    Module.finrank_tensorProduct
  have hne : Module.finrank ℂ ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≠
      Module.finrank ℂ (H₁ ⊗[ℂ] H₂) := by rw [hdom, hcod]; nlinarith
  exact ⟨hne, ⟨fun e ↦ hne e.finrank_eq⟩⟩

/-- Inverse linear map to the repaired Paulsen–Shultz isomorphism `psOp F`. -/
def psInvOp [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α] (F : α → H₁ →ₗ[ℂ] H₁) :
    ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) →ₗ[ℂ] ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :=
  TensorProduct.lift
    { toFun M :=
        { toFun N :=
            { toFun A := (∑ a, hsInner (F a) M * hsInner (F a) A) • N
              map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib, add_smul]
              map_smul' _ _ := by simp [mul_left_comm, ← Finset.mul_sum, smul_smul] }
          map_add' _ _ := by ext A; simp [smul_add]
          map_smul' _ _ := by ext A; exact smul_comm _ _ _ }
      map_add' _ _ := by ext N A; simp [add_mul, Finset.sum_add_distrib, add_smul]
      map_smul' _ _ := by ext N A; simp [mul_assoc, ← Finset.mul_sum, smul_smul] }
theorem psInvOp_def [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α]
    (F : α → H₁ →ₗ[ℂ] H₁) (M : H₁ →ₗ[ℂ] H₁) (N : H₂ →ₗ[ℂ] H₂) (A : H₁ →ₗ[ℂ] H₁) :
    psInvOp F (M ⊗ₜ[ℂ] N) A = (∑ a, hsInner (F a) M * hsInner (F a) A) • N := rfl
@[simp, grind =] theorem psInvOp_tmul [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α]
    (F : α → H₁ →ₗ[ℂ] H₁) (M : H₁ →ₗ[ℂ] H₁) (N : H₂ →ₗ[ℂ] H₂) (A : H₁ →ₗ[ℂ] H₁) :
    psInvOp F (M ⊗ₜ[ℂ] N) A = (∑ a, hsInner (F a) M * hsInner (F a) A) • N := rfl

/-- The repaired Paulsen–Shultz linear equivalence
$L(L(\mathcal{H}_1), L(\mathcal{H}_2)) \simeq_{\mathbb{C}}
L(\mathcal{H}_1) \otimes_{\mathbb{C}} L(\mathcal{H}_2)$ associated with a Hilbert–Schmidt
orthonormal basis `F`. -/
def psEquiv [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) :
    ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ[ℂ] ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) where
  toFun := psOp F
  invFun := psInvOp F
  left_inv ℰ := by
    classical
    refine LinearMap.ext fun A ↦ ?_
    rw [psOp_def, map_sum]; simp only [LinearMap.sum_apply]
    have hterm (a : α) : psInvOp F (F a ⊗ₜ[ℂ] ℰ (F a)) A = hsInner (F a) A • ℰ (F a) := by
      rw [psInvOp_tmul]; simp_rw [(isHSOrthonormal_iff_ite F).mp hF.1]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    simp_rw [hterm, ← map_smul, ← map_sum, hs_sum_repr hF A]
  right_inv x := by
    have hps_add (ℰ₁ ℰ₂ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
        psOp F (ℰ₁ + ℰ₂) = psOp F ℰ₁ + psOp F ℰ₂ := by
      simp [psOp_def, TensorProduct.tmul_add, Finset.sum_add_distrib]
    refine TensorProduct.inductionOn x (fun M N ↦ ?_) (fun x y hx hy ↦ by
      rw [map_add, hps_add, hx, hy])
    rw [psOp_def]
    have hcoeff (a : α) : psInvOp F (M ⊗ₜ[ℂ] N) (F a) = hsInner (F a) M • N := by
      classical
      rw [psInvOp_tmul]; simp_rw [(isHSOrthonormal_iff_ite F).mp hF.1]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    simp_rw [hcoeff, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, hs_sum_repr hF M]
  map_add' ℰ₁ ℰ₂ := by simp [psOp_def, TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' c ℰ := by simp [psOp_def, TensorProduct.tmul_smul, Finset.smul_sum]
theorem psEquiv_def [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) :
    ⇑(psEquiv (H₂ := H₂) hF) = psOp F := rfl
@[simp, grind =] theorem psEquiv_apply [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : psEquiv hF ℰ = psOp F ℰ := rfl
theorem psEquiv_symm_apply [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (x : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) : (psEquiv hF).symm x = psInvOp F x := rfl
@[simp, grind =] theorem psEquiv_symm_tmul [FiniteDimensional ℂ H₁] {α : Type*} [Fintype α]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (M : H₁ →ₗ[ℂ] H₁) (N : H₂ →ₗ[ℂ] H₂) (A : H₁ →ₗ[ℂ] H₁) :
    (psEquiv hF).symm (M ⊗ₜ[ℂ] N) A = (∑ a, hsInner (F a) M * hsInner (F a) A) • N := rfl

/-- In the Hermitian Pauli basis `pauliOpONB`, `psOp pauliOpONB ℰ` coincides with `dPJOp
pauliOpONB ℰ`. -/
theorem psOp_pauliOpONB_eq_dPJOp
    (ℰ : (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    psOp pauliOpONB ℰ = dPJOp pauliOpONB ℰ := by
  rw [psOp_def, dPJOp_def]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hstar : star (pauliOpONB α) = pauliOpONB α := by
    rw [pauliOpONB_def, ← opToMatrix_basisFun_symm (pauliONBMat α), ← map_star]
    congr 1; exact (isHermitian_pauliONBMat α).eq
  rw [hstar]

/-- Because `pauliOpONB` is Hermitian, the Paulsen–Shultz operator of $2 \times 2$ transposition
in the Pauli basis is positive and fails to detect non-complete positivity. -/
theorem isPositive_tensorOpEquiv_psOp_pauliOpONB_transposeOp :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    (tensorOpEquiv _ _ (psOp pauliOpONB (transposeOp e₂))).IsPositive ∧
      ¬ IsCompletelyPositive (transposeOp e₂) := by
  intro e₂; rw [psOp_pauliOpONB_eq_dPJOp]
  exact isPositive_tensorOpEquiv_dPJOp_transposeOp isHSOrthonormalBasis_pauliOpONB

/-- In the standard matrix-unit basis `fun p ↦ matrixUnitOp e p.1 p.2`, `psOp` coincides with
`choiTensorEquiv e`. -/
theorem psOp_matrixUnitOp_eq_choiTensorEquiv [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    psOp (fun p : ι × ι ↦ matrixUnitOp e p.1 p.2) ℰ = choiTensorEquiv e ℰ := by
  rw [psOp_def, Fintype.sum_prod_type, choiTensorEquiv_eq_sum]

/-- In the matrix-unit basis, positivity of the Paulsen–Shultz operator characterizes complete
positivity. -/
theorem isPositive_tensorOpEquiv_psOp_matrixUnitOp_iff
    [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    (ℰ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (tensorOpEquiv H₁ H₂ (psOp (fun p : ι × ι ↦ matrixUnitOp e p.1 p.2) ℰ)).IsPositive ↔
      IsCompletelyPositive ℰ := by
  rw [psOp_matrixUnitOp_eq_choiTensorEquiv, choiTensorEquiv_apply, StarAlgEquiv.apply_symm_apply,
    isCompletelyPositive_iff_isPositive_choiOp e ℰ]

/-- In the matrix-unit basis, the Paulsen–Shultz operator of $2 \times 2$ transposition is not
positive. -/
theorem not_isPositive_tensorOpEquiv_psOp_matrixUnitOp_transposeOp :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    ¬ (tensorOpEquiv _ _
      (psOp (fun p : Fin 2 × Fin 2 ↦ matrixUnitOp e₂ p.1 p.2) (transposeOp e₂))).IsPositive := by
  intro e₂; rw [isPositive_tensorOpEquiv_psOp_matrixUnitOp_iff]
  exact not_isCompletelyPositive_transposeOp (by rw [finrank_euclideanSpace_fin]) e₂

end Erratum2AndPS

section PSKHSection
variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- The conjugation superoperator $\sigma_s(A) = s A s^*$ on $L(\mathcal{H}_1)$. -/
def sandwichOp (s : H₁ →ₗ[ℂ] H₁) : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁) where
  toFun A := s ∘ₗ A ∘ₗ star s
  map_add' _ _ := by simp [LinearMap.comp_add, LinearMap.add_comp]
  map_smul' _ _ := by simp [LinearMap.comp_smul, LinearMap.smul_comp]
theorem sandwichOp_def (s : H₁ →ₗ[ℂ] H₁) (A : H₁ →ₗ[ℂ] H₁) :
    sandwichOp s A = s ∘ₗ A ∘ₗ star s := rfl
@[simp, grind =] theorem sandwichOp_apply (s A : H₁ →ₗ[ℂ] H₁) :
    sandwichOp s A = s ∘ₗ A ∘ₗ star s := rfl
@[simp] theorem sandwichOp_one : sandwichOp (1 : H₁ →ₗ[ℂ] H₁) = LinearMap.id := by ext A; simp
@[simp] theorem sandwichOp_comp (s₁ s₂ : H₁ →ₗ[ℂ] H₁) :
    sandwichOp s₁ ∘ₗ sandwichOp s₂ = sandwichOp (s₁ ∘ₗ s₂) := by
  ext A v; change s₁ (s₂ (A (star s₂ (star s₁ v)))) = (s₁ * s₂) (A (star (s₁ * s₂) v))
  rw [star_mul, mul_apply_eq_comp, mul_apply_eq_comp]

/-- Relation between `pskhOp` and `choiTensorEquiv` via `sandwichOp`:
`pskhOp e s φ = choiTensorEquiv e (φ ∘ₗ sandwichOp s)`. -/
theorem pskhOp_eq_choiTensorEquiv_comp_sandwichOp {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (s : H₁ →ₗ[ℂ] H₁)
    (φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    pskhOp e s φ = choiTensorEquiv e (φ ∘ₗ sandwichOp s) := by
  rw [pskhOp_def, choiTensorEquiv_eq_sum]; simp [sandwichOp_apply]

/-- Specialization of `pskhOp` at `s = 1` recovers `choiTensorEquiv`. -/
@[simp] theorem pskhOp_one_eq_choiTensorEquiv {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) (φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    pskhOp e 1 φ = choiTensorEquiv e φ := by
  rw [pskhOp_eq_choiTensorEquiv_comp_sandwichOp, sandwichOp_one, LinearMap.comp_id]

/-- The Paulsen–Shultz–Kye–Han (PSKH) isomorphism bundled as a $\mathbb{C}$-linear equivalence
when `s : H₁ →ₗ[ℂ] H₁` is invertible (`IsUnit s`). -/
def pskhEquiv {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    {s : H₁ →ₗ[ℂ] H₁} (hs : IsUnit s) :
    ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ[ℂ] ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) where
  toFun := pskhOp e s
  invFun x := (choiTensorEquiv e).symm x ∘ₗ sandwichOp (hs.unit⁻¹ : (H₁ →ₗ[ℂ] H₁)ˣ).val
  left_inv φ := by
    dsimp only
    rw [pskhOp_eq_choiTensorEquiv_comp_sandwichOp, LinearEquiv.symm_apply_apply,
      LinearMap.comp_assoc, sandwichOp_comp]
    have hmul : s ∘ₗ (hs.unit⁻¹ : (H₁ →ₗ[ℂ] H₁)ˣ).val = 1 := by
      change s * (hs.unit⁻¹ : (H₁ →ₗ[ℂ] H₁)ˣ).val = 1; exact Units.mul_inv_of_eq hs.unit_spec.symm
    rw [hmul, sandwichOp_one, LinearMap.comp_id]
  right_inv x := by
    dsimp only
    rw [pskhOp_eq_choiTensorEquiv_comp_sandwichOp, LinearMap.comp_assoc, sandwichOp_comp]
    have hmul : (hs.unit⁻¹ : (H₁ →ₗ[ℂ] H₁)ˣ).val ∘ₗ s = 1 := by
      change (hs.unit⁻¹ : (H₁ →ₗ[ℂ] H₁)ˣ).val * s = 1; exact Units.inv_mul_of_eq hs.unit_spec.symm
    rw [hmul, sandwichOp_one, LinearMap.comp_id, LinearEquiv.apply_symm_apply]
  map_add' φ₁ φ₂ := by
    simp [pskhOp_eq_choiTensorEquiv_comp_sandwichOp, LinearMap.add_comp, map_add]
  map_smul' c φ := by
    simp [pskhOp_eq_choiTensorEquiv_comp_sandwichOp, LinearMap.smul_comp, map_smul]
theorem pskhEquiv_def {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    {s : H₁ →ₗ[ℂ] H₁} (hs : IsUnit s) : ⇑(pskhEquiv (H₂ := H₂) e hs) = pskhOp e s := rfl
@[simp, grind =] theorem pskhEquiv_apply {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ H₁)
    {s : H₁ →ₗ[ℂ] H₁} (hs : IsUnit s) (φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    pskhEquiv e hs φ = pskhOp e s φ := rfl
@[simp, grind =] theorem pskhEquiv_symm_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H₁) {s : H₁ →ₗ[ℂ] H₁} (hs : IsUnit s)
    (x : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (pskhEquiv e hs).symm x =
      (choiTensorEquiv e).symm x ∘ₗ sandwichOp (hs.unit⁻¹ : (H₁ →ₗ[ℂ] H₁)ˣ).val := rfl

/-- Right multiplication by a unitary operator preserves the Hilbert–Schmidt orthonormal basis
`matrixUnitBasis e`. -/
theorem isHSOrthonormalBasis_matrixUnitBasis_comp_unitary {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U) :
    IsHSOrthonormalBasis (fun p : ι × ι ↦ matrixUnitBasis e p ∘ₗ U) := by
  classical
  have hbase := isHSOrthonormalBasis_matrixUnitBasis e
  have hcard : Fintype.card (ι × ι) = Module.finrank ℂ H ^ 2 :=
    ((isHSOrthonormalBasis_iff_card (matrixUnitBasis e)).mp hbase).2
  refine (isHSOrthonormalBasis_iff_card _).mpr
    ⟨(isHSOrthonormal_iff_ite _).mpr fun p q ↦ ?_, hcard⟩
  rw [hsInner_comp_right, LinearMap.comp_assoc, ((isUnitaryOp_iff U).mp hU).2,
    Module.End.one_eq_id, LinearMap.comp_id]
  exact (isHSOrthonormal_iff_ite (matrixUnitBasis e)).mp hbase.1 p q

/-- GKS expansion of `φ (star U ∘ₗ A ∘ₗ U)` in the basis `matrixUnitBasis e p ∘ₗ U`. -/
theorem apply_conj_unitary_eq_sum_gksMatrix {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U)
    (φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (A : H →ₗ[ℂ] H) :
    φ (star U ∘ₗ A ∘ₗ U) =
      ∑ α, ∑ β, gksMatrix (fun p ↦ matrixUnitBasis e p ∘ₗ U) φ α β •
        (matrixUnitBasis e α ∘ₗ A ∘ₗ star (matrixUnitBasis e β)) := by
  let F : ι × ι → H →ₗ[ℂ] H := fun p ↦ matrixUnitBasis e p ∘ₗ U
  have hF := isHSOrthonormalBasis_matrixUnitBasis_comp_unitary e hU
  rw [eq_sum_gksMatrix hF φ (star U ∘ₗ A ∘ₗ U)]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  have hUstar : U * star U = 1 := ((isUnitaryOp_iff U).mp hU).2
  have hconj : F α ∘ₗ (star U ∘ₗ A ∘ₗ U) ∘ₗ star (F β) =
      matrixUnitBasis e α ∘ₗ A ∘ₗ star (matrixUnitBasis e β) := by
    change (matrixUnitBasis e α * U) * (star U * A * U) * star (matrixUnitBasis e β * U) =
      matrixUnitBasis e α * A * star (matrixUnitBasis e β)
    rw [star_mul]; simp only [mul_assoc]
    rw [← mul_assoc U (star U) _, hUstar, one_mul, ← mul_assoc U (star U) _, hUstar, one_mul]
  rw [hconj]

/-- Identification of the PSKH operator `pskhOp e (star U) φ` (mapped into $L(\mathcal{H} \otimes
\mathcal{H})$) with `choiOp e (φ ∘ₗ sandwichOp (star U))`. -/
theorem tensorOpEquiv_pskhOp_star_unitary {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℂ H) (U : H →ₗ[ℂ] H) (φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    tensorOpEquiv H H (pskhOp e (star U) φ) = choiOp e (φ ∘ₗ sandwichOp (star U)) := by
  rw [pskhOp_eq_choiTensorEquiv_comp_sandwichOp, choiTensorEquiv_apply,
    StarAlgEquiv.apply_symm_apply]

/-- For a unitary $U$ and $F_\alpha = E_\alpha U$, the matrix of the PSKH operator
`pskhOp e (star U) φ` coincides with the GKS matrix `gksMatrix F φ`. -/
theorem opToMatrix_tensorOpEquiv_pskhOp_star_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) {U : H →ₗ[ℂ] H} (hU : IsUnitaryOp U)
    (φ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    opToMatrix (e.tensorProduct e) (tensorOpEquiv H H (pskhOp e (star U) φ)) =
      gksMatrix (fun p ↦ matrixUnitBasis e p ∘ₗ U) φ := by
  rw [tensorOpEquiv_pskhOp_star_unitary, ← choiMatrixOfOp_def]
  refine (choiMatrixOfOp_eq_iff_apply_eq_sum e (φ ∘ₗ sandwichOp (star U)) _).mpr fun A ↦ ?_
  simp only [LinearMap.comp_apply, sandwichOp_apply, star_star, gksFamily_apply]
  exact apply_conj_unitary_eq_sum_gksMatrix e hU φ A

/-- General diagonal entry formula for the matrix of `pskhOp e s (transposeOp e)`: every diagonal
entry equals `‖⟪e k, s (e i)⟫_ℂ‖ ^ 2`. -/
theorem opToMatrix_tensorOpEquiv_pskhOp_transposeOp_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℂ H) (s : H →ₗ[ℂ] H) (i k : ι) :
    opToMatrix (e.tensorProduct e) (tensorOpEquiv H H (pskhOp e s (transposeOp e))) (i, k)
      (i, k) = ((‖⟪e k, s (e i)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [pskhOp_eq_choiTensorEquiv_comp_sandwichOp, choiTensorEquiv_apply,
    StarAlgEquiv.apply_symm_apply, ← choiMatrixOfOp_def, choiMatrixOfOp_apply,
    LinearMap.comp_apply, sandwichOp_apply]
  have htr : ⟪e k, transposeOp e (s ∘ₗ matrixUnitOp e i i ∘ₗ star s) (e k)⟫_ℂ =
      ⟪e k, (s ∘ₗ matrixUnitOp e i i ∘ₗ star s) (e k)⟫_ℂ := by
    rw [← opToMatrix_apply e (transposeOp e _), opToMatrix_transposeOp,
      Matrix.transpose_apply, opToMatrix_apply]
  rw [htr, LinearMap.comp_apply, LinearMap.comp_apply, matrixUnitOp_apply, map_smul,
    inner_smul_right, LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right,
    show ⟪s (e i), e k⟫_ℂ = star ⟪e k, s (e i)⟫_ℂ from (inner_conj_symm _ _).symm,
    Complex.star_def, RCLike.conj_mul]
  push_cast; rfl

/-- **Strict separation between GKS and PSKH** on `EuclideanSpace ℂ (Fin 2)`: for every operator
`s`, every diagonal entry of the PSKH matrix of `transposeOp e₂` is a nonnegative real number,
whereas `gksMatrix pauliOpONB (transposeOp e₂) 2 2 = -1`, so no `s` and no index bijection
`σ : Fin 2 × Fin 2 ≃ Fin 4` can equate the PSKH matrix with `pauliGKSTransposeMat`. -/
theorem pskhOp_transposeOp_ne_pauliGKSTransposeMat :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    (∀ (s : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (i k : Fin 2),
      0 ≤ (opToMatrix (e₂.tensorProduct e₂)
        (tensorOpEquiv _ _ (pskhOp e₂ s (transposeOp e₂))) (i, k) (i, k)).re ∧
      (opToMatrix (e₂.tensorProduct e₂)
        (tensorOpEquiv _ _ (pskhOp e₂ s (transposeOp e₂))) (i, k) (i, k)).im = 0) ∧
      gksMatrix pauliOpONB (transposeOp e₂) 2 2 = -1 ∧
      ∀ (s : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
        (σ : Fin 2 × Fin 2 ≃ Fin 4),
        Matrix.reindex σ σ
          (opToMatrix (e₂.tensorProduct e₂)
            (tensorOpEquiv _ _ (pskhOp e₂ s (transposeOp e₂)))) ≠ pauliGKSTransposeMat := by
  intro e₂
  have hdiag (s : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (i k : Fin 2) :
      0 ≤ (opToMatrix (e₂.tensorProduct e₂)
          (tensorOpEquiv _ _ (pskhOp e₂ s (transposeOp e₂))) (i, k) (i, k)).re ∧
        (opToMatrix (e₂.tensorProduct e₂)
          (tensorOpEquiv _ _ (pskhOp e₂ s (transposeOp e₂))) (i, k) (i, k)).im = 0 := by
    rw [opToMatrix_tensorOpEquiv_pskhOp_transposeOp_diag e₂ s i k, Complex.ofReal_re,
      Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩
  have hgks22 : gksMatrix pauliOpONB (transposeOp e₂) 2 2 = -1 := by
    rw [gksMatrix_pauliOpONB_transposeOp, pauliGKSTransposeMat_apply]; simp
  refine ⟨hdiag, hgks22, fun s σ hEq ↦ ?_⟩
  have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 2 2) hEq
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, pauliGKSTransposeMat_apply,
    Matrix.diagonal_apply_eq, Matrix.cons_val] at h22
  have hnonneg := (hdiag s (σ.symm 2).1 (σ.symm 2).2).1
  rw [h22] at hnonneg; norm_num at hnonneg

end PSKHSection

end PaulsenShultzAndPSKH

/-! ### 4. Frembs–Cavalcanti isomorphism -/

section FrembsCavalcanti

section JordanAndLie
variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- The Jordan product (anticommutator) $\{a, b\} = a b + b a$ on $L(\mathcal{H})$. -/
def jordanProd (a b : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := a ∘ₗ b + b ∘ₗ a
theorem jordanProd_def (a b : H →ₗ[ℂ] H) : jordanProd a b = a ∘ₗ b + b ∘ₗ a := rfl
@[simp, grind =] theorem jordanProd_apply (a b : H →ₗ[ℂ] H) (v : H) :
    jordanProd a b v = a (b v) + b (a v) := rfl

/-- Symmetry of the Jordan product: $\{a, b\} = \{b, a\}$. -/
theorem jordanProd_comm (a b : H →ₗ[ℂ] H) : jordanProd a b = jordanProd b a := by
  rw [jordanProd_def, jordanProd_def, add_comm]

/-- The Lie bracket (commutator) $[a, b] = a b - b a$ on $L(\mathcal{H})$. -/
def lieBracketOp (a b : H →ₗ[ℂ] H) : H →ₗ[ℂ] H := a ∘ₗ b - b ∘ₗ a
theorem lieBracketOp_def (a b : H →ₗ[ℂ] H) : lieBracketOp a b = a ∘ₗ b - b ∘ₗ a := rfl
@[simp, grind =] theorem lieBracketOp_apply (a b : H →ₗ[ℂ] H) (v : H) :
    lieBracketOp a b v = a (b v) - b (a v) := rfl

/-- Antisymmetry of the Lie bracket: $[a, b] = -[b, a]$. -/
theorem lieBracketOp_antisymm (a b : H →ₗ[ℂ] H) : lieBracketOp a b = -lieBracketOp b a := by
  rw [lieBracketOp_def, lieBracketOp_def, neg_sub]
@[simp] theorem lieBracketOp_self (a : H →ₗ[ℂ] H) : lieBracketOp a a = 0 := by
  rw [lieBracketOp_def, sub_self]

/-- Recovery of the associative product $a \cdot_+ b = \frac{1}{2}\{a,b\} + \frac{1}{2}[a,b] =
ab$. -/
theorem jordanProd_add_lieBracketOp (a b : H →ₗ[ℂ] H) :
    (1 / 2 : ℂ) • (jordanProd a b + lieBracketOp a b) = a ∘ₗ b := by
  ext v; simp only [LinearMap.smul_apply, LinearMap.add_apply, jordanProd_apply, lieBracketOp_apply,
    LinearMap.comp_apply]; module

/-- Recovery of the opposite associative product
$a \cdot_- b = \frac{1}{2}\{a,b\} - \frac{1}{2}[a,b] = ba =
(a^{\mathrm{op}} b^{\mathrm{op}})^{\mathrm{unop}}$. -/
theorem jordanProd_sub_lieBracketOp (a b : H →ₗ[ℂ] H) :
    (1 / 2 : ℂ) • (jordanProd a b - lieBracketOp a b) = b ∘ₗ a ∧
      b ∘ₗ a = (MulOpposite.op a * MulOpposite.op b).unop := by
  refine ⟨?_, by rw [← MulOpposite.op_mul, MulOpposite.unop_op]; rfl⟩
  ext v; simp only [LinearMap.smul_apply, LinearMap.sub_apply, jordanProd_apply, lieBracketOp_apply,
    LinearMap.comp_apply]; module

end JordanAndLie

section OppositeTensorAndTFC
variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- Positivity of an element $X \in L(\mathcal{H}_1)^{\mathrm{op}} \otimes_{\mathbb{C}}
L(\mathcal{H}_2)$, defined by $X = A A^*$ for some $A$. -/
def IsOppositeTensorPositive (X : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) : Prop :=
  ∃ A : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂), X = A * star A
theorem isOppositeTensorPositive_def (X : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsOppositeTensorPositive X =
      ∃ A : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂), X = A * star A := rfl
@[simp, grind =] theorem isOppositeTensorPositive_iff
    (X : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsOppositeTensorPositive X ↔
      ∃ A : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂), X = A * star A := Iff.rfl

omit [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] in
private lemma exists_fin_sum_opposite_tmul (A : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → H₁ →ₗ[ℂ] H₁) (b : Fin m → H₂ →ₗ[ℂ] H₂),
      A = ∑ k : Fin m, c k • (MulOpposite.op (a k) ⊗ₜ[ℂ] b k) := by
  refine TensorProduct.inductionOn A (fun x y ↦ ⟨1, fun _ ↦ 1, fun _ ↦ x.unop, fun _ ↦ y, by simp⟩)
    ?_
  rintro _ _ ⟨m₁, c₁, a₁, b₁, rfl⟩ ⟨m₂, c₂, a₂, b₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append a₁ a₂, Fin.append b₁ b₂, ?_⟩
  rw [Fin.sum_univ_add]; congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.append_left]
  · exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.append_right]

/-- Finite-sum expansion (–) of $A A^*$ in
$L(\mathcal{H}_1)^{\mathrm{op}} \otimes_{\mathbb{C}} L(\mathcal{H}_2)$. -/
theorem oppositeTensor_mul_star_eq_sum {m : ℕ} (c : Fin m → ℂ)
    (a : Fin m → H₁ →ₗ[ℂ] H₁) (b : Fin m → H₂ →ₗ[ℂ] H₂) :
    let A : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂) :=
      ∑ k : Fin m, c k • (MulOpposite.op (a k) ⊗ₜ[ℂ] b k)
    A * star A = ∑ k : Fin m, ∑ l : Fin m,
      (c k * star (c l)) •
        (MulOpposite.op (star (a l) ∘ₗ a k) ⊗ₜ[ℂ] (b k ∘ₗ star (b l))) := by
  intro A
  have hstar : star A =
      ∑ l : Fin m, star (c l) • (MulOpposite.op (star (a l)) ⊗ₜ[ℂ] star (b l)) := by
    simp [A, star_sum, star_smul]
  rw [hstar]; dsimp only [A]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.TensorProduct.tmul_mul_tmul, ← MulOpposite.op_mul]; rfl

/-- Characterization of `IsOppositeTensorPositive` by finite-sum positive-form expansions. -/
theorem isOppositeTensorPositive_iff_exists_sum
    (X : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsOppositeTensorPositive X ↔
      ∃ (m : ℕ) (c : Fin m → ℂ) (a : Fin m → H₁ →ₗ[ℂ] H₁) (b : Fin m → H₂ →ₗ[ℂ] H₂),
        X = ∑ k : Fin m, ∑ l : Fin m,
          (c k * star (c l)) •
            (MulOpposite.op (star (a l) ∘ₗ a k) ⊗ₜ[ℂ] (b k ∘ₗ star (b l))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, rfl⟩; obtain ⟨m, c, a, b, hA⟩ := exists_fin_sum_opposite_tmul A
    exact ⟨m, c, a, b, hA ▸ oppositeTensor_mul_star_eq_sum c a b⟩
  · rintro ⟨m, c, a, b, rfl⟩
    exact ⟨∑ k : Fin m, c k • (MulOpposite.op (a k) ⊗ₜ[ℂ] b k),
      (oppositeTensor_mul_star_eq_sum c a b).symm⟩

/-- The $\star$-algebra isomorphism $\tau \otimes \mathbbm{1} :
L(\mathcal{H}_1)^{\mathrm{op}} \otimes_{\mathbb{C}} L(\mathcal{H}_2) \simeq_{\star}
L(\mathcal{H}_1) \otimes_{\mathbb{C}} L(\mathcal{H}_2)$ induced by transposition `e₁`. -/
def transposeIdTensorMap {ι : Type*} [Fintype ι] (e₁ : OrthonormalBasis ι ℂ H₁) :
    ((H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃⋆ₐ[ℂ]
      ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :=
  StarAlgEquiv.ofAlgEquiv
    (Algebra.TensorProduct.congr (transposeOpStarAlgEquiv e₁).toAlgEquiv AlgEquiv.refl)
    fun x ↦ x.inductionOn
      (fun a b ↦ by simp [TensorProduct.star_tmul, transposeOpStarAlgEquiv_apply, transposeOp_star])
      (fun x y hx hy ↦ by simp [star_add, map_add, hx, hy])
theorem transposeIdTensorMap_def {ι : Type*} [Fintype ι] (e₁ : OrthonormalBasis ι ℂ H₁)
    (x : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    transposeIdTensorMap (H₂ := H₂) e₁ x =
      Algebra.TensorProduct.congr (transposeOpStarAlgEquiv e₁).toAlgEquiv AlgEquiv.refl x := rfl
@[simp, grind =] theorem transposeIdTensorMap_tmul {ι : Type*} [Fintype ι]
    (e₁ : OrthonormalBasis ι ℂ H₁) (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂) :
    transposeIdTensorMap e₁ (MulOpposite.op A ⊗ₜ[ℂ] B) = transposeOp e₁ A ⊗ₜ[ℂ] B := rfl
@[simp, grind =] theorem transposeIdTensorMap_symm_tmul {ι : Type*} [Fintype ι]
    (e₁ : OrthonormalBasis ι ℂ H₁) (A : H₁ →ₗ[ℂ] H₁) (B : H₂ →ₗ[ℂ] H₂) :
    (transposeIdTensorMap e₁).symm (A ⊗ₜ[ℂ] B) =
      MulOpposite.op (transposeOp e₁ A) ⊗ₜ[ℂ] B := rfl

/-- Explicit image of a positive finite-sum expansion under `transposeIdTensorMap e₁`. -/
theorem transposeIdTensorMap_mul_star_sum {ι : Type*} [Fintype ι]
    (e₁ : OrthonormalBasis ι ℂ H₁) {m : ℕ} (c : Fin m → ℂ)
    (a : Fin m → H₁ →ₗ[ℂ] H₁) (b : Fin m → H₂ →ₗ[ℂ] H₂) :
    let A : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂) :=
      ∑ k : Fin m, c k • (MulOpposite.op (a k) ⊗ₜ[ℂ] b k)
    transposeIdTensorMap e₁ (A * star A) =
      ∑ k : Fin m, ∑ l : Fin m, (c k * star (c l)) •
        ((transposeOp e₁ (a k) ∘ₗ star (transposeOp e₁ (a l))) ⊗ₜ[ℂ] (b k ∘ₗ star (b l))) := by
  intro A; rw [oppositeTensor_mul_star_eq_sum c a b, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, transposeIdTensorMap_tmul, transposeOp_comp, transposeOp_star]

/-- Positivity in $L(\mathcal{H}_1)^{\mathrm{op}} \otimes_{\mathbb{C}} L(\mathcal{H}_2)$ is
equivalent to operator positivity in $L(\mathcal{H}_1 \otimes \mathcal{H}_2)$ after applying
`transposeIdTensorMap e₁`. -/
theorem isOppositeTensorPositive_iff_isPositive_tensorOpEquiv {ι : Type*} [Fintype ι]
    (e₁ : OrthonormalBasis ι ℂ H₁) (X : (H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsOppositeTensorPositive X ↔
      (tensorOpEquiv H₁ H₂ (transposeIdTensorMap e₁ X)).IsPositive := by
  let Ψ : ((H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃⋆ₐ[ℂ] ((H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂)) :=
    (transposeIdTensorMap e₁).trans (tensorOpEquiv H₁ H₂)
  change IsOppositeTensorPositive X ↔ (Ψ X).IsPositive
  constructor
  · rintro ⟨A, rfl⟩; rw [map_mul, map_star]
    exact LinearMap.isPositive_self_comp_adjoint (Ψ A)
  · intro hpos
    let b := stdOrthonormalBasis ℂ (H₁ ⊗[ℂ] H₂); let n := Module.finrank ℂ (H₁ ⊗[ℂ] H₂)
    have hM : (opToMatrix b (Ψ X)).PosSemidef := (posSemidef_opToMatrix_iff b (Ψ X)).mpr hpos
    let U : Matrix (Fin n) (Fin n) ℂ :=
      (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
    let D : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal fun i ↦ ((Real.sqrt (hM.isHermitian.eigenvalues i) : ℝ) : ℂ)
    let R : Matrix (Fin n) (Fin n) ℂ := U * D
    have hD_star : star D = D := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [D]
      · simp [D, hij, Ne.symm hij]
    have hD_mul : D * D = Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Matrix.PosSemidef.eigenvalues_nonneg hM i)]
        rfl
      · simp [D, hij]
    have hR : opToMatrix b (Ψ X) = R * star R := by
      conv_lhs => rw [hM.isHermitian.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]
      change U * Matrix.diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * star U =
        U * D * star (U * D)
      rw [star_mul, hD_star, ← mul_assoc, mul_assoc U D D, hD_mul]
    let S : (H₁ ⊗[ℂ] H₂) →ₗ[ℂ] (H₁ ⊗[ℂ] H₂) := (opToMatrix b).symm R
    have hS : Ψ X = S * star S := by
      refine (opToMatrix b).injective ?_
      change opToMatrix b (Ψ X) = opToMatrix b (S * star S)
      rw [map_mul, map_star, show opToMatrix b S = R from StarAlgEquiv.apply_symm_apply _ _, hR]
    refine ⟨Ψ.symm S, EquivLike.injective Ψ ?_⟩
    rw [map_mul, map_star, StarAlgEquiv.apply_symm_apply, hS]

omit [FiniteDimensional ℂ H₂] in
/-- Matrix-unit expansion of the opposite-algebra Frembs–Cavalcanti operator `fcOpOp F Φstar`. -/
theorem fcOpOp_eq_sum_matrixUnitOp {α ι : Type*} [Fintype α] [Fintype ι]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) (e : OrthonormalBasis ι ℂ H₁)
    (Φstar : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    fcOpOp F Φstar =
      ∑ i, ∑ j, MulOpposite.op (matrixUnitOp e j i) ⊗ₜ[ℂ] Φstar (matrixUnitOp e i j) := by
  let L : ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ[ℂ] ((H₁ →ₗ[ℂ] H₁)ᵐᵒᵖ ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :=
    TensorProduct.AlgebraTensorModule.congr
      (MulOpposite.opLinearEquiv ℂ) (LinearEquiv.refl ℂ (H₂ →ₗ[ℂ] H₂))
  have hd : L (dPJOp F Φstar) = fcOpOp F Φstar := by
    rw [dPJOp_def, fcOpOp_def, map_sum]; exact Finset.sum_congr rfl fun a _ ↦ rfl
  rw [← hd, dPJOp_eq_sum_matrixUnitOp hF e Φstar, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ rfl

omit [FiniteDimensional ℂ H₂] in
/-- **Basis independence** of the opposite-algebra Frembs–Cavalcanti operator:
`fcOpOp F Φstar` is independent of the Hilbert–Schmidt orthonormal basis `F` (even across
distinct index types). -/
theorem fcOpOp_eq_of_isHSOrthonormalBasis {α β : Type*} [Fintype α] [Fintype β]
    {F : α → H₁ →ₗ[ℂ] H₁} {G : β → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (hG : IsHSOrthonormalBasis G) (Φstar : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    fcOpOp F Φstar = fcOpOp G Φstar := by
  let e := stdOrthonormalBasis ℂ H₁
  rw [fcOpOp_eq_sum_matrixUnitOp hF e Φstar, fcOpOp_eq_sum_matrixUnitOp hG e Φstar]

/-- Relating `transposeIdTensorMap e₁ (fcOpOp F Φ)` and `fcOp F e₁ Φ`. -/
theorem transposeIdTensorMap_fcOpOp {α ι : Type*} [Fintype α] [Fintype ι]
    (F : α → H₁ →ₗ[ℂ] H₁) (e₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    transposeIdTensorMap e₁ (fcOpOp F Φ) = fcOp F e₁ Φ := by
  rw [fcOpOp_def, fcOp_def, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [transposeIdTensorMap_tmul, conjOp_def]

/-- Coincidence of the Frembs–Cavalcanti matrix-conjugate operator `fcOp F e₁ Φ` with the Choi
tensor operator `choiTensorEquiv e₁ Φ` for any Hilbert–Schmidt orthonormal basis `F`. -/
theorem fcOp_eq_choiTensorEquiv {α ι : Type*} [Fintype α] [Fintype ι]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) (e₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    fcOp F e₁ Φ = choiTensorEquiv e₁ Φ := by
  rw [← transposeIdTensorMap_fcOpOp, fcOpOp_eq_sum_matrixUnitOp hF e₁ Φ, map_sum,
    choiTensorEquiv_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [transposeIdTensorMap_tmul, transposeOp_matrixUnitOp]

/-- **Basis independence** of the matrix-conjugate Frembs–Cavalcanti operator:
`fcOp F e₁ Φ` is independent of the Hilbert–Schmidt orthonormal basis `F`. -/
theorem fcOp_eq_of_isHSOrthonormalBasis {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    {F : α → H₁ →ₗ[ℂ] H₁} {G : β → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (hG : IsHSOrthonormalBasis G) (e₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    fcOp F e₁ Φ = fcOp G e₁ Φ := by
  rw [fcOp_eq_choiTensorEquiv hF e₁ Φ, fcOp_eq_choiTensorEquiv hG e₁ Φ]

/-- **Frembs–Cavalcanti theorem**: for any Hilbert–Schmidt orthonormal basis `F`,
`fcOpOp F Φstar` is positive in $L(\mathcal{H}_1)^{\mathrm{op}} \otimes_{\mathbb{C}}
L(\mathcal{H}_2)$ iff `Φstar` is completely positive. -/
theorem isOppositeTensorPositive_fcOpOp_iff {α : Type*} [Fintype α]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (Φstar : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    IsOppositeTensorPositive (fcOpOp F Φstar) ↔ IsCompletelyPositive Φstar := by
  let e₁ := stdOrthonormalBasis ℂ H₁
  rw [isOppositeTensorPositive_iff_isPositive_tensorOpEquiv e₁, transposeIdTensorMap_fcOpOp,
    fcOp_eq_choiTensorEquiv hF e₁, choiTensorEquiv_apply, StarAlgEquiv.apply_symm_apply,
    isCompletelyPositive_iff_isPositive_choiOp e₁ Φstar]

/-- Adjoint corollary of : `fcOpOp F (superAdjoint Φ)` is positive in
$L(\mathcal{H}_1)^{\mathrm{op}} \otimes_{\mathbb{C}} L(\mathcal{H}_2)$ iff `Φ` is completely
positive. -/
theorem isOppositeTensorPositive_fcOpOp_superAdjoint_iff {α : Type*} [Fintype α]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F)
    (Φ : (H₂ →ₗ[ℂ] H₂) →ₗ[ℂ] (H₁ →ₗ[ℂ] H₁)) :
    IsOppositeTensorPositive (fcOpOp F (superAdjoint Φ)) ↔ IsCompletelyPositive Φ := by
  rw [isOppositeTensorPositive_fcOpOp_iff hF (superAdjoint Φ),
    isCompletelyPositive_superAdjoint_iff]

/-- The Frembs–Cavalcanti matrix-conjugate isomorphism bundled as a $\mathbb{C}$-linear
equivalence. -/
def fcEquiv {α ι : Type*} [Fintype α] [Fintype ι] {F : α → H₁ →ₗ[ℂ] H₁}
    (hF : IsHSOrthonormalBasis F) (e₁ : OrthonormalBasis ι ℂ H₁) :
    ((H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) ≃ₗ[ℂ] ((H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) where
  toFun := fcOp F e₁
  invFun := (choiTensorEquiv e₁).symm
  left_inv Φ := by rw [fcOp_eq_choiTensorEquiv hF e₁ Φ, LinearEquiv.symm_apply_apply]
  right_inv x := by rw [fcOp_eq_choiTensorEquiv hF e₁, LinearEquiv.apply_symm_apply]
  map_add' Φ₁ Φ₂ := by simp [fcOp_eq_choiTensorEquiv hF e₁, map_add]
  map_smul' c Φ := by simp [fcOp_eq_choiTensorEquiv hF e₁, map_smul]
theorem fcEquiv_def {α ι : Type*} [Fintype α] [Fintype ι] {F : α → H₁ →ₗ[ℂ] H₁}
    (hF : IsHSOrthonormalBasis F) (e₁ : OrthonormalBasis ι ℂ H₁) :
    ⇑(fcEquiv (H₂ := H₂) hF e₁) = fcOp F e₁ := rfl
@[simp, grind =] theorem fcEquiv_apply {α ι : Type*} [Fintype α] [Fintype ι]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) (e₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) : fcEquiv hF e₁ Φ = fcOp F e₁ Φ := rfl
@[simp, grind =] theorem fcEquiv_symm_apply {α ι : Type*} [Fintype α] [Fintype ι]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) (e₁ : OrthonormalBasis ι ℂ H₁)
    (x : (H₁ →ₗ[ℂ] H₁) ⊗[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (fcEquiv hF e₁).symm x = (choiTensorEquiv e₁).symm x := rfl

/-- **Frembs–Cavalcanti matrix-conjugate theorem**: for any Hilbert–Schmidt
orthonormal basis `F` and orthonormal basis `e₁`, `tensorOpEquiv H₁ H₂ (fcOp F e₁ Φ)` is
positive iff `Φ` is completely positive. -/
theorem isPositive_tensorOpEquiv_fcOp_iff {α ι : Type*} [Fintype α] [Fintype ι]
    {F : α → H₁ →ₗ[ℂ] H₁} (hF : IsHSOrthonormalBasis F) (e₁ : OrthonormalBasis ι ℂ H₁)
    (Φ : (H₁ →ₗ[ℂ] H₁) →ₗ[ℂ] (H₂ →ₗ[ℂ] H₂)) :
    (tensorOpEquiv H₁ H₂ (fcOp F e₁ Φ)).IsPositive ↔ IsCompletelyPositive Φ := by
  rw [fcOp_eq_choiTensorEquiv hF e₁ Φ, choiTensorEquiv_apply, StarAlgEquiv.apply_symm_apply,
    isCompletelyPositive_iff_isPositive_choiOp e₁ Φ]

end OppositeTensorAndTFC

section SeparationN2

private lemma fcOp_transposeOp_mat_eq {α : Type*} [Fintype α]
    {F : α → EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hF : IsHSOrthonormalBasis F) :
    Matrix.reindex finTwoProdEquivFinFour finTwoProdEquivFinFour
      (opToMatrix ((EuclideanSpace.basisFun (Fin 2) ℂ).tensorProduct
          (EuclideanSpace.basisFun (Fin 2) ℂ))
        (tensorOpEquiv (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
          (fcOp F (EuclideanSpace.basisFun (Fin 2) ℂ)
            (transposeOp (EuclideanSpace.basisFun (Fin 2) ℂ))))) = transposeMatrixRep := by
  rw [fcOp_eq_choiTensorEquiv hF (EuclideanSpace.basisFun (Fin 2) ℂ), choiTensorEquiv_apply,
    StarAlgEquiv.apply_symm_apply, ← choiMatrixOfOp_def]
  exact reindex_choiMatrixOfOp_transposeOp

/-- $N = 2$ separation witness for the Frembs–Cavalcanti isomorphism vs. GKS: in both the
standard basis `stdN2Op` and the Pauli basis `pauliOpONB`, `fcOp` of $2 \times 2$ transposition
has matrix `transposeMatrixRep` (hence is not positive), whereas the Pauli GKS matrix is
`pauliGKSTransposeMat`. -/
theorem fcOp_transposeOp_separation_witness :
    let e₂ := EuclideanSpace.basisFun (Fin 2) ℂ
    Matrix.reindex finTwoProdEquivFinFour finTwoProdEquivFinFour
        (opToMatrix (e₂.tensorProduct e₂)
          (tensorOpEquiv (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
            (fcOp stdN2Op e₂ (transposeOp e₂)))) = transposeMatrixRep ∧
      Matrix.reindex finTwoProdEquivFinFour finTwoProdEquivFinFour
        (opToMatrix (e₂.tensorProduct e₂)
          (tensorOpEquiv (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
            (fcOp pauliOpONB e₂ (transposeOp e₂)))) = transposeMatrixRep ∧
      ¬ (tensorOpEquiv (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
          (fcOp stdN2Op e₂ (transposeOp e₂))).IsPositive ∧
      ¬ (tensorOpEquiv (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))
          (fcOp pauliOpONB e₂ (transposeOp e₂))).IsPositive ∧
      gksMatrix pauliOpONB (transposeOp e₂) = pauliGKSTransposeMat ∧
      transposeMatrixRep ≠ pauliGKSTransposeMat := by
  intro e₂
  have hncp : ¬ IsCompletelyPositive (transposeOp e₂) :=
    not_isCompletelyPositive_transposeOp (by rw [finrank_euclideanSpace_fin]) e₂
  have hne : transposeMatrixRep ≠ pauliGKSTransposeMat := fun heq ↦ by
    have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ ↦ M 2 2) heq
    simp [transposeMatrixRep_apply, pauliGKSTransposeMat_apply] at h22
  refine ⟨fcOp_transposeOp_mat_eq isHSOrthonormalBasis_stdN2Op,
    fcOp_transposeOp_mat_eq isHSOrthonormalBasis_pauliOpONB, ?_, ?_,
    gksMatrix_pauliOpONB_transposeOp, hne⟩
  · rw [isPositive_tensorOpEquiv_fcOp_iff isHSOrthonormalBasis_stdN2Op]; exact hncp
  · rw [isPositive_tensorOpEquiv_fcOp_iff isHSOrthonormalBasis_pauliOpONB]; exact hncp

end SeparationN2

end FrembsCavalcanti

end Papers.arxiv_2408_03086
