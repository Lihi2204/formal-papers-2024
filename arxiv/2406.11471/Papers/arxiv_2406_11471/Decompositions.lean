module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas El Hachimi, Khalide Jbilou, Ahmed
   Ratnani, "Non-negative Einstein tensor factorization for unmixing hyperspectral images",
   arXiv:2406.11471 (v1), https://arxiv.org/abs/2406.11471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.11471/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2406_11471.Preliminaries

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Einstein Tensor Singular Value Decomposition, One-Sided Inverses, and QR Decomposition

This module formalizes the Einstein tensor singular value decomposition (SVD), singular-value outer
product expansion and Einstein rank identity, left and right Einstein tensor inverses, and the
Gram–Schmidt Tensor Einstein QR (E-QR) decomposition under standard Lean axioms for
`arXiv:2406.11471v1`.

## Main declarations

- `Papers.«arxiv-2406.11471».tensorSingularValues`,
  `Papers.«arxiv-2406.11471».tensorSingularValues_nonneg`,
  `Papers.«arxiv-2406.11471».tensorSingularValues_antitone`,
  `Papers.«arxiv-2406.11471».card_tensorSingularValues_ne_zero_eq_einsteinRank`: ordered nonnegative
  singular values of a mode-split tensor and characterization of `einsteinRank` as the number of
  nonzero singular values.
- `Papers.«arxiv-2406.11471».exists_tensor_svd_pseudoDiagonal`,
  `Papers.«arxiv-2406.11471».exists_tensor_svd_modeDiagonal`,
  `Papers.«arxiv-2406.11471».exists_tensor_svd_outerProd_sum`: general rectangular Einstein tensor
  SVD with pseudo-diagonal core, square mode-diagonal specialization, and orthonormal outer-product
  singular-value expansion.
- `Papers.«arxiv-2406.11471».HasLeftTensorInverse`,
  `Papers.«arxiv-2406.11471».HasRightTensorInverse`,
  `Papers.«arxiv-2406.11471».leftTensorInv`, `Papers.«arxiv-2406.11471».rightTensorInv`,
  `Papers.«arxiv-2406.11471».hasLeftTensorInverse_iff_einsteinRank_eq`,
  `Papers.«arxiv-2406.11471».hasRightTensorInverse_iff_einsteinRank_eq`: one-sided Einstein tensor
  invertibility, closed-form normal-equation witnesses, and exact full-rank characterizations.
- `Papers.«arxiv-2406.11471».IsEinsteinQR`, `Papers.«arxiv-2406.11471».einsteinQRQ`,
  `Papers.«arxiv-2406.11471».einsteinQRR`,
  `Papers.«arxiv-2406.11471».einsteinTranspose_einsteinProd_self_eq_id_iff`,
  `Papers.«arxiv-2406.11471».linearIndependent_rightSlice_iff_einsteinRank_eq`,
  `Papers.«arxiv-2406.11471».isEinsteinQR_einsteinQR`,
  `Papers.«arxiv-2406.11471».positive_diag_einsteinQRR`: Tensor Einstein QR predicate, explicit
  Gram–Schmidt E-QR construction, step-1 and general step-`j` recurrences, and full-rank E-QR
  correctness.

## Source correspondence

- Section 2, Theorem 2.5 and SVD outer-product / rank discussion (lines 224–243):
  `tensorSingularValues`, `tensorSingularValues_nonneg`, `tensorSingularValues_antitone`,
  `card_tensorSingularValues_ne_zero_eq_einsteinRank`, `exists_tensor_svd_pseudoDiagonal`,
  `exists_tensor_svd_modeDiagonal`, `exists_tensor_svd_outerProd_sum`.
- Section 2, Definition 2.6 (lines 246–258): `HasLeftTensorInverse`, `HasRightTensorInverse`,
  `leftTensorInv`, `rightTensorInv`, `hasLeftTensorInverse_iff_einsteinRank_eq`,
  `hasRightTensorInverse_iff_einsteinRank_eq`, `leftTensorInv_einsteinProd`,
  `einsteinProd_rightTensorInv`.
- Section 2, Tensor Einstein QR decomposition and Algorithm 1 (lines 260–283): `IsEinsteinQR`,
  `einsteinTranspose_einsteinProd_self_eq_id_iff`, `einsteinQRQ`, `einsteinQRR`,
  `linearIndependent_rightSlice_iff_einsteinRank_eq`, `isEinsteinQR_einsteinQR`,
  `positive_diag_einsteinQRR`, `isUnit_einsteinQRR`, `eq_einsteinProd_einsteinQR`,
  `einsteinQRR_zero_zero`, `rightSlice_einsteinQRQ_zero`.
-/

@[expose] public section
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2406_11471

/-! ### 1. Tensor Singular Value Decomposition and Outer-Product Expansion -/

section TensorSVD
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Singular values of a mode-split tensor `A : Tensor (Fin.append I J)`, defined via the Euclidean
linear map of its matricization `unfoldMat A` in nonincreasing order. -/
noncomputable def tensorSingularValues (A : Tensor (Fin.append I J)) (k : ℕ) : ℝ :=
  (Matrix.toEuclideanLin (unfoldMat A)).singularValues k

/-- Definitional formula for `tensorSingularValues`. -/
theorem tensorSingularValues_def (A : Tensor (Fin.append I J)) (k : ℕ) :
    tensorSingularValues A k = (Matrix.toEuclideanLin (unfoldMat A)).singularValues k := rfl

/-- Every singular value of a tensor is nonnegative. -/
theorem tensorSingularValues_nonneg (A : Tensor (Fin.append I J)) (k : ℕ) :
    0 ≤ tensorSingularValues A k :=
  (Matrix.toEuclideanLin (unfoldMat A)).singularValues_nonneg k

/-- The singular values of a tensor are ordered nonincreasingly (`Antitone`). -/
theorem tensorSingularValues_antitone (A : Tensor (Fin.append I J)) :
    Antitone (tensorSingularValues A) :=
  (Matrix.toEuclideanLin (unfoldMat A)).singularValues_antitone

/-- All singular values of the zero tensor vanish. -/
@[simp] theorem tensorSingularValues_zero (k : ℕ) :
    tensorSingularValues (0 : Tensor (Fin.append I J)) k = 0 := by
  simp [tensorSingularValues_def]

/-- Einstein transposition preserves every tensor singular value. -/
@[simp] theorem tensorSingularValues_einsteinTranspose (A : Tensor (Fin.append I J)) (k : ℕ) :
    tensorSingularValues (einsteinTranspose A) k = tensorSingularValues A k := by
  rw [tensorSingularValues_def, tensorSingularValues_def, unfoldMat_einsteinTranspose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_adjoint]

/-- The `k`-th singular value of `A` is strictly positive if and only if `k < einsteinRank A`. -/
theorem tensorSingularValues_pos_iff_lt_einsteinRank {A : Tensor (Fin.append I J)} {k : ℕ} :
    0 < tensorSingularValues A k ↔ k < einsteinRank A := by
  rw [tensorSingularValues_def, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, ← einsteinRank_def]

/-- The `k`-th singular value of `A` is nonzero if and only if `k < einsteinRank A`. -/
theorem tensorSingularValues_ne_zero_iff_lt_einsteinRank {A : Tensor (Fin.append I J)} {k : ℕ} :
    tensorSingularValues A k ≠ 0 ↔ k < einsteinRank A := by
  rw [← tensorSingularValues_pos_iff_lt_einsteinRank, tensorSingularValues_def,
    LinearMap.singularValues_pos_iff_ne_zero]

/-- The `k`-th singular value of `A` vanishes if and only if `einsteinRank A ≤ k`. -/
theorem tensorSingularValues_eq_zero_iff_einsteinRank_le {A : Tensor (Fin.append I J)} {k : ℕ} :
    tensorSingularValues A k = 0 ↔ einsteinRank A ≤ k := by
  rw [tensorSingularValues_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin, ← einsteinRank_def]

/-- Singular values at indices `k ≥ min (∏ a, I a) (∏ b, J b)` vanish. -/
theorem tensorSingularValues_eq_zero_of_min_le (A : Tensor (Fin.append I J)) {k : ℕ}
    (hk : min (∏ a, I a) (∏ b, J b) ≤ k) : tensorSingularValues A k = 0 :=
  tensorSingularValues_eq_zero_iff_einsteinRank_le.mpr ((einsteinRank_le_min A).trans hk)

/-- The number of nonzero singular values of `A` among the first `min (∏ a, I a) (∏ b, J b)` indices
equals `einsteinRank A`. -/
theorem card_tensorSingularValues_ne_zero_eq_einsteinRank (A : Tensor (Fin.append I J)) :
    (Finset.univ.filter fun k : Fin (min (∏ a, I a) (∏ b, J b)) ↦
      tensorSingularValues A k ≠ 0).card = einsteinRank A := by
  simp_rw [tensorSingularValues_ne_zero_iff_lt_einsteinRank]
  rw [Fin.card_filter_val_lt, Nat.min_eq_right (einsteinRank_le_min A)]

/-- Inner product of two right slices `rightSlice Q j₁` and `rightSlice Q j₂` equals the `(j₁, j₂)`
entry of `Q^T *_N Q`. -/
theorem tensorInner_rightSlice_eq_einsteinProd {K : ℕ} {L : Fin K → ℕ}
    (Q : Tensor (Fin.append I L)) (j₁ j₂ : MultiIdx L) :
    tensorInner (rightSlice Q j₁) (rightSlice Q j₂) =
      einsteinProd (einsteinTranspose Q) Q (joinIdx j₁ j₂) := by
  simp [tensorInner_def]

/-- Right slices of an orthonormal tensor form an orthonormal family under `tensorInner`. -/
theorem tensorInner_rightSlice_of_isOrthonormalTensor {U : Tensor (Fin.append I I)}
    (hU : IsOrthonormalTensor U) (i₁ i₂ : MultiIdx I) :
    tensorInner (rightSlice U i₁) (rightSlice U i₂) = if i₁ = i₂ then 1 else 0 := by
  rw [tensorInner_rightSlice_eq_einsteinProd, (isOrthonormalTensor_iff.mp hU).1,
    einsteinId_apply_joinIdx]

/-- **General rectangular Einstein tensor SVD.** Every tensor `A : Tensor (Fin.append I J)` factors
as `A = (U *_N S) *_M V^T` for orthonormal tensors `U` and `V` and a pseudo-diagonal tensor `S`
carrying `tensorSingularValues A` along matching lexicographical positions. -/
theorem exists_tensor_svd_pseudoDiagonal (A : Tensor (Fin.append I J)) :
    ∃ (U : Tensor (Fin.append I I)) (S : Tensor (Fin.append I J)) (V : Tensor (Fin.append J J)),
      IsOrthonormalTensor U ∧ IsOrthonormalTensor V ∧ IsPseudoDiagonalTensor S ∧
        (∀ i j, (lexIdxEquiv I i : ℕ) = (lexIdxEquiv J j : ℕ) →
          S (joinIdx i j) = tensorSingularValues A (lexIdxEquiv I i)) ∧
        A = einsteinProd (einsteinProd U S) (einsteinTranspose V) := by
  let bI := EuclideanSpace.basisFun (MultiIdx I) ℝ
  let bJ := EuclideanSpace.basisFun (MultiIdx J) ℝ
  let f : OrthonormalBasis (Fin (∏ a, I a)) ℝ (EuclideanSpace ℝ (MultiIdx I)) :=
    bI.reindex (lexIdxEquiv I)
  let e : OrthonormalBasis (Fin (∏ b, J b)) ℝ (EuclideanSpace ℝ (MultiIdx J)) :=
    bJ.reindex (lexIdxEquiv J)
  let T := Matrix.toEuclideanLin (unfoldMat A)
  obtain ⟨U_iso, V_iso, hT⟩ := T.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let D₀ : Matrix (Fin (∏ a, I a)) (Fin (∏ b, J b)) ℝ :=
    Matrix.of fun a b ↦ if (a : ℕ) = (b : ℕ) then (T.singularValues (b : ℕ) : ℝ) else 0
  have hcU : (U_iso : EuclideanSpace ℝ (MultiIdx I) →ₗ[ℝ] EuclideanSpace ℝ (MultiIdx I)) =
      U_iso.toLinearEquiv.toLinearMap := rfl
  have hcV : (V_iso : EuclideanSpace ℝ (MultiIdx J) →ₗ[ℝ] EuclideanSpace ℝ (MultiIdx J)) =
      V_iso.toLinearEquiv.toLinearMap := rfl
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hT
  have hD₀ : (Matrix.of fun (a : Fin (∏ k, I k)) (b : Fin (∏ k, J k)) ↦
      if (a : ℕ) = (b : ℕ) then T.singularValues (b : ℕ) else 0) = D₀ := rfl
  rw [hcU, hcV, hD₀] at hT
  let U_mat : Matrix (MultiIdx I) (MultiIdx I) ℝ :=
    U_iso.toLinearEquiv.toLinearMap.toMatrix bI.toBasis bI.toBasis
  let W_mat : Matrix (MultiIdx J) (MultiIdx J) ℝ :=
    V_iso.toLinearEquiv.toLinearMap.toMatrix bJ.toBasis bJ.toBasis
  let S_mat : Matrix (MultiIdx I) (MultiIdx J) ℝ :=
    (Matrix.toLin e.toBasis f.toBasis D₀).toMatrix bJ.toBasis bI.toBasis
  have hU_mem : U_mat ∈ Matrix.unitaryGroup (MultiIdx I) ℝ := U_iso.toMatrix_mem_unitaryGroup bI bI
  have hW_mem : W_mat ∈ Matrix.unitaryGroup (MultiIdx J) ℝ := V_iso.toMatrix_mem_unitaryGroup bJ bJ
  have hU_orth : IsOrthonormalTensor (unfoldMat.symm U_mat) := by
    rw [isOrthonormalTensor_iff_unfoldMat, LinearEquiv.apply_symm_apply,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp hU_mem, Matrix.mem_unitaryGroup_iff.mp hU_mem⟩
  have hW_orth : IsOrthonormalTensor (unfoldMat.symm W_mat) := by
    rw [isOrthonormalTensor_iff_unfoldMat, LinearEquiv.apply_symm_apply,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact ⟨Matrix.mem_unitaryGroup_iff'.mp hW_mem, Matrix.mem_unitaryGroup_iff.mp hW_mem⟩
  have hS_apply : ∀ (i : MultiIdx I) (j : MultiIdx J),
      S_mat i j = D₀ (lexIdxEquiv I i) (lexIdxEquiv J j) := by
    intro i j
    have hej : bJ.toBasis j = e.toBasis (lexIdxEquiv J j) := by simp [e]
    have hfa : ∀ a, f.toBasis a = bI.toBasis ((lexIdxEquiv I).symm a) := fun a ↦ by simp [f]
    change (LinearMap.toMatrix bJ.toBasis bI.toBasis (Matrix.toLin e.toBasis f.toBasis D₀)) i j = _
    rw [LinearMap.toMatrix_apply]
    change Finsupp.lapply (R := ℝ) i (bI.toBasis.repr
      ((Matrix.toLin e.toBasis f.toBasis D₀) (bJ.toBasis j))) = _
    rw [hej, Matrix.toLin_self, map_sum, map_sum, Finset.sum_eq_single (lexIdxEquiv I i)]
    · rw [Finsupp.lapply_apply, map_smul, hfa, Equiv.symm_apply_apply, Module.Basis.repr_self,
        Finsupp.smul_single_one, Finsupp.single_eq_same]
    · intro a _ ha
      have hne : (lexIdxEquiv I).symm a ≠ i :=
        fun h ↦ ha ((lexIdxEquiv I).symm_apply_eq.mp h)
      rw [Finsupp.lapply_apply, map_smul, hfa, Module.Basis.repr_self, Finsupp.smul_single_one]
      exact Finsupp.single_eq_of_ne hne.symm
    · simp
  refine ⟨unfoldMat.symm U_mat, unfoldMat.symm S_mat, einsteinTranspose (unfoldMat.symm W_mat),
    hU_orth, isOrthonormalTensor_einsteinTranspose hW_orth, ?_, ?_, ?_⟩
  · rw [isPseudoDiagonalTensor_iff]
    intro i j hij
    rw [unfoldMat_symm_apply_joinIdx, hS_apply]
    simp [D₀, hij]
  · intro i j hij
    rw [unfoldMat_symm_apply_joinIdx, hS_apply]
    simp only [D₀, Matrix.of_apply, hij, ↓reduceIte, tensorSingularValues_def, T]
  · refine unfoldMat.injective ?_
    have hmat := congrArg (LinearMap.toMatrix bJ.toBasis bI.toBasis) hT
    have hLHS : LinearMap.toMatrix bJ.toBasis bI.toBasis T = unfoldMat A := by
      simp [T, bI, bJ, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hLHS, LinearMap.toMatrix_comp bJ.toBasis bI.toBasis bI.toBasis,
      LinearMap.toMatrix_comp bJ.toBasis bJ.toBasis bI.toBasis] at hmat
    simpa only [U_mat, W_mat, S_mat, unfoldMat_einsteinProd, einsteinTranspose_einsteinTranspose,
      LinearEquiv.apply_symm_apply, Matrix.mul_assoc] using hmat

/-- **Square mode-profile Einstein tensor SVD.** Every square Einstein tensor
`A : Tensor (Fin.append I I)` factors as `A = (U *_N S) *_N V^T` with orthonormal `U, V` and a
nonnegative modewise diagonal core `S`. -/
theorem exists_tensor_svd_modeDiagonal (A : Tensor (Fin.append I I)) :
    ∃ U S V : Tensor (Fin.append I I),
      IsOrthonormalTensor U ∧ IsOrthonormalTensor V ∧ IsModeDiagonalTensor S ∧ 0 ≤ S ∧
        A = einsteinProd (einsteinProd U S) (einsteinTranspose V) := by
  obtain ⟨U, S, V, hU, hV, hSpseudo, hSdiag, hA⟩ := exists_tensor_svd_pseudoDiagonal A
  refine ⟨U, S, V, hU, hV, isModeDiagonalTensor_self_iff_isPseudoDiagonalTensor.mpr hSpseudo,
    ?_, hA⟩
  rw [tensor_nonneg_iff, forall_multiIdx_append]
  intro i j
  by_cases hij : (lexIdxEquiv I i : ℕ) = (lexIdxEquiv I j : ℕ)
  · rw [hSdiag i j hij]
    exact tensorSingularValues_nonneg A _
  · rw [isPseudoDiagonalTensor_iff.mp hSpseudo i j hij]

/-- **Outer-product singular-value expansion.** Every tensor `A : Tensor (Fin.append I J)` expands
as `∑ k : Fin r, tensorSingularValues A k • tensorOuterProd (u k) (v k)` where
`r = min (∏ a, I a) (∏ b, J b)` and `u`, `v` are orthonormal families in `Tensor I` and `Tensor J`
with respect to `tensorInner`. -/
theorem exists_tensor_svd_outerProd_sum (A : Tensor (Fin.append I J)) :
    ∃ (u : Fin (min (∏ a, I a) (∏ b, J b)) → Tensor I)
      (v : Fin (min (∏ a, I a) (∏ b, J b)) → Tensor J),
      (∀ a b, tensorInner (u a) (u b) = if a = b then 1 else 0) ∧
      (∀ a b, tensorInner (v a) (v b) = if a = b then 1 else 0) ∧
      A = ∑ k : Fin (min (∏ a, I a) (∏ b, J b)),
        tensorSingularValues A k • tensorOuterProd (u k) (v k) := by
  obtain ⟨U, S, V, hU, hV, hSpseudo, hSdiag, hA⟩ := exists_tensor_svd_pseudoDiagonal A
  let r := min (∏ a, I a) (∏ b, J b)
  let embI : Fin r → MultiIdx I :=
    fun k ↦ (lexIdxEquiv I).symm (Fin.castLE (Nat.min_le_left _ _) k)
  let embJ : Fin r → MultiIdx J :=
    fun k ↦ (lexIdxEquiv J).symm (Fin.castLE (Nat.min_le_right _ _) k)
  have hembI : Function.Injective embI :=
    (lexIdxEquiv I).symm.injective.comp (Fin.castLE_injective _)
  have hembJ : Function.Injective embJ :=
    (lexIdxEquiv J).symm.injective.comp (Fin.castLE_injective _)
  let u : Fin r → Tensor I := fun k ↦ rightSlice U (embI k)
  let v : Fin r → Tensor J := fun k ↦ rightSlice V (embJ k)
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro a b
    simp only [u, tensorInner_rightSlice_of_isOrthonormalTensor hU, hembI.eq_iff]
  · intro a b
    simp only [v, tensorInner_rightSlice_of_isOrthonormalTensor hV, hembJ.eq_iff]
  · refine tensor_ext_joinIdx fun i j ↦ ?_
    conv_lhs => rw [hA]
    rw [einsteinProd_apply_joinIdx]
    simp_rw [einsteinProd_apply_joinIdx, einsteinTranspose_apply_joinIdx, Finset.sum_mul,
      Finset.sum_apply, Pi.smul_apply, tensorOuterProd_apply_joinIdx, smul_eq_mul]
    rw [Finset.sum_comm]
    trans ∑ p : MultiIdx I × MultiIdx J, U (joinIdx i p.1) * S (joinIdx p.1 p.2) * V (joinIdx j p.2)
    · exact (Fintype.sum_prod_type fun p : MultiIdx I × MultiIdx J ↦
        U (joinIdx i p.1) * S (joinIdx p.1 p.2) * V (joinIdx j p.2)).symm
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ (embI k, embJ k)) ?_ ?_ ?_ ?_
    · intro _ _ _; exact Finset.mem_univ _
    · intro a _ _ b _ _ hab
      exact hembI (Prod.mk.inj hab).1
    · rintro ⟨i', j'⟩ _ hne
      have heq : (lexIdxEquiv I i' : ℕ) = (lexIdxEquiv J j' : ℕ) := by
        by_contra hne_idx
        exact hne (by simp [isPseudoDiagonalTensor_iff.mp hSpseudo i' j' hne_idx])
      have hlt : (lexIdxEquiv I i' : ℕ) < r :=
        lt_min (lexIdxEquiv I i').isLt (heq ▸ (lexIdxEquiv J j').isLt)
      let k : Fin r := ⟨(lexIdxEquiv I i' : ℕ), hlt⟩
      have hi' : embI k = i' := by
        dsimp [embI, k]
        exact (lexIdxEquiv I).symm_apply_eq.mpr (Fin.ext rfl)
      have hj' : embJ k = j' := by
        dsimp [embJ, k]
        exact (lexIdxEquiv J).symm_apply_eq.mpr (Fin.ext heq)
      refine ⟨k, Finset.mem_univ k, ?_, Prod.ext hi' hj'⟩
      intro hzero
      apply hne
      have hSk : S (joinIdx i' j') = tensorSingularValues A (k : ℕ) :=
        hSdiag i' j' heq
      rw [← hi', ← hj'] at hSk
      have hval : S (joinIdx (embI k) (embJ k)) * (u k i * v k j) = 0 := by
        rwa [hSk]
      simpa [u, v, hi', hj', mul_assoc, mul_left_comm, mul_comm] using hval
    · intro k _ _
      have heq : (lexIdxEquiv I (embI k) : ℕ) = (lexIdxEquiv J (embJ k) : ℕ) := by
        simp [embI, embJ]
      have hSk : S (joinIdx (embI k) (embJ k)) = tensorSingularValues A (k : ℕ) := by
        simpa [embI] using hSdiag (embI k) (embJ k) heq
      dsimp only [u, v]
      rw [rightSlice_apply, rightSlice_apply, ← hSk]
      ring

end TensorSVD

/-! ### 2. Left and Right Einstein Tensor Inverses -/

section OneSidedInverses
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Existence of a left Einstein inverse `B` satisfying `B *_N A = I_M`. -/
def HasLeftTensorInverse (A : Tensor (Fin.append I J)) : Prop :=
  ∃ B : Tensor (Fin.append J I), einsteinProd B A = einsteinId J

/-- Definitional formula for `HasLeftTensorInverse`. -/
theorem hasLeftTensorInverse_def (A : Tensor (Fin.append I J)) :
    HasLeftTensorInverse A = ∃ B : Tensor (Fin.append J I), einsteinProd B A = einsteinId J := rfl

/-- Simplification characterization of `HasLeftTensorInverse`. -/
@[simp, grind =] theorem hasLeftTensorInverse_iff {A : Tensor (Fin.append I J)} :
    HasLeftTensorInverse A ↔ ∃ B : Tensor (Fin.append J I), einsteinProd B A = einsteinId J :=
  Iff.rfl

/-- Existence of a right Einstein inverse `B` satisfying `A *_M B = I_N`. -/
def HasRightTensorInverse (A : Tensor (Fin.append I J)) : Prop :=
  ∃ B : Tensor (Fin.append J I), einsteinProd A B = einsteinId I

/-- Definitional formula for `HasRightTensorInverse`. -/
theorem hasRightTensorInverse_def (A : Tensor (Fin.append I J)) :
    HasRightTensorInverse A = ∃ B : Tensor (Fin.append J I), einsteinProd A B = einsteinId I := rfl

/-- Simplification characterization of `HasRightTensorInverse`. -/
@[simp, grind =] theorem hasRightTensorInverse_iff {A : Tensor (Fin.append I J)} :
    HasRightTensorInverse A ↔ ∃ B : Tensor (Fin.append J I), einsteinProd A B = einsteinId I :=
  Iff.rfl

/-- Canonical normal-equation left Einstein inverse `(A^T *_N A)⁻¹ *_M A^T`. -/
noncomputable def leftTensorInv (A : Tensor (Fin.append I J)) : Tensor (Fin.append J I) :=
  einsteinProd (einsteinInv (einsteinProd (einsteinTranspose A) A)) (einsteinTranspose A)

/-- Definitional formula for `leftTensorInv`. -/
theorem leftTensorInv_def (A : Tensor (Fin.append I J)) :
    leftTensorInv A =
      einsteinProd (einsteinInv (einsteinProd (einsteinTranspose A) A)) (einsteinTranspose A) :=
  rfl

/-- Canonical normal-equation right Einstein inverse `A^T *_N (A *_M A^T)⁻¹`. -/
noncomputable def rightTensorInv (A : Tensor (Fin.append I J)) : Tensor (Fin.append J I) :=
  einsteinProd (einsteinTranspose A) (einsteinInv (einsteinProd A (einsteinTranspose A)))

/-- Definitional formula for `rightTensorInv`. -/
theorem rightTensorInv_def (A : Tensor (Fin.append I J)) :
    rightTensorInv A =
      einsteinProd (einsteinTranspose A) (einsteinInv (einsteinProd A (einsteinTranspose A))) :=
  rfl

/-- The Gram tensor `A^T *_N A` is Einstein-invertible if and only if `A` has full right-mode rank
`einsteinRank A = ∏ b, J b`. -/
theorem isInvertibleTensor_einsteinTranspose_einsteinProd_self_iff
    {A : Tensor (Fin.append I J)} :
    IsInvertibleTensor (einsteinProd (einsteinTranspose A) A) ↔
      einsteinRank A = ∏ b : Fin M, J b := by
  let M_mat : Matrix (MultiIdx I) (MultiIdx J) ℝ := unfoldMat A
  rw [isInvertibleTensor_iff_isUnit_unfoldMat, unfoldMat_einsteinProd,
    unfoldMat_einsteinTranspose]
  change IsUnit (M_matᵀ * M_mat) ↔ einsteinRank A = ∏ b : Fin M, J b
  rw [← Matrix.mulVec_injective_iff_isUnit,
    ← (M_matᵀ * M_mat).rank_eq_card_iff_mulVec_injective,
    Matrix.rank_transpose_mul_self, card_multiIdx, ← einsteinRank_def]

/-- When `einsteinRank A = ∏ b, J b`, `leftTensorInv A` satisfies
`(leftTensorInv A) *_N A = I_M`. -/
theorem leftTensorInv_einsteinProd_of_einsteinRank_eq {A : Tensor (Fin.append I J)}
    (hA : einsteinRank A = ∏ b : Fin M, J b) :
    einsteinProd (leftTensorInv A) A = einsteinId J := by
  rw [leftTensorInv_def, einsteinProd_assoc]
  exact einsteinInv_einsteinProd
    (isInvertibleTensor_einsteinTranspose_einsteinProd_self_iff.mpr hA)

/-- **Left Einstein inverse rank characterization.** `A` admits a left Einstein inverse if and only
if `einsteinRank A = ∏ b, J b`. -/
theorem hasLeftTensorInverse_iff_einsteinRank_eq {A : Tensor (Fin.append I J)} :
    HasLeftTensorInverse A ↔ einsteinRank A = ∏ b : Fin M, J b := by
  refine ⟨?_, fun hA ↦ ⟨leftTensorInv A, leftTensorInv_einsteinProd_of_einsteinRank_eq hA⟩⟩
  rintro ⟨B, hBA⟩
  refine le_antisymm ((einsteinRank_le_min A).trans (Nat.min_le_right _ _)) ?_
  calc ∏ b : Fin M, J b = einsteinRank (einsteinId J) := (einsteinRank_einsteinId J).symm
    _ = einsteinRank (einsteinProd B A) := by rw [hBA]
    _ ≤ einsteinRank A := einsteinRank_einsteinProd_le_right B A

/-- If `A` has a left Einstein inverse, `leftTensorInv A` is an explicit left Einstein inverse. -/
theorem leftTensorInv_einsteinProd {A : Tensor (Fin.append I J)} (hA : HasLeftTensorInverse A) :
    einsteinProd (leftTensorInv A) A = einsteinId J :=
  leftTensorInv_einsteinProd_of_einsteinRank_eq (hasLeftTensorInverse_iff_einsteinRank_eq.mp hA)

/-- Existence of a left Einstein inverse forces `∏ b, J b ≤ ∏ a, I a`. -/
theorem prod_le_of_hasLeftTensorInverse {A : Tensor (Fin.append I J)}
    (hA : HasLeftTensorInverse A) : (∏ b : Fin M, J b) ≤ ∏ a : Fin N, I a := by
  rw [← hasLeftTensorInverse_iff_einsteinRank_eq.mp hA]
  exact (einsteinRank_le_min A).trans (Nat.min_le_left _ _)

/-- Duality between right Einstein inverses of `A` and left Einstein inverses of `A^T`. -/
theorem hasRightTensorInverse_iff_hasLeftTensorInverse_einsteinTranspose
    {A : Tensor (Fin.append I J)} :
    HasRightTensorInverse A ↔ HasLeftTensorInverse (einsteinTranspose A) := by
  rw [hasRightTensorInverse_iff, hasLeftTensorInverse_iff]
  refine ⟨fun ⟨B, hAB⟩ ↦ ⟨einsteinTranspose B, ?_⟩, fun ⟨B, hBA⟩ ↦ ⟨einsteinTranspose B, ?_⟩⟩
  · simpa [einsteinTranspose_einsteinProd] using congrArg einsteinTranspose hAB
  · simpa [einsteinTranspose_einsteinProd] using congrArg einsteinTranspose hBA

/-- **Right Einstein inverse rank characterization.** `A` admits a right Einstein inverse if and
only if `einsteinRank A = ∏ a, I a`. -/
theorem hasRightTensorInverse_iff_einsteinRank_eq {A : Tensor (Fin.append I J)} :
    HasRightTensorInverse A ↔ einsteinRank A = ∏ a : Fin N, I a := by
  rw [hasRightTensorInverse_iff_hasLeftTensorInverse_einsteinTranspose,
    hasLeftTensorInverse_iff_einsteinRank_eq, einsteinRank_einsteinTranspose]

/-- When `einsteinRank A = ∏ a, I a`, `rightTensorInv A` satisfies
`A *_M (rightTensorInv A) = I_N`. -/
theorem einsteinProd_rightTensorInv_of_einsteinRank_eq {A : Tensor (Fin.append I J)}
    (hA : einsteinRank A = ∏ a : Fin N, I a) :
    einsteinProd A (rightTensorInv A) = einsteinId I := by
  have hAT : einsteinRank (einsteinTranspose A) = ∏ a : Fin N, I a := by
    rwa [einsteinRank_einsteinTranspose]
  have hinv : IsInvertibleTensor (einsteinProd A (einsteinTranspose A)) := by
    simpa using isInvertibleTensor_einsteinTranspose_einsteinProd_self_iff.mpr hAT
  rw [rightTensorInv_def, ← einsteinProd_assoc]
  exact einsteinProd_einsteinInv hinv

/-- If `A` has a right Einstein inverse, `rightTensorInv A` is an explicit right Einstein
inverse. -/
theorem einsteinProd_rightTensorInv {A : Tensor (Fin.append I J)} (hA : HasRightTensorInverse A) :
    einsteinProd A (rightTensorInv A) = einsteinId I :=
  einsteinProd_rightTensorInv_of_einsteinRank_eq (hasRightTensorInverse_iff_einsteinRank_eq.mp hA)

/-- Existence of a right Einstein inverse forces `∏ a, I a ≤ ∏ b, J b`. -/
theorem prod_le_of_hasRightTensorInverse {A : Tensor (Fin.append I J)}
    (hA : HasRightTensorInverse A) : (∏ a : Fin N, I a) ≤ ∏ b : Fin M, J b := by
  rw [← hasRightTensorInverse_iff_einsteinRank_eq.mp hA]
  exact (einsteinRank_le_min A).trans (Nat.min_le_right _ _)

end OneSidedInverses

/-! ### 3. Tensor Einstein QR Decomposition (Gram–Schmidt E-QR) -/

section EinsteinQR
variable {N k : ℕ} {I : Fin N → ℕ}

/-- Tensor Einstein QR decomposition predicate: `Q` has orthonormal slices (`Q^T *_N Q = I_k`), `R`
is upper triangular with nonnegative diagonal entries, and `A = Q ×_{N+1} R^T`. -/
def IsEinsteinQR (A Q : Tensor (Fin.append I ![k])) (R : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  einsteinProd (einsteinTranspose Q) Q = einsteinId ![k] ∧
    R.BlockTriangular id ∧
    (∀ j : Fin k, 0 ≤ R j j) ∧
    A = lastModeProd Q Rᵀ

/-- Definitional formula for `IsEinsteinQR`. -/
theorem isEinsteinQR_def (A Q : Tensor (Fin.append I ![k])) (R : Matrix (Fin k) (Fin k) ℝ) :
    IsEinsteinQR A Q R =
      (einsteinProd (einsteinTranspose Q) Q = einsteinId ![k] ∧
        R.BlockTriangular id ∧
        (∀ j : Fin k, 0 ≤ R j j) ∧
        A = lastModeProd Q Rᵀ) := rfl

/-- Simplification characterization of `IsEinsteinQR`. -/
@[simp, grind =] theorem isEinsteinQR_iff {A Q : Tensor (Fin.append I ![k])}
    {R : Matrix (Fin k) (Fin k) ℝ} :
    IsEinsteinQR A Q R ↔
      einsteinProd (einsteinTranspose Q) Q = einsteinId ![k] ∧
        R.BlockTriangular id ∧
        (∀ j : Fin k, 0 ≤ R j j) ∧
        A = lastModeProd Q Rᵀ := Iff.rfl

/-- Orthonormality of the `k` right slices of `Q` under `tensorInner` is equivalent to the Einstein
identity `Q^T *_N Q = I_k`. -/
theorem einsteinTranspose_einsteinProd_self_eq_id_iff {Q : Tensor (Fin.append I ![k])} :
    einsteinProd (einsteinTranspose Q) Q = einsteinId ![k] ↔
      ∀ i j : Fin k,
        tensorInner (rightSlice Q ((singleIdxEquiv k).symm i))
          (rightSlice Q ((singleIdxEquiv k).symm j)) = if i = j then 1 else 0 := by
  constructor
  · intro hQ i j
    rw [tensorInner_rightSlice_eq_einsteinProd, hQ, einsteinId_apply_joinIdx]
    simp only [(singleIdxEquiv k).symm.injective.eq_iff]
  · intro hQ
    refine tensor_ext_joinIdx fun a b ↦ ?_
    have hab := hQ (singleIdxEquiv k a) (singleIdxEquiv k b)
    simpa only [Equiv.symm_apply_apply, tensorInner_rightSlice_eq_einsteinProd,
      einsteinId_apply_joinIdx, (singleIdxEquiv k).injective.eq_iff] using hab

/-- Orthonormal slice tensor `Q` produced by the Gram–Schmidt Einstein QR algorithm on `A`. -/
noncomputable def einsteinQRQ (A : Tensor (Fin.append I ![k])) : Tensor (Fin.append I ![k]) :=
  let f : Fin k → EuclideanSpace ℝ (MultiIdx I) :=
    fun j ↦ WithLp.toLp 2 (rightSlice A ((singleIdxEquiv k).symm j))
  fun idx ↦ let p := splitIdxEquiv I ![k] idx
    (InnerProductSpace.gramSchmidtNormed ℝ f (singleIdxEquiv k p.2)).ofLp p.1

/-- Definitional formula for `einsteinQRQ`. -/
theorem einsteinQRQ_def (A : Tensor (Fin.append I ![k])) :
    einsteinQRQ A =
      let f : Fin k → EuclideanSpace ℝ (MultiIdx I) :=
        fun j ↦ WithLp.toLp 2 (rightSlice A ((singleIdxEquiv k).symm j))
      fun idx ↦ let p := splitIdxEquiv I ![k] idx
        (InnerProductSpace.gramSchmidtNormed ℝ f (singleIdxEquiv k p.2)).ofLp p.1 := rfl

/-- Upper-triangular `k × k` factor `R` produced by the Gram–Schmidt Einstein QR algorithm on
`A`. -/
noncomputable def einsteinQRR (A : Tensor (Fin.append I ![k])) : Matrix (Fin k) (Fin k) ℝ :=
  let f : Fin k → EuclideanSpace ℝ (MultiIdx I) :=
    fun j ↦ WithLp.toLp 2 (rightSlice A ((singleIdxEquiv k).symm j))
  Matrix.of fun i j ↦ ⟪InnerProductSpace.gramSchmidtNormed ℝ f i, f j⟫_ℝ

/-- Definitional formula for `einsteinQRR`. -/
theorem einsteinQRR_def (A : Tensor (Fin.append I ![k])) :
    einsteinQRR A =
      let f : Fin k → EuclideanSpace ℝ (MultiIdx I) :=
        fun j ↦ WithLp.toLp 2 (rightSlice A ((singleIdxEquiv k).symm j))
      Matrix.of fun i j ↦ ⟪InnerProductSpace.gramSchmidtNormed ℝ f i, f j⟫_ℝ := rfl

private def sliceLp (A : Tensor (Fin.append I ![k])) (j : Fin k) :
    EuclideanSpace ℝ (MultiIdx I) :=
  WithLp.toLp 2 (rightSlice A ((singleIdxEquiv k).symm j))

private theorem toLp_sum_tensor {ι : Type*} (s : Finset ι) (g : ι → Tensor I) :
    WithLp.toLp 2 (∑ a ∈ s, g a) = ∑ a ∈ s, WithLp.toLp 2 (g a) :=
  map_sum (WithLp.linearEquiv 2 ℝ (MultiIdx I → ℝ)).symm g s

private theorem rightSlice_einsteinQRQ_eq_gramSchmidtNormed (A : Tensor (Fin.append I ![k]))
    (j : Fin k) :
    rightSlice (einsteinQRQ A) ((singleIdxEquiv k).symm j) =
      (InnerProductSpace.gramSchmidtNormed ℝ (sliceLp A) j).ofLp := by
  ext i
  rw [rightSlice_apply, einsteinQRQ_def]
  dsimp only
  rw [splitIdxEquiv_joinIdx, Equiv.apply_symm_apply]
  rfl

private theorem toLp_rightSlice_einsteinQRQ (A : Tensor (Fin.append I ![k])) (j : Fin k) :
    WithLp.toLp 2 (rightSlice (einsteinQRQ A) ((singleIdxEquiv k).symm j)) =
      InnerProductSpace.gramSchmidtNormed ℝ (sliceLp A) j := by
  rw [rightSlice_einsteinQRQ_eq_gramSchmidtNormed, WithLp.toLp_ofLp]

/-- Entry `(i, j)` of `einsteinQRR A` equals `tensorInner Q_i A_j`. -/
theorem einsteinQRR_apply (A : Tensor (Fin.append I ![k])) (i j : Fin k) :
    einsteinQRR A i j =
      tensorInner (rightSlice (einsteinQRQ A) ((singleIdxEquiv k).symm i))
        (rightSlice A ((singleIdxEquiv k).symm j)) := by
  rw [tensorInner_eq_euclidean_inner, toLp_rightSlice_einsteinQRQ]
  rfl

/-- Strict lower-triangular entries of `einsteinQRR A` vanish (`j < i → R i j = 0`). -/
theorem einsteinQRR_of_lt (A : Tensor (Fin.append I ![k])) {i j : Fin k} (hij : j < i) :
    einsteinQRR A i j = 0 := by
  change ⟪InnerProductSpace.gramSchmidtNormed ℝ (sliceLp A) i, sliceLp A j⟫_ℝ = 0
  rw [InnerProductSpace.gramSchmidtNormed, inner_smul_left,
    InnerProductSpace.gramSchmidt_inv_triangular ℝ (sliceLp A) hij, mul_zero]

/-- `einsteinQRR A` is upper triangular (`BlockTriangular id`). -/
theorem blockTriangular_einsteinQRR (A : Tensor (Fin.append I ![k])) :
    (einsteinQRR A).BlockTriangular id :=
  fun _ _ hij ↦ einsteinQRR_of_lt A hij

private theorem einsteinQRR_diag_eq_norm_gramSchmidt (A : Tensor (Fin.append I ![k]))
    (j : Fin k) :
    einsteinQRR A j j = ‖InnerProductSpace.gramSchmidt ℝ (sliceLp A) j‖ := by
  let g := InnerProductSpace.gramSchmidt ℝ (sliceLp A)
  change ⟪InnerProductSpace.gramSchmidtNormed ℝ (sliceLp A) j, sliceLp A j⟫_ℝ = ‖g j‖
  have horth : ⟪g j, sliceLp A j⟫_ℝ = ‖g j‖ ^ 2 := by
    conv_lhs => rw [InnerProductSpace.gramSchmidt_def' ℝ (sliceLp A) j]
    rw [inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
    suffices ∑ i ∈ Finset.Iio j,
        ⟪g j, (ℝ ∙ g i).starProjection (sliceLp A j)⟫_ℝ = 0 by linarith
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Submodule.starProjection_singleton, inner_smul_right,
      InnerProductSpace.gramSchmidt_orthogonal ℝ (sliceLp A) (Finset.mem_Iio.mp hi).ne', mul_zero]
  rw [InnerProductSpace.gramSchmidtNormed, real_inner_smul_left, horth]
  change ‖g j‖⁻¹ * ‖g j‖ ^ 2 = ‖g j‖
  by_cases h0 : ‖g j‖ = 0
  · simp [h0]
  · field_simp [h0]

/-- Every diagonal entry of `einsteinQRR A` is nonnegative. -/
theorem einsteinQRR_diag_nonneg (A : Tensor (Fin.append I ![k])) (j : Fin k) :
    0 ≤ einsteinQRR A j j := by
  rw [einsteinQRR_diag_eq_norm_gramSchmidt]
  exact norm_nonneg _

private theorem gramSchmidt_sliceLp_eq_sub (A : Tensor (Fin.append I ![k])) (j : Fin k) :
    InnerProductSpace.gramSchmidt ℝ (sliceLp A) j =
      sliceLp A j - ∑ i ∈ Finset.Iio j,
        einsteinQRR A i j • InnerProductSpace.gramSchmidtNormed ℝ (sliceLp A) i := by
  rw [InnerProductSpace.gramSchmidt_def ℝ (sliceLp A) j]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let u := InnerProductSpace.gramSchmidt ℝ (sliceLp A) i
  change (ℝ ∙ u).starProjection (sliceLp A j) =
    ⟪‖u‖⁻¹ • u, sliceLp A j⟫_ℝ • (‖u‖⁻¹ • u)
  rw [Submodule.starProjection_singleton]
  simp only [RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left, smul_smul]
  congr 1
  by_cases hu : ‖u‖ = 0
  · simp [hu]
  · field_simp [hu]

/-- General step-`j` diagonal formula matching the Gram–Schmidt residual norm `‖W_j‖_F`. -/
theorem einsteinQRR_diag (A : Tensor (Fin.append I ![k])) (j : Fin k) :
    einsteinQRR A j j =
      frobNorm (rightSlice A ((singleIdxEquiv k).symm j) -
        ∑ i ∈ Finset.Iio j,
          einsteinQRR A i j • rightSlice (einsteinQRQ A) ((singleIdxEquiv k).symm i)) := by
  rw [einsteinQRR_diag_eq_norm_gramSchmidt, frobNorm_eq_euclidean_norm,
    gramSchmidt_sliceLp_eq_sub, WithLp.toLp_sub, toLp_sum_tensor]
  simp_rw [WithLp.toLp_smul, toLp_rightSlice_einsteinQRQ]
  rfl

/-- General step-`j` slice normalization formula `Q_j = R_{j,j}⁻¹ • W_j`. -/
theorem rightSlice_einsteinQRQ (A : Tensor (Fin.append I ![k])) (j : Fin k) :
    rightSlice (einsteinQRQ A) ((singleIdxEquiv k).symm j) =
      (einsteinQRR A j j)⁻¹ •
        (rightSlice A ((singleIdxEquiv k).symm j) -
          ∑ i ∈ Finset.Iio j,
            einsteinQRR A i j • rightSlice (einsteinQRQ A) ((singleIdxEquiv k).symm i)) := by
  apply (WithLp.toLp_injective 2)
  rw [toLp_rightSlice_einsteinQRQ, InnerProductSpace.gramSchmidtNormed,
    einsteinQRR_diag_eq_norm_gramSchmidt, gramSchmidt_sliceLp_eq_sub,
    WithLp.toLp_smul, WithLp.toLp_sub, toLp_sum_tensor]
  simp_rw [RCLike.ofReal_real_eq_id, id_eq, WithLp.toLp_smul, toLp_rightSlice_einsteinQRQ]
  rfl

/-- Exact step-1 diagonal agreement: `R_{0,0} = ‖A_0‖_F`. -/
theorem einsteinQRR_zero_zero (A : Tensor (Fin.append I ![k])) (hk : 0 < k) :
    einsteinQRR A ⟨0, hk⟩ ⟨0, hk⟩ =
      frobNorm (rightSlice A ((singleIdxEquiv k).symm ⟨0, hk⟩)) := by
  have hempty : Finset.Iio (⟨0, hk⟩ : Fin k) = ∅ := by
    ext i; simp [Fin.lt_def]
  rw [einsteinQRR_diag, hempty, Finset.sum_empty, sub_zero]

/-- Exact step-1 normalized slice agreement: `Q_0 = R_{0,0}⁻¹ • A_0`. -/
theorem rightSlice_einsteinQRQ_zero (A : Tensor (Fin.append I ![k])) (hk : 0 < k) :
    rightSlice (einsteinQRQ A) ((singleIdxEquiv k).symm ⟨0, hk⟩) =
      (einsteinQRR A ⟨0, hk⟩ ⟨0, hk⟩)⁻¹ • rightSlice A ((singleIdxEquiv k).symm ⟨0, hk⟩) := by
  have hempty : Finset.Iio (⟨0, hk⟩ : Fin k) = ∅ := by
    ext i; simp [Fin.lt_def]
  rw [rightSlice_einsteinQRQ, hempty, Finset.sum_empty, sub_zero]

/-- Unconditional mode-product reconstruction `A = (einsteinQRQ A) ×_{N+1} (einsteinQRR A)ᵀ`. -/
theorem eq_lastModeProd_einsteinQR (A : Tensor (Fin.append I ![k])) :
    A = lastModeProd (einsteinQRQ A) (einsteinQRR A)ᵀ := by
  rw [tensor_eq_iff_forall_rightSlice]
  intro m
  let j : Fin k := singleIdxEquiv k m
  have hm : m = (singleIdxEquiv k).symm j := ((singleIdxEquiv k).symm_apply_apply m).symm
  rw [hm]
  have hrhs : rightSlice (lastModeProd (einsteinQRQ A) (einsteinQRR A)ᵀ)
      ((singleIdxEquiv k).symm j) =
      ∑ r : Fin k, einsteinQRR A r j • rightSlice (einsteinQRQ A) ((singleIdxEquiv k).symm r) := by
    ext i
    simp [Finset.sum_apply, mul_comm]
  rw [hrhs]
  apply (WithLp.toLp_injective 2)
  rw [toLp_sum_tensor]
  simp_rw [WithLp.toLp_smul, toLp_rightSlice_einsteinQRQ]
  have hsplit : (Finset.univ : Finset (Fin k)) =
      insert j (Finset.Iio j) ∪ Finset.Ioi j := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_Iio,
      Finset.mem_Ioi, true_iff]
    rcases lt_trichotomy r j with h | rfl | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr h
  have hdisj : Disjoint (insert j (Finset.Iio j)) (Finset.Ioi j) := by
    rw [Finset.disjoint_left]
    intro r hr hgt
    rcases Finset.mem_insert.mp hr with rfl | hlt
    · exact lt_irrefl _ (Finset.mem_Ioi.mp hgt)
    · exact (lt_trans (Finset.mem_Iio.mp hlt) (Finset.mem_Ioi.mp hgt)).false
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert Finset.notMem_Iio_self]
  have htail : ∑ r ∈ Finset.Ioi j,
      einsteinQRR A r j • InnerProductSpace.gramSchmidtNormed ℝ (sliceLp A) r = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [einsteinQRR_of_lt A (Finset.mem_Ioi.mp hr), zero_smul]
  rw [htail, add_zero]
  have hdiag : einsteinQRR A j j • InnerProductSpace.gramSchmidtNormed ℝ (sliceLp A) j =
      InnerProductSpace.gramSchmidt ℝ (sliceLp A) j := by
    rw [einsteinQRR_diag_eq_norm_gramSchmidt, InnerProductSpace.gramSchmidtNormed,
      RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    by_cases hg : InnerProductSpace.gramSchmidt ℝ (sliceLp A) j = 0
    · simp [hg]
    · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_smul]
  rw [hdiag, gramSchmidt_sliceLp_eq_sub A j, sub_add_cancel]
  rfl

/-- Unconditional Einstein-product reconstruction
`A = (einsteinQRQ A) *_1 matToTensor (einsteinQRR A)`. -/
theorem eq_einsteinProd_einsteinQR (A : Tensor (Fin.append I ![k])) :
    A = einsteinProd (einsteinQRQ A) (matToTensor (einsteinQRR A)) := by
  rw [einsteinProd_matToTensor_eq_lastModeProd_transpose]
  exact eq_lastModeProd_einsteinQR A

/-- Linear independence of the `k` right slices of `A` is equivalent to `einsteinRank A = k`. -/
theorem linearIndependent_rightSlice_iff_einsteinRank_eq {A : Tensor (Fin.append I ![k])} :
    LinearIndependent ℝ (fun j : Fin k ↦ rightSlice A ((singleIdxEquiv k).symm j)) ↔
      einsteinRank A = k := by
  let M_mat : Matrix (MultiIdx I) (MultiIdx ![k]) ℝ := unfoldMat A
  have heq : (fun j : Fin k ↦ rightSlice A ((singleIdxEquiv k).symm j)) =
      M_mat.col ∘ (singleIdxEquiv k).symm := by
    ext j i
    simp [M_mat, Matrix.col_apply]
  rw [heq, linearIndependent_equiv (singleIdxEquiv k).symm, ← Matrix.mulVec_injective_iff,
    ← M_mat.rank_eq_card_iff_mulVec_injective, Fintype.card_congr (singleIdxEquiv k),
    Fintype.card_fin, ← einsteinRank_def]

private theorem linearIndependent_sliceLp_iff {A : Tensor (Fin.append I ![k])} :
    LinearIndependent ℝ (sliceLp A) ↔
      LinearIndependent ℝ (fun j : Fin k ↦ rightSlice A ((singleIdxEquiv k).symm j)) :=
  LinearMap.linearIndependent_iff (WithLp.linearEquiv 2 ℝ (MultiIdx I → ℝ)).symm.toLinearMap
    (LinearEquiv.ker _)

/-- When the `k` right slices of `A` are linearly independent, every diagonal entry of
`einsteinQRR A` is strictly positive. -/
theorem positive_diag_einsteinQRR {A : Tensor (Fin.append I ![k])}
    (hA : LinearIndependent ℝ (fun j : Fin k ↦ rightSlice A ((singleIdxEquiv k).symm j)))
    (j : Fin k) : 0 < einsteinQRR A j j := by
  rw [einsteinQRR_diag_eq_norm_gramSchmidt]
  exact norm_pos_iff.mpr
    (InnerProductSpace.gramSchmidt_ne_zero j (linearIndependent_sliceLp_iff.mpr hA))

/-- When the `k` right slices of `A` are linearly independent, `einsteinQRR A` is invertible
(`IsUnit`). -/
theorem isUnit_einsteinQRR {A : Tensor (Fin.append I ![k])}
    (hA : LinearIndependent ℝ (fun j : Fin k ↦ rightSlice A ((singleIdxEquiv k).symm j))) :
    IsUnit (einsteinQRR A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_of_isUpperTriangular (blockTriangular_einsteinQRR A), Finset.prod_ne_zero_iff]
  intro j _
  exact (positive_diag_einsteinQRR hA j).ne'

/-- **Gram–Schmidt Tensor Einstein QR theorem.** When the `k` right slices of `A` are linearly
independent, `(einsteinQRQ A, einsteinQRR A)` forms a valid Einstein QR decomposition of `A`. -/
theorem isEinsteinQR_einsteinQR {A : Tensor (Fin.append I ![k])}
    (hA : LinearIndependent ℝ (fun j : Fin k ↦ rightSlice A ((singleIdxEquiv k).symm j))) :
    IsEinsteinQR A (einsteinQRQ A) (einsteinQRR A) := by
  refine ⟨?_, blockTriangular_einsteinQRR A, einsteinQRR_diag_nonneg A,
    eq_lastModeProd_einsteinQR A⟩
  rw [einsteinTranspose_einsteinProd_self_eq_id_iff]
  have horth :=
    InnerProductSpace.gramSchmidtNormed_orthonormal (linearIndependent_sliceLp_iff.mpr hA)
  intro i j
  rw [tensorInner_eq_euclidean_inner, toLp_rightSlice_einsteinQRQ, toLp_rightSlice_einsteinQRQ]
  exact orthonormal_iff_ite.mp horth i j

/-- Full-rank Einstein-rank formulation of `isEinsteinQR_einsteinQR`. -/
theorem isEinsteinQR_einsteinQR_of_einsteinRank_eq {A : Tensor (Fin.append I ![k])}
    (hA : einsteinRank A = k) :
    IsEinsteinQR A (einsteinQRQ A) (einsteinQRR A) :=
  isEinsteinQR_einsteinQR (linearIndependent_rightSlice_iff_einsteinRank_eq.mpr hA)

end EinsteinQR

/-! ### 4. Rectangular Mode-Diagonal SVD & Right-Inverse Subscript Counterexamples -/

section Counterexamples

/-- Concrete nonnegative `2 × 2 × 3` tensor (`N = 2, M = 1`, `M ≤ N`) of Einstein rank `3` that
admits neither a factorization `U *_2 S *_1 V^T` with modewise diagonal `S` nor a
`min(I_0, J_0) = 2`-term outer-product decomposition. -/
theorem exists_not_exists_tensor_svd_isModeDiagonalTensor :
    ∃ A : Tensor (Fin.append ![2, 2] ![3]),
      0 ≤ A ∧ einsteinRank A = 3 ∧
      (¬ ∃ (U : Tensor (Fin.append ![2, 2] ![2, 2]))
          (S : Tensor (Fin.append ![2, 2] ![3]))
          (V : Tensor (Fin.append ![3] ![3])),
          IsModeDiagonalTensor S ∧
            A = einsteinProd (einsteinProd U S) (einsteinTranspose V)) ∧
      (¬ ∃ (μ : Fin 2 → ℝ) (u : Fin 2 → Tensor ![2, 2]) (v : Fin 2 → Tensor ![3]),
          A = ∑ k : Fin 2, μ k • tensorOuterProd (u k) (v k)) := by
  let A : Tensor (Fin.append ![2, 2] ![3]) :=
    unfoldMat.symm (Matrix.of fun i j ↦
      if (lexIdxEquiv ![2, 2] i : ℕ) = (singleIdxEquiv 3 j : ℕ) then 1 else 0)
  have hA0 : 0 ≤ A := by
    rw [unfoldMat_symm_nonneg_iff]
    intro i j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
  have hleft : HasLeftTensorInverse A := by
    refine ⟨einsteinTranspose A, tensor_ext_joinIdx fun j₁ j₂ ↦ ?_⟩
    rw [einsteinProd_apply_joinIdx, einsteinId_apply_joinIdx]
    let i₁ : MultiIdx ![2, 2] :=
      (lexIdxEquiv ![2, 2]).symm ⟨(singleIdxEquiv 3 j₁ : ℕ), by
        have := (singleIdxEquiv 3 j₁).isLt; decide +revert⟩
    rw [Finset.sum_eq_single i₁]
    · have hi₁ : (lexIdxEquiv ![2, 2] i₁ : ℕ) = (singleIdxEquiv 3 j₁ : ℕ) := by simp [i₁]
      simp only [A, einsteinTranspose_apply_joinIdx, unfoldMat_symm_apply_joinIdx,
        Matrix.of_apply, hi₁, ↓reduceIte, one_mul, Fin.val_inj,
        (singleIdxEquiv 3).injective.eq_iff]
    · intro i _ hne
      have hval : (lexIdxEquiv ![2, 2] i : ℕ) ≠ (singleIdxEquiv 3 j₁ : ℕ) := by
        intro heq
        apply hne
        apply (lexIdxEquiv ![2, 2]).injective
        ext
        simpa [i₁] using heq
      simp only [A, einsteinTranspose_apply_joinIdx, unfoldMat_symm_apply_joinIdx,
        Matrix.of_apply, hval, ↓reduceIte, zero_mul]
    · simp
  have hrank : einsteinRank A = 3 := by
    simpa using hasLeftTensorInverse_iff_einsteinRank_eq.mp hleft
  refine ⟨A, hA0, hrank, ?_, ?_⟩
  · rintro ⟨U, S, V, hSmode, hfac⟩
    have hSnot : ¬ HasLeftTensorInverse S := by
      intro hSleft
      let S_mat : Matrix (MultiIdx ![2, 2]) (MultiIdx ![3]) ℝ := unfoldMat S
      have hSrank : S_mat.rank = Fintype.card (MultiIdx ![3]) := by
        rw [card_multiIdx]
        exact hasLeftTensorInverse_iff_einsteinRank_eq.mp hSleft
      have hinj := S_mat.rank_eq_card_iff_mulVec_injective.mp hSrank
      let j₂ : MultiIdx ![3] := (singleIdxEquiv 3).symm ⟨2, by decide⟩
      have hcol : S_mat.mulVec (Pi.single j₂ (1 : ℝ)) = 0 := by
        ext i
        have hlt : (i 0).1 < 2 := (i 0).isLt
        have hzero : S (joinIdx i j₂) = 0 := by
          refine isModeDiagonalTensor_iff.mp hSmode i j₂ ⟨⟨0, by decide⟩, ?_⟩
          change (i 0).1 ≠ (j₂ 0).1
          have hj₂ : (j₂ 0).1 = 2 := rfl
          omega
        rw [Matrix.mulVec, dotProduct, Pi.zero_apply,
          Fintype.sum_eq_single j₂ (fun x hx ↦ by simp [hx])]
        simp only [S_mat, Pi.single_eq_same, mul_one]
        exact (unfoldMat_apply S i j₂).trans hzero
      have hne : (Pi.single j₂ (1 : ℝ) : MultiIdx ![3] → ℝ) ≠ 0 :=
        fun h ↦ (one_ne_zero (α := ℝ)) (by simpa using congrFun h j₂)
      exact hne (hinj (hcol.trans (Matrix.mulVec_zero _).symm))
    have hSlt : einsteinRank S < 3 := by
      have hle : einsteinRank S ≤ 3 := by
        simpa using (einsteinRank_le_min S).trans (Nat.min_le_right _ _)
      have hne : einsteinRank S ≠ 3 := fun h3 ↦ hSnot
        (hasLeftTensorInverse_iff_einsteinRank_eq.mpr (by simpa using h3))
      omega
    have hAle : einsteinRank A ≤ einsteinRank S := by
      rw [hfac]
      exact (einsteinRank_einsteinProd_le_left _ _).trans
        (einsteinRank_einsteinProd_le_right U S)
    omega
  · rintro ⟨μ, u, v, hsum⟩
    have hle : einsteinRank A ≤ 2 := by
      let X : Tensor (Fin.append ![2, 2] ![2]) :=
        unfoldMat.symm (Matrix.of fun i a ↦ μ (singleIdxEquiv 2 a) * u (singleIdxEquiv 2 a) i)
      let Y : Tensor (Fin.append ![2] ![3]) :=
        unfoldMat.symm (Matrix.of fun a j ↦ v (singleIdxEquiv 2 a) j)
      have hXY : A = einsteinProd X Y := by
        rw [hsum, einsteinProd_eq_sum_tensorOuterProd]
        refine Finset.sum_congr rfl fun k _ ↦ tensor_ext_joinIdx fun i j ↦ ?_
        simp only [X, Y, Pi.smul_apply, smul_eq_mul, tensorOuterProd_apply_joinIdx,
          rightSlice_apply, leftSlice_apply, unfoldMat_symm_apply_joinIdx, Matrix.of_apply,
          Equiv.apply_symm_apply, mul_assoc]
      rw [hXY]
      exact (einsteinRank_einsteinProd_le_left X Y).trans
        (by simpa using (einsteinRank_le_min X).trans (Nat.min_le_right _ _))
    omega

/-- Concrete nonnegative `2 × 2 × 4` tensor (`N = 2, M = 1`) satisfying `∏ a, I a ≤ ∏ b, J b` and
`einsteinRank A = I 0 = 2`, yet admitting no right Einstein inverse because
`einsteinRank A ≠ ∏ a, I a = 4`. -/
theorem exists_einsteinRank_eq_prefix_not_hasRightTensorInverse :
    ∃ A : Tensor (Fin.append ![2, 2] ![4]),
      0 ≤ A ∧ (∏ a : Fin 2, (![2, 2] : Fin 2 → ℕ) a) ≤ (∏ b : Fin 1, (![4] : Fin 1 → ℕ) b) ∧
      einsteinRank A = (∏ b : Fin 1, (![2, 2] : Fin 2 → ℕ) (Fin.castLE (by decide) b)) ∧
      ¬ HasRightTensorInverse A := by
  let X : Tensor (Fin.append ![2, 2] ![2]) :=
    unfoldMat.symm (Matrix.of fun i k ↦
      if (lexIdxEquiv ![2, 2] i : ℕ) = (singleIdxEquiv 2 k : ℕ) then 1 else 0)
  let Y : Tensor (Fin.append ![2] ![4]) :=
    unfoldMat.symm (Matrix.of fun k j ↦
      if (singleIdxEquiv 2 k : ℕ) = (singleIdxEquiv 4 j : ℕ) then 1 else 0)
  let A : Tensor (Fin.append ![2, 2] ![4]) := einsteinProd X Y
  have hX0 : 0 ≤ X := by
    rw [unfoldMat_symm_nonneg_iff]; intro _ _; simp only [Matrix.of_apply]; split_ifs <;> norm_num
  have hY0 : 0 ≤ Y := by
    rw [unfoldMat_symm_nonneg_iff]; intro _ _; simp only [Matrix.of_apply]; split_ifs <;> norm_num
  have hid : einsteinProd (einsteinTranspose X) (einsteinProd A (einsteinTranspose Y)) =
      einsteinId ![2] := by
    have hXX : einsteinProd (einsteinTranspose X) X = einsteinId ![2] := by
      refine tensor_ext_joinIdx fun k₁ k₂ ↦ ?_
      rw [einsteinProd_apply_joinIdx, einsteinId_apply_joinIdx]
      let i₁ : MultiIdx ![2, 2] :=
        (lexIdxEquiv ![2, 2]).symm ⟨(singleIdxEquiv 2 k₁ : ℕ), by
          have := (singleIdxEquiv 2 k₁).isLt; decide +revert⟩
      rw [Finset.sum_eq_single i₁]
      · have hi₁ : (lexIdxEquiv ![2, 2] i₁ : ℕ) = (singleIdxEquiv 2 k₁ : ℕ) := by simp [i₁]
        simp only [X, einsteinTranspose_apply_joinIdx, unfoldMat_symm_apply_joinIdx,
          Matrix.of_apply, hi₁, ↓reduceIte, one_mul, Fin.val_inj,
          (singleIdxEquiv 2).injective.eq_iff]
      · intro i _ hne
        have hval : (lexIdxEquiv ![2, 2] i : ℕ) ≠ (singleIdxEquiv 2 k₁ : ℕ) := fun heq ↦
          hne ((lexIdxEquiv ![2, 2]).injective (Fin.ext (by simpa [i₁] using heq)))
        simp only [X, einsteinTranspose_apply_joinIdx, unfoldMat_symm_apply_joinIdx,
          Matrix.of_apply, hval, ↓reduceIte, zero_mul]
      · simp
    have hYY : einsteinProd Y (einsteinTranspose Y) = einsteinId ![2] := by
      refine tensor_ext_joinIdx fun k₁ k₂ ↦ ?_
      rw [einsteinProd_apply_joinIdx, einsteinId_apply_joinIdx]
      let j₁ : MultiIdx ![4] :=
        (singleIdxEquiv 4).symm ⟨(singleIdxEquiv 2 k₁ : ℕ), by
          have := (singleIdxEquiv 2 k₁).isLt; omega⟩
      rw [Finset.sum_eq_single j₁]
      · have hj₁ : (singleIdxEquiv 4 j₁ : ℕ) = (singleIdxEquiv 2 k₁ : ℕ) := by simp [j₁]
        simp only [Y, einsteinTranspose_apply_joinIdx, unfoldMat_symm_apply_joinIdx,
          Matrix.of_apply, hj₁, ↓reduceIte, one_mul, eq_comm (a := (singleIdxEquiv 2 k₂ : ℕ)),
          Fin.val_inj, (singleIdxEquiv 2).injective.eq_iff]
      · intro j _ hne
        have hval : (singleIdxEquiv 2 k₁ : ℕ) ≠ (singleIdxEquiv 4 j : ℕ) := fun heq ↦
          hne ((singleIdxEquiv 4).injective (Fin.ext (by simpa [j₁] using heq.symm)))
        simp only [Y, einsteinTranspose_apply_joinIdx, unfoldMat_symm_apply_joinIdx,
          Matrix.of_apply, hval, ↓reduceIte, zero_mul]
      · simp
    rw [← einsteinProd_assoc, ← einsteinProd_assoc, hXX, einsteinId_einsteinProd, hYY]
  have hrankA : einsteinRank A = 2 := by
    have hle : einsteinRank A ≤ 2 := (einsteinRank_einsteinProd_le_left X Y).trans
      (by simpa using (einsteinRank_le_min X).trans (Nat.min_le_right _ _))
    have hge : 2 ≤ einsteinRank A := by
      calc 2 = einsteinRank (einsteinId ![2]) := by simp
        _ = einsteinRank (einsteinProd (einsteinTranspose X)
              (einsteinProd A (einsteinTranspose Y))) := by rw [hid]
        _ ≤ einsteinRank (einsteinProd A (einsteinTranspose Y)) :=
            einsteinRank_einsteinProd_le_right _ _
        _ ≤ einsteinRank A := einsteinRank_einsteinProd_le_left _ _
    omega
  refine ⟨A, einsteinProd_nonneg hX0 hY0, by decide, by simpa using hrankA, ?_⟩
  rw [hasRightTensorInverse_iff_einsteinRank_eq, hrankA]
  decide

/-- Concrete nonnegative `2 × 2 × 3` witness with linearly independent right slices satisfying
`IsEinsteinQR`, positive diagonal entries of `einsteinQRR`, and invertibility of `einsteinQRR`. -/
theorem exists_linearIndependent_rightSlice_isEinsteinQR :
    ∃ A : Tensor (Fin.append ![2, 2] ![3]),
      0 ≤ A ∧
      LinearIndependent ℝ (fun j : Fin 3 ↦ rightSlice A ((singleIdxEquiv 3).symm j)) ∧
      IsEinsteinQR A (einsteinQRQ A) (einsteinQRR A) ∧
      (∀ j : Fin 3, 0 < einsteinQRR A j j) ∧
      IsUnit (einsteinQRR A) := by
  obtain ⟨A, hA0, hrank, -, -⟩ := exists_not_exists_tensor_svd_isModeDiagonalTensor
  have hli : LinearIndependent ℝ (fun j : Fin 3 ↦ rightSlice A ((singleIdxEquiv 3).symm j)) :=
    linearIndependent_rightSlice_iff_einsteinRank_eq.mpr hrank
  exact ⟨A, hA0, hli, isEinsteinQR_einsteinQR hli, positive_diag_einsteinQRR hli,
    isUnit_einsteinQRR hli⟩

end Counterexamples

end Papers.arxiv_2406_11471
