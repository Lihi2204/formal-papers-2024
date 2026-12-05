module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.Matrix.SylvesterExponential
public import Papers.arxiv_2409_19707.MaterialSpin

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Principal Stretches, Symmetric Tensor Products, and Sylvester Eigenprojections

Spectral and Sylvester eigenprojection calculus on `Sym3` and `SymPosDef3` (Section 3.0,
`\eqref{2}`–`\eqref{7}` of `arXiv:2409.19707v1`), formalized under standard Lean axioms.

## Source correspondence

- Section 3.0 (`pos_cor_1_2509.tex`, `\eqref{2}`–`\eqref{7}`): `symTensorProd`, `dyad3`,
  `principalStretches`, `leftStretchOfSym3`, `coe_leftStretchOfSym3_eq_conj_diagonal`,
  `exists_specialOrthogonal_principalStretches`, `distinctEigenvalueFinset`, `eigenIndex`,
  `distinctEigenvalue`, `eigenProjection`, `coe_eigenProjection_eq_noncommProd`,
  `coe_eigenProjection_of_eigenIndex_eq_one`, `coe_eigenProjection_of_eigenIndex_eq_two`,
  `coe_eigenProjection_of_eigenIndex_eq_three`,
  `coe_eq_sum_distinctEigenvalue_smul_eigenProjection`,
  `mat3_eq_sum_diag_add_sum_offDiag_eigenProjection`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

/-! ### Private Helpers -/

private def mkSym3 (M : Mat3) (hM : Mᵀ = M) : Sym3 := ⟨M, mem_selfAdjoint_mat3_iff.mpr hM⟩
private lemma coe_smul_sym3 (c : ℝ) (X : Sym3) : ((c • X : Sym3) : Mat3) = c • (X : Mat3) := rfl

private lemma conj_mat3_mul (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((Q : Mat3) * X * (Q : Mat3)ᵀ) * ((Q : Mat3) * Y * (Q : Mat3)ᵀ) =
      (Q : Mat3) * (X * Y) * (Q : Mat3)ᵀ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q : Mat3)ᵀ (Q : Mat3) (Y * (Q : Mat3)ᵀ),
    mem_orthogonalGroup_fin3_iff'.mp Q.2, Matrix.one_mul]

private lemma conj_transpose_restore (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    (Q : Mat3)ᵀ * ((Q : Mat3) * X * (Q : Mat3)ᵀ) * (Q : Mat3) = X := by
  have hQ := mem_orthogonalGroup_fin3_iff'.mp Q.2
  simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul]; rw [Matrix.mul_assoc, hQ, Matrix.mul_one]

private lemma conj_orthogonal_mul (Q U : Matrix.orthogonalGroup (Fin 3) ℝ) (X : Mat3) :
    ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3) * X *
      ((Q * U : Matrix.orthogonalGroup (Fin 3) ℝ) : Mat3)ᵀ =
      (Q : Mat3) * ((U : Mat3) * X * (U : Mat3)ᵀ) * (Q : Mat3)ᵀ := by
  rw [Submonoid.coe_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private lemma smul_conj_diagonal (U : Matrix.orthogonalGroup (Fin 3) ℝ) (c : ℝ) (w : Fin 3 → ℝ) :
    c • ((U : Mat3) * Matrix.diagonal w * (U : Mat3)ᵀ) =
      (U : Mat3) * Matrix.diagonal (fun k ↦ c * w k) * (U : Mat3)ᵀ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl

/-! ### Symmetric Tensor Product, Dyadic Outer Product, and Principal-Stretch Frame -/

/-- Fourth-order symmetric tensor product `(A ⊗^sym H) X = A * sym(X) * Hᵀ` on `Mat3`. -/
noncomputable def symTensorProd (A H : Mat3) : Mat3 →ₗ[ℝ] Mat3 where
  toFun X := A * Matrix.infinitesimalStrain X * Hᵀ
  map_add' X Y := by rw [Matrix.infinitesimalStrain_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    have h : (symPartCLM (c • X) : Mat3) = c • (symPartCLM X : Mat3) :=
      congrArg Subtype.val (symPartCLM.map_smul c X)
    rw [symPartCLM_apply, coe_symPartSym3, symPartCLM_apply, coe_symPartSym3] at h
    rw [RingHom.id_apply, h, Matrix.mul_smul, Matrix.smul_mul]

/-- Unfolding lemma for `symTensorProd`. -/
theorem symTensorProd_def (A H : Mat3) :
    (symTensorProd A H : Mat3 → Mat3) = fun X ↦ A * Matrix.infinitesimalStrain X * Hᵀ := by rfl
/-- Application of `symTensorProd A H` to `X : Mat3`. -/
@[simp, grind =] theorem symTensorProd_apply (A H X : Mat3) :
    symTensorProd A H X = A * Matrix.infinitesimalStrain X * Hᵀ := by rfl
/-- Evaluation of `symTensorProd A H` on `D : Sym3`. -/
@[grind =] theorem symTensorProd_coe_sym3 (A H : Mat3) (D : Sym3) :
    symTensorProd A H (D : Mat3) = A * (D : Mat3) * Hᵀ := by
  rw [symTensorProd_apply, Matrix.infinitesimalStrain_eq_self_of_isSymm (sym3_coe_isSymm D)]
/-- Vanishing of `symTensorProd A H` on `Ω : Skew3`. -/
@[grind =] theorem symTensorProd_coe_skew3 (A H : Mat3) (Ω : Skew3) :
    symTensorProd A H (Ω : Mat3) = 0 := by
  rw [symTensorProd_apply,
    Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg (skew3_coe_transpose Ω),
    Matrix.mul_zero, Matrix.zero_mul]

/-- Dyadic outer product `u ⊗ v` of two vectors in `ℝ³` as a `3 × 3` matrix. -/
def dyad3 (u v : Fin 3 → ℝ) : Mat3 := Matrix.vecMulVec u v
/-- Unfolding lemma for `dyad3`. -/
theorem dyad3_def : dyad3 = fun u v : Fin 3 → ℝ ↦ Matrix.vecMulVec u v := by rfl
/-- Entry `(i, j)` of `dyad3 u v`. -/
@[simp, grind =] theorem dyad3_apply (u v : Fin 3 → ℝ) (i j : Fin 3) :
    dyad3 u v i j = u i * v j := Matrix.vecMulVec_apply u v i j
/-- Transpose of `dyad3 u v` equals `dyad3 v u`. -/
@[simp, grind =] theorem dyad3_transpose (u v : Fin 3 → ℝ) : (dyad3 u v)ᵀ = dyad3 v u := by
  ext i j; simp [dyad3_apply, mul_comm]

/-- Frobenius inner product of two dyadic outer products factors into Euclidean dot products. -/
theorem frobenius_inner_dyad3 (a b c d : Fin 3 → ℝ) :
    ⟪dyad3 a b, dyad3 c d⟫_ℝ = dotProduct a c * dotProduct b d := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    dyad3_apply, dotProduct, Fin.sum_univ_three]; ring

/-- Kronecker contraction identity `⟨n_i ⊗ n_j, n_k ⊗ n_l⟩ = δ_{ik} δ_{jl}` for `Q ∈ O(3)`. -/
theorem frobenius_inner_dyad3_orthogonal_cols (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    (i j k l : Fin 3) :
    ⟪dyad3 (fun r ↦ (Q : Mat3) r i) (fun r ↦ (Q : Mat3) r j),
      dyad3 (fun r ↦ (Q : Mat3) r k) (fun r ↦ (Q : Mat3) r l)⟫_ℝ =
      (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0) := by
  have hdot (p q : Fin 3) :
      dotProduct (fun r ↦ (Q : Mat3) r p) (fun r ↦ (Q : Mat3) r q) =
        if p = q then (1 : ℝ) else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct] using
      congrFun (congrFun (mem_orthogonalGroup_fin3_iff'.mp Q.2) p) q
  rw [frobenius_inner_dyad3, hdot i k, hdot j l]

/-- Dyadic expansion `M * d * Mᵀ = ∑ i, ∑ j, d i j • (m_i ⊗ m_j)` in the columns of `M`. -/
theorem mul_mul_transpose_eq_sum_dyad3 (M d : Mat3) :
    M * d * Mᵀ = ∑ i : Fin 3, ∑ j : Fin 3, d i j • dyad3 (fun r ↦ M r i) (fun r ↦ M r j) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply,
    dyad3_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Spectral dyadic expansion `M * diagonal w * Mᵀ = ∑ k, w k • (m_k ⊗ m_k)`. -/
theorem mul_diagonal_mul_transpose_eq_sum_dyad3 (M : Mat3) (w : Fin 3 → ℝ) :
    M * Matrix.diagonal w * Mᵀ = ∑ k : Fin 3, w k • dyad3 (fun r ↦ M r k) (fun r ↦ M r k) := by
  rw [mul_mul_transpose_eq_sum_dyad3]
  refine Finset.sum_congr rfl fun k _ ↦ (Finset.sum_eq_single k
    (fun j _ hjk ↦ by simp [Matrix.diagonal_apply_ne _ hjk.symm])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans (by simp)

/-- Ordered principal stretches `λ_i = √(principalEigenvalues B i)` associated with `B : Sym3`. -/
noncomputable def principalStretches (B : Sym3) (i : Fin 3) : ℝ :=
  Real.sqrt (principalEigenvalues B i)
/-- Unfolding lemma for `principalStretches`. -/
theorem principalStretches_def (B : Sym3) :
    principalStretches B = fun i : Fin 3 ↦ Real.sqrt (principalEigenvalues B i) := by rfl
/-- Evaluation of `principalStretches B i`. -/
@[simp, grind =] theorem principalStretches_apply (B : Sym3) (i : Fin 3) :
    principalStretches B i = Real.sqrt (principalEigenvalues B i) := by rfl
/-- Nonnegativity of `principalStretches B i`. -/
theorem principalStretches_nonneg (B : Sym3) (i : Fin 3) : 0 ≤ principalStretches B i :=
  Real.sqrt_nonneg _
/-- Strict positivity of `principalStretches B i` for `B ∈ SymPosDef3`. -/
theorem principalStretches_pos_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) (i : Fin 3) :
    0 < principalStretches B i :=
  Real.sqrt_pos.mpr (principalEigenvalues_pos_of_mem_symPosDef3 hB i)
/-- Squared principal stretch equals the principal eigenvalue on `SymPosDef3`. -/
theorem principalStretches_sq_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) (i : Fin 3) :
    principalStretches B i ^ 2 = principalEigenvalues B i :=
  Real.sq_sqrt (principalEigenvalues_pos_of_mem_symPosDef3 hB i).le
/-- Antitone ordering `λ₀ ≥ λ₁ ≥ λ₂` of `principalStretches B`. -/
theorem antitone_principalStretches (B : Sym3) : Antitone (principalStretches B) :=
  fun _ _ hij ↦ Real.sqrt_le_sqrt (antitone_principalEigenvalues B hij)
/-- Orthogonal invariance of `principalStretches`. -/
theorem principalStretches_conjSym3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (B : Sym3) :
    principalStretches (conjSym3 (Q : Mat3) B) = principalStretches B := by
  funext i; simp only [principalStretches_apply, principalEigenvalues_conjSym3]
/-- Positive scaling homogeneity `principalStretches (α • B) i = √α * principalStretches B i`. -/
theorem principalStretches_smul_of_nonneg (B : Sym3) {α : ℝ} (hα : 0 ≤ α) (i : Fin 3) :
    principalStretches (α • B) i = Real.sqrt α * principalStretches B i := by
  simp only [principalStretches_apply, principalEigenvalues_smul_of_nonneg B hα, Pi.smul_apply,
    smul_eq_mul, Real.sqrt_mul hα]

/-- Symmetric matrix square root `V = √B` packaged in `Sym3`. -/
noncomputable def leftStretchOfSym3 (B : Sym3) : Sym3 :=
  mkSym3 (CFC.sqrt (B : Mat3)) (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B : Mat3))).isHermitian)
/-- Unfolding lemma for `leftStretchOfSym3`. -/
theorem leftStretchOfSym3_def : leftStretchOfSym3 = fun B : Sym3 ↦
    ⟨CFC.sqrt (B : Mat3), mem_selfAdjoint_mat3_iff.mpr (Matrix.isHermitian_iff_isSymm.mp
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B : Mat3))).isHermitian)⟩ := by rfl
/-- Underlying `Mat3` coercion of `leftStretchOfSym3 B`. -/
@[simp, grind =] theorem coe_leftStretchOfSym3 (B : Sym3) :
    (leftStretchOfSym3 B : Mat3) = CFC.sqrt (B : Mat3) := by rfl
/-- Spectral diagonalization of `leftStretchOfSym3 B` from a diagonalization of `B`. -/
theorem coe_leftStretchOfSym3_eq_conj_diagonal (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    {B : Sym3} {w : Fin 3 → ℝ} (hw : ∀ k, 0 ≤ w k)
    (hBmat : (B : Mat3) = (Q : Mat3) * Matrix.diagonal (fun k ↦ w k ^ 2) * (Q : Mat3)ᵀ) :
    (leftStretchOfSym3 B : Mat3) = (Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ := by
  have hpsd (v : Fin 3 → ℝ) (hv : ∀ k, 0 ≤ v k) :
      ((Q : Mat3) * Matrix.diagonal v * (Q : Mat3)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      (Matrix.PosSemidef.diagonal hv).conjTranspose_mul_mul_same (Q : Mat3)ᵀ
  have hMM : ((Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ) *
      ((Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ) =
      (Q : Mat3) * Matrix.diagonal (fun k ↦ w k ^ 2) * (Q : Mat3)ᵀ := by
    rw [conj_mat3_mul, Matrix.diagonal_mul_diagonal]; simp only [sq]
  rw [coe_leftStretchOfSym3, hBmat]
  exact (CFC.sqrt_eq_iff _ _ (hpsd _ fun k ↦ sq_nonneg (w k)).nonneg (hpsd w hw).nonneg).mpr hMM
/-- Compatibility of `leftStretchOfSym3` with `leftStretch F`. -/
@[grind =] theorem coe_leftStretchOfSym3_leftCauchyGreenSym3 (F : Mat3) :
    (leftStretchOfSym3 (leftCauchyGreenSym3 F) : Mat3) = leftStretch F := by
  rw [coe_leftStretchOfSym3, coe_leftCauchyGreenSym3, leftStretch_apply]
/-- Square identity `(leftStretchOfSym3 B : Mat3) ^ 2 = (B : Mat3)` on `SymPosDef3`. -/
theorem leftStretchOfSym3_sq_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    (leftStretchOfSym3 B : Mat3) ^ 2 = (B : Mat3) := by
  rw [sq, coe_leftStretchOfSym3,
    CFC.sqrt_mul_sqrt_self _ ((mem_symPosDef3_iff B).mp hB).posSemidef.nonneg]

private lemma exists_orthogonal_coe_principalEigenvalues (V : Sym3) :
    ∃ U : Matrix.orthogonalGroup (Fin 3) ℝ,
      (V : Mat3) = (U : Mat3) * Matrix.diagonal (principalEigenvalues V) * (U : Mat3)ᵀ := by
  obtain ⟨U, hU⟩ := exists_orthogonal_conj_principalEigenvalues V
  exact ⟨U, by simpa only [coe_conjSym3, coe_diagSym3] using congrArg Subtype.val hU⟩

private lemma cfc_sqrt_eq_orthogonal_conj_diagonal (Q : Matrix.orthogonalGroup (Fin 3) ℝ)
    {w : Fin 3 → ℝ} (hw : ∀ k, 0 ≤ w k) :
    CFC.sqrt ((Q : Mat3) * Matrix.diagonal (fun k ↦ w k ^ 2) * (Q : Mat3)ᵀ) =
      (Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ := by
  have hpsd (v : Fin 3 → ℝ) (hv : ∀ k, 0 ≤ v k) :
      ((Q : Mat3) * Matrix.diagonal v * (Q : Mat3)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      (Matrix.PosSemidef.diagonal hv).conjTranspose_mul_mul_same (Q : Mat3)ᵀ
  have hMM : ((Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ) *
      ((Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ) =
      (Q : Mat3) * Matrix.diagonal (fun k ↦ w k ^ 2) * (Q : Mat3)ᵀ := by
    rw [conj_mat3_mul, Matrix.diagonal_mul_diagonal]; simp only [sq]
  exact (CFC.sqrt_eq_iff _ _ (hpsd _ fun k ↦ sq_nonneg (w k)).nonneg (hpsd w hw).nonneg).mpr hMM

private lemma leftStretchOfSym3_conj_diag {B : Sym3} (hB : B ∈ SymPosDef3) :
    ∃ U : Matrix.orthogonalGroup (Fin 3) ℝ,
      (B : Mat3) =
        (U : Mat3) * Matrix.diagonal (fun k ↦ principalStretches B k ^ 2) * (U : Mat3)ᵀ ∧
      (leftStretchOfSym3 B : Mat3) =
        (U : Mat3) * Matrix.diagonal (principalStretches B) * (U : Mat3)ᵀ := by
  obtain ⟨U, hU⟩ := exists_orthogonal_coe_principalEigenvalues B
  have hBmat : (B : Mat3) =
      (U : Mat3) * Matrix.diagonal (fun k ↦ principalStretches B k ^ 2) * (U : Mat3)ᵀ := by
    simpa only [principalStretches_sq_of_mem_symPosDef3 hB] using hU
  exact ⟨U, hBmat, by rw [coe_leftStretchOfSym3, hBmat]; exact
    cfc_sqrt_eq_orthogonal_conj_diagonal U (principalStretches_nonneg B)⟩

/-- Equivalence `leftStretchOfSym3 B ∈ SymPosDef3 ↔ B ∈ SymPosDef3` across `Sym3`. -/
theorem leftStretchOfSym3_mem_symPosDef3_iff (B : Sym3) :
    leftStretchOfSym3 B ∈ SymPosDef3 ↔ B ∈ SymPosDef3 := by
  refine ⟨fun hV ↦ ?_, fun hB ↦ ?_⟩
  · by_cases hnn : 0 ≤ (B : Mat3)
    · rw [mem_symPosDef3_iff, show (B : Mat3) =
        (leftStretchOfSym3 B : Mat3) * (leftStretchOfSym3 B : Mat3)ᵀ by
        rw [sym3_coe_transpose, coe_leftStretchOfSym3, CFC.sqrt_mul_sqrt_self _ hnn]]
      exact Matrix.posDef_mul_transpose_of_isUnit_det
        (isUnit_iff_ne_zero.mpr ((mem_symPosDef3_iff _).mp hV).det_pos.ne')
    · exfalso; have hdetpos := ((mem_symPosDef3_iff _).mp hV).det_pos
      rw [coe_leftStretchOfSym3, CFC.sqrt_eq_cfc, cfc_apply_of_not_predicate (B : Mat3) hnn,
        Matrix.det_zero] at hdetpos; exact lt_irrefl 0 hdetpos
  · obtain ⟨U, _, hVmat⟩ := leftStretchOfSym3_conj_diag hB
    have hVeq : leftStretchOfSym3 B = conjSym3 (U : Mat3) (diagSym3 (principalStretches B)) :=
      Subtype.ext (by rw [hVmat, coe_conjSym3, coe_diagSym3])
    rw [hVeq, conjSym3_mem_symPosDef3_iff, diagSym3_mem_symPosDef3_iff]
    exact principalStretches_pos_of_mem_symPosDef3 hB

/-- Orthogonal equivariance of `leftStretchOfSym3` on `SymPosDef3`. -/
theorem leftStretchOfSym3_conjSym3 (Q : Matrix.orthogonalGroup (Fin 3) ℝ) {B : Sym3}
    (hB : B ∈ SymPosDef3) :
    leftStretchOfSym3 (conjSym3 (Q : Mat3) B) = conjSym3 (Q : Mat3) (leftStretchOfSym3 B) := by
  obtain ⟨U, hBmat, hVmat⟩ := leftStretchOfSym3_conj_diag hB
  apply Subtype.ext
  rw [coe_leftStretchOfSym3, coe_conjSym3, hBmat, ← conj_orthogonal_mul Q U,
    cfc_sqrt_eq_orthogonal_conj_diagonal (Q * U) (principalStretches_nonneg B),
    conj_orthogonal_mul, ← hVmat, coe_conjSym3]

/-- Positive-dilation homogeneity `√(α • B) = √α • √B` of `leftStretchOfSym3` on `SymPosDef3`. -/
theorem leftStretchOfSym3_smul_of_pos {B : Sym3} (hB : B ∈ SymPosDef3) {α : ℝ} (hα : 0 < α) :
    leftStretchOfSym3 (α • B) = Real.sqrt α • leftStretchOfSym3 B := by
  obtain ⟨U, hBmat, hVmat⟩ := leftStretchOfSym3_conj_diag hB
  have hαB : α • (B : Mat3) =
      (U : Mat3) * Matrix.diagonal (fun k ↦ (Real.sqrt α * principalStretches B k) ^ 2) *
        (U : Mat3)ᵀ := by
    rw [hBmat, smul_conj_diagonal]; congr 3; ext k; rw [mul_pow, Real.sq_sqrt hα.le]
  apply Subtype.ext
  rw [coe_leftStretchOfSym3, coe_smul_sym3, coe_smul_sym3, hαB,
    cfc_sqrt_eq_orthogonal_conj_diagonal U
      (fun k ↦ mul_nonneg (Real.sqrt_nonneg α) (principalStretches_nonneg B k)), hVmat,
    smul_conj_diagonal]

private lemma det_smul_one_sub_conj_diagonal (U : Matrix.orthogonalGroup (Fin 3) ℝ)
    (d : Fin 3 → ℝ) (x : ℝ) :
    (x • (1 : Mat3) - (U : Mat3) * Matrix.diagonal d * (U : Mat3)ᵀ).det =
      ∏ j : Fin 3, (x - d j) := by
  have hUU := mem_orthogonalGroup_fin3_iff.mp U.2
  have hdiag : Matrix.diagonal (fun j ↦ x - d j) = x • (1 : Mat3) - Matrix.diagonal d := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply_ne, Matrix.diagonal_apply_ne]
  have hsub : (U : Mat3) * Matrix.diagonal (fun j ↦ x - d j) * (U : Mat3)ᵀ =
      x • (1 : Mat3) - (U : Mat3) * Matrix.diagonal d * (U : Mat3)ᵀ := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUU]
  have hdetU : (U : Mat3).det * (U : Mat3)ᵀ.det = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  rw [← hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul, Matrix.det_diagonal]

/-- For any antitone tuple `μ : Fin 3 → ℝ`, `principalEigenvalues (diagSym3 μ) = μ`. -/
theorem principalEigenvalues_diagSym3_of_antitone {μ : Fin 3 → ℝ} (hμ : Antitone μ) :
    principalEigenvalues (diagSym3 μ) = μ := by
  set b := principalEigenvalues (diagSym3 μ)
  have hb := antitone_principalEigenvalues (diagSym3 μ)
  obtain ⟨U, hUmat⟩ := exists_orthogonal_coe_principalEigenvalues (diagSym3 μ)
  rw [coe_diagSym3] at hUmat
  have hprod (x : ℝ) : (x - μ 0) * (x - μ 1) * (x - μ 2) = (x - b 0) * (x - b 1) * (x - b 2) := by
    have h1 := det_smul_one_sub_conj_diagonal 1 μ x
    have h2 := det_smul_one_sub_conj_diagonal U b x
    simp only [OneMemClass.coe_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
      Fin.prod_univ_three] at h1 h2
    rw [← h1, hUmat, h2]
  have hμ01 : μ 1 ≤ μ 0 := hμ (by decide); have hμ12 : μ 2 ≤ μ 1 := hμ (by decide)
  have hb01 : b 1 ≤ b 0 := hb (by decide); have hb12 : b 2 ≤ b 1 := hb (by decide)
  have hroot {x d0 d1 d2 : ℝ} (h0 : (x - d0) * (x - d1) * (x - d2) = 0) :
      x = d0 ∨ x = d1 ∨ x = d2 := by
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2 <;>
        [exact Or.inl (sub_eq_zero.mp h1); exact Or.inr (Or.inl (sub_eq_zero.mp h2))]
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  have h0 : b 0 = μ 0 := le_antisymm
    (by rcases hroot ((hprod (b 0)).trans (by simp)) with h | h | h <;> linarith)
    (by rcases hroot ((hprod (μ 0)).symm.trans (by simp)) with h | h | h <;> linarith)
  have h2 : b 2 = μ 2 := le_antisymm
    (by rcases hroot ((hprod (μ 2)).symm.trans (by simp)) with h | h | h <;> linarith)
    (by rcases hroot ((hprod (b 2)).trans (by simp)) with h | h | h <;> linarith)
  have htr := congrArg Matrix.trace hUmat
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mem_orthogonalGroup_fin3_iff'.mp U.2,
    Matrix.one_mul, Matrix.trace_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_three, Fin.sum_univ_three] at htr
  have h1 : b 1 = μ 1 := by linarith
  ext k; fin_cases k <;> assumption

/-- On `SymPosDef3`, ordered eigenvalues of `leftStretchOfSym3 B` equal `principalStretches B`. -/
theorem principalEigenvalues_leftStretchOfSym3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    principalEigenvalues (leftStretchOfSym3 B) = principalStretches B := by
  obtain ⟨U, _, hVmat⟩ := leftStretchOfSym3_conj_diag hB
  have hVeq : leftStretchOfSym3 B = conjSym3 (U : Mat3) (diagSym3 (principalStretches B)) :=
    Subtype.ext (by rw [hVmat, coe_conjSym3, coe_diagSym3])
  rw [hVeq, principalEigenvalues_conjSym3,
    principalEigenvalues_diagSym3_of_antitone (antitone_principalStretches B)]

/-- Right-oriented (`SO(3)`) principal-stretch spectral decomposition of `V = √B` and `B` on
`SymPosDef3`. -/
theorem exists_specialOrthogonal_principalStretches {B : Sym3} (hB : B ∈ SymPosDef3) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (leftStretchOfSym3 B : Mat3) =
        (Q : Mat3) * Matrix.diagonal (principalStretches B) * (Q : Mat3)ᵀ ∧
      (leftStretchOfSym3 B : Mat3) =
        ∑ k : Fin 3, principalStretches B k •
          dyad3 (fun r ↦ (Q : Mat3) r k) (fun r ↦ (Q : Mat3) r k) ∧
      (B : Mat3) =
        (Q : Mat3) * Matrix.diagonal (fun k ↦ principalStretches B k ^ 2) * (Q : Mat3)ᵀ ∧
      (B : Mat3) =
        ∑ k : Fin 3, (principalStretches B k ^ 2) •
          dyad3 (fun r ↦ (Q : Mat3) r k) (fun r ↦ (Q : Mat3) r k) := by
  obtain ⟨U, hB0, _⟩ := leftStretchOfSym3_conj_diag hB
  have hdet_pm : (U : Mat3).det = 1 ∨ (U : Mat3).det = -1 := mul_self_eq_one_iff.mp <| by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det (mem_orthogonalGroup_fin3_iff.mp U.2)
  let J : Mat3 := Matrix.diagonal ![-1, 1, 1]
  have hJ_orth : J ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_fin3_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨Q, hQ_conj⟩ : ∃ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ w : Fin 3 → ℝ, (Q : Mat3) * Matrix.diagonal w * (Q : Mat3)ᵀ =
        (U : Mat3) * Matrix.diagonal w * (U : Mat3)ᵀ := by
    rcases hdet_pm with h1 | hm1
    · exact ⟨⟨(U : Mat3), Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨U.2, h1⟩⟩, fun _ ↦ rfl⟩
    · refine ⟨⟨(U : Mat3) * J, Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨Submonoid.mul_mem _ U.2 hJ_orth, by
          rw [Matrix.det_mul, hm1, Matrix.det_diagonal, Fin.prod_univ_three]; simp⟩⟩, fun w ↦ ?_⟩
      have hJ_diag : J * Matrix.diagonal w * Jᵀ = Matrix.diagonal w := by
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext k; fin_cases k <;> simp
      change ((U : Mat3) * J) * Matrix.diagonal w * ((U : Mat3) * J)ᵀ = _
      rw [Matrix.transpose_mul, show (U : Mat3) * J * Matrix.diagonal w * (Jᵀ * (U : Mat3)ᵀ) =
        (U : Mat3) * (J * Matrix.diagonal w * Jᵀ) * (U : Mat3)ᵀ by simp only [Matrix.mul_assoc],
        hJ_diag]
  have hBmat := hB0.trans (hQ_conj _).symm
  have hVmat : (leftStretchOfSym3 B : Mat3) =
      (Q : Mat3) * Matrix.diagonal (principalStretches B) * (Q : Mat3)ᵀ := by
    rw [coe_leftStretchOfSym3, hBmat]
    exact cfc_sqrt_eq_orthogonal_conj_diagonal
      ⟨(Q : Mat3), (Matrix.mem_specialOrthogonalGroup_iff.mp Q.2).1⟩ (principalStretches_nonneg B)
  exact ⟨Q, hVmat, hVmat.trans (mul_diagonal_mul_transpose_eq_sum_dyad3 _ _),
    hBmat, hBmat.trans (mul_diagonal_mul_transpose_eq_sum_dyad3 _ _)⟩

/-! ### Sylvester Eigenprojections and Spectral Resolution -/

/-- Finite set of distinct eigenvalues of a symmetric `3 × 3` tensor `V : Sym3`. -/
noncomputable def distinctEigenvalueFinset (V : Sym3) : Finset ℝ :=
  Finset.univ.image (principalEigenvalues V)
/-- Unfolding lemma for `distinctEigenvalueFinset`. -/
theorem distinctEigenvalueFinset_def (V : Sym3) :
    distinctEigenvalueFinset V = Finset.univ.image (principalEigenvalues V) := by rfl
/-- Membership characterization for `distinctEigenvalueFinset V`. -/
@[simp, grind =] theorem mem_distinctEigenvalueFinset_iff (V : Sym3) (x : ℝ) :
    x ∈ distinctEigenvalueFinset V ↔ ∃ k : Fin 3, principalEigenvalues V k = x := by
  simp [distinctEigenvalueFinset_def]
/-- Every principal eigenvalue of `V` belongs to `distinctEigenvalueFinset V`. -/
theorem principalEigenvalues_mem_distinctEigenvalueFinset (V : Sym3) (k : Fin 3) :
    principalEigenvalues V k ∈ distinctEigenvalueFinset V :=
  (mem_distinctEigenvalueFinset_iff V _).mpr ⟨k, rfl⟩

/-- Eigenindex `m ∈ {1, 2, 3}` counting the distinct eigenvalues of `V : Sym3`. -/
noncomputable def eigenIndex (V : Sym3) : ℕ := (distinctEigenvalueFinset V).card
/-- Unfolding lemma for `eigenIndex`. -/
theorem eigenIndex_def (V : Sym3) : eigenIndex V = (distinctEigenvalueFinset V).card := by rfl
/-- Bounds `1 ≤ eigenIndex V ∧ eigenIndex V ≤ 3` on the number of distinct eigenvalues. -/
theorem eigenIndex_bounds (V : Sym3) : 1 ≤ eigenIndex V ∧ eigenIndex V ≤ 3 := by
  rw [eigenIndex_def, distinctEigenvalueFinset_def]
  exact ⟨Finset.one_le_card.mpr (Finset.Nonempty.image Finset.univ_nonempty _),
    (Finset.card_image_le (f := principalEigenvalues V)).trans (by simp)⟩
/-- Positivity `0 < eigenIndex V`. -/
theorem eigenIndex_pos (V : Sym3) : 0 < eigenIndex V := (eigenIndex_bounds V).1

/-- Strictly increasing enumeration of the `eigenIndex V` distinct eigenvalues of `V : Sym3`. -/
noncomputable def distinctEigenvalue (V : Sym3) (i : Fin (eigenIndex V)) : ℝ :=
  (distinctEigenvalueFinset V).orderEmbOfFin (eigenIndex_def V).symm i
/-- Unfolding lemma for `distinctEigenvalue`. -/
theorem distinctEigenvalue_def (V : Sym3) : distinctEigenvalue V = fun i : Fin (eigenIndex V) ↦
    (distinctEigenvalueFinset V).orderEmbOfFin (eigenIndex_def V).symm i := by rfl
/-- Evaluation of `distinctEigenvalue V i`. -/
@[simp, grind =] theorem distinctEigenvalue_apply (V : Sym3) (i : Fin (eigenIndex V)) :
    distinctEigenvalue V i =
      (distinctEigenvalueFinset V).orderEmbOfFin (eigenIndex_def V).symm i := by rfl
/-- Strict monotonicity of `distinctEigenvalue V`. -/
theorem strictMono_distinctEigenvalue (V : Sym3) : StrictMono (distinctEigenvalue V) :=
  ((distinctEigenvalueFinset V).orderEmbOfFin (eigenIndex_def V).symm).strictMono
/-- Injectivity of `distinctEigenvalue V`. -/
theorem injective_distinctEigenvalue (V : Sym3) : Function.Injective (distinctEigenvalue V) :=
  (strictMono_distinctEigenvalue V).injective
/-- Strict positivity of every distinct eigenvalue when `V ∈ SymPosDef3`. -/
theorem distinctEigenvalue_pos_of_mem_symPosDef3 {V : Sym3} (hV : V ∈ SymPosDef3)
    (i : Fin (eigenIndex V)) : 0 < distinctEigenvalue V i := by
  obtain ⟨k, hk⟩ := (mem_distinctEigenvalueFinset_iff V _).mp
    (Finset.orderEmbOfFin_mem (distinctEigenvalueFinset V) (eigenIndex_def V).symm i)
  rw [← distinctEigenvalue_apply] at hk
  rw [← hk]; exact principalEigenvalues_pos_of_mem_symPosDef3 hV k

/-- Subordinate Frobenius–Sylvester eigenprojection `V_i` of `V : Sym3` packaged in `Sym3`. -/
noncomputable def eigenProjection (V : Sym3) (i : Fin (eigenIndex V)) : Sym3 :=
  ⟨Matrix.sylvesterProjector Finset.univ (distinctEigenvalue V) (V : Mat3) i,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_sylvesterProjector Finset.univ
      (distinctEigenvalue V) (sym3_coe_isHermitian V) i)⟩
/-- Unfolding lemma for `eigenProjection`. -/
theorem eigenProjection_def (V : Sym3) : eigenProjection V = fun i : Fin (eigenIndex V) ↦
    ⟨Matrix.sylvesterProjector Finset.univ (distinctEigenvalue V) (V : Mat3) i,
      Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_sylvesterProjector Finset.univ
        (distinctEigenvalue V) (sym3_coe_isHermitian V) i)⟩ := by rfl
/-- Coercion of `eigenProjection V i` to `Matrix.sylvesterProjector`. -/
@[simp, grind =] theorem coe_eigenProjection (V : Sym3) (i : Fin (eigenIndex V)) :
    (eigenProjection V i : Mat3) =
      Matrix.sylvesterProjector Finset.univ (distinctEigenvalue V) (V : Mat3) i := by rfl

private lemma aeval_orthogonal_conj (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (M : Mat3)
    (p : Polynomial ℝ) :
    Polynomial.aeval ((Q : Mat3) * M * (Q : Mat3)ᵀ) p =
      (Q : Mat3) * Polynomial.aeval M p * (Q : Mat3)ᵀ := by
  have hpow (n : ℕ) : ((Q : Mat3) * M * (Q : Mat3)ᵀ) ^ n = (Q : Mat3) * M ^ n * (Q : Mat3)ᵀ := by
    induction n with
    | zero => simp [mem_orthogonalGroup_fin3_iff.mp Q.2]
    | succ n ih => rw [_root_.pow_succ, ih, _root_.pow_succ, conj_mat3_mul]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, map_add, hp₁, hp₂, Matrix.mul_add, Matrix.add_mul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_one_mul, smul_one_mul, hpow, Matrix.mul_smul, Matrix.smul_mul]

private lemma aeval_diagonal_mat3 (d : Fin 3 → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun k ↦ p.eval (d k)) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, hp₁, hp₂]; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_one_mul,
      Matrix.diagonal_pow, ← Matrix.diagonal_smul]
    ext i j; by_cases hij : i = j <;> simp [hij, Polynomial.eval_monomial]

private lemma mem_distinctEigenvalueFinset_of_conj_diagonal {V : Sym3}
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (V : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ) (k : Fin 3) :
    wv k ∈ distinctEigenvalueFinset V := by
  obtain ⟨U, hUmat⟩ := exists_orthogonal_coe_principalEigenvalues V
  have hdet_eq : ∏ j : Fin 3, (wv k - principalEigenvalues V j) = ∏ j : Fin 3, (wv k - wv j) := by
    rw [← det_smul_one_sub_conj_diagonal U _ (wv k), ← hUmat, hV,
      det_smul_one_sub_conj_diagonal Q wv (wv k)]
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp
    (hdet_eq.trans (Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)))
  exact (mem_distinctEigenvalueFinset_iff V _).mpr ⟨j, (sub_eq_zero.mp hj).symm⟩

private lemma exists_distinctEigenvalue_eq_of_mem {V : Sym3} {x : ℝ}
    (hx : x ∈ distinctEigenvalueFinset V) :
    ∃ i : Fin (eigenIndex V), distinctEigenvalue V i = x := by
  have hrange : (distinctEigenvalueFinset V : Set ℝ) = Set.range (distinctEigenvalue V) := by
    rw [distinctEigenvalue_def]; exact (Finset.range_orderEmbOfFin _ _).symm
  change x ∈ Set.range (distinctEigenvalue V); rwa [← hrange]

/-- In any orthogonal principal-axes basis `(V : Mat3) = Q * diagonal wv * Qᵀ`, each
`eigenProjection V i` diagonalizes to the indicator of `wv k = distinctEigenvalue V i`. -/
theorem conj_transpose_eigenProjection_of_conj_diagonal {V : Sym3}
    {Q : Matrix.orthogonalGroup (Fin 3) ℝ} {wv : Fin 3 → ℝ}
    (hV : (V : Mat3) = (Q : Mat3) * Matrix.diagonal wv * (Q : Mat3)ᵀ)
    (i : Fin (eigenIndex V)) :
    (Q : Mat3)ᵀ * (eigenProjection V i : Mat3) * (Q : Mat3) =
      Matrix.diagonal (fun k ↦ if wv k = distinctEigenvalue V i then (1 : ℝ) else 0) := by
  rw [coe_eigenProjection, Matrix.sylvesterProjector_def, hV, aeval_orthogonal_conj,
    aeval_diagonal_mat3, conj_transpose_restore]
  congr 1; ext k
  obtain ⟨j, hj⟩ := exists_distinctEigenvalue_eq_of_mem
    (mem_distinctEigenvalueFinset_of_conj_diagonal hV k)
  rw [← hj]
  by_cases hij : j = i
  · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact Lagrange.eval_basis_self (injective_distinctEigenvalue V).injOn (Finset.mem_univ j)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ((injective_distinctEigenvalue V).ne hij)]
    exact Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ j)

/-- Annihilation of `V : Sym3` by the nodal polynomial over its distinct eigenvalues. -/
theorem aeval_nodal_distinctEigenvalue_eq_zero (V : Sym3) :
    Polynomial.aeval (V : Mat3) (Lagrange.nodal Finset.univ (distinctEigenvalue V)) = 0 := by
  obtain ⟨U, hUmat⟩ := exists_orthogonal_coe_principalEigenvalues V
  rw [hUmat, aeval_orthogonal_conj, aeval_diagonal_mat3]
  have hdiag0 : (fun k : Fin 3 ↦ (Lagrange.nodal Finset.univ
      (distinctEigenvalue V)).eval (principalEigenvalues V k)) = 0 := by
    funext k
    obtain ⟨i, hi⟩ := exists_distinctEigenvalue_eq_of_mem
      (principalEigenvalues_mem_distinctEigenvalueFinset V k)
    rw [← hi]; exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)
  rw [hdiag0, show Matrix.diagonal (0 : Fin 3 → ℝ) = 0 from Matrix.diagonal_zero,
    Matrix.mul_zero, Matrix.zero_mul]

/-- Pairwise commutativity of Sylvester linear factors `(λ_i - λ_j)⁻¹ • (V - λ_j • 1)`. -/
theorem commute_sylvesterFactor (V : Sym3) (i j k : Fin (eigenIndex V)) :
    Commute ((distinctEigenvalue V i - distinctEigenvalue V j)⁻¹ •
        ((V : Mat3) - distinctEigenvalue V j • (1 : Mat3)))
      ((distinctEigenvalue V i - distinctEigenvalue V k)⁻¹ •
        ((V : Mat3) - distinctEigenvalue V k • (1 : Mat3))) := by
  have h1 := (Commute.one_right (V : Mat3)).smul_right (distinctEigenvalue V k)
  have h2 := (Commute.one_left (V : Mat3)).smul_left (distinctEigenvalue V j)
  have h3 := ((Commute.one_left (1 : Mat3)).smul_left (distinctEigenvalue V j)).smul_right
    (distinctEigenvalue V k)
  exact ((((Commute.refl (V : Mat3)).sub_right h1).sub_left
    (h2.sub_right h3)).smul_left _).smul_right _

private lemma aeval_lagrange_basisDivisor (V : Sym3) (i j : Fin (eigenIndex V)) :
    Polynomial.aeval (V : Mat3)
        (Lagrange.basisDivisor (distinctEigenvalue V i) (distinctEigenvalue V j)) =
      (distinctEigenvalue V i - distinctEigenvalue V j)⁻¹ •
        ((V : Mat3) - distinctEigenvalue V j • (1 : Mat3)) := by
  rw [Lagrange.basisDivisor, ← Polynomial.smul_eq_C_mul, map_smul, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

private lemma map_prod_eq_noncommProd {α : Type*} (A : Mat3) (s : Finset α)
    (p : α → Polynomial ℝ) :
    Polynomial.aeval A (∏ j ∈ s, p j) =
      s.noncommProd (fun j ↦ Polynomial.aeval A (p j)) (fun j _ k _ _ ↦ by
        change Polynomial.aeval A (p j) * Polynomial.aeval A (p k) =
          Polynomial.aeval A (p k) * Polynomial.aeval A (p j)
        rw [← map_mul, mul_comm (p j) (p k), map_mul]) := by
  classical
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, map_one]; exact (Finset.noncommProd_empty _ _).symm
  | cons a t hat ih =>
    rw [Finset.prod_cons, map_mul, ih]
    exact (Finset.noncommProd_cons t a (fun j ↦ Polynomial.aeval A (p j)) hat _).symm

/-- Sylvester's product formula for `eigenProjection V i` across all `m ∈ {1, 2, 3}`. -/
theorem coe_eigenProjection_eq_noncommProd (V : Sym3) (i : Fin (eigenIndex V)) :
    (eigenProjection V i : Mat3) =
      (Finset.univ.erase i).noncommProd
        (fun j ↦ (distinctEigenvalue V i - distinctEigenvalue V j)⁻¹ •
          ((V : Mat3) - distinctEigenvalue V j • (1 : Mat3)))
        (fun j _ k _ _ ↦ commute_sylvesterFactor V i j k) := by
  rw [coe_eigenProjection, Matrix.sylvesterProjector_def, Lagrange.basis, map_prod_eq_noncommProd]
  exact Finset.noncommProd_congr rfl (fun j _ ↦ aeval_lagrange_basisDivisor V i j) _

/-- When `eigenIndex V = 1`, the unique eigenprojection `eigenProjection V i` equals `1`. -/
theorem coe_eigenProjection_of_eigenIndex_eq_one {V : Sym3} (hm : eigenIndex V = 1)
    (i : Fin (eigenIndex V)) : (eigenProjection V i : Mat3) = 1 := by
  have huniv : (Finset.univ : Finset (Fin (eigenIndex V))) = {i} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; omega
  rw [coe_eigenProjection, huniv, Matrix.sylvesterProjector_singleton]

/-- Closed-form Sylvester formula for `eigenProjection V i` when `eigenIndex V = 2`. -/
theorem coe_eigenProjection_of_eigenIndex_eq_two {V : Sym3} (hm : eigenIndex V = 2)
    {i j : Fin (eigenIndex V)} (hij : i ≠ j) :
    (eigenProjection V i : Mat3) =
      (distinctEigenvalue V i - distinctEigenvalue V j)⁻¹ •
        ((V : Mat3) - distinctEigenvalue V j • (1 : Mat3)) := by
  have huniv : (Finset.univ : Finset (Fin (eigenIndex V))) = {i, j} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have := i.isLt; have := j.isLt; have := x.isLt; have := Fin.val_ne_of_ne hij
    by_cases hxi : x.val = i.val
    · exact Or.inl (Fin.ext hxi)
    · exact Or.inr (Fin.ext (by omega))
  rw [coe_eigenProjection, huniv, Matrix.sylvesterProjector_pair_left hij]

/-- Closed-form Sylvester formula for `eigenProjection V i` when `eigenIndex V = 3`. -/
theorem coe_eigenProjection_of_eigenIndex_eq_three {V : Sym3} (hm : eigenIndex V = 3)
    {i j k : Fin (eigenIndex V)} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (eigenProjection V i : Mat3) =
      ((distinctEigenvalue V i - distinctEigenvalue V j)⁻¹ •
        ((V : Mat3) - distinctEigenvalue V j • (1 : Mat3))) *
      ((distinctEigenvalue V i - distinctEigenvalue V k)⁻¹ •
        ((V : Mat3) - distinctEigenvalue V k • (1 : Mat3))) := by
  have herase : (Finset.univ : Finset (Fin (eigenIndex V))).erase i = {j, k} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    have := i.isLt; have := j.isLt; have := k.isLt; have := x.isLt
    have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
    refine ⟨fun hxi ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact hij.symm; exact hik.symm]⟩
    have := Fin.val_ne_of_ne hxi
    by_cases hxj : x.val = j.val
    · exact Or.inl (Fin.ext hxj)
    · exact Or.inr (Fin.ext (by omega))
  rw [coe_eigenProjection, Matrix.sylvesterProjector_def, Lagrange.basis, herase,
    Finset.prod_pair hjk, map_mul, aeval_lagrange_basisDivisor, aeval_lagrange_basisDivisor]

/-- Spectral resolution `(V : Mat3) = ∑ i, distinctEigenvalue V i • V_i`. -/
theorem coe_eq_sum_distinctEigenvalue_smul_eigenProjection (V : Sym3) :
    (V : Mat3) =
      ∑ i : Fin (eigenIndex V), distinctEigenvalue V i • (eigenProjection V i : Mat3) :=
  Matrix.eq_sum_sylvesterProjector (injective_distinctEigenvalue V).injOn
    (aeval_nodal_distinctEigenvalue_eq_zero V)

/-- Spectral power formula `(V : Mat3) ^ n = ∑ i, distinctEigenvalue V i ^ n • V_i`. -/
theorem coe_pow_eq_sum_distinctEigenvalue_pow_smul_eigenProjection (V : Sym3) (n : ℕ) :
    (V : Mat3) ^ n =
      ∑ i : Fin (eigenIndex V), (distinctEigenvalue V i ^ n) • (eigenProjection V i : Mat3) :=
  Matrix.pow_eq_sum_sylvesterProjector (injective_distinctEigenvalue V).injOn
    (aeval_nodal_distinctEigenvalue_eq_zero V) n

/-- Left eigenvalue absorption `(V : Mat3) * V_i = distinctEigenvalue V i • V_i`. -/
theorem mul_coe_eigenProjection (V : Sym3) (i : Fin (eigenIndex V)) :
    (V : Mat3) * (eigenProjection V i : Mat3) =
      distinctEigenvalue V i • (eigenProjection V i : Mat3) :=
  Matrix.mul_sylvesterProjector (aeval_nodal_distinctEigenvalue_eq_zero V) (Finset.mem_univ i)

/-- Right eigenvalue absorption `V_i * (V : Mat3) = distinctEigenvalue V i • V_i`. -/
theorem coe_eigenProjection_mul (V : Sym3) (i : Fin (eigenIndex V)) :
    (eigenProjection V i : Mat3) * (V : Mat3) =
      distinctEigenvalue V i • (eigenProjection V i : Mat3) :=
  Matrix.sylvesterProjector_mul (aeval_nodal_distinctEigenvalue_eq_zero V) (Finset.mem_univ i)

/-- Idempotence `V_i * V_i = V_i` of each Sylvester eigenprojection. -/
@[grind =] theorem coe_eigenProjection_mul_self (V : Sym3) (i : Fin (eigenIndex V)) :
    (eigenProjection V i : Mat3) * (eigenProjection V i : Mat3) = (eigenProjection V i : Mat3) :=
  Matrix.sylvesterProjector_mul_self (injective_distinctEigenvalue V).injOn
    (aeval_nodal_distinctEigenvalue_eq_zero V) (Finset.mem_univ i)

/-- Mutual annihilation `V_i * V_j = 0` for distinct indices `i ≠ j`. -/
theorem coe_eigenProjection_mul_of_ne (V : Sym3) {i j : Fin (eigenIndex V)} (hij : i ≠ j) :
    (eigenProjection V i : Mat3) * (eigenProjection V j : Mat3) = 0 :=
  Matrix.sylvesterProjector_mul_of_ne (aeval_nodal_distinctEigenvalue_eq_zero V)
    (Finset.mem_univ i) (Finset.mem_univ j) hij

/-- Combined idempotence and mutual annihilation `V_i * V_j = if i = j then V_i else 0`. -/
theorem coe_eigenProjection_mul_eigenProjection (V : Sym3) (i j : Fin (eigenIndex V)) :
    (eigenProjection V i : Mat3) * (eigenProjection V j : Mat3) =
      if i = j then (eigenProjection V i : Mat3) else 0 := by
  split_ifs with hij
  · subst hij; exact coe_eigenProjection_mul_self V i
  · exact coe_eigenProjection_mul_of_ne V hij

/-- Partition of unity `∑ i, (eigenProjection V i : Mat3) = 1`. -/
theorem sum_coe_eigenProjection (V : Sym3) :
    ∑ i : Fin (eigenIndex V), (eigenProjection V i : Mat3) = 1 :=
  Matrix.sum_sylvesterProjector (injective_distinctEigenvalue V).injOn
    ⟨⟨0, eigenIndex_pos V⟩, Finset.mem_univ _⟩ (V : Mat3)

/-- Trace of `eigenProjection V i` equals the algebraic multiplicity of `distinctEigenvalue V i`. -/
theorem trace_coe_eigenProjection (V : Sym3) (i : Fin (eigenIndex V)) :
    (eigenProjection V i : Mat3).trace =
      ((Finset.univ.filter fun k : Fin 3 ↦
        principalEigenvalues V k = distinctEigenvalue V i).card : ℝ) := by
  obtain ⟨U, hUmat⟩ := exists_orthogonal_coe_principalEigenvalues V
  have htr : ((U : Mat3)ᵀ * (eigenProjection V i : Mat3) * (U : Mat3)).trace =
      (eigenProjection V i : Mat3).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (U : Mat3)ᵀ, Matrix.mul_assoc _ (U : Mat3) (U : Mat3)ᵀ,
      mem_orthogonalGroup_fin3_iff.mp U.2, Matrix.mul_one]
  rw [← htr, conj_transpose_eigenProjection_of_conj_diagonal hUmat i,
    Matrix.trace_diagonal, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Eigenprojection representation of `B = V²` on `SymPosDef3` (`V = leftStretchOfSym3 B`). -/
theorem coe_eq_sum_sq_eigenProjection_leftStretchOfSym3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    let V := leftStretchOfSym3 B
    (B : Mat3) =
      ∑ i : Fin (eigenIndex V), (distinctEigenvalue V i ^ 2) • (eigenProjection V i : Mat3) := by
  intro V; rw [← leftStretchOfSym3_sq_of_mem_symPosDef3 hB]
  exact coe_pow_eq_sum_distinctEigenvalue_pow_smul_eigenProjection V 2

/-- Left eigenvalue absorption of `B` on `eigenProjection (leftStretchOfSym3 B) i`. -/
theorem mul_coe_eigenProjection_leftStretchOfSym3 {B : Sym3} (hB : B ∈ SymPosDef3)
    (i : Fin (eigenIndex (leftStretchOfSym3 B))) :
    (B : Mat3) * (eigenProjection (leftStretchOfSym3 B) i : Mat3) =
      (distinctEigenvalue (leftStretchOfSym3 B) i ^ 2) •
        (eigenProjection (leftStretchOfSym3 B) i : Mat3) := by
  rw [← leftStretchOfSym3_sq_of_mem_symPosDef3 hB, sq, Matrix.mul_assoc,
    mul_coe_eigenProjection (leftStretchOfSym3 B) i, Matrix.mul_smul,
    mul_coe_eigenProjection (leftStretchOfSym3 B) i, smul_smul, ← sq]

/-- Right eigenvalue absorption of `B` on `eigenProjection (leftStretchOfSym3 B) i`. -/
theorem coe_eigenProjection_leftStretchOfSym3_mul {B : Sym3} (hB : B ∈ SymPosDef3)
    (i : Fin (eigenIndex (leftStretchOfSym3 B))) :
    (eigenProjection (leftStretchOfSym3 B) i : Mat3) * (B : Mat3) =
      (distinctEigenvalue (leftStretchOfSym3 B) i ^ 2) •
        (eigenProjection (leftStretchOfSym3 B) i : Mat3) := by
  rw [← leftStretchOfSym3_sq_of_mem_symPosDef3 hB, sq, ← Matrix.mul_assoc,
    coe_eigenProjection_mul (leftStretchOfSym3 B) i, Matrix.smul_mul,
    coe_eigenProjection_mul (leftStretchOfSym3 B) i, smul_smul, ← sq]

private lemma mat3_block_split {m : ℕ} (P : Fin m → Mat3) (hsum : ∑ i : Fin m, P i = 1)
    (X : Mat3) :
    X = ∑ i : Fin m, P i * X * P i + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, P i * X * P j := by
  rw [← Finset.sum_add_distrib]
  calc X = (∑ i : Fin m, P i) * X * (∑ j : Fin m, P j) := by
          rw [hsum, Matrix.one_mul, Matrix.mul_one]
    _ = ∑ i : Fin m, ∑ j : Fin m, P i * X * P j := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.mul_sum]
    _ = ∑ i : Fin m, (P i * X * P i + ∑ j ∈ Finset.univ.erase i, P i * X * P j) :=
          Finset.sum_congr rfl fun i _ ↦
            (Finset.add_sum_erase Finset.univ (fun j ↦ P i * X * P j) (Finset.mem_univ i)).symm

/-- General two-sided eigenprojection resolution of any `X : Mat3` into diagonal and off-diagonal
blocks with respect to `eigenProjection V`. -/
theorem mat3_eq_sum_diag_add_sum_offDiag_eigenProjection (V : Sym3) (X : Mat3) :
    X = ∑ i : Fin (eigenIndex V),
          (eigenProjection V i : Mat3) * X * (eigenProjection V i : Mat3) +
        ∑ i : Fin (eigenIndex V), ∑ j ∈ Finset.univ.erase i,
          (eigenProjection V i : Mat3) * X * (eigenProjection V j : Mat3) :=
  mat3_block_split (fun i ↦ (eigenProjection V i : Mat3)) (sum_coe_eigenProjection V) X


end Papers.arxiv_2409_19707
