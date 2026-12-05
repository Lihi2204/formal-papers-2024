module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Core-Conditioned
   Regularized Matrix Tri-Factorization for High-Dimensional Structured Systems",
   arXiv:2409.06321, https://arxiv.org/abs/2409.06321. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2409_06321.Defs

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Closed-Form Block Updates, Sylvester Spectrum, and Core-Conditioned Block Stability

This module formalizes the closed-form quadratic block-update equations, the spectral
characterization of the core Sylvester operator, the completing-the-square unique minimization
identities, and the core-conditioned block-system conditioning bounds of `arXiv:2409.06321`.

## Main declarations

* `Papers.arxiv_2409_06321.pUpdateNormalMat`, `pUpdateMat`,
  `qUpdateNormalMat`, `qUpdateMat`, `sylvesterCoreOp`, `sylvesterCoreMat`, `dUpdateMat`:
  closed-form regularized least-squares and Sylvester block updates.
* `Papers.arxiv_2409_06321.posDef_pUpdateNormalMat`, `posDef_qUpdateNormalMat`,
  `posDef_sylvesterCoreMat`, `vec_sylvesterCoreOp_apply`,
  `sylvesterCoreMat_mulVec_kronEigenvector`, `spectrum_sylvesterCoreMat`:
  positive definiteness, vectorization, Kronecker eigenvectors, and exact Sylvester spectrum.
* `Papers.arxiv_2409_06321.quadraticObjective_sub_pUpdateMat`,
  `quadraticObjective_sub_dUpdateMat`, `quadraticObjective_sub_qUpdateMat`,
  `existsUnique_isMin_pBlock`, `existsUnique_isMin_dBlock`, `existsUnique_isMin_qBlock`:
  completing-the-square identities and unique block minimizers.
* `Papers.arxiv_2409_06321.theorem2Const`, `condNumber_le_div_of_mem_coreAdmissibleSet`,
  `core_conditioning_and_block_bounds`: core conditioning and block-system condition bounds.

## Source correspondence

Corresponds to `preprint.tex`, Section 2.4, Section 4.1
(`\label{eq:algorithm_P_update}`--`\label{eq:algorithm_Q_update}`), and Section 3.2, Theorem 2
(`\label{thm:core_conditioning}`, `\label{eq:kappa_D_bound}`--`\label{eq:D_operator_condition}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_06321

open Filter Matrix Set Topology
open scoped ENNReal Kronecker

section BlockUpdateDefs

/-- Normal-equation matrix `D * Q * Qᵀ * Dᵀ + αP • 1` for the `P`-block update. -/
noncomputable def pUpdateNormalMat {r n : ℕ} (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αP : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  D * Q * Qᵀ * Dᵀ + αP • 1

/-- Definitional formula for `pUpdateNormalMat`. -/
theorem pUpdateNormalMat_def {r n : ℕ} (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αP : ℝ) :
    pUpdateNormalMat D Q αP = D * Q * Qᵀ * Dᵀ + αP • 1 := by
  rfl

/-- Closed-form `P`-block update `A * Qᵀ * Dᵀ * (D * Q * Qᵀ * Dᵀ + αP • 1)⁻¹`. -/
noncomputable def pUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP : ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  A * Qᵀ * Dᵀ * (pUpdateNormalMat D Q αP)⁻¹

/-- Definitional formula for `pUpdateMat`. -/
theorem pUpdateMat_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP : ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    pUpdateMat A αP D Q = A * Qᵀ * Dᵀ * (pUpdateNormalMat D Q αP)⁻¹ := by
  rfl

/-- Normal-equation matrix `Dᵀ * Pᵀ * P * D + αQ • 1` for the `Q`-block update. -/
noncomputable def qUpdateNormalMat {m r : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (αQ : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Dᵀ * Pᵀ * P * D + αQ • 1

/-- Definitional formula for `qUpdateNormalMat`. -/
theorem qUpdateNormalMat_def {m r : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (αQ : ℝ) :
    qUpdateNormalMat P D αQ = Dᵀ * Pᵀ * P * D + αQ • 1 := by
  rfl

/-- Closed-form `Q`-block update `(Dᵀ * Pᵀ * P * D + αQ • 1)⁻¹ * Dᵀ * Pᵀ * A`. -/
noncomputable def qUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αQ : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin n) ℝ :=
  (qUpdateNormalMat P D αQ)⁻¹ * Dᵀ * Pᵀ * A

/-- Definitional formula for `qUpdateMat`. -/
theorem qUpdateMat_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αQ : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) :
    qUpdateMat A αQ P D = (qUpdateNormalMat P D αQ)⁻¹ * Dᵀ * Pᵀ * A := by
  rfl

/-- Linear Sylvester-type operator `Y ↦ (Pᵀ * P) * Y * (Q * Qᵀ) + αD • Y` for the
`D`-block update. -/
noncomputable def sylvesterCoreOp {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αD : ℝ) :
    Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ where
  toFun Y := (Pᵀ * P) * Y * (Q * Qᵀ) + αD • Y
  map_add' Y₁ Y₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c Y := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_comm c αD Y]

/-- Definitional evaluation formula for `sylvesterCoreOp`. -/
@[simp]
theorem sylvesterCoreOp_apply {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αD : ℝ) (Y : Matrix (Fin r) (Fin r) ℝ) :
    sylvesterCoreOp P Q αD Y = (Pᵀ * P) * Y * (Q * Qᵀ) + αD • Y := by
  rfl

/-- Vectorized Kronecker matrix `(Q * Qᵀ) ⊗ₖ (Pᵀ * P) + αD • 1` representing
`sylvesterCoreOp P Q αD`. -/
noncomputable def sylvesterCoreMat {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αD : ℝ) :
    Matrix (Fin r × Fin r) (Fin r × Fin r) ℝ :=
  (Q * Qᵀ) ⊗ₖ (Pᵀ * P) + αD • 1

/-- Definitional formula for `sylvesterCoreMat`. -/
theorem sylvesterCoreMat_def {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αD : ℝ) :
    sylvesterCoreMat P Q αD = (Q * Qᵀ) ⊗ₖ (Pᵀ * P) + αD • 1 := by
  rfl

/-- Closed-form `D`-block update solving `(Pᵀ * P) * D * (Q * Qᵀ) + αD • D = Pᵀ * A * Qᵀ`. -/
noncomputable def dUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αD : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦ ((sylvesterCoreMat P Q αD)⁻¹ *ᵥ Matrix.vec (Pᵀ * A * Qᵀ)) (j, i)

/-- Definitional formula for `dUpdateMat`. -/
theorem dUpdateMat_def {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αD : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    dUpdateMat A αD P Q =
      Matrix.of fun i j ↦ ((sylvesterCoreMat P Q αD)⁻¹ *ᵥ Matrix.vec (Pᵀ * A * Qᵀ)) (j, i) := by
  rfl

/-- Vectorization of `dUpdateMat` recovers `(sylvesterCoreMat P Q αD)⁻¹ *ᵥ vec (Pᵀ * A * Qᵀ)`. -/
@[simp]
theorem vec_dUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αD : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    Matrix.vec (dUpdateMat A αD P Q) =
      (sylvesterCoreMat P Q αD)⁻¹ *ᵥ Matrix.vec (Pᵀ * A * Qᵀ) := by
  ext ⟨j, i⟩
  rfl

end BlockUpdateDefs

section BlockUpdateWellPosedness

/-- Vectorization identity `vec (sylvesterCoreOp P Q αD Y) = sylvesterCoreMat P Q αD *ᵥ vec Y`. -/
theorem vec_sylvesterCoreOp_apply {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αD : ℝ) (Y : Matrix (Fin r) (Fin r) ℝ) :
    Matrix.vec (sylvesterCoreOp P Q αD Y) = sylvesterCoreMat P Q αD *ᵥ Matrix.vec Y := by
  rw [sylvesterCoreOp_apply, sylvesterCoreMat_def, Matrix.add_mulVec,
    Matrix.kronecker_mulVec_vec, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vec_add, Matrix.vec_smul]

/-- Symmetry of `pUpdateNormalMat D Q αP`. -/
theorem isSymm_pUpdateNormalMat {r n : ℕ} (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αP : ℝ) :
    (pUpdateNormalMat D Q αP).IsSymm := by
  rw [Matrix.IsSymm, pUpdateNormalMat_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Positive definiteness of `pUpdateNormalMat D Q αP` for `0 < αP`. -/
theorem posDef_pUpdateNormalMat {r n : ℕ} (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) {αP : ℝ} (hαP : 0 < αP) :
    (pUpdateNormalMat D Q αP).PosDef := by
  have heq : pUpdateNormalMat D Q αP = (D * Q) * (D * Q)ᴴ + αP • 1 := by
    rw [pUpdateNormalMat_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]
  exact Matrix.posDef_self_mul_conjTranspose_add_smul_one (D * Q) hαP

/-- Nonsingularity (`IsUnit`) of `pUpdateNormalMat D Q αP` for `0 < αP`. -/
theorem isUnit_pUpdateNormalMat {r n : ℕ} (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) {αP : ℝ} (hαP : 0 < αP) :
    IsUnit (pUpdateNormalMat D Q αP) :=
  (posDef_pUpdateNormalMat D Q hαP).isUnit

/-- Symmetry of `qUpdateNormalMat P D αQ`. -/
theorem isSymm_qUpdateNormalMat {m r : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (αQ : ℝ) :
    (qUpdateNormalMat P D αQ).IsSymm := by
  rw [Matrix.IsSymm, qUpdateNormalMat_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Positive definiteness of `qUpdateNormalMat P D αQ` for `0 < αQ`. -/
theorem posDef_qUpdateNormalMat {m r : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) {αQ : ℝ} (hαQ : 0 < αQ) :
    (qUpdateNormalMat P D αQ).PosDef := by
  have heq : qUpdateNormalMat P D αQ = (P * D)ᴴ * (P * D) + αQ • 1 := by
    rw [qUpdateNormalMat_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.mul_assoc]
  rw [heq]
  exact Matrix.posDef_conjTranspose_mul_self_add_smul_one (P * D) hαQ

/-- Nonsingularity (`IsUnit`) of `qUpdateNormalMat P D αQ` for `0 < αQ`. -/
theorem isUnit_qUpdateNormalMat {m r : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) {αQ : ℝ} (hαQ : 0 < αQ) :
    IsUnit (qUpdateNormalMat P D αQ) :=
  (posDef_qUpdateNormalMat P D hαQ).isUnit

/-- Symmetry of `sylvesterCoreMat P Q αD`. -/
theorem isSymm_sylvesterCoreMat {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) (αD : ℝ) :
    (sylvesterCoreMat P Q αD).IsSymm := by
  rw [Matrix.IsSymm, sylvesterCoreMat_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, ← Matrix.kroneckerMap_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Positive definiteness of `sylvesterCoreMat P Q αD` for `0 < αD`. -/
theorem posDef_sylvesterCoreMat {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) {αD : ℝ} (hαD : 0 < αD) :
    (sylvesterCoreMat P Q αD).PosDef := by
  have hQ : (Q * Qᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Q
  have hP : (Pᵀ * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P
  have hpos : ((Q * Qᵀ) ⊗ₖ (Pᵀ * P)).PosSemidef := hQ.kronecker hP
  rw [sylvesterCoreMat_def]
  exact Matrix.PosDef.posSemidef_add hpos (Matrix.PosDef.one.smul hαD)

/-- Nonsingularity (`IsUnit`) of `sylvesterCoreMat P Q αD` for `0 < αD`. -/
theorem isUnit_sylvesterCoreMat {m r n : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) {αD : ℝ} (hαD : 0 < αD) :
    IsUnit (sylvesterCoreMat P Q αD) :=
  (posDef_sylvesterCoreMat P Q hαD).isUnit

/-- Kronecker-product eigenvector `w_{j, i}(b, a) = q_j(b) * p_i(a)` built from orthonormal
eigenvector bases of `Pᵀ * P` and `Q * Qᵀ`. -/
noncomputable def sylvesterKronEigenvector {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    (j i : Fin r) : Fin r × Fin r → ℝ :=
  fun p ↦ (hQ.eigenvectorBasis j).ofLp p.1 * (hP.eigenvectorBasis i).ofLp p.2

/-- Definitional formula for `sylvesterKronEigenvector`. -/
theorem sylvesterKronEigenvector_def {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    (j i : Fin r) :
    sylvesterKronEigenvector hP hQ j i =
      fun p ↦ (hQ.eigenvectorBasis j).ofLp p.1 * (hP.eigenvectorBasis i).ofLp p.2 := by
  rfl

/-- Evaluation formula for `sylvesterKronEigenvector`. -/
@[simp]
theorem sylvesterKronEigenvector_apply {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    (j i b a : Fin r) :
    sylvesterKronEigenvector hP hQ j i (b, a) =
      (hQ.eigenvectorBasis j).ofLp b * (hP.eigenvectorBasis i).ofLp a := by
  rfl

/-- Orthonormality of the Kronecker eigenvector family
`(j, i) ↦ sylvesterKronEigenvector hP hQ j i` in `EuclideanSpace ℝ (Fin r × Fin r)`. -/
theorem orthonormal_sylvesterKronEigenvector {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian) :
    Orthonormal ℝ (fun p : Fin r × Fin r ↦
      WithLp.toLp 2 (sylvesterKronEigenvector hP hQ p.1 p.2)) := by
  rw [orthonormal_iff_ite]
  intro p₁ p₂
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    sylvesterKronEigenvector_apply, Fintype.sum_prod_type]
  have hfact :
      (∑ b : Fin r, ∑ a : Fin r,
          ((hQ.eigenvectorBasis p₂.1).ofLp b * (hP.eigenvectorBasis p₂.2).ofLp a) *
            ((hQ.eigenvectorBasis p₁.1).ofLp b * (hP.eigenvectorBasis p₁.2).ofLp a)) =
        (∑ b : Fin r, (hQ.eigenvectorBasis p₂.1).ofLp b * (hQ.eigenvectorBasis p₁.1).ofLp b) *
          (∑ a : Fin r,
            (hP.eigenvectorBasis p₂.2).ofLp a * (hP.eigenvectorBasis p₁.2).ofLp a) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hfact]
  have hQ_orth :
      ∑ b : Fin r, (hQ.eigenvectorBasis p₂.1).ofLp b * (hQ.eigenvectorBasis p₁.1).ofLp b =
        if p₁.1 = p₂.1 then 1 else 0 := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using
      (orthonormal_iff_ite.mp hQ.eigenvectorBasis.orthonormal) p₁.1 p₂.1
  have hP_orth :
      ∑ a : Fin r, (hP.eigenvectorBasis p₂.2).ofLp a * (hP.eigenvectorBasis p₁.2).ofLp a =
        if p₁.2 = p₂.2 then 1 else 0 := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] using
      (orthonormal_iff_ite.mp hP.eigenvectorBasis.orthonormal) p₁.2 p₂.2
  rw [hQ_orth, hP_orth]
  by_cases h1 : p₁.1 = p₂.1 <;> by_cases h2 : p₁.2 = p₂.2 <;>
    simp [Prod.ext_iff, h1, h2]

/-- Each Kronecker eigenvector has Euclidean unit norm `1`. -/
theorem norm_sylvesterKronEigenvector {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    (j i : Fin r) :
    ‖WithLp.toLp 2 (sylvesterKronEigenvector hP hQ j i)‖ = 1 :=
  (orthonormal_sylvesterKronEigenvector hP hQ).norm_eq_one (j, i)

/-- Every Kronecker eigenvector is nonzero. -/
theorem sylvesterKronEigenvector_ne_zero {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    (j i : Fin r) :
    sylvesterKronEigenvector hP hQ j i ≠ 0 := by
  intro h0
  have hn := norm_sylvesterKronEigenvector hP hQ j i
  have hzero : WithLp.toLp 2 (0 : Fin r × Fin r → ℝ) = 0 := rfl
  rw [h0, hzero, norm_zero] at hn
  exact zero_ne_one hn

/-- `sylvesterKronEigenvector hP hQ j i` is an eigenvector of `sylvesterCoreMat P Q αD` with
eigenvalue `hP.eigenvalues i * hQ.eigenvalues j + αD`. -/
theorem sylvesterCoreMat_mulVec_kronEigenvector {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    (αD : ℝ) (j i : Fin r) :
    sylvesterCoreMat P Q αD *ᵥ sylvesterKronEigenvector hP hQ j i =
      (hP.eigenvalues i * hQ.eigenvalues j + αD) • sylvesterKronEigenvector hP hQ j i := by
  have hQ_eig := hQ.mulVec_eigenvectorBasis j
  have hP_eig := hP.mulVec_eigenvectorBasis i
  ext ⟨b, a⟩
  simp only [sylvesterCoreMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, sylvesterKronEigenvector_apply]
  have hkron :
      (((Q * Qᵀ) ⊗ₖ (Pᵀ * P)) *ᵥ sylvesterKronEigenvector hP hQ j i) (b, a) =
        (hP.eigenvalues i * hQ.eigenvalues j * (hQ.eigenvectorBasis j).ofLp b) *
          (hP.eigenvectorBasis i).ofLp a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type,
      sylvesterKronEigenvector_apply]
    have hsplit :
        (∑ b' : Fin r, ∑ a' : Fin r,
            (Q * Qᵀ) b b' * (Pᵀ * P) a a' *
              ((hQ.eigenvectorBasis j).ofLp b' * (hP.eigenvectorBasis i).ofLp a')) =
          (∑ b' : Fin r, (Q * Qᵀ) b b' * (hQ.eigenvectorBasis j).ofLp b') *
            (∑ a' : Fin r, (Pᵀ * P) a a' * (hP.eigenvectorBasis i).ofLp a') := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun a' _ ↦ by ring
    rw [hsplit]
    have hQb : ∑ b' : Fin r, (Q * Qᵀ) b b' * (hQ.eigenvectorBasis j).ofLp b' =
        hQ.eigenvalues j * (hQ.eigenvectorBasis j).ofLp b := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hQ_eig b
    have hPa : ∑ a' : Fin r, (Pᵀ * P) a a' * (hP.eigenvectorBasis i).ofLp a' =
        hP.eigenvalues i * (hP.eigenvectorBasis i).ofLp a := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hP_eig a
    rw [hQb, hPa]
    ring
  rw [hkron]
  ring

/-- Lower bound `αD ≤ hP.eigenvalues i * hQ.eigenvalues j + αD` from positive semidefiniteness
of `Pᵀ * P` and `Q * Qᵀ`. -/
theorem le_sylvesterKronEigenvalue {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    (αD : ℝ) (i j : Fin r) :
    αD ≤ hP.eigenvalues i * hQ.eigenvalues j + αD := by
  have hP_psd : (Pᵀ * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P
  have hQ_psd : (Q * Qᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Q
  have hi : 0 ≤ hP.eigenvalues i := by
    simpa only [hP_psd.isHermitian] using hP_psd.eigenvalues_nonneg i
  have hj : 0 ≤ hQ.eigenvalues j := by
    simpa only [hQ_psd.isHermitian] using hQ_psd.eigenvalues_nonneg j
  linarith [mul_nonneg hi hj]

/-- Exact spectrum of the vectorized Sylvester operator `sylvesterCoreMat P Q αD`:
`spectrum ℝ (sylvesterCoreMat P Q αD) = { λ_i(Pᵀ P) * λ_j(Q Qᵀ) + αD | i, j : Fin r }`. -/
theorem spectrum_sylvesterCoreMat {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    (αD : ℝ) :
    spectrum ℝ (sylvesterCoreMat P Q αD) =
      { μ : ℝ | ∃ i j : Fin r, μ = hP.eigenvalues i * hQ.eigenvalues j + αD } := by
  classical
  ext μ
  constructor
  · intro hμ
    have hS : (sylvesterCoreMat P Q αD).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact isSymm_sylvesterCoreMat P Q αD
    rw [hS.spectrum_real_eq_range_eigenvalues] at hμ
    obtain ⟨k, rfl⟩ := hμ
    have : Nonempty (Fin r × Fin r) := ⟨k⟩
    let v : EuclideanSpace ℝ (Fin r × Fin r) := hS.eigenvectorBasis k
    have hv_norm : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.norm_eq_one k
    have hv_eig : sylvesterCoreMat P Q αD *ᵥ v.ofLp = hS.eigenvalues k • v.ofLp :=
      hS.mulVec_eigenvectorBasis k
    let w : Fin r × Fin r → EuclideanSpace ℝ (Fin r × Fin r) :=
      fun p ↦ WithLp.toLp 2 (sylvesterKronEigenvector hP hQ p.1 p.2)
    have hon : Orthonormal ℝ w := orthonormal_sylvesterKronEigenvector hP hQ
    have hsp : Submodule.span ℝ (Set.range w) = ⊤ :=
      hon.linearIndependent.span_eq_top_of_card_eq_finrank finrank_euclideanSpace.symm
    have hex : ∃ p : Fin r × Fin r, inner ℝ (w p) v ≠ 0 := by
      by_contra hall
      push Not at hall
      have horth : ∀ x ∈ Submodule.span ℝ (Set.range w), inner ℝ x v = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
            rcases hy with ⟨p, rfl⟩
            exact hall p
        | zero => exact inner_zero_left v
        | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
        | smul a x _ hx => rw [inner_smul_left, starRingEnd_apply, star_trivial, hx, mul_zero]
      have hv0 : inner ℝ v v = 0 := horth v (hsp.symm ▸ Submodule.mem_top)
      rw [inner_self_eq_zero] at hv0
      rw [hv0, norm_zero] at hv_norm
      exact zero_ne_one hv_norm
    obtain ⟨⟨j, i⟩, hne⟩ := hex
    have hdot_ne : (w (j, i)).ofLp ⬝ᵥ v.ofLp ≠ 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hne
    have hw_eig : sylvesterCoreMat P Q αD *ᵥ (w (j, i)).ofLp =
        (hP.eigenvalues i * hQ.eigenvalues j + αD) • (w (j, i)).ofLp :=
      sylvesterCoreMat_mulVec_kronEigenvector hP hQ αD j i
    have h1 : (w (j, i)).ofLp ⬝ᵥ (sylvesterCoreMat P Q αD *ᵥ v.ofLp) =
        hS.eigenvalues k * ((w (j, i)).ofLp ⬝ᵥ v.ofLp) := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul]
    have h2 : (w (j, i)).ofLp ⬝ᵥ (sylvesterCoreMat P Q αD *ᵥ v.ofLp) =
        (hP.eigenvalues i * hQ.eigenvalues j + αD) * ((w (j, i)).ofLp ⬝ᵥ v.ofLp) := by
      calc
        (w (j, i)).ofLp ⬝ᵥ (sylvesterCoreMat P Q αD *ᵥ v.ofLp)
            = ((w (j, i)).ofLp ᵥ* sylvesterCoreMat P Q αD) ⬝ᵥ v.ofLp :=
              Matrix.dotProduct_mulVec _ _ _
        _ = ((w (j, i)).ofLp ᵥ* (sylvesterCoreMat P Q αD)ᵀ) ⬝ᵥ v.ofLp := by
              rw [isSymm_sylvesterCoreMat P Q αD]
        _ = (sylvesterCoreMat P Q αD *ᵥ (w (j, i)).ofLp) ⬝ᵥ v.ofLp := by
              rw [Matrix.vecMul_transpose]
        _ = ((hP.eigenvalues i * hQ.eigenvalues j + αD) • (w (j, i)).ofLp) ⬝ᵥ v.ofLp := by
              rw [hw_eig]
        _ = (hP.eigenvalues i * hQ.eigenvalues j + αD) * ((w (j, i)).ofLp ⬝ᵥ v.ofLp) := by
              rw [smul_dotProduct, smul_eq_mul]
    exact ⟨i, j, mul_right_cancel₀ hdot_ne (h1.symm.trans h2)⟩
  · rintro ⟨i, j, rfl⟩
    rw [← Matrix.spectrum_toLpLin 2]
    refine Module.End.HasEigenvalue.mem_spectrum ?_
    refine Module.End.hasEigenvalue_of_hasEigenvector
      (x := WithLp.toLp 2 (sylvesterKronEigenvector hP hQ j i)) ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply] using sylvesterCoreMat_mulVec_kronEigenvector hP hQ αD j i
    · intro h0
      apply sylvesterKronEigenvector_ne_zero hP hQ j i
      exact congrArg WithLp.ofLp h0

/-- Every spectral value of `sylvesterCoreMat P Q αD` is bounded below by `αD` (and strictly
positive when `0 < αD`). -/
theorem le_of_mem_spectrum_sylvesterCoreMat {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} (hP : (Pᵀ * P).IsHermitian) (hQ : (Q * Qᵀ).IsHermitian)
    {αD : ℝ} (hαD : 0 < αD) {μ : ℝ} (hμ : μ ∈ spectrum ℝ (sylvesterCoreMat P Q αD)) :
    αD ≤ μ ∧ 0 < μ := by
  rw [spectrum_sylvesterCoreMat hP hQ αD] at hμ
  rcases hμ with ⟨i, j, rfl⟩
  have hle := le_sylvesterKronEigenvalue hP hQ αD i j
  exact ⟨hle, hαD.trans_le hle⟩

/-- Normal-equation identity for the `P`-block update:
`pUpdateMat A αP D Q * pUpdateNormalMat D Q αP = A * Qᵀ * Dᵀ` for `0 < αP`. -/
theorem pUpdateMat_mul_pUpdateNormalMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αP : ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) (hαP : 0 < αP) :
    pUpdateMat A αP D Q * pUpdateNormalMat D Q αP = A * Qᵀ * Dᵀ := by
  have hdet : IsUnit (pUpdateNormalMat D Q αP).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_pUpdateNormalMat D Q hαP)
  rw [pUpdateMat_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Normal-equation identity for the `Q`-block update:
`qUpdateNormalMat P D αQ * qUpdateMat A αQ P D = Dᵀ * Pᵀ * A` for `0 < αQ`. -/
theorem qUpdateNormalMat_mul_qUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αQ : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (D : Matrix (Fin r) (Fin r) ℝ) (hαQ : 0 < αQ) :
    qUpdateNormalMat P D αQ * qUpdateMat A αQ P D = Dᵀ * Pᵀ * A := by
  have hdet : IsUnit (qUpdateNormalMat P D αQ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_qUpdateNormalMat P D hαQ)
  rw [qUpdateMat_def]
  calc
    qUpdateNormalMat P D αQ * ((qUpdateNormalMat P D αQ)⁻¹ * Dᵀ * Pᵀ * A)
        = (qUpdateNormalMat P D αQ * (qUpdateNormalMat P D αQ)⁻¹) * (Dᵀ * Pᵀ * A) := by
          simp only [Matrix.mul_assoc]
    _ = Dᵀ * Pᵀ * A := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Sylvester-equation identity for the `D`-block update:
`sylvesterCoreOp P Q αD (dUpdateMat A αD P Q) = Pᵀ * A * Qᵀ` for `0 < αD`. -/
theorem sylvesterCoreOp_dUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αD : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) (hαD : 0 < αD) :
    sylvesterCoreOp P Q αD (dUpdateMat A αD P Q) = Pᵀ * A * Qᵀ := by
  have hdet : IsUnit (sylvesterCoreMat P Q αD).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sylvesterCoreMat P Q hαD)
  rw [← Matrix.vec_inj, vec_sylvesterCoreOp_apply, vec_dUpdateMat, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Unique solvability equivalence for the `D`-block Sylvester equation (`0 < αD`). -/
theorem sylvesterCoreOp_eq_iff {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αD : ℝ)
    (P : Matrix (Fin m) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) (hαD : 0 < αD)
    (Y : Matrix (Fin r) (Fin r) ℝ) :
    sylvesterCoreOp P Q αD Y = Pᵀ * A * Qᵀ ↔ Y = dUpdateMat A αD P Q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sylvesterCoreOp_dUpdateMat A αD P Q hαD⟩
  have hdet : IsUnit (sylvesterCoreMat P Q αD).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sylvesterCoreMat P Q hαD)
  rw [← Matrix.vec_inj, vec_dUpdateMat]
  have hv := congrArg Matrix.vec h
  rw [vec_sylvesterCoreOp_apply] at hv
  calc
    Matrix.vec Y = 1 *ᵥ Matrix.vec Y := (Matrix.one_mulVec _).symm
    _ = ((sylvesterCoreMat P Q αD)⁻¹ * sylvesterCoreMat P Q αD) *ᵥ Matrix.vec Y := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (sylvesterCoreMat P Q αD)⁻¹ *ᵥ (sylvesterCoreMat P Q αD *ᵥ Matrix.vec Y) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = (sylvesterCoreMat P Q αD)⁻¹ *ᵥ Matrix.vec (Pᵀ * A * Qᵀ) := by rw [hv]

end BlockUpdateWellPosedness

section FrobeniusBlockMinimization

open scoped Matrix.Norms.Frobenius

/-- Completing-the-square identity for the `P`-block subproblem (`0 < αP`). -/
theorem quadraticObjective_sub_pUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP : ℝ} (αD αQ : ℝ) (hαP : 0 < αP) (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    quadraticObjective A αP αD αQ P D Q -
        quadraticObjective A αP αD αQ (pUpdateMat A αP D Q) D Q =
      (1 / 2 : ℝ) * ‖(P - pUpdateMat A αP D Q) * (D * Q)‖ ^ 2 +
        (αP / 2) * ‖P - pUpdateMat A αP D Q‖ ^ 2 := by
  let P₀ := pUpdateMat A αP D Q
  let Δ := P - P₀
  have hP : P = P₀ + Δ := (add_sub_cancel P₀ P).symm
  have hres : A - P * D * Q = (A - P₀ * D * Q) + (-(Δ * (D * Q))) := by
    rw [hP, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    abel
  have h1 : ‖A - P * D * Q‖ ^ 2 =
      ‖A - P₀ * D * Q‖ ^ 2 + 2 * ((A - P₀ * D * Q)ᵀ * (-(Δ * (D * Q)))).trace +
        ‖Δ * (D * Q)‖ ^ 2 := by
    rw [hres, frob_norm_add_sq, norm_neg]
  have h2 : ‖P‖ ^ 2 = ‖P₀‖ ^ 2 + 2 * (P₀ᵀ * Δ).trace + ‖Δ‖ ^ 2 := by
    conv_lhs => rw [hP]
    exact frob_norm_add_sq P₀ Δ
  have hnormal : D * Q * Aᵀ - D * Q * Qᵀ * Dᵀ * P₀ᵀ = αP • P₀ᵀ := by
    have ht := congrArg Matrix.transpose (pUpdateMat_mul_pUpdateNormalMat A αP D Q hαP)
    rw [pUpdateNormalMat_def, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at ht
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at ht
    simpa only [Matrix.mul_assoc] using (eq_sub_of_add_eq' ht).symm
  have hcross : -((A - P₀ * D * Q)ᵀ * (-(Δ * (D * Q)))).trace = αP * (P₀ᵀ * Δ).trace := by
    have htr1 : ((A - P₀ * D * Q)ᵀ * (-(Δ * (D * Q)))).trace =
        -((Δ * (D * Q)) * (A - P₀ * D * Q)ᵀ).trace := by
      rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
    have htr2 : ((Δ * (D * Q)) * (A - P₀ * D * Q)ᵀ).trace =
        (Δ * (D * Q * Aᵀ - D * Q * Qᵀ * Dᵀ * P₀ᵀ)).trace := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_assoc]
      simp only [Matrix.mul_assoc]
    have htr3 : (P₀ᵀ * Δ).trace = (Δ * P₀ᵀ).trace := Matrix.trace_mul_comm _ _
    rw [htr1, neg_neg, htr2, hnormal, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr3]
  have hcross' : ((A - P₀ * D * Q)ᵀ * (-(Δ * (D * Q)))).trace + αP * (P₀ᵀ * Δ).trace = 0 := by
    linarith
  rw [quadraticObjective_def, quadraticObjective_def, quadraticReg_def, quadraticReg_def,
    h1, h2]
  change (1 / 2 : ℝ) * (‖A - P₀ * D * Q‖ ^ 2 +
      2 * ((A - P₀ * D * Q)ᵀ * (-(Δ * (D * Q)))).trace + ‖Δ * (D * Q)‖ ^ 2) +
      ((αP / 2) * (‖P₀‖ ^ 2 + 2 * (P₀ᵀ * Δ).trace + ‖Δ‖ ^ 2) +
        (αD / 2) * ‖D‖ ^ 2 + (αQ / 2) * ‖Q‖ ^ 2) -
      ((1 / 2 : ℝ) * ‖A - P₀ * D * Q‖ ^ 2 +
        ((αP / 2) * ‖P₀‖ ^ 2 + (αD / 2) * ‖D‖ ^ 2 + (αQ / 2) * ‖Q‖ ^ 2)) =
    (1 / 2 : ℝ) * ‖Δ * (D * Q)‖ ^ 2 + (αP / 2) * ‖Δ‖ ^ 2
  linarith

/-- Completing-the-square identity for the `D`-block subproblem (`0 < αD`). -/
theorem quadraticObjective_sub_dUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP : ℝ) {αD : ℝ} (αQ : ℝ) (hαD : 0 < αD) (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    quadraticObjective A αP αD αQ P D Q -
        quadraticObjective A αP αD αQ P (dUpdateMat A αD P Q) Q =
      (1 / 2 : ℝ) * ‖P * (D - dUpdateMat A αD P Q) * Q‖ ^ 2 +
        (αD / 2) * ‖D - dUpdateMat A αD P Q‖ ^ 2 := by
  let D₀ := dUpdateMat A αD P Q
  let Δ := D - D₀
  have hD : D = D₀ + Δ := (add_sub_cancel D₀ D).symm
  have hres : A - P * D * Q = (A - P * D₀ * Q) + (-(P * Δ * Q)) := by
    rw [hD, Matrix.mul_add, Matrix.add_mul]
    abel
  have h1 : ‖A - P * D * Q‖ ^ 2 =
      ‖A - P * D₀ * Q‖ ^ 2 + 2 * ((A - P * D₀ * Q)ᵀ * (-(P * Δ * Q))).trace +
        ‖P * Δ * Q‖ ^ 2 := by
    rw [hres, frob_norm_add_sq, norm_neg]
  have h2 : ‖D‖ ^ 2 = ‖D₀‖ ^ 2 + 2 * (D₀ᵀ * Δ).trace + ‖Δ‖ ^ 2 := by
    conv_lhs => rw [hD]
    exact frob_norm_add_sq D₀ Δ
  have hnormal : Q * (A - P * D₀ * Q)ᵀ * P = αD • D₀ᵀ := by
    have hs := sylvesterCoreOp_dUpdateMat A αD P Q hαD
    rw [sylvesterCoreOp_apply] at hs
    have ht := congrArg Matrix.transpose hs
    rw [Matrix.transpose_add, Matrix.transpose_smul] at ht
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at ht
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    exact (eq_sub_of_add_eq' ht).symm
  have hcross : ((A - P * D₀ * Q)ᵀ * (-(P * Δ * Q))).trace + αD * (D₀ᵀ * Δ).trace = 0 := by
    have htr1 : ((A - P * D₀ * Q)ᵀ * (-(P * Δ * Q))).trace =
        -(Q * (A - P * D₀ * Q)ᵀ * P * Δ).trace := by
      rw [Matrix.mul_neg, Matrix.trace_neg]
      have hcomm : ((A - P * D₀ * Q)ᵀ * (P * Δ * Q)).trace =
          (Q * (A - P * D₀ * Q)ᵀ * P * Δ).trace := by
        calc
          ((A - P * D₀ * Q)ᵀ * (P * Δ * Q)).trace
              = (((A - P * D₀ * Q)ᵀ * P * Δ) * Q).trace := by simp only [Matrix.mul_assoc]
          _ = (Q * ((A - P * D₀ * Q)ᵀ * P * Δ)).trace := Matrix.trace_mul_comm _ _
          _ = (Q * (A - P * D₀ * Q)ᵀ * P * Δ).trace := by simp only [Matrix.mul_assoc]
      rw [hcomm]
    rw [htr1, hnormal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    linarith
  rw [quadraticObjective_def, quadraticObjective_def, quadraticReg_def, quadraticReg_def,
    h1, h2]
  change (1 / 2 : ℝ) * (‖A - P * D₀ * Q‖ ^ 2 +
      2 * ((A - P * D₀ * Q)ᵀ * (-(P * Δ * Q))).trace + ‖P * Δ * Q‖ ^ 2) +
      ((αP / 2) * ‖P‖ ^ 2 +
        (αD / 2) * (‖D₀‖ ^ 2 + 2 * (D₀ᵀ * Δ).trace + ‖Δ‖ ^ 2) +
        (αQ / 2) * ‖Q‖ ^ 2) -
      ((1 / 2 : ℝ) * ‖A - P * D₀ * Q‖ ^ 2 +
        ((αP / 2) * ‖P‖ ^ 2 + (αD / 2) * ‖D₀‖ ^ 2 + (αQ / 2) * ‖Q‖ ^ 2)) =
    (1 / 2 : ℝ) * ‖P * Δ * Q‖ ^ 2 + (αD / 2) * ‖Δ‖ ^ 2
  linarith

/-- Completing-the-square identity for the `Q`-block subproblem (`0 < αQ`). -/
theorem quadraticObjective_sub_qUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD : ℝ) {αQ : ℝ} (hαQ : 0 < αQ) (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) (Q : Matrix (Fin r) (Fin n) ℝ) :
    quadraticObjective A αP αD αQ P D Q -
        quadraticObjective A αP αD αQ P D (qUpdateMat A αQ P D) =
      (1 / 2 : ℝ) * ‖(P * D) * (Q - qUpdateMat A αQ P D)‖ ^ 2 +
        (αQ / 2) * ‖Q - qUpdateMat A αQ P D‖ ^ 2 := by
  let Q₀ := qUpdateMat A αQ P D
  let Δ := Q - Q₀
  have hQ : Q = Q₀ + Δ := (add_sub_cancel Q₀ Q).symm
  have hres : A - P * D * Q = (A - P * D * Q₀) + (-((P * D) * Δ)) := by
    rw [hQ, Matrix.mul_add]
    abel
  have h1 : ‖A - P * D * Q‖ ^ 2 =
      ‖A - P * D * Q₀‖ ^ 2 + 2 * ((A - P * D * Q₀)ᵀ * (-((P * D) * Δ))).trace +
        ‖(P * D) * Δ‖ ^ 2 := by
    rw [hres, frob_norm_add_sq, norm_neg]
  have h2 : ‖Q‖ ^ 2 = ‖Q₀‖ ^ 2 + 2 * (Q₀ᵀ * Δ).trace + ‖Δ‖ ^ 2 := by
    conv_lhs => rw [hQ]
    exact frob_norm_add_sq Q₀ Δ
  have hnormal : (A - P * D * Q₀)ᵀ * (P * D) = αQ • Q₀ᵀ := by
    have hq := qUpdateNormalMat_mul_qUpdateMat A αQ P D hαQ
    rw [qUpdateNormalMat_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at hq
    have ht := congrArg Matrix.transpose hq
    rw [Matrix.transpose_add, Matrix.transpose_smul] at ht
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at ht
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    exact (eq_sub_of_add_eq' ht).symm
  have hcross : ((A - P * D * Q₀)ᵀ * (-((P * D) * Δ))).trace + αQ * (Q₀ᵀ * Δ).trace = 0 := by
    have htr1 : ((A - P * D * Q₀)ᵀ * (-((P * D) * Δ))).trace =
        -((A - P * D * Q₀)ᵀ * (P * D) * Δ).trace := by
      rw [Matrix.mul_neg, Matrix.trace_neg]
      simp only [Matrix.mul_assoc]
    rw [htr1, hnormal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    linarith
  rw [quadraticObjective_def, quadraticObjective_def, quadraticReg_def, quadraticReg_def,
    h1, h2]
  change (1 / 2 : ℝ) * (‖A - P * D * Q₀‖ ^ 2 +
      2 * ((A - P * D * Q₀)ᵀ * (-((P * D) * Δ))).trace + ‖(P * D) * Δ‖ ^ 2) +
      ((αP / 2) * ‖P‖ ^ 2 + (αD / 2) * ‖D‖ ^ 2 +
        (αQ / 2) * (‖Q₀‖ ^ 2 + 2 * (Q₀ᵀ * Δ).trace + ‖Δ‖ ^ 2)) -
      ((1 / 2 : ℝ) * ‖A - P * D * Q₀‖ ^ 2 +
        ((αP / 2) * ‖P‖ ^ 2 + (αD / 2) * ‖D‖ ^ 2 + (αQ / 2) * ‖Q₀‖ ^ 2)) =
    (1 / 2 : ℝ) * ‖(P * D) * Δ‖ ^ 2 + (αQ / 2) * ‖Δ‖ ^ 2
  linarith

/-- `pUpdateMat A αP D Q` minimizes the `P`-block slice of `quadraticObjective`. -/
theorem isMinOn_pUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP : ℝ} (αD αQ : ℝ) (hαP : 0 < αP) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    IsMinOn (fun P ↦ quadraticObjective A αP αD αQ P D Q) Set.univ
      (pUpdateMat A αP D Q) := by
  refine (TauCeti.existsUnique_isMinOn_of_quadratic_growth (S := Set.univ)
    (f := fun P ↦ quadraticObjective A αP αD αQ P D Q)
    (Set.mem_univ (pUpdateMat A αP D Q)) hαP fun P _ ↦ ?_).1
  have hsub := quadraticObjective_sub_pUpdateMat A αD αQ hαP P D Q
  have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖(P - pUpdateMat A αP D Q) * (D * Q)‖ ^ 2 := by positivity
  linarith

/-- Unique `P`-block minimizer characterization for `quadraticObjective`. -/
theorem existsUnique_isMin_pBlock {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {αP : ℝ} (αD αQ : ℝ) (hαP : 0 < αP) (D : Matrix (Fin r) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    ∃! P : Matrix (Fin m) (Fin r) ℝ,
      IsMinOn (fun X ↦ quadraticObjective A αP αD αQ X D Q) Set.univ P := by
  have h := (TauCeti.existsUnique_isMinOn_of_quadratic_growth (S := Set.univ)
    (f := fun P ↦ quadraticObjective A αP αD αQ P D Q)
    (Set.mem_univ (pUpdateMat A αP D Q)) hαP fun P _ ↦ by
      have hsub := quadraticObjective_sub_pUpdateMat A αD αQ hαP P D Q
      have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖(P - pUpdateMat A αP D Q) * (D * Q)‖ ^ 2 := by
        positivity
      linarith).2
  simpa only [Set.mem_univ, true_and] using h

/-- `dUpdateMat A αD P Q` minimizes the `D`-block slice of `quadraticObjective`. -/
theorem isMinOn_dUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP : ℝ) {αD : ℝ} (αQ : ℝ) (hαD : 0 < αD) (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    IsMinOn (fun D ↦ quadraticObjective A αP αD αQ P D Q) Set.univ
      (dUpdateMat A αD P Q) := by
  refine (TauCeti.existsUnique_isMinOn_of_quadratic_growth (S := Set.univ)
    (f := fun D ↦ quadraticObjective A αP αD αQ P D Q)
    (Set.mem_univ (dUpdateMat A αD P Q)) hαD fun D _ ↦ ?_).1
  have hsub := quadraticObjective_sub_dUpdateMat A αP αQ hαD P D Q
  have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖P * (D - dUpdateMat A αD P Q) * Q‖ ^ 2 := by positivity
  linarith

/-- Unique `D`-block minimizer characterization for `quadraticObjective`. -/
theorem existsUnique_isMin_dBlock {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP : ℝ) {αD : ℝ} (αQ : ℝ) (hαD : 0 < αD) (P : Matrix (Fin m) (Fin r) ℝ)
    (Q : Matrix (Fin r) (Fin n) ℝ) :
    ∃! D : Matrix (Fin r) (Fin r) ℝ,
      IsMinOn (fun X ↦ quadraticObjective A αP αD αQ P X Q) Set.univ D := by
  have h := (TauCeti.existsUnique_isMinOn_of_quadratic_growth (S := Set.univ)
    (f := fun D ↦ quadraticObjective A αP αD αQ P D Q)
    (Set.mem_univ (dUpdateMat A αD P Q)) hαD fun D _ ↦ by
      have hsub := quadraticObjective_sub_dUpdateMat A αP αQ hαD P D Q
      have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖P * (D - dUpdateMat A αD P Q) * Q‖ ^ 2 := by
        positivity
      linarith).2
  simpa only [Set.mem_univ, true_and] using h

/-- `qUpdateMat A αQ P D` minimizes the `Q`-block slice of `quadraticObjective`. -/
theorem isMinOn_qUpdateMat {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD : ℝ) {αQ : ℝ} (hαQ : 0 < αQ) (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) :
    IsMinOn (fun Q ↦ quadraticObjective A αP αD αQ P D Q) Set.univ
      (qUpdateMat A αQ P D) := by
  refine (TauCeti.existsUnique_isMinOn_of_quadratic_growth (S := Set.univ)
    (f := fun Q ↦ quadraticObjective A αP αD αQ P D Q)
    (Set.mem_univ (qUpdateMat A αQ P D)) hαQ fun Q _ ↦ ?_).1
  have hsub := quadraticObjective_sub_qUpdateMat A αP αD hαQ P D Q
  have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖(P * D) * (Q - qUpdateMat A αQ P D)‖ ^ 2 := by positivity
  linarith

/-- Unique `Q`-block minimizer characterization for `quadraticObjective`. -/
theorem existsUnique_isMin_qBlock {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD : ℝ) {αQ : ℝ} (hαQ : 0 < αQ) (P : Matrix (Fin m) (Fin r) ℝ)
    (D : Matrix (Fin r) (Fin r) ℝ) :
    ∃! Q : Matrix (Fin r) (Fin n) ℝ,
      IsMinOn (fun X ↦ quadraticObjective A αP αD αQ P D X) Set.univ Q := by
  have h := (TauCeti.existsUnique_isMinOn_of_quadratic_growth (S := Set.univ)
    (f := fun Q ↦ quadraticObjective A αP αD αQ P D Q)
    (Set.mem_univ (qUpdateMat A αQ P D)) hαQ fun Q _ ↦ by
      have hsub := quadraticObjective_sub_qUpdateMat A αP αD hαQ P D Q
      have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖(P * D) * (Q - qUpdateMat A αQ P D)‖ ^ 2 := by
        positivity
      linarith).2
  simpa only [Set.mem_univ, true_and] using h

/-- The objective upper bound constant `C_A = (1 / 2) * ‖A‖_F^2 + (αD / 2) * r * δ^2`. -/
noncomputable def theorem2Const {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αD : ℝ) (r : ℕ)
    (δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖A‖ ^ 2 + (αD / 2) * (r : ℝ) * δ ^ 2

/-- Definitional formula for `theorem2Const`. -/
theorem theorem2Const_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (αD : ℝ) (r : ℕ) (δ : ℝ) :
    theorem2Const A αD r δ =
      (1 / 2 : ℝ) * (open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2) +
        (αD / 2) * (r : ℝ) * δ ^ 2 := by
  rfl

/-- Nonnegativity of `theorem2Const` for `0 ≤ αD`. -/
theorem theorem2Const_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {αD : ℝ} (hαD : 0 ≤ αD)
    (r : ℕ) (δ : ℝ) :
    0 ≤ theorem2Const A αD r δ := by
  rw [theorem2Const_def]
  positivity

/-- Value of `quadraticObjective` at the canonical feasible triple `(0, δ • 1, 0)`. -/
theorem quadraticObjective_zero_smul_one_zero {m r n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (αP αD αQ δ : ℝ) :
    quadraticObjective A αP αD αQ (0 : Matrix (Fin m) (Fin r) ℝ) (δ • 1)
      (0 : Matrix (Fin r) (Fin n) ℝ) = theorem2Const A αD r δ := by
  rw [quadraticObjective_def, quadraticReg_def, theorem2Const_def]
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero, frob_norm_smul_one_sq]
  ring

/-- Frobenius norm bounds for optimal constrained tri-factorization factors `P_*` and `Q_*`. -/
theorem frob_norm_sq_factors_le_of_isMinOn {m r n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) {δ M αP αD αQ : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    (hαP : 0 < αP) (hαD : 0 ≤ αD) (hαQ : 0 < αQ)
    {P_star : Matrix (Fin m) (Fin r) ℝ} {D_star : Matrix (Fin r) (Fin r) ℝ}
    {Q_star : Matrix (Fin r) (Fin n) ℝ}
    (hmin : IsMinOn (fun z ↦ quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2)
      {z | z.2.1 ∈ coreAdmissibleSet r δ M} (P_star, D_star, Q_star)) :
    ‖P_star‖ ^ 2 ≤ 2 * theorem2Const A αD r δ / αP ∧
      ‖Q_star‖ ^ 2 ≤ 2 * theorem2Const A αD r δ / αQ := by
  have hfeas : ((0 : Matrix (Fin m) (Fin r) ℝ), δ • (1 : Matrix (Fin r) (Fin r) ℝ),
      (0 : Matrix (Fin r) (Fin n) ℝ)) ∈ {z | z.2.1 ∈ coreAdmissibleSet r δ M} :=
    smul_one_mem_coreAdmissibleSet hδ hδM
  have hle : quadraticObjective A αP αD αQ P_star D_star Q_star ≤ theorem2Const A αD r δ := by
    calc
      quadraticObjective A αP αD αQ P_star D_star Q_star
          ≤ quadraticObjective A αP αD αQ 0 (δ • 1) 0 := hmin hfeas
      _ = theorem2Const A αD r δ := quadraticObjective_zero_smul_one_zero A αP αD αQ δ
  have hP_le : (αP / 2) * ‖P_star‖ ^ 2 ≤ theorem2Const A αD r δ := by
    have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖A - P_star * D_star * Q_star‖ ^ 2 := by positivity
    have hD_nn : 0 ≤ (αD / 2) * ‖D_star‖ ^ 2 := by positivity
    have hQ_nn : 0 ≤ (αQ / 2) * ‖Q_star‖ ^ 2 := by positivity
    rw [quadraticObjective_def, quadraticReg_def] at hle
    linarith
  have hQ_le : (αQ / 2) * ‖Q_star‖ ^ 2 ≤ theorem2Const A αD r δ := by
    have hres_nn : 0 ≤ (1 / 2 : ℝ) * ‖A - P_star * D_star * Q_star‖ ^ 2 := by positivity
    have hP_nn : 0 ≤ (αP / 2) * ‖P_star‖ ^ 2 := by positivity
    have hD_nn : 0 ≤ (αD / 2) * ‖D_star‖ ^ 2 := by positivity
    rw [quadraticObjective_def, quadraticReg_def] at hle
    linarith
  refine ⟨(le_div_iff₀ hαP).mpr (by linarith), (le_div_iff₀ hαQ).mpr (by linarith)⟩

end FrobeniusBlockMinimization

section L2OperatorConditioning

open scoped Matrix.Norms.L2Operator

private lemma posDef_add_smul_one {ι : Type*} [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (M + α • (1 : Matrix ι ι ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add hM (Matrix.PosDef.one.smul hα)

/-- Inverse spectral norm bound `‖(M + α • 1)⁻¹‖₂ ≤ α⁻¹` for `M.PosSemidef` and `0 < α`. -/
theorem l2_opNorm_inv_add_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {α : ℝ} (hα : 0 < α) :
    ‖(M + α • (1 : Matrix ι ι ℝ))⁻¹‖ ≤ α⁻¹ := by
  let H := M + α • (1 : Matrix ι ι ℝ)
  have hH : H.PosDef := posDef_add_smul_one hM hα
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le) fun y ↦ ?_
  let x : EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) H⁻¹ y
  change ‖x‖ ≤ α⁻¹ * ‖y‖
  have hHx : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) H x = y := by
    apply WithLp.ofLp_injective 2
    simp only [x, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have hinner : α * ‖x‖ ^ 2 ≤ inner ℝ x y := by
    have hin : inner ℝ x y = x.ofLp ⬝ᵥ H *ᵥ x.ofLp := by
      rw [← hHx]
      exact Matrix.inner_toEuclideanCLM H x x
    have hMnn : 0 ≤ x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x.ofLp
    have hxx : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq]
    have hsplit : x.ofLp ⬝ᵥ H *ᵥ x.ofLp = x.ofLp ⬝ᵥ M *ᵥ x.ofLp + α * (x.ofLp ⬝ᵥ x.ofLp) := by
      simp [H, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    rw [hin, hsplit, hxx]
    linarith
  have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  by_cases hx0 : x = 0
  · rw [hx0, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg y)
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hmul : α * ‖x‖ ≤ ‖y‖ := by
      have : (α * ‖x‖) * ‖x‖ ≤ ‖y‖ * ‖x‖ := by linarith [hinner.trans hcs]
      exact le_of_mul_le_mul_right this hx_pos
    exact (le_inv_mul_iff₀ hα).mpr hmul

/-- Spectral norm upper bound `‖M + α • 1‖₂ ≤ α + B` for `0 ≤ α` and `‖M‖₂ ≤ B`. -/
theorem l2_opNorm_add_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {α B : ℝ} (hα : 0 ≤ α) (hMB : ‖M‖ ≤ B) :
    ‖M + α • (1 : Matrix ι ι ℝ)‖ ≤ α + B := by
  calc
    ‖M + α • (1 : Matrix ι ι ℝ)‖
        ≤ ‖M‖ + ‖α • (1 : Matrix ι ι ℝ)‖ := norm_add_le _ _
    _ = ‖M‖ + |α| * ‖(1 : Matrix ι ι ℝ)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ B + α * 1 := by
        rw [abs_of_nonneg hα]
        exact add_le_add hMB (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le hα)
    _ = α + B := by ring

/-- Spectral condition-number bound `(M + α • 1).l2CondNumber ≤ 1 + B / α`. -/
theorem l2CondNumber_add_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {α B : ℝ} (hα : 0 < α) (hMB : ‖M‖ ≤ B) :
    (M + α • (1 : Matrix ι ι ℝ)).l2CondNumber ≤ 1 + B / α := by
  have hB : 0 ≤ B := (norm_nonneg M).trans hMB
  rw [Matrix.l2CondNumber_def]
  calc
    ‖M + α • (1 : Matrix ι ι ℝ)‖ * ‖(M + α • (1 : Matrix ι ι ℝ))⁻¹‖
        ≤ (α + B) * α⁻¹ :=
          mul_le_mul (l2_opNorm_add_smul_one_le hα.le hMB)
            (l2_opNorm_inv_add_smul_one_le hM hα) (norm_nonneg _) (by linarith)
    _ = 1 + B / α := by field_simp [hα.ne']

/-- Extended condition-number bound `condNumber (M + α • 1) ≤ ENNReal.ofReal (1 + B / α)`. -/
theorem condNumber_add_smul_one_le {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : M.PosSemidef) {α B : ℝ} (hα : 0 < α) (hMB : ‖M‖ ≤ B) :
    condNumber (M + α • (1 : Matrix (Fin r) (Fin r) ℝ)) ≤ ENNReal.ofReal (1 + B / α) :=
  condNumber_le_of_isUnit_of_mul_le (posDef_add_smul_one hM hα).isUnit
    (by simpa [Matrix.l2CondNumber_def] using l2CondNumber_add_smul_one_le hM hα hMB)

/-- The squared Euclidean `ℓ₂` operator norm is bounded above by the squared Frobenius norm. -/
theorem l2_opNorm_sq_le_frob_norm_sq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖X‖ ^ 2 ≤ (open scoped Matrix.Norms.Frobenius in ‖X‖ ^ 2) := by
  have h := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul X).1
  have hsq : ‖X‖ ^ 2 ≤ Real.sqrt (∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg X) h 2
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sq_sqrt hnn] at hsq
  have hsum : ∑ i : Fin m, ∑ j : Fin n, ‖X i j‖ ^ 2 =
      (open scoped Matrix.Norms.Frobenius in ‖X‖ ^ 2) := by
    rw [frob_norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  exact hsq.trans_eq hsum

private lemma l2_opNorm_reindex_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    ‖A.reindex e e‖ ≤ ‖A‖ := by
  let U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) (A.reindex e e) x =
      U (Matrix.toEuclideanCLM (𝕜 := ℝ) A (U.symm x)) := by
    apply PiLp.ext
    intro j
    simp only [Matrix.ofLp_toEuclideanCLM, U, LinearIsometryEquiv.piLpCongrLeft_apply,
      LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.piCongrLeft'_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    simpa using (Equiv.sum_comp e.symm fun k ↦ A (e.symm j) k * x.ofLp (e k))
  rw [heq, U.norm_map, ← U.symm.norm_map x]
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (U.symm x)

private lemma l2_opNorm_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    ‖A.reindex e e‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_reindex_le e A) ?_
  have hback : (A.reindex e e).reindex e.symm e.symm = A := by ext i j; simp
  simpa only [hback] using l2_opNorm_reindex_le e.symm (A.reindex e e)

private lemma l2CondNumber_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    (A.reindex e e).l2CondNumber = A.l2CondNumber := by
  have hinv : (A.reindex e e)⁻¹ = A⁻¹.reindex e e := by
    by_cases hA : IsUnit A
    · refine Matrix.inv_eq_right_inv ?_
      have hmul : (A.reindex e e) * (A⁻¹.reindex e e) = (A * A⁻¹).reindex e e := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * A⁻¹ k (e.symm j)
      rw [hmul, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)]
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
      have hnotR : ¬ IsUnit (A.reindex e e).det := by rwa [Matrix.det_reindex_self]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnotR,
        Matrix.nonsing_inv_apply_not_isUnit _ hnotA]
      ext i j
      simp
  rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def, hinv, l2_opNorm_reindex,
    l2_opNorm_reindex]

/-- Standalone condition-number bound `κ(D) ≤ M / δ` for any `D ∈ coreAdmissibleSet r δ M`
with `0 < δ`. -/
theorem condNumber_le_div_of_mem_coreAdmissibleSet {r : ℕ} {δ M : ℝ} (hδ : 0 < δ)
    {D : Matrix (Fin r) (Fin r) ℝ} (hD : D ∈ coreAdmissibleSet r δ M) :
    condNumber D ≤ ENNReal.ofReal (M / δ) :=
  condNumber_le_of_mem_coreAdmissibleSet hδ hD

/-- Conditioning bound for `pUpdateNormalMat D Q αP` given `‖D‖₂ ≤ M` and
`‖Q‖_F^2 ≤ Bq`. -/
theorem condNumber_pUpdateNormalMat_le {r n : ℕ} {D : Matrix (Fin r) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} {αP M Bq : ℝ} (hαP : 0 < αP)
    (hD : ‖D‖ ≤ M) (hQ : (open scoped Matrix.Norms.Frobenius in ‖Q‖ ^ 2) ≤ Bq) :
    condNumber (pUpdateNormalMat D Q αP) ≤ ENNReal.ofReal (1 + M ^ 2 * Bq / αP) := by
  have heq : pUpdateNormalMat D Q αP = (D * Q) * (D * Q)ᴴ + αP • 1 := by
    rw [pUpdateNormalMat_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.mul_assoc]
  have hpsd : ((D * Q) * (D * Q)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (D * Q)
  have hnorm : ‖(D * Q) * (D * Q)ᴴ‖ ≤ M ^ 2 * Bq := by
    calc
      ‖(D * Q) * (D * Q)ᴴ‖ ≤ ‖D * Q‖ * ‖(D * Q)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖D * Q‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
      _ ≤ (‖D‖ * ‖Q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mul D Q) 2
      _ = ‖D‖ ^ 2 * ‖Q‖ ^ 2 := mul_pow _ _ _
      _ ≤ M ^ 2 * Bq :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD 2)
            ((l2_opNorm_sq_le_frob_norm_sq Q).trans hQ) (sq_nonneg _) (sq_nonneg M)
  rw [heq]
  exact condNumber_add_smul_one_le hpsd hαP hnorm

/-- Conditioning bound for `qUpdateNormalMat P D αQ` given `‖D‖₂ ≤ M` and
`‖P‖_F^2 ≤ Bp`. -/
theorem condNumber_qUpdateNormalMat_le {m r : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {D : Matrix (Fin r) (Fin r) ℝ} {αQ M Bp : ℝ} (hαQ : 0 < αQ)
    (hD : ‖D‖ ≤ M) (hP : (open scoped Matrix.Norms.Frobenius in ‖P‖ ^ 2) ≤ Bp) :
    condNumber (qUpdateNormalMat P D αQ) ≤ ENNReal.ofReal (1 + M ^ 2 * Bp / αQ) := by
  have heq : qUpdateNormalMat P D αQ = (P * D)ᴴ * (P * D) + αQ • 1 := by
    rw [qUpdateNormalMat_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.mul_assoc]
  have hpsd : ((P * D)ᴴ * (P * D)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (P * D)
  have hnorm : ‖(P * D)ᴴ * (P * D)‖ ≤ M ^ 2 * Bp := by
    calc
      ‖(P * D)ᴴ * (P * D)‖ ≤ ‖(P * D)ᴴ‖ * ‖P * D‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖P * D‖ ^ 2 := by rw [Matrix.l2_opNorm_conjTranspose, sq]
      _ ≤ (‖P‖ * ‖D‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mul P D) 2
      _ = ‖D‖ ^ 2 * ‖P‖ ^ 2 := by ring
      _ ≤ M ^ 2 * Bp :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD 2)
            ((l2_opNorm_sq_le_frob_norm_sq P).trans hP) (sq_nonneg _) (sq_nonneg M)
  rw [heq]
  exact condNumber_add_smul_one_le hpsd hαQ hnorm

/-- Spectral condition-number bound for `sylvesterCoreMat P Q αD` given `‖P‖_F^2 ≤ Bp` and
`‖Q‖_F^2 ≤ Bq`. -/
theorem l2CondNumber_sylvesterCoreMat_le {m r n : ℕ} {P : Matrix (Fin m) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin n) ℝ} {αD Bp Bq : ℝ} (hαD : 0 < αD)
    (hP : (open scoped Matrix.Norms.Frobenius in ‖P‖ ^ 2) ≤ Bp)
    (hQ : (open scoped Matrix.Norms.Frobenius in ‖Q‖ ^ 2) ≤ Bq) :
    (sylvesterCoreMat P Q αD).l2CondNumber ≤ 1 + Bp * Bq / αD := by
  have hQ_psd : (Q * Qᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Q
  have hP_psd : (Pᵀ * P).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self P
  have hpsd : ((Q * Qᵀ) ⊗ₖ (Pᵀ * P)).PosSemidef := hQ_psd.kronecker hP_psd
  have hQ_norm : ‖Q * Qᵀ‖ ≤ Bq := by
    calc
      ‖Q * Qᵀ‖ ≤ ‖Q‖ * ‖Qᵀ‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖Q‖ ^ 2 := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose, sq]
      _ ≤ Bq := (l2_opNorm_sq_le_frob_norm_sq Q).trans hQ
  have hP_norm : ‖Pᵀ * P‖ ≤ Bp := by
    calc
      ‖Pᵀ * P‖ ≤ ‖Pᵀ‖ * ‖P‖ := Matrix.l2_opNorm_mul _ _
      _ = ‖P‖ ^ 2 := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose, sq]
      _ ≤ Bp := (l2_opNorm_sq_le_frob_norm_sq P).trans hP
  have hkron_norm : ‖(Q * Qᵀ) ⊗ₖ (Pᵀ * P)‖ ≤ Bp * Bq := by
    rw [Matrix.l2_opNorm_kronecker, mul_comm]
    exact mul_le_mul hP_norm hQ_norm (norm_nonneg _)
      ((norm_nonneg (Pᵀ * P)).trans hP_norm)
  rw [sylvesterCoreMat_def]
  exact l2CondNumber_add_smul_one_le hpsd hαD hkron_norm

/-- **Core conditioning and block-system bounds**:
For `[NeZero r]`, `0 < δ ≤ M`, `0 < αP, αD, αQ`, and any constrained minimizer
`(P_*, D_*, Q_*)` of `quadraticObjective A αP αD αQ` over
`{z | z.2.1 ∈ coreAdmissibleSet r δ M}`, the core factor `D_*`, the factor Frobenius norms,
and all three block-update systems satisfy explicit a priori conditioning bounds in terms of
`C_A = theorem2Const A αD r δ`. -/
theorem core_conditioning_and_block_bounds {m r n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) {δ M αP αD αQ : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    {P_star : Matrix (Fin m) (Fin r) ℝ} {D_star : Matrix (Fin r) (Fin r) ℝ}
    {Q_star : Matrix (Fin r) (Fin n) ℝ}
    (hD_mem : D_star ∈ coreAdmissibleSet r δ M)
    (hmin : IsMinOn (fun z ↦ quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2)
      {z | z.2.1 ∈ coreAdmissibleSet r δ M} (P_star, D_star, Q_star)) :
    condNumber D_star ≤ ENNReal.ofReal (M / δ) ∧
      (open scoped Matrix.Norms.Frobenius in ‖P_star‖ ^ 2) ≤ 2 * theorem2Const A αD r δ / αP ∧
      (open scoped Matrix.Norms.Frobenius in ‖Q_star‖ ^ 2) ≤ 2 * theorem2Const A αD r δ / αQ ∧
      condNumber (pUpdateNormalMat D_star Q_star αP) ≤
        ENNReal.ofReal (1 + 2 * M ^ 2 * theorem2Const A αD r δ / (αP * αQ)) ∧
      condNumber (qUpdateNormalMat P_star D_star αQ) ≤
        ENNReal.ofReal (1 + 2 * M ^ 2 * theorem2Const A αD r δ / (αQ * αP)) ∧
      condNumber ((sylvesterCoreMat P_star Q_star αD).reindex finProdFinEquiv finProdFinEquiv) ≤
        ENNReal.ofReal (1 + 4 * theorem2Const A αD r δ ^ 2 / (αD * αP * αQ)) := by
  have hD_norm : ‖D_star‖ ≤ M := (mem_coreAdmissibleSet_iff.mp hD_mem).2
  obtain ⟨hP_frob, hQ_frob⟩ :=
    frob_norm_sq_factors_le_of_isMinOn A hδ hδM hαP hαD.le hαQ hmin
  have hP_cond : condNumber (pUpdateNormalMat D_star Q_star αP) ≤
      ENNReal.ofReal (1 + 2 * M ^ 2 * theorem2Const A αD r δ / (αP * αQ)) := by
    have h := condNumber_pUpdateNormalMat_le hαP hD_norm hQ_frob
    have halg : 1 + M ^ 2 * (2 * theorem2Const A αD r δ / αQ) / αP =
        1 + 2 * M ^ 2 * theorem2Const A αD r δ / (αP * αQ) := by
      field_simp [hαP.ne', hαQ.ne']
    rwa [halg] at h
  have hQ_cond : condNumber (qUpdateNormalMat P_star D_star αQ) ≤
      ENNReal.ofReal (1 + 2 * M ^ 2 * theorem2Const A αD r δ / (αQ * αP)) := by
    have h := condNumber_qUpdateNormalMat_le hαQ hD_norm hP_frob
    have halg : 1 + M ^ 2 * (2 * theorem2Const A αD r δ / αP) / αQ =
        1 + 2 * M ^ 2 * theorem2Const A αD r δ / (αQ * αP) := by
      field_simp [hαP.ne', hαQ.ne']
    rwa [halg] at h
  have hS_l2 : (sylvesterCoreMat P_star Q_star αD).l2CondNumber ≤
      1 + 4 * theorem2Const A αD r δ ^ 2 / (αD * αP * αQ) := by
    have h := l2CondNumber_sylvesterCoreMat_le hαD hP_frob hQ_frob
    have halg :
        1 + (2 * theorem2Const A αD r δ / αP) * (2 * theorem2Const A αD r δ / αQ) / αD =
          1 + 4 * theorem2Const A αD r δ ^ 2 / (αD * αP * αQ) := by
      field_simp [hαP.ne', hαD.ne', hαQ.ne']
      ring
    rwa [halg] at h
  have hS_unit :
      IsUnit ((sylvesterCoreMat P_star Q_star αD).reindex finProdFinEquiv finProdFinEquiv) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_sylvesterCoreMat P_star Q_star hαD
  have hS_cond :
      condNumber ((sylvesterCoreMat P_star Q_star αD).reindex finProdFinEquiv finProdFinEquiv) ≤
        ENNReal.ofReal (1 + 4 * theorem2Const A αD r δ ^ 2 / (αD * αP * αQ)) := by
    rw [condNumber_of_isUnit hS_unit, l2CondNumber_reindex]
    exact ENNReal.ofReal_le_ofReal hS_l2
  exact ⟨condNumber_le_div_of_mem_coreAdmissibleSet hδ hD_mem, hP_frob, hQ_frob, hP_cond,
    hQ_cond, hS_cond⟩

/-- Standalone `ℓ₂` spectral condition-number bound for `sylvesterCoreMat P_* Q_* αD` under
the core-conditioned optimality hypotheses. -/
theorem l2CondNumber_sylvesterCoreMat_le_of_isMinOn {m r n : ℕ} [NeZero r]
    (A : Matrix (Fin m) (Fin n) ℝ) {δ M αP αD αQ : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    (hαP : 0 < αP) (hαD : 0 < αD) (hαQ : 0 < αQ)
    {P_star : Matrix (Fin m) (Fin r) ℝ} {D_star : Matrix (Fin r) (Fin r) ℝ}
    {Q_star : Matrix (Fin r) (Fin n) ℝ}
    (hmin : IsMinOn (fun z ↦ quadraticObjective A αP αD αQ z.1 z.2.1 z.2.2)
      {z | z.2.1 ∈ coreAdmissibleSet r δ M} (P_star, D_star, Q_star)) :
    (sylvesterCoreMat P_star Q_star αD).l2CondNumber ≤
      1 + 4 * theorem2Const A αD r δ ^ 2 / (αD * αP * αQ) := by
  obtain ⟨hP_frob, hQ_frob⟩ :=
    frob_norm_sq_factors_le_of_isMinOn A hδ hδM hαP hαD.le hαQ hmin
  have h := l2CondNumber_sylvesterCoreMat_le hαD hP_frob hQ_frob
  have halg :
      1 + (2 * theorem2Const A αD r δ / αP) * (2 * theorem2Const A αD r δ / αQ) / αD =
        1 + 4 * theorem2Const A αD r δ ^ 2 / (αD * αP * αQ) := by
    field_simp [hαP.ne', hαD.ne', hαQ.ne']
    ring
  rwa [halg] at h

end L2OperatorConditioning

end Papers.arxiv_2409_06321
