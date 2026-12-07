module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mehrmann, Emre Mengi, "Minimization
   of the Pseudospectral Abscissa of a Quadratic Matrix Polynomial", arXiv:2409.04297,
   https://arxiv.org/abs/2409.04297v3, DOI: https://doi.org/10.1137/24m1692071. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04297.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixPolynomial.Linearization

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Companion Linearization and Standard vs. Polynomial Pseudospectral Abscissa

Section 6 of `arXiv:2409.04297`: companion linearization
(`eq:linearize`) via `MatrixPolynomial.frobeniusCompanionX`/`Y`, `standardPseudospectrum`,
`standardPseudospectralAbscissa`, `thm:psa_poly_vs_stan` + parameter minimization, and a `Fin 2`
strict-gap witness (`ex_linearization`). Source discrepancies: None in this module.
-/

@[expose] public section
noncomputable section

open Complex Matrix
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace Topology

namespace Papers.arxiv_2409_04297

/-! ### Companion linearization and Frobenius equivalence (`eq:linearize`) -/

section CompanionLinearization
variable {n : ℕ}
namespace QuadraticMatrixPoly

/-- Companion linearization `[-P.M⁻¹ * P.C, -P.M⁻¹ * P.K; 1, 0]` (`eq:linearize`). -/
def companionMatrix (P : QuadraticMatrixPoly n) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  Matrix.comp (Fin 2) (Fin 2) (Fin n) (Fin n) ℂ (Matrix.of fun a b : Fin 2 ↦
    if a = 0 then (if b = 0 then -P.M⁻¹ * P.C else -P.M⁻¹ * P.K) else (if b = 0 then 1 else 0))

theorem companionMatrix_def (P : QuadraticMatrixPoly n) :
    P.companionMatrix = Matrix.comp (Fin 2) (Fin 2) (Fin n) (Fin n) ℂ
      (Matrix.of fun a b : Fin 2 ↦ if a = 0 then (if b = 0 then -P.M⁻¹ * P.C else -P.M⁻¹ * P.K)
        else (if b = 0 then 1 else 0)) := rfl
@[simp] theorem companionMatrix_apply_zero_zero (P : QuadraticMatrixPoly n) (i j : Fin n) :
    P.companionMatrix (0, i) (0, j) = (-P.M⁻¹ * P.C) i j := by simp [companionMatrix_def]
@[simp] theorem companionMatrix_apply_zero_one (P : QuadraticMatrixPoly n) (i j : Fin n) :
    P.companionMatrix (0, i) (1, j) = (-P.M⁻¹ * P.K) i j := by simp [companionMatrix_def]
@[simp] theorem companionMatrix_apply_one_zero (P : QuadraticMatrixPoly n) (i j : Fin n) :
    P.companionMatrix (1, i) (0, j) = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  simp [companionMatrix_def]
@[simp] theorem companionMatrix_apply_one_one (P : QuadraticMatrixPoly n) (i j : Fin n) :
    P.companionMatrix (1, i) (1, j) = 0 := by simp [companionMatrix_def]

/-- Factored form `[-M⁻¹, 0; 0, I] * [C, K; I, 0]` of `companionMatrix` (`eq:linearize`). -/
theorem companionMatrix_eq_diag_mul (P : QuadraticMatrixPoly n) :
    P.companionMatrix = Matrix.comp (Fin 2) (Fin 2) (Fin n) (Fin n) ℂ
        (Matrix.diagonal fun a : Fin 2 ↦ if a = 0 then -P.M⁻¹ else 1) *
      Matrix.comp (Fin 2) (Fin 2) (Fin n) (Fin n) ℂ (Matrix.of fun a b : Fin 2 ↦
        if a = 0 then (if b = 0 then P.C else P.K) else (if b = 0 then 1 else 0)) := by
  ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

/-- Flattened `(2 * n) × (2 * n)` companion matrix on `Fin (2 * n)` via `finProdFinEquiv`. -/
def companionMatrixFin (P : QuadraticMatrixPoly n) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  P.companionMatrix.reindex finProdFinEquiv finProdFinEquiv
theorem companionMatrixFin_def (P : QuadraticMatrixPoly n) :
    P.companionMatrixFin = P.companionMatrix.reindex finProdFinEquiv finProdFinEquiv := rfl
@[simp] theorem companionMatrixFin_apply (P : QuadraticMatrixPoly n) (i j : Fin (2 * n)) :
    P.companionMatrixFin i j =
      P.companionMatrix (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

/-- Coefficient family `k ↦ P_k` (`P_0 = K`, `P_1 = C`, `P_2 = M`) as a `MatrixPolynomial`. -/
def toPolyCoeffs (P : QuadraticMatrixPoly n) : Fin 3 → Matrix (Fin n) (Fin n) ℂ
  | 0 => P.K | 1 => P.C | 2 => P.M
@[simp] theorem toPolyCoeffs_zero (P : QuadraticMatrixPoly n) : P.toPolyCoeffs 0 = P.K := rfl
@[simp] theorem toPolyCoeffs_one (P : QuadraticMatrixPoly n) : P.toPolyCoeffs 1 = P.C := rfl
@[simp] theorem toPolyCoeffs_two (P : QuadraticMatrixPoly n) : P.toPolyCoeffs 2 = P.M := rfl
@[simp] theorem matrixPolynomial_eval_toPolyCoeffs (P : QuadraticMatrixPoly n) (z : ℂ) :
    MatrixPolynomial.eval P.toPolyCoeffs z = P.eval z := by
  rw [MatrixPolynomial.eval_def, RectQuadraticMatrixPoly.eval_def, Fin.sum_univ_three]
  simp [add_comm, add_assoc]

end QuadraticMatrixPoly

private def diagComp (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ :=
  Matrix.comp (Fin 2) (Fin 2) (Fin n) (Fin n) ℂ
    (Matrix.diagonal fun a : Fin 2 ↦ if a = 0 then A else 1)
private lemma diagComp_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    diagComp A * diagComp B = diagComp (A * B) := by
  change Matrix.compRingEquiv (Fin 2) (Fin n) ℂ _ *
    Matrix.compRingEquiv (Fin 2) (Fin n) ℂ _ = Matrix.compRingEquiv (Fin 2) (Fin n) ℂ _
  rw [← map_mul, Matrix.diagonal_mul_diagonal]; congr 1
  ext a b; fin_cases a <;> fin_cases b <;> simp
private lemma diagComp_one : diagComp (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  change Matrix.compRingEquiv (Fin 2) (Fin n) ℂ _ = 1
  rw [← map_one (Matrix.compRingEquiv (Fin 2) (Fin n) ℂ)]
  congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp
private lemma diagComp_inv_mul_frobeniusX {P : QuadraticMatrixPoly n} (hM : IsUnit P.M) :
    diagComp P.M⁻¹ * MatrixPolynomial.frobeniusCompanionX P.toPolyCoeffs = 1 := by
  have hfx : MatrixPolynomial.frobeniusCompanionX P.toPolyCoeffs = diagComp P.M := by
    rw [MatrixPolynomial.frobeniusCompanionX_def]
    congr 1; ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.last]
  rw [hfx, diagComp_mul, Matrix.nonsing_inv_mul P.M (P.M.isUnit_iff_isUnit_det.mp hM), diagComp_one]
private lemma diagComp_inv_mul_frobeniusY (P : QuadraticMatrixPoly n) :
    diagComp P.M⁻¹ * MatrixPolynomial.frobeniusCompanionY P.toPolyCoeffs = -P.companionMatrix := by
  rw [MatrixPolynomial.frobeniusCompanionY_def, P.companionMatrix_def]
  change Matrix.compRingEquiv (Fin 2) (Fin n) ℂ _ *
    Matrix.compRingEquiv (Fin 2) (Fin n) ℂ _ = -(Matrix.compRingEquiv (Fin 2) (Fin n) ℂ _)
  rw [← map_mul, ← map_neg]; congr 1; ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, neg_mul]

/-- When `IsUnit P.M`, `(1, -P.companionMatrix)` is a strong linearization of `P.toPolyCoeffs`. -/
theorem QuadraticMatrixPoly.isStrongLinearization_companion {P : QuadraticMatrixPoly n}
    (hM : IsUnit P.M) :
    MatrixPolynomial.IsStrongLinearization (by decide : 1 ≤ 2) P.toPolyCoeffs
      (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) (-P.companionMatrix) := by
  have hdet : IsUnit P.M.det := P.M.isUnit_iff_isUnit_det.mp hM
  have hunit : IsUnit (diagComp P.M⁻¹) := ⟨⟨diagComp P.M⁻¹, diagComp P.M,
    by rw [diagComp_mul, Matrix.nonsing_inv_mul P.M hdet, diagComp_one],
    by rw [diagComp_mul, Matrix.mul_nonsing_inv P.M hdet, diagComp_one]⟩, rfl⟩
  simpa [diagComp_inv_mul_frobeniusX hM, diagComp_inv_mul_frobeniusY P] using
    (MatrixPolynomial.isStrongLinearization_frobeniusCompanion
      (by decide : 1 ≤ 2) P.toPolyCoeffs).of_strictEquiv hunit isUnit_one

/-- Block eigenvector `[z v; v]` on `Fin 2 × Fin n` (`eq:linearize`). -/
def companionEigvec (z : ℂ) (v : Fin n → ℂ) : Fin 2 × Fin n → ℂ :=
  fun p ↦ if p.1 = 0 then z * v p.2 else v p.2
@[simp] theorem companionEigvec_zero (z : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    companionEigvec z v (0, i) = z * v i := rfl
@[simp] theorem companionEigvec_one (z : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    companionEigvec z v (1, i) = v i := rfl
theorem companionEigvec_ne_zero_iff (z : ℂ) (v : Fin n → ℂ) : companionEigvec z v ≠ 0 ↔ v ≠ 0 :=
  ⟨fun h hv ↦ h (by ext ⟨a, i⟩; fin_cases a <;> simp [hv]),
    fun hv h0 ↦ hv (funext fun i ↦ congrFun h0 (1, i))⟩

namespace QuadraticMatrixPoly

/-- **Eigenvector equivalence (`eq:linearize`)**: when `IsUnit P.M`,
`P.companionMatrix *ᵥ u = z • u` iff `u(a, i) = z^(1-a) u(1, i)` and `P.eval z *ᵥ u(1, ·) = 0`. -/
theorem companionMatrix_mulVec_eq_smul_iff {P : QuadraticMatrixPoly n} (hM : IsUnit P.M) (z : ℂ)
    (u : Fin 2 × Fin n → ℂ) : P.companionMatrix *ᵥ u = z • u ↔
      (∀ (a : Fin 2) (i : Fin n), u (a, i) = z ^ (1 - a.1) * u (1, i)) ∧
        P.eval z *ᵥ (fun i ↦ u (1, i)) = 0 := by
  let X := MatrixPolynomial.frobeniusCompanionX P.toPolyCoeffs
  let Y := MatrixPolynomial.frobeniusCompanionY P.toPolyCoeffs
  have hpen : diagComp P.M⁻¹ * MatrixPolynomial.pencilEval X Y z =
      z • (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ) - P.companionMatrix := by
    rw [MatrixPolynomial.pencilEval_def, Matrix.mul_add, Matrix.mul_smul,
      diagComp_inv_mul_frobeniusX hM, diagComp_inv_mul_frobeniusY P, sub_eq_add_neg]
  have hker :
      (P.companionMatrix *ᵥ u = z • u) ↔ MatrixPolynomial.pencilEval X Y z *ᵥ u = 0 := by
    rw [show (P.companionMatrix *ᵥ u = z • u) ↔ (z • (1 : Matrix (Fin 2 × Fin n)
          (Fin 2 × Fin n) ℂ) - P.companionMatrix) *ᵥ u = 0 by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm],
      ← hpen, ← Matrix.mulVec_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
    have h' := congrArg (diagComp P.M *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, diagComp_mul, Matrix.mul_nonsing_inv P.M
      (P.M.isUnit_iff_isUnit_det.mp hM), diagComp_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h'
  rw [hker]; simpa [matrixPolynomial_eval_toPolyCoeffs] using
    MatrixPolynomial.frobeniusCompanion_mulVec_eq_zero_iff (by decide : 1 ≤ 2) P.toPolyCoeffs z u

/-- **Block eigenvector equivalence (`eq:linearize`)**: when `IsUnit P.M`,
`P.eval z *ᵥ v = 0 ↔ P.companionMatrix *ᵥ companionEigvec z v = z • companionEigvec z v`. -/
theorem companionMatrix_mulVec_companionEigvec_iff {P : QuadraticMatrixPoly n} (hM : IsUnit P.M)
    (z : ℂ) (v : Fin n → ℂ) :
    P.eval z *ᵥ v = 0 ↔ P.companionMatrix *ᵥ companionEigvec z v = z • companionEigvec z v := by
  rw [P.companionMatrix_mulVec_eq_smul_iff hM z (companionEigvec z v)]
  exact ⟨fun hv ↦ ⟨fun a i ↦ by fin_cases a <;> simp, by simpa using hv⟩, fun ⟨_, hv⟩ ↦ hv⟩

/-- **Eigenvalue equivalence (`eq:linearize`)**: when `IsUnit P.M`, `z` is an eigenvalue of
`P.companionMatrix` iff `z ∈ P.eigenvalues`. -/
theorem det_companionMatrix_sub_smul_eq_zero_iff {P : QuadraticMatrixPoly n} (hM : IsUnit P.M)
    (z : ℂ) : (P.companionMatrix - z • (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)).det = 0 ↔
      z ∈ P.eigenvalues := by
  rw [mem_eigenvalues_iff, ← Matrix.exists_mulVec_eq_zero_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun ⟨u, hu_ne, hu_ker⟩ ↦ ?_, fun ⟨v, hv_ne, hv_ker⟩ ↦ ?_⟩
  · have hsmul : P.companionMatrix *ᵥ u = z • u := by
      rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu_ker
    obtain ⟨hchain, hPv⟩ := (P.companionMatrix_mulVec_eq_smul_iff hM z u).mp hsmul
    refine ⟨fun i ↦ u (1, i), fun hv0 ↦ hu_ne ?_, hPv⟩
    ext ⟨a, i⟩; simp [hchain a i, congrFun hv0 i]
  · refine ⟨companionEigvec z v, (companionEigvec_ne_zero_iff z v).mpr hv_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      (P.companionMatrix_mulVec_companionEigvec_iff hM z v).mp hv_ker, sub_self]

/-- **Eigenvalue equivalence for `companionMatrixFin`** when `IsUnit P.M`. -/
theorem det_companionMatrixFin_sub_smul_eq_zero_iff {P : QuadraticMatrixPoly n} (hM : IsUnit P.M)
    (z : ℂ) : (P.companionMatrixFin - z • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)).det = 0 ↔
      z ∈ P.eigenvalues := by
  have hre : P.companionMatrixFin - z • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ) =
      (P.companionMatrix - z • (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)).reindex
        finProdFinEquiv finProdFinEquiv := by
    ext i j; simp only [companionMatrixFin_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right (finProdFinEquiv.symm.injective.ne hij)]
  rw [hre, Matrix.det_reindex_self]; exact P.det_companionMatrix_sub_smul_eq_zero_iff hM z

end QuadraticMatrixPoly
end CompanionLinearization

/-! ### Standard matrix $\epsilon$-pseudospectrum and singular-value characterization -/

section StandardPseudospectrum

/-- Standard matrix $\epsilon$-pseudospectrum
$\Lambda_\epsilon^{\mathrm{st}}(A) := \bigcup_{\|\Delta\|_2 \le \epsilon} \Lambda(A + \Delta)$. -/
def standardPseudospectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) : Set ℂ :=
  { z : ℂ | ∃ Δ : Matrix ι ι ℂ, ‖Δ‖ ≤ ε ∧ (A + Δ - z • (1 : Matrix ι ι ℂ)).det = 0 }
theorem standardPseudospectrum_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) : standardPseudospectrum A ε =
      { z : ℂ | ∃ Δ : Matrix ι ι ℂ, ‖Δ‖ ≤ ε ∧ (A + Δ - z • (1 : Matrix ι ι ℂ)).det = 0 } := rfl
@[simp] theorem mem_standardPseudospectrum_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) (z : ℂ) : z ∈ standardPseudospectrum A ε ↔
      ∃ Δ : Matrix ι ι ℂ, ‖Δ‖ ≤ ε ∧ (A + Δ - z • (1 : Matrix ι ι ℂ)).det = 0 := Iff.rfl

private lemma subset_standardPseudospectrum_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) (ε : ℝ) :
    standardPseudospectrum A ε ⊆ standardPseudospectrum (A.reindex e e) ε := by
  rintro z ⟨Δ, hΔ, hdet⟩
  have hnorm : ‖Δ.reindex e e‖ = ‖Δ‖ := by
    rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, ← Matrix.l2OpNorm_def, ← Matrix.l2OpNorm_def]
    exact Matrix.l2OpNorm_reindex e e Δ
  refine ⟨Δ.reindex e e, hnorm ▸ hΔ, ?_⟩
  rwa [show A.reindex e e + Δ.reindex e e - z • (1 : Matrix κ κ ℂ) =
      (A + Δ - z • (1 : Matrix ι ι ℂ)).reindex e e by ext i j; simp [Matrix.one_apply],
    Matrix.det_reindex_self]

/-- Reindexing rows and columns by an equivalence preserves `standardPseudospectrum`. -/
theorem standardPseudospectrum_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℂ) (ε : ℝ) :
    standardPseudospectrum (A.reindex e e) ε = standardPseudospectrum A ε := by
  refine le_antisymm ?_ (subset_standardPseudospectrum_reindex e A ε)
  simpa [show (A.reindex e e).reindex e.symm e.symm = A by ext i j; simp] using
    subset_standardPseudospectrum_reindex e.symm (A.reindex e e) ε

/-- The standard pseudospectrum of `P.companionMatrixFin` coincides with `P.companionMatrix`. -/
theorem standardPseudospectrum_companionMatrixFin_eq {n : ℕ} (P : QuadraticMatrixPoly n) (ε : ℝ) :
    standardPseudospectrum P.companionMatrixFin ε = standardPseudospectrum P.companionMatrix ε :=
  standardPseudospectrum_reindex finProdFinEquiv P.companionMatrix ε

/-- **Singular-value characterization of `standardPseudospectrum`**: for `0 < m` and `0 ≤ ε`,
`z ∈ standardPseudospectrum A ε ↔ (A - z • 1).minSingularValue ≤ ε`. -/
theorem mem_standardPseudospectrum_iff_minSingularValue_le {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) {ε : ℝ} (hε : 0 ≤ ε) (z : ℂ) :
    z ∈ standardPseudospectrum A ε ↔
      (A - z • (1 : Matrix (Fin m) (Fin m) ℂ)).minSingularValue ≤ ε := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; have : NeZero m := ⟨hm.ne'⟩
  set B : Matrix (Fin m) (Fin m) ℂ := A - z • (1 : Matrix (Fin m) (Fin m) ℂ)
  rw [mem_standardPseudospectrum_iff]
  by_cases hB : IsUnit B
  · have hσ : B.minSingularValue = ‖B⁻¹‖⁻¹ := by
      rw [Matrix.minSingularValue_def, Fintype.card_fin,
        Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hB, inv_inv]
    refine ⟨fun ⟨Δ, hΔ, hdet⟩ ↦ hσ ▸ (Matrix.inv_l2_opNorm_inv_le_of_det_add_eq_zero hB
        (by simpa [B, sub_add_eq_add_sub] using hdet)).trans hΔ, fun hle ↦ ?_⟩
    obtain ⟨Δ, _, hdet', hnorm, _⟩ :=
      Matrix.exists_rank_le_one_det_add_eq_zero_and_l2_opNorm_eq hB
    exact ⟨Δ, by rwa [hnorm, ← hσ], by simpa [B, sub_add_eq_add_sub] using hdet'⟩
  · have hdet0 : B.det = 0 :=
      by_contra fun hne ↦ hB (B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hne))
    have hσ0 : B.minSingularValue = 0 := (minSingularValue_eq_zero_iff_det_eq_zero hm B).mpr hdet0
    exact ⟨fun _ ↦ hσ0.symm ▸ hε, fun _ ↦ ⟨0, by simp [hε], by simpa [B] using hdet0⟩⟩

/-- For `0 < m` and `0 ≤ ε`, `standardPseudospectrum A ε` is closed in `ℂ`. -/
theorem isClosed_standardPseudospectrum {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsClosed (standardPseudospectrum A ε) := by
  rw [show standardPseudospectrum A ε =
      (fun z : ℂ ↦ (A - z • (1 : Matrix (Fin m) (Fin m) ℂ)).minSingularValue) ⁻¹' Set.Iic ε from
    Set.ext fun z ↦ mem_standardPseudospectrum_iff_minSingularValue_le hm A hε z]
  refine isClosed_Iic.preimage (continuous_iff_continuousAt.mpr fun z₀ ↦
    Metric.continuousAt_iff.mpr fun δ hδ ↦ ⟨δ, hδ, fun {z} hz ↦ ?_⟩)
  have hnorm : ‖(A - z • (1 : Matrix (Fin m) (Fin m) ℂ)) -
      (A - z₀ • (1 : Matrix (Fin m) (Fin m) ℂ))‖ ≤ dist z z₀ := by
    rw [show (A - z • (1 : Matrix (Fin m) (Fin m) ℂ)) -
        (A - z₀ • (1 : Matrix (Fin m) (Fin m) ℂ)) =
        (z₀ - z) • (1 : Matrix (Fin m) (Fin m) ℂ) by ext i j; simp [sub_mul], norm_smul]
    exact (mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (norm_nonneg _)).trans_eq
      (by rw [mul_one, dist_comm, Complex.dist_eq])
  exact ((abs_minSingularValue_sub_le _ _).trans hnorm).trans_lt hz

/-- Every element `z ∈ standardPseudospectrum A ε` satisfies `‖z‖ ≤ ‖A‖ + ε`. -/
theorem norm_le_of_mem_standardPseudospectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {ε : ℝ} {z : ℂ} (hz : z ∈ standardPseudospectrum A ε) :
    ‖z‖ ≤ ‖A‖ + ε := by
  obtain ⟨Δ, hΔ, hdet⟩ := (mem_standardPseudospectrum_iff A ε z).mp hz
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x := (EuclideanSpace.equiv ι ℂ).symm v
  have hx_pos : 0 < ‖x‖ :=
    norm_pos_iff.mpr fun hx0 ↦ hv_ne (congrArg (EuclideanSpace.equiv ι ℂ) hx0)
  have hAx : (A + Δ).toEuclideanLin x = z • x := WithLp.ofLp_injective 2 <| sub_eq_zero.mp <| by
    change (A + Δ) *ᵥ v - z • v = 0
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv_ker
  have hle : ‖(A + Δ).toEuclideanLin x‖ ≤ ‖A + Δ‖ * ‖x‖ := (A + Δ).l2_opNorm_mulVec x
  rw [hAx, norm_smul] at hle
  exact le_of_mul_le_mul_right (hle.trans (mul_le_mul_of_nonneg_right
    ((norm_add_le A Δ).trans (add_le_add_right hΔ _)) (norm_nonneg x))) hx_pos

/-- **Boundedness of `standardPseudospectrum`**: `standardPseudospectrum A ε` is bounded in `ℂ`. -/
theorem isBounded_standardPseudospectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) : Bornology.IsBounded (standardPseudospectrum A ε) :=
  Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr ⟨‖A‖ + ε, fun _ hz ↦
    (Metric.mem_closedBall.trans (by rw [dist_zero_right])).mpr
      (norm_le_of_mem_standardPseudospectrum hz)⟩

/-- For `0 < m` and `0 ≤ ε`, `standardPseudospectrum A ε` is compact. -/
theorem isCompact_standardPseudospectrum {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsCompact (standardPseudospectrum A ε) :=
  Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_standardPseudospectrum hm A hε, isBounded_standardPseudospectrum A ε⟩

/-- **Nonemptiness of `standardPseudospectrum`** for `[Nonempty ι]` and `0 ≤ ε`. -/
theorem nonempty_standardPseudospectrum {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) {ε : ℝ} (hε : 0 ≤ ε) : (standardPseudospectrum A ε).Nonempty := by
  have hdeg0 : A.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]; exact_mod_cast Fintype.card_pos.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root A.charpoly hdeg0
  refine ⟨z, 0, by simp [hε], ?_⟩
  have hdet0 : (z • (1 : Matrix ι ι ℂ) - A).det = 0 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, Matrix.scalar_apply,
      show (Matrix.diagonal fun _ : ι ↦ z) = z • (1 : Matrix ι ι ℂ) by
        ext i j; by_cases hij : i = j <;> simp [hij]] at hz
    exact hz
  rw [show A + 0 - z • (1 : Matrix ι ι ℂ) = -(z • (1 : Matrix ι ι ℂ) - A) by rw [add_zero, neg_sub],
    Matrix.det_neg, hdet0, mul_zero]

/-- Extended-real standard $\epsilon$-pseudospectral abscissa $\alpha_\epsilon^{\mathrm{st}}(A)$. -/
def standardPseudospectralAbscissaEReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) : EReal := ⨆ z ∈ standardPseudospectrum A ε, (z.re : EReal)
theorem standardPseudospectralAbscissaEReal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) : standardPseudospectralAbscissaEReal A ε =
      ⨆ z ∈ standardPseudospectrum A ε, (z.re : EReal) := rfl

/-- Real-valued standard $\epsilon$-pseudospectral abscissa $\alpha_\epsilon^{\mathrm{st}}(A)$. -/
def standardPseudospectralAbscissa {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) : ℝ := sSup (Complex.re '' standardPseudospectrum A ε)
theorem standardPseudospectralAbscissa_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) :
    standardPseudospectralAbscissa A ε = sSup (Complex.re '' standardPseudospectrum A ε) := rfl

/-- Attainment of a rightmost point in `standardPseudospectrum A ε` for `0 < m` and `0 ≤ ε`. -/
theorem exists_rightmost_mem_standardPseudospectrum {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ z ∈ standardPseudospectrum A ε, z.re = standardPseudospectralAbscissa A ε := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hne := nonempty_standardPseudospectrum A hε
  have hcomp := isCompact_standardPseudospectrum hm A hε
  obtain ⟨z, hz, hmax⟩ := hcomp.exists_isMaxOn hne Complex.continuous_re.continuousOn
  exact ⟨z, hz, le_antisymm (le_csSup (hcomp.image Complex.continuous_re).bddAbove ⟨z, hz, rfl⟩)
    (csSup_le (hne.image Complex.re) fun _ ⟨w', hw', hw_eq⟩ ↦ hw_eq ▸ hmax hw')⟩

/-- On `0 < m` and `0 ≤ ε`, `standardPseudospectralAbscissa` agrees with `EReal`. -/
theorem coe_standardPseudospectralAbscissa_eq_EReal {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    (standardPseudospectralAbscissa A ε : EReal) = standardPseudospectralAbscissaEReal A ε := by
  have hbdd := ((isCompact_standardPseudospectrum hm A hε).image Complex.continuous_re).bddAbove
  obtain ⟨z₀, hz₀, hz₀_eq⟩ := exists_rightmost_mem_standardPseudospectrum hm A hε
  exact le_antisymm (hz₀_eq ▸ le_iSup₂_of_le z₀ hz₀ le_rfl)
    (iSup₂_le fun z hz ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨z, hz, rfl⟩))

end StandardPseudospectrum

/-! ### Comparison theorem `thm:psa_poly_vs_stan` and parameter-minimization corollary -/

section PsaPolyVsStan

/-- Perturbation weights `(w_m, w_c, w_k) = (0, 1, 1)` used in `thm:psa_poly_vs_stan`. -/
def linearConstWeights : PerturbWeights where
  wm := 0; wc := 1; wk := 1
  wm_nonneg := le_rfl; wc_nonneg := zero_le_one; wk_nonneg := zero_le_one
@[simp] theorem linearConstWeights_wm : linearConstWeights.wm = 0 := rfl
@[simp] theorem linearConstWeights_wc : linearConstWeights.wc = 1 := rfl
@[simp] theorem linearConstWeights_wk : linearConstWeights.wk = 1 := rfl

private lemma horizBlock3_apply_one {m n : ℕ} (ΔM ΔC ΔK : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : horizBlock3 ΔM ΔC ΔK i (1, j) = ΔC i j := rfl
private lemma horizBlock3_apply_two {m n : ℕ} (ΔM ΔC ΔK : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : horizBlock3 ΔM ΔC ΔK i (2, j) = ΔK i j := rfl

private lemma l2_opNorm_companionPerturb_le {n : ℕ} (A ΔM ΔC ΔK : Matrix (Fin n) (Fin n) ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hnorm : ‖horizBlock3 ΔM ΔC ΔK‖ ≤ ε) :
    ‖Matrix.of (fun p q : Fin 2 × Fin n ↦
      if p.1 = 0 then (if q.1 = 0 then -(A * ΔC) p.2 q.2 else -(A * ΔK) p.2 q.2) else 0)‖ ≤
      ε * ‖A‖ := by
  let Δ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ := Matrix.of fun p q : Fin 2 × Fin n ↦
    if p.1 = 0 then (if q.1 = 0 then -(A * ΔC) p.2 q.2 else -(A * ΔK) p.2 q.2) else 0
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε (norm_nonneg _)) fun x ↦ ?_
  let y : EuclideanSpace ℂ (Fin 3 × Fin n) := WithLp.toLp 2 fun p ↦ match p.1 with
    | 0 => 0 | 1 => x.ofLp (0, p.2) | 2 => x.ofLp (1, p.2)
  have hy_norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg x)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    have h0 : ∑ j : Fin n, ‖y.ofLp (0, j)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by change ‖(0 : ℂ)‖ ^ 2 = 0; simp
    rw [h0, zero_add]
  let z₁ := (EuclideanSpace.equiv (Fin n) ℂ).symm ((horizBlock3 ΔM ΔC ΔK) *ᵥ y.ofLp)
  let u := (EuclideanSpace.equiv (Fin n) ℂ).symm ((-A) *ᵥ z₁.ofLp)
  let w := (EuclideanSpace.equiv (Fin 2 × Fin n) ℂ).symm (Δ *ᵥ x.ofLp)
  have hw0 (i : Fin n) : w.ofLp (0, i) = u.ofLp i := by
    change (Δ *ᵥ x.ofLp) (0, i) = ((-A) *ᵥ ((horizBlock3 ΔM ΔC ΔK) *ᵥ y.ofLp)) i
    have hhy : (horizBlock3 ΔM ΔC ΔK) *ᵥ y.ofLp = ΔC *ᵥ (fun j ↦ x.ofLp (0, j)) +
        ΔK *ᵥ (fun j ↦ x.ofLp (1, j)) := by
      ext k; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        horizBlock3_apply_one, horizBlock3_apply_two, y, mul_zero, Finset.sum_const_zero,
        zero_add, Pi.add_apply]
    have hlhs : (Δ *ᵥ x.ofLp) (0, i) = ((-A * ΔC) *ᵥ (fun j ↦ x.ofLp (0, j)) +
        (-A * ΔK) *ᵥ (fun j ↦ x.ofLp (1, j))) i := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [Δ, Matrix.mulVec, dotProduct]
    rw [hlhs, hhy, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hw1 (i : Fin n) : w.ofLp (1, i) = 0 := by
    change (Δ *ᵥ x.ofLp) (1, i) = 0
    rw [Matrix.mulVec, dotProduct]; exact Finset.sum_eq_zero fun q _ ↦ by simp [Δ]
  have hw_norm : ‖w‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg u)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ∑ i : Fin n, ‖w.ofLp (0, i)‖ ^ 2 = ∑ i : Fin n, ‖u.ofLp i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hw0 i]
    have h1 : ∑ i : Fin n, ‖w.ofLp (1, i)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hw1 i, norm_zero, zero_pow two_ne_zero]
    rw [h0, h1, add_zero]
  change ‖w‖ ≤ ε * ‖A‖ * ‖x‖; rw [hw_norm]
  calc ‖u‖ ≤ ‖-A‖ * ‖z₁‖ := (-A).l2_opNorm_mulVec z₁
    _ ≤ ‖A‖ * (‖horizBlock3 ΔM ΔC ΔK‖ * ‖y‖) := norm_neg A ▸
        mul_le_mul_of_nonneg_left ((horizBlock3 ΔM ΔC ΔK).l2_opNorm_mulVec y) (norm_nonneg _)
    _ ≤ ‖A‖ * (ε * ‖x‖) := by
        rw [hy_norm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x)) (norm_nonneg _)
    _ = ε * ‖A‖ * ‖x‖ := by ring

namespace QuadraticMatrixPoly

/-- **Theorem `thm:psa_poly_vs_stan`, Part 1**: for `0 < n`, `IsUnit P.M`, weights `(0, 1, 1)`,
and `0 ≤ ε`, `P.svPseudospectrum linearConstWeights ε ⊆
standardPseudospectrum P.companionMatrix (ε * ‖P.M⁻¹‖)`. -/
theorem svPseudospectrum_subset_standardPseudospectrum {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (hM : IsUnit P.M) {ε : ℝ} (hε : 0 ≤ ε) :
    P.svPseudospectrum linearConstWeights ε ⊆
      standardPseudospectrum P.companionMatrix (ε * ‖P.M⁻¹‖) := by
  intro z hz
  obtain ⟨ΔM, ΔC, ΔK, hnorm, hdet⟩ :=
    (P.mem_pseudospectrum_iff_svPseudospectrum hn linearConstWeights hε z).mpr hz
  let P' : QuadraticMatrixPoly n := ⟨P.M, P.C + ΔC, P.K + ΔK⟩
  have hP'_eval : P'.eval z = P.eval z + ((linearConstWeights.wm : ℂ) * z ^ 2) • ΔM +
      ((linearConstWeights.wc : ℂ) * z) • ΔC + (linearConstWeights.wk : ℂ) • ΔK := by
    ext i j; simp [P', RectQuadraticMatrixPoly.eval_def]; ring
  have hdet_comp : (P'.companionMatrix -
      z • (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)).det = 0 :=
    (P'.det_companionMatrix_sub_smul_eq_zero_iff hM z).mpr (by rwa [mem_eigenvalues_iff, hP'_eval])
  let Δ : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ := Matrix.of fun p q : Fin 2 × Fin n ↦
    if p.1 = 0 then (if q.1 = 0 then -(P.M⁻¹ * ΔC) p.2 q.2 else -(P.M⁻¹ * ΔK) p.2 q.2) else 0
  have hcomp_add : P'.companionMatrix = P.companionMatrix + Δ := by
    ext ⟨a, i⟩ ⟨b, j⟩; fin_cases a <;> fin_cases b
    · change P'.companionMatrix (0, i) (0, j) = (P.companionMatrix + Δ) (0, i) (0, j)
      simp [P', Δ, Matrix.mul_add, neg_mul]; ring
    · change P'.companionMatrix (0, i) (1, j) = (P.companionMatrix + Δ) (0, i) (1, j)
      simp [P', Δ, Matrix.mul_add, neg_mul]; ring
    · change P'.companionMatrix (1, i) (0, j) = (P.companionMatrix + Δ) (1, i) (0, j); simp [P', Δ]
    · change P'.companionMatrix (1, i) (1, j) = (P.companionMatrix + Δ) (1, i) (1, j); simp [P', Δ]
  exact (mem_standardPseudospectrum_iff _ _ _).mpr
    ⟨Δ, l2_opNorm_companionPerturb_le P.M⁻¹ ΔM ΔC ΔK hε hnorm, hcomp_add ▸ hdet_comp⟩

/-- **Theorem `thm:psa_poly_vs_stan`, Part 1** (perturbation-set form). -/
theorem pseudospectrum_subset_standardPseudospectrum {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (hM : IsUnit P.M) {ε : ℝ} (hε : 0 ≤ ε) :
    P.pseudospectrum linearConstWeights ε ⊆
      standardPseudospectrum P.companionMatrix (ε * ‖P.M⁻¹‖) := fun z hz ↦
  P.svPseudospectrum_subset_standardPseudospectrum hn hM hε
    ((P.mem_pseudospectrum_iff_svPseudospectrum hn linearConstWeights hε z).mp hz)

/-- Under `0 < n`, `IsUnit P.M`, and `0 ≤ ε`, `P.svPseudospectrum w ε` is nonempty. -/
theorem nonempty_svPseudospectrum_of_isUnit_M {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (hM : IsUnit P.M) (w : PerturbWeights) {ε : ℝ} (hε : 0 ≤ ε) :
    (P.svPseudospectrum w ε).Nonempty := by
  have : Nonempty (Fin 2 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
  obtain ⟨z, Δ, hΔ, hdet⟩ := nonempty_standardPseudospectrum P.companionMatrix (le_refl 0)
  rw [norm_le_zero_iff.mp hΔ, add_zero] at hdet
  exact ⟨z, P.eigenvalues_subset_svPseudospectrum hn w hε
    ((P.det_companionMatrix_sub_smul_eq_zero_iff hM z).mp hdet)⟩

/-- Under `0 < n`, `IsUnit P.M`, weights `(0, 1, 1)`, and `0 ≤ ε`,
`P.svPseudospectrum linearConstWeights ε` is bounded in `ℂ`. -/
theorem isBounded_svPseudospectrum_of_isUnit_M {n : ℕ} (hn : 0 < n)
    (P : QuadraticMatrixPoly n) (hM : IsUnit P.M) {ε : ℝ} (hε : 0 ≤ ε) :
    Bornology.IsBounded (P.svPseudospectrum linearConstWeights ε) :=
  (isBounded_standardPseudospectrum P.companionMatrix (ε * ‖P.M⁻¹‖)).subset
    (P.svPseudospectrum_subset_standardPseudospectrum hn hM hε)

/-- **Theorem `thm:psa_poly_vs_stan`, Part 2 (`EReal` form)**. -/
theorem pseudospectralAbscissaEReal_le_standardPseudospectralAbscissaEReal
    {n : ℕ} (hn : 0 < n) (P : QuadraticMatrixPoly n) (hM : IsUnit P.M) {ε : ℝ} (hε : 0 ≤ ε) :
    P.pseudospectralAbscissaEReal linearConstWeights ε ≤
      standardPseudospectralAbscissaEReal P.companionMatrix (ε * ‖P.M⁻¹‖) :=
  iSup₂_le fun z hz ↦ le_iSup₂_of_le z
    (P.svPseudospectrum_subset_standardPseudospectrum hn hM hε hz) le_rfl

/-- **Theorem `thm:psa_poly_vs_stan`, Part 2 (guarded `ℝ` form)**: for `0 < n`, `IsUnit P.M`,
and `0 ≤ ε`, `P.pseudospectralAbscissa linearConstWeights ε ≤
standardPseudospectralAbscissa P.companionMatrix (ε * ‖P.M⁻¹‖)`. -/
theorem pseudospectralAbscissa_le_standardPseudospectralAbscissa {n : ℕ}
    (hn : 0 < n) (P : QuadraticMatrixPoly n) (hM : IsUnit P.M) {ε : ℝ} (hε : 0 ≤ ε) :
    P.pseudospectralAbscissa linearConstWeights ε ≤
      standardPseudospectralAbscissa P.companionMatrix (ε * ‖P.M⁻¹‖) :=
  csSup_le_csSup ⟨‖P.companionMatrix‖ + ε * ‖P.M⁻¹‖, fun _ ⟨z, hz, hx⟩ ↦
      hx ▸ (le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans
        (norm_le_of_mem_standardPseudospectrum hz))⟩
    ((P.nonempty_svPseudospectrum_of_isUnit_M hn hM linearConstWeights hε).image Complex.re)
    (Set.image_mono (P.svPseudospectrum_subset_standardPseudospectrum hn hM hε))

end QuadraticMatrixPoly

/-- **Parameter-dependent minimization corollary (`EReal` form)**: when $M(\nu) = M_0$ is
parameter-independent and invertible on `Ωsub`. -/
theorem ParamQuadraticMatrixPoly.sInf_pseudospectralAbscissaEReal_le
    {n d sm sc sk : ℕ} (hn : 0 < n) (P : ParamQuadraticMatrixPoly n d sm sc sk)
    (Ωsub : Set (Fin d → ℝ)) (M₀ : Matrix (Fin n) (Fin n) ℂ)
    (hM_indep : ∀ ν ∈ Ωsub, P.M ν = M₀) (hM_unit : IsUnit M₀) {ε : ℝ} (hε : 0 ≤ ε) :
    sInf ((fun ν ↦ (P.atParam ν).pseudospectralAbscissaEReal linearConstWeights ε) '' Ωsub) ≤
      sInf ((fun ν ↦ standardPseudospectralAbscissaEReal
        (P.atParam ν).companionMatrix (ε * ‖M₀⁻¹‖)) '' Ωsub) := by
  refine le_sInf ?_; rintro _ ⟨ν, hν, rfl⟩
  have hMν : (P.atParam ν).M = M₀ := hM_indep ν hν
  have hle := (P.atParam ν).pseudospectralAbscissaEReal_le_standardPseudospectralAbscissaEReal
    hn (hMν ▸ hM_unit) hε
  rw [hMν] at hle
  exact (sInf_le (⟨ν, hν, rfl⟩ : _ ∈ (fun ν ↦
    (P.atParam ν).pseudospectralAbscissaEReal linearConstWeights ε) '' Ωsub)).trans hle

/-- **Parameter-dependent minimization corollary (Section 6)**: for `0 < n`, a nonempty compact
subset `Ωsub ⊆ P.domain` on which $M(\nu) = M_0$ is parameter-independent and invertible, weights
`(0, 1, 1)`, and `0 ≤ ε`. -/
theorem ParamQuadraticMatrixPoly.sInf_pseudospectralAbscissa_le_of_isCompact
    {n d sm sc sk : ℕ} (hn : 0 < n) (P : ParamQuadraticMatrixPoly n d sm sc sk)
    {Ωsub : Set (Fin d → ℝ)} (hΩ_sub : Ωsub ⊆ P.domain) (hΩ_ne : Ωsub.Nonempty)
    (hΩ_comp : IsCompact Ωsub) (M₀ : Matrix (Fin n) (Fin n) ℂ)
    (hM_indep : ∀ ν ∈ Ωsub, P.M ν = M₀) (hM_unit : IsUnit M₀) {ε : ℝ} (hε : 0 ≤ ε) :
    sInf ((fun ν ↦ (P.atParam ν).pseudospectralAbscissa linearConstWeights ε) '' Ωsub) ≤
      sInf ((fun ν ↦ standardPseudospectralAbscissa (P.atParam ν).companionMatrix
        (ε * ‖M₀⁻¹‖)) '' Ωsub) := by
  have : Nonempty (Fin 2 × Fin n) := ⟨(0, ⟨0, hn⟩)⟩
  have hMmul (F : (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (hF : AnalyticOnNhd ℝ F P.domain) :
      Continuous (fun ν : Ωsub ↦ -M₀⁻¹ * F ν) := continuous_const.matrix_mul
    (continuousOn_iff_continuous_domRestrict.mp (hF.continuousOn.mono hΩ_sub))
  have hcont_comp : ContinuousOn (fun ν ↦ (P.atParam ν).companionMatrix) Ωsub := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_matrix fun ⟨a, i⟩ ⟨b, j⟩ ↦ ?_)
    fin_cases a <;> fin_cases b
    · exact ((hMmul P.C P.analyticOnNhd_C).matrix_elem i j).congr fun ν ↦ by
        simp [Set.domRestrict_apply, QuadraticMatrixPoly.companionMatrix_def, hM_indep ν.1 ν.2]
    · exact ((hMmul P.K P.analyticOnNhd_K).matrix_elem i j).congr fun ν ↦ by
        simp [Set.domRestrict_apply, QuadraticMatrixPoly.companionMatrix_def, hM_indep ν.1 ν.2]
    · exact (continuous_const (y := (1 : Matrix (Fin n) (Fin n) ℂ) i j)).congr fun ν ↦ by
        simp [Set.domRestrict_apply, QuadraticMatrixPoly.companionMatrix_def]
    · exact (continuous_const (y := (0 : ℂ))).congr fun ν ↦ by
        simp [Set.domRestrict_apply, QuadraticMatrixPoly.companionMatrix_def]
  obtain ⟨R, hR⟩ :=
    (hΩ_comp.image_of_continuousOn (continuous_norm.comp_continuousOn hcont_comp)).bddAbove
  have hbdd_below : BddBelow
      ((fun ν ↦ (P.atParam ν).pseudospectralAbscissa linearConstWeights ε) '' Ωsub) := by
    refine ⟨-R, ?_⟩; rintro _ ⟨ν, hν, rfl⟩
    have hunitν : IsUnit (P.atParam ν).M := by rw [P.atParam_M, hM_indep ν hν]; exact hM_unit
    obtain ⟨z₀, hz₀⟩ := nonempty_standardPseudospectrum (P.atParam ν).companionMatrix (le_refl 0)
    have hdet : ((P.atParam ν).companionMatrix -
        z₀ • (1 : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ)).det = 0 := by
      obtain ⟨Δ, hΔ, hdet⟩ := hz₀; rwa [norm_le_zero_iff.mp hΔ, add_zero] at hdet
    have hz₀_le : z₀.re ≤ (P.atParam ν).pseudospectralAbscissa linearConstWeights ε :=
      le_csSup ((Metric.isCompact_iff_isClosed_bounded.mpr
        ⟨(P.atParam ν).isClosed_svPseudospectrum _ _,
          (P.atParam ν).isBounded_svPseudospectrum_of_isUnit_M hn hunitν hε⟩).image
        Complex.continuous_re).bddAbove ⟨z₀, (P.atParam ν).eigenvalues_subset_svPseudospectrum hn
        linearConstWeights hε (((P.atParam ν).det_companionMatrix_sub_smul_eq_zero_iff
          hunitν z₀).mp hdet), rfl⟩
    have hnorm_z₀ : ‖z₀‖ ≤ R :=
      (norm_le_of_mem_standardPseudospectrum hz₀).trans (by simpa using hR ⟨ν, hν, rfl⟩)
    linarith [neg_abs_le z₀.re, Complex.abs_re_le_norm z₀]
  refine le_csInf (hΩ_ne.image _) ?_; rintro _ ⟨ν, hν, rfl⟩
  have hMν : (P.atParam ν).M = M₀ := hM_indep ν hν
  have hle_pt := (P.atParam ν).pseudospectralAbscissa_le_standardPseudospectralAbscissa
    hn (hMν ▸ hM_unit) hε
  rw [hMν] at hle_pt; exact (csInf_le hbdd_below ⟨ν, hν, rfl⟩).trans hle_pt

end PsaPolyVsStan

/-! ### Concrete `Fin 2` strict-gap witness (`ex_linearization` phenomenon) -/

section StrictGapWitness

/-- Concrete $2 \times 2$ damped quadratic matrix polynomial with unequal masses
`M = diag(1, 2)`, `C = diag(10, 20)`, `K = diag(1, 2)`. -/
def strictGapPoly : QuadraticMatrixPoly 2 where
  M := Matrix.diagonal ![(1 : ℂ), 2]
  C := Matrix.diagonal ![(10 : ℂ), 20]
  K := Matrix.diagonal ![(1 : ℂ), 2]

private lemma strictGapPoly_M_mul_diag :
    strictGapPoly.M * Matrix.diagonal ![(1 : ℂ), (1 / 2 : ℂ)] = 1 := by
  rw [strictGapPoly, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma strictGapPoly_M_inv :
    strictGapPoly.M⁻¹ = Matrix.diagonal ![(1 : ℂ), (1 / 2 : ℂ)] :=
  Matrix.inv_eq_right_inv strictGapPoly_M_mul_diag

theorem isUnit_strictGapPoly_M : IsUnit strictGapPoly.M :=
  ⟨⟨strictGapPoly.M, Matrix.diagonal ![(1 : ℂ), (1 / 2 : ℂ)], strictGapPoly_M_mul_diag, by
    rw [strictGapPoly, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩, rfl⟩

theorem norm_strictGapPoly_M_inv : ‖strictGapPoly.M⁻¹‖ = 1 := by
  rw [strictGapPoly_M_inv, Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num)
    (by simpa using norm_le_pi_norm ![(1 : ℂ), (1 / 2 : ℂ)] 0)

theorem strictGapPoly_abscissa_lt_zero :
    strictGapPoly.pseudospectralAbscissa linearConstWeights (1 / 2 : ℝ) < 0 := by
  have hne : (strictGapPoly.svPseudospectrum linearConstWeights (1 / 2)).Nonempty :=
    strictGapPoly.nonempty_svPseudospectrum_of_isUnit_M (by decide) isUnit_strictGapPoly_M _
      (by norm_num)
  have hbdd : Bornology.IsBounded (strictGapPoly.svPseudospectrum linearConstWeights (1 / 2)) :=
    strictGapPoly.isBounded_svPseudospectrum_of_isUnit_M (by decide) isUnit_strictGapPoly_M
      (by norm_num)
  obtain ⟨z, hz_mem, hz_re, _⟩ := strictGapPoly.exists_rightmost_mem_svPseudospectrum hne hbdd
  rw [← hz_re]; by_contra hge; push Not at hge
  obtain ⟨u, v, hu_norm, hv_norm, hPv, _⟩ :=
    exists_unit_singularVectors_minSingularValue (by decide : 0 < 2) le_rfl (strictGapPoly.eval z)
  set q : ℂ := z ^ 2 + 10 * z + 1
  have hPz_diag : strictGapPoly.eval z = Matrix.diagonal ![q, 2 * q] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [RectQuadraticMatrixPoly.eval_def, strictGapPoly, q] <;> ring
  have hPv_norm : ‖(strictGapPoly.eval z).toEuclideanLin v‖ ^ 2 =
      ‖q‖ ^ 2 * (‖v.ofLp 0‖ ^ 2 + 4 * ‖v.ofLp 1‖ ^ 2) := by
    rw [hPz_diag, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change ‖(Matrix.diagonal ![q, 2 * q] *ᵥ v.ofLp) 0‖ ^ 2 +
      ‖(Matrix.diagonal ![q, 2 * q] *ᵥ v.ofLp) 1‖ ^ 2 = _
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]; ring
  have hv_sq : ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 = 1 := by
    rw [← Fin.sum_univ_two fun i ↦ ‖v.ofLp i‖ ^ 2, ← EuclideanSpace.norm_sq_eq v, hv_norm, one_pow]
  have hσ_lb : ‖q‖ ^ 2 ≤ (strictGapPoly.eval z).minSingularValue ^ 2 := by
    have hP_eq : ‖(strictGapPoly.eval z).toEuclideanLin v‖ =
        (strictGapPoly.eval z).minSingularValue := by
      rw [hPv, norm_smul, hu_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (strictGapPoly.eval z).minSingularValue_nonneg]
    rw [← hP_eq, hPv_norm]; nlinarith [sq_nonneg ‖v.ofLp 1‖, sq_nonneg ‖q‖]
  have hq_lb : ‖z‖ ^ 2 + 1 ≤ ‖q‖ ^ 2 := by
    have hre : q.re = z.re * z.re - z.im * z.im + 10 * z.re + 1 := by simp [q, sq]
    have him : q.im = 2 * z.re * z.im + 10 * z.im := by simp [q, sq]; ring
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, hre, him]
    have hexp : (z.re * z.re - z.im * z.im + 10 * z.re + 1) ^ 2 +
        (2 * z.re * z.im + 10 * z.im) ^ 2 - (z.re * z.re + z.im * z.im + 1) = z.re ^ 4 +
        20 * z.re ^ 3 + 101 * z.re ^ 2 + 20 * z.re + 2 * z.re ^ 2 * z.im ^ 2 +
        20 * z.re * z.im ^ 2 + 97 * z.im ^ 2 + z.im ^ 4 := by ring
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, sq_nonneg (z.re * z.im)]
  have hpow := pow_le_pow_left₀ (strictGapPoly.eval z).minSingularValue_nonneg
    ((strictGapPoly.mem_svPseudospectrum_iff linearConstWeights (1 / 2) z).mp hz_mem) 2
  rw [mul_pow, linearConstWeights.scalingFun_sq, PerturbWeights.scalingSq_def] at hpow
  simp only [linearConstWeights_wm, linearConstWeights_wc, linearConstWeights_wk] at hpow
  linarith [sq_nonneg ‖z‖]

theorem strictGapPoly_companion_abscissa_pos :
    (1 / 10 : ℝ) ≤ standardPseudospectralAbscissa strictGapPoly.companionMatrix
      ((1 / 2 : ℝ) * ‖strictGapPoly.M⁻¹‖) := by
  have hz_mem : (1 / 10 : ℂ) ∈ standardPseudospectrum strictGapPoly.companionMatrix
      ((1 / 2 : ℝ) * ‖strictGapPoly.M⁻¹‖) := by
    let Δ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      Matrix.single ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) (201 / 1010 : ℂ)
    refine (mem_standardPseudospectrum_iff _ _ _).mpr ⟨Δ, ?_, ?_⟩
    · rw [Matrix.l2_opNorm_def, ← Matrix.l2OpNorm_def,
        Matrix.l2OpNorm_single ((1 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2))
          (201 / 1010 : ℂ), norm_strictGapPoly_M_inv, mul_one]
      norm_num
    · let u : Fin 2 × Fin 2 → ℂ :=
        fun p ↦ if p = (0, 0) then 1 else if p = (1, 0) then (-101 / 10 : ℂ) else 0
      refine Matrix.exists_mulVec_eq_zero_iff.mp
        ⟨u, fun hu0 ↦ by simpa [u] using congrFun hu0 (0, 0), ?_⟩
      have hMC : -strictGapPoly.M⁻¹ * strictGapPoly.C = Matrix.diagonal ![(-10 : ℂ), -10] := by
        rw [strictGapPoly_M_inv, strictGapPoly]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
      have hMK : -strictGapPoly.M⁻¹ * strictGapPoly.K = Matrix.diagonal ![(-1 : ℂ), -1] := by
        rw [strictGapPoly_M_inv, strictGapPoly]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
      ext ⟨a, i⟩; fin_cases a <;> fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
          QuadraticMatrixPoly.companionMatrix_def, hMC, hMK, Δ, u] <;> norm_num
  have hcomp : IsCompact (standardPseudospectrum strictGapPoly.companionMatrix
      ((1 / 2 : ℝ) * ‖strictGapPoly.M⁻¹‖)) := by
    rw [← standardPseudospectrum_companionMatrixFin_eq]
    exact isCompact_standardPseudospectrum (by decide : 0 < 2 * 2) strictGapPoly.companionMatrixFin
      (by rw [norm_strictGapPoly_M_inv]; norm_num)
  exact le_csSup (hcomp.image Complex.continuous_re).bddAbove ⟨(1 / 10 : ℂ), hz_mem, by norm_num⟩

/-- **Strict-gap witness (`ex_linearization` phenomenon)**: there exist `P : QuadraticMatrixPoly 2`
with `IsUnit P.M` and `0 < ε` such that `P.pseudospectralAbscissa linearConstWeights ε < 0 <
standardPseudospectralAbscissa P.companionMatrix (ε * ‖P.M⁻¹‖)`. -/
theorem exists_strict_gap_companionLinearization :
    ∃ (P : QuadraticMatrixPoly 2) (ε : ℝ), IsUnit P.M ∧ 0 < ε ∧
      P.pseudospectralAbscissa linearConstWeights ε < 0 ∧
      0 < standardPseudospectralAbscissa P.companionMatrix (ε * ‖P.M⁻¹‖) ∧
      P.pseudospectralAbscissa linearConstWeights ε <
        standardPseudospectralAbscissa P.companionMatrix (ε * ‖P.M⁻¹‖) :=
  ⟨strictGapPoly, 1 / 2, isUnit_strictGapPoly_M, by norm_num, strictGapPoly_abscissa_lt_zero,
    lt_of_lt_of_le (by norm_num) strictGapPoly_companion_abscissa_pos,
    strictGapPoly_abscissa_lt_zero.trans
      (lt_of_lt_of_le (by norm_num) strictGapPoly_companion_abscissa_pos)⟩

end StrictGapWitness
end Papers.arxiv_2409_04297
