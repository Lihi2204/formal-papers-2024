module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v3),
   https://arxiv.org/abs/2410.18254v3, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18254.LinearProgram
public import Papers.arxiv_2410_18254.TensorGeometry
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Tensor-Product Majorization Counterexamples and Partial Alignment

Counterexamples and partial-alignment majorization relations for bipartite tensor-product sums
from Mohammad A. Alhejji, "Refining Ky Fan's majorization relation with linear programming",
`arXiv:2410.18254v3` (2025), formalized under standard Lean axioms.

## Main declarations

- `ex41_B₁`, `ex41_B₂`, `ex41_C₁`, `ex41_C₂`, `ex41_lhs_sortedEigenvalues`,
  `ex41_rhs_sortedEigenvalues`, `ex41_not_isMatrixMajorizedBy`,
  `ex41_not_isMatrixMajorizedBy_reindex`: Hermitian counterexample showing that positive
  semidefiniteness cannot be dropped in bipartite tensor-product Ky Fan majorization.
- `isMatrixMajorizedBy_one_factor_aligned`, `isMatrixMajorizedBy_one_factor_aligned_reindex`:
  majorization `B₁^↓ ⊗ C₁ + B₂^↓ ⊗ C₂ ⪯ B₁^↓ ⊗ C₁^↓ + B₂^↓ ⊗ C₂^↓` for positive semidefinite
  `B₁, B₂` and Hermitian `C₁, C₂`.
- `ex51_e`, `ex51_B₁`, `ex51_B₂`, `ex51_C₂`, `posSemidef_ex51_B₁`, `posSemidef_ex51_B₂`,
  `posSemidef_ex51_C₂`, `ex51_rhs_opKyFanSum_two`, `ex51_lhs_opKyFanSum_two_ge`,
  `ex51_opKyFanSum_two_sub_lt`, `ex51_not_isMatrixMajorizedBy`,
  `ex51_not_isMatrixMajorizedBy_reindex`: positive semidefinite counterexample showing that
  aligning only the first tensor factor fails to majorize `B₁ ⊗ C₁ + B₂ ⊗ C₂`.

## Source correspondence

Corresponds to `main.tex` Sections 4 and 5 (`arXiv:2410.18254v3`):
- `ex: counter example with negative eigenvalues` (L544-547).
- Concluding remarks one-factor alignment relation (L826-829).
- `ex: counter example to one da` (L836-850).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

private lemma finProdFinEquiv_fin2 (i j : Fin 2) :
    (finProdFinEquiv (i, j) : Fin 4) = ![![0, 1], ![2, 3]] i j := by
  fin_cases i <;> fin_cases j <;> decide

/-! ### 1. Counterexample with Negative Eigenvalues -/

section CounterexampleNegative

/-- First `B` operator `B₁ = I₂` in the negative-eigenvalue counterexample. -/
def ex41_B₁ : Matrix (Fin 2) (Fin 2) ℂ := 1

/-- Second `B` operator `B₂ = -I₂` in the negative-eigenvalue counterexample. -/
def ex41_B₂ : Matrix (Fin 2) (Fin 2) ℂ := -1

/-- First `C` operator `C₁ = diag(1, 0)` in the negative-eigenvalue counterexample. -/
def ex41_C₁ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℝ) i : ℂ)

/-- Second `C` operator `C₂ = diag(0, 1)` in the negative-eigenvalue counterexample. -/
def ex41_C₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ ((![0, 1] : Fin 2 → ℝ) i : ℂ)

/-- `ex41_B₁` is Hermitian. -/
theorem isHermitian_ex41_B₁ : ex41_B₁.IsHermitian := Matrix.isHermitian_one

/-- `ex41_B₂` is Hermitian. -/
theorem isHermitian_ex41_B₂ : ex41_B₂.IsHermitian := Matrix.isHermitian_one.neg

/-- `ex41_C₁` is Hermitian. -/
theorem isHermitian_ex41_C₁ : ex41_C₁.IsHermitian := Matrix.isHermitian_diagonal_ofReal _

/-- `ex41_C₂` is Hermitian. -/
theorem isHermitian_ex41_C₂ : ex41_C₂.IsHermitian := Matrix.isHermitian_diagonal_ofReal _

/-- Alignment of `ex41_B₁` equals `1`. -/
theorem alignmentMap_ex41_B₁ : alignmentMap ex41_B₁ = 1 := by
  have h : ex41_B₁ = Matrix.diagonal fun i : Fin 2 ↦ ((![1, 1] : Fin 2 → ℝ) i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex41_B₁]
  rw [h, alignmentMap_diagonal_of_antitone fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp,
    ← h]
  rfl

/-- Alignment of `ex41_B₂` equals `-1`. -/
theorem alignmentMap_ex41_B₂ : alignmentMap ex41_B₂ = -1 := by
  have h : ex41_B₂ = Matrix.diagonal fun i : Fin 2 ↦ ((![-1, -1] : Fin 2 → ℝ) i : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex41_B₂]
  rw [h, alignmentMap_diagonal_of_antitone fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp,
    ← h]
  rfl

/-- Alignment of `ex41_C₁` fixes `ex41_C₁`. -/
theorem alignmentMap_ex41_C₁ : alignmentMap ex41_C₁ = ex41_C₁ :=
  alignmentMap_diagonal_of_antitone fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp_all

/-- Alignment of `ex41_C₂` equals `ex41_C₁`. -/
theorem alignmentMap_ex41_C₂ : alignmentMap ex41_C₂ = ex41_C₁ := by
  rw [alignmentMap_of_isHermitian isHermitian_ex41_C₂]
  have hspec : sortedEigenvalues isHermitian_ex41_C₂ = ![1, 0] := by
    refine sortedEigenvalues_eq_of_orthonormal_eigenvectors isHermitian_ex41_C₂
      ((EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.comp Fin.rev Fin.rev_injective)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) fun i ↦ ?_
    ext a; fin_cases i <;> fin_cases a <;>
      simp [ex41_C₂, EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal]
  rw [hspec]; rfl

/-- The aligned tensor-product sum vanishes identically on `Fin 2 × Fin 2` in the
negative-eigenvalue counterexample. -/
theorem ex41_aligned_sum_eq_zero :
    alignmentMap ex41_B₁ ⊗ₖ alignmentMap ex41_C₁ +
      alignmentMap ex41_B₂ ⊗ₖ alignmentMap ex41_C₂ = 0 := by
  rw [alignmentMap_ex41_B₁, alignmentMap_ex41_B₂, alignmentMap_ex41_C₁, alignmentMap_ex41_C₂]
  ext i j; simp

/-- The reindexed aligned tensor-product sum vanishes identically on `Fin 4` in the
negative-eigenvalue counterexample. -/
theorem ex41_aligned_sum_reindex_eq_zero :
    (alignmentMap ex41_B₁ ⊗ₖ alignmentMap ex41_C₁ +
      alignmentMap ex41_B₂ ⊗ₖ alignmentMap ex41_C₂).reindex
      finProdFinEquiv finProdFinEquiv = 0 := by
  rw [ex41_aligned_sum_eq_zero]; rfl

/-- The unaligned tensor-product sum has sorted eigenvalues `(1, 1, -1, -1)`. -/
theorem ex41_lhs_sortedEigenvalues
    (hL : ((ex41_B₁ ⊗ₖ ex41_C₁ + ex41_B₂ ⊗ₖ ex41_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian) :
    sortedEigenvalues hL = ![1, 1, -1, -1] := by
  let perm : Fin 4 → Fin 4 := ![0, 2, 1, 3]
  have hpinj : Function.Injective perm := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [perm]
  refine sortedEigenvalues_eq_of_orthonormal_eigenvectors (d := 4) hL
    ((EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.comp perm hpinj)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) fun i ↦ ?_
  have hdiag : ((ex41_B₁ ⊗ₖ ex41_C₁ + ex41_B₂ ⊗ₖ ex41_C₂).reindex
      finProdFinEquiv finProdFinEquiv : Matrix (Fin 4) (Fin 4) ℂ) =
      Matrix.diagonal ![(1 : ℂ), -1, 1, -1] := by
    ext a b
    rcases (finProdFinEquiv (m := 2) (n := 2)).surjective a with ⟨⟨a₁, a₂⟩, rfl⟩
    rcases (finProdFinEquiv (m := 2) (n := 2)).surjective b with ⟨⟨b₁, b₂⟩, rfl⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [finProdFinEquiv_fin2, finProdFinEquiv_fin2]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [ex41_B₁, ex41_B₂, ex41_C₁, ex41_C₂]
  change ((ex41_B₁ ⊗ₖ ex41_C₁ + ex41_B₂ ⊗ₖ ex41_C₂).reindex
      finProdFinEquiv finProdFinEquiv : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ _ = _
  rw [hdiag]; ext a; fin_cases i <;> fin_cases a <;>
    simp [perm, EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal]

/-- The aligned tensor-product sum has sorted eigenvalues `(0, 0, 0, 0)`. -/
theorem ex41_rhs_sortedEigenvalues
    (hR : ((alignmentMap ex41_B₁ ⊗ₖ alignmentMap ex41_C₁ +
      alignmentMap ex41_B₂ ⊗ₖ alignmentMap ex41_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian) :
    sortedEigenvalues hR = ![0, 0, 0, 0] := by
  refine sortedEigenvalues_eq_of_orthonormal_eigenvectors (d := 4) hR
    (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp) fun i ↦ by
    rw [ex41_aligned_sum_reindex_eq_zero]; ext a; fin_cases i <;> fin_cases a <;> simp

/-- Reindexed negative-eigenvalue counterexample on `Fin 4`: `B₁ ⊗ C₁ + B₂ ⊗ C₂` is not majorized
by `B₁^↓ ⊗ C₁^↓ + B₂^↓ ⊗ C₂^↓` when negative eigenvalues are permitted. -/
theorem ex41_not_isMatrixMajorizedBy_reindex :
    ¬ IsMatrixMajorizedBy
      ((ex41_B₁ ⊗ₖ ex41_C₁ + ex41_B₂ ⊗ₖ ex41_C₂).reindex finProdFinEquiv finProdFinEquiv)
      ((alignmentMap ex41_B₁ ⊗ₖ alignmentMap ex41_C₁ +
        alignmentMap ex41_B₂ ⊗ₖ alignmentMap ex41_C₂).reindex finProdFinEquiv finProdFinEquiv) := by
  have hL : ((ex41_B₁ ⊗ₖ ex41_C₁ + ex41_B₂ ⊗ₖ ex41_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian :=
    ((isHermitian_ex41_B₁.kronecker isHermitian_ex41_C₁).add
      (isHermitian_ex41_B₂.kronecker isHermitian_ex41_C₂)).submatrix _
  have hR : ((alignmentMap ex41_B₁ ⊗ₖ alignmentMap ex41_C₁ +
      alignmentMap ex41_B₂ ⊗ₖ alignmentMap ex41_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian := by
    rw [ex41_aligned_sum_reindex_eq_zero]; exact Matrix.isHermitian_zero
  rw [isMatrixMajorizedBy_iff_kyFanSum hL hR]
  rintro ⟨hk, _⟩; have h2 := hk 2 (by norm_num)
  rw [opKyFanSum_eq_sum_fin (by norm_num) hL, opKyFanSum_eq_sum_fin (by norm_num) hR,
    ex41_lhs_sortedEigenvalues hL, ex41_rhs_sortedEigenvalues hR] at h2
  simp [Fin.sum_univ_two] at h2; linarith

/-- Positive semidefiniteness cannot be dropped: `B₁ ⊗ C₁ + B₂ ⊗ C₂` is not majorized by
`B₁^↓ ⊗ C₁^↓ + B₂^↓ ⊗ C₂^↓` on `Fin 2 × Fin 2` when negative eigenvalues are permitted. -/
theorem ex41_not_isMatrixMajorizedBy :
    ¬ IsMatrixMajorizedBy
      (ex41_B₁ ⊗ₖ ex41_C₁ + ex41_B₂ ⊗ₖ ex41_C₂)
      (alignmentMap ex41_B₁ ⊗ₖ alignmentMap ex41_C₁ +
        alignmentMap ex41_B₂ ⊗ₖ alignmentMap ex41_C₂) := by
  rw [← isMatrixMajorizedBy_reindex_iff finProdFinEquiv]
  exact ex41_not_isMatrixMajorizedBy_reindex

end CounterexampleNegative

/-! ### 2. Majorization under Single-Factor Alignment on the Left -/

section OneFactorAlignedMajorization

/-- Block-diagonal combination of doubly stochastic matrices on `Fin dC` indexed by `Fin dB` is
doubly stochastic on `Fin (dB * dC)`. -/
private lemma blockDiag_mem_doublyStochastic {dB dC : ℕ}
    {D : Fin dB → Matrix (Fin dC) (Fin dC) ℝ}
    (hD : ∀ i : Fin dB, D i ∈ doublyStochastic ℝ (Fin dC)) :
    (Matrix.of (fun p q : Fin dB × Fin dC ↦
      if p.1 = q.1 then D p.1 p.2 q.2 else 0)).reindex
        finProdFinEquiv finProdFinEquiv ∈ doublyStochastic ℝ (Fin (dB * dC)) := by
  refine reindex_mem_doublyStochastic (mem_doublyStochastic.mpr ⟨?_, ?_, ?_⟩)
  · rintro ⟨i, j⟩ ⟨i', j'⟩; simp only [Matrix.of_apply]
    split_ifs
    · exact nonneg_of_mem_doublyStochastic (hD i)
    · exact le_rfl
  · ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, sum_row_of_mem_doublyStochastic (hD i)]
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · ext ⟨i, j⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.one_apply, one_mul,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, sum_col_of_mem_doublyStochastic (hD i)]
    · intro i' _ hi'; simp [hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Spectrum of `B₁^↓ ⊗ C₁ + B₂^↓ ⊗ C₂` equals the decreasing rearrangement of the spectra of its
diagonal blocks `λ_i(B₁) C₁ + λ_i(B₂) C₂`. -/
private lemma sortedEigenvalues_reindex_alignmentMap_kronecker_add {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian)
    (hSum : ((alignmentMap B₁ ⊗ₖ C₁ + alignmentMap B₂ ⊗ₖ C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian) :
    sortedEigenvalues hSum = TauCeti.decSort (fun t : Fin (dB * dC) ↦
      sortedEigenvalues
        ((isHermitian_real_smul hC₁ (sortedEigenvalues hB₁ (finProdFinEquiv.symm t).1)).add
          (isHermitian_real_smul hC₂ (sortedEigenvalues hB₂ (finProdFinEquiv.symm t).1)))
        (finProdFinEquiv.symm t).2) := by
  let hBlock : ∀ i : Fin dB,
      (sortedEigenvalues hB₁ i • C₁ + sortedEigenvalues hB₂ i • C₂).IsHermitian := fun i ↦
    (isHermitian_real_smul hC₁ _).add (isHermitian_real_smul hC₂ _)
  let V : ∀ i : Fin dB, SpectralFlag (hBlock i) := fun i ↦ SpectralFlag.canonical (hBlock i)
  let eB := EuclideanSpace.basisFun (Fin dB) ℂ
  let wProd : Fin dB × Fin dC → EuclideanSpace ℂ (Fin (dB * dC)) := fun p ↦
    vecKron (eB p.1) ((V p.1).vec p.2)
  have hwProd : Orthonormal ℂ wProd := by
    rw [orthonormal_iff_ite]; rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp only [wProd, inner_vecKron]
    by_cases hi : i₁ = i₂
    · subst hi
      have he1 : ⟪eB i₁, eB i₁⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp eB.orthonormal]; simp
      rw [he1, one_mul, orthonormal_iff_ite.mp (V i₁).orthonormal j₁ j₂]; simp
    · have he0 : ⟪eB i₁, eB i₂⟫_ℂ = 0 := by
        rw [orthonormal_iff_ite.mp eB.orthonormal, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      rw [he0, zero_mul]; simp [hi]
  have hw : Orthonormal ℂ (wProd ∘ finProdFinEquiv.symm) :=
    hwProd.comp _ finProdFinEquiv.symm.injective
  refine sortedEigenvalues_eq_decSort_of_orthonormal_eigenvectors hSum hw fun t ↦ ?_
  set i := (finProdFinEquiv.symm t).1; set j := (finProdFinEquiv.symm t).2
  let v : EuclideanSpace ℂ (Fin dC) := (V i).vec j
  have hv_eig : (sortedEigenvalues hB₁ i • C₁ + sortedEigenvalues hB₂ i • C₂) *ᵥ v.ofLp =
      (sortedEigenvalues (hBlock i) j : ℂ) • v.ofLp := (V i).mulVec_eq j
  have hadd : ((alignmentMap B₁ ⊗ₖ C₁ + alignmentMap B₂ ⊗ₖ C₂).reindex
      finProdFinEquiv finProdFinEquiv) =
      (alignmentMap B₁ ⊗ₖ C₁).reindex finProdFinEquiv finProdFinEquiv +
        (alignmentMap B₂ ⊗ₖ C₂).reindex finProdFinEquiv finProdFinEquiv := by ext a b; rfl
  have heB₁ := (alignmentSpectralFlag hB₁).mulVec_eq i
  have heB₂ := (alignmentSpectralFlag hB₂).mulVec_eq i
  simp only [alignmentSpectralFlag_vec, sortedEigenvalues_alignmentMap hB₁,
    sortedEigenvalues_alignmentMap hB₂] at heB₁ heB₂
  change ((alignmentMap B₁ ⊗ₖ C₁ + alignmentMap B₂ ⊗ₖ C₂).reindex
      finProdFinEquiv finProdFinEquiv) *ᵥ (vecKron (eB i) v).ofLp =
    (sortedEigenvalues (hBlock i) j : ℂ) • (vecKron (eB i) v).ofLp
  rw [hadd, Matrix.add_mulVec, mulVec_reindex_kronecker_vecKron (alignmentMap B₁) C₁ (eB i) v,
    mulVec_reindex_kronecker_vecKron (alignmentMap B₂) C₂ (eB i) v, heB₁, heB₂]
  have hvec :
      vecKron (WithLp.toLp 2 ((sortedEigenvalues hB₁ i : ℂ) • (eB i).ofLp))
        (WithLp.toLp 2 (C₁ *ᵥ v.ofLp)) +
      vecKron (WithLp.toLp 2 ((sortedEigenvalues hB₂ i : ℂ) • (eB i).ofLp))
        (WithLp.toLp 2 (C₂ *ᵥ v.ofLp)) =
      (sortedEigenvalues (hBlock i) j : ℂ) • vecKron (eB i) v := by
    have hsmul₁ : WithLp.toLp 2 ((sortedEigenvalues hB₁ i : ℂ) • (eB i).ofLp) =
        (sortedEigenvalues hB₁ i : ℂ) • eB i := rfl
    have hsmul₂ : WithLp.toLp 2 ((sortedEigenvalues hB₂ i : ℂ) • (eB i).ofLp) =
        (sortedEigenvalues hB₂ i : ℂ) • eB i := rfl
    rw [hsmul₁, hsmul₂, vecKron_smul_left, ← vecKron_smul_right,
      vecKron_smul_left, ← vecKron_smul_right, ← vecKron_add_right, ← vecKron_smul_right]
    congr 1; apply PiLp.ext; intro b
    have hb := congrFun hv_eig b
    simp only [Matrix.add_mulVec, Pi.add_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      Matrix.smul_mulVec, Pi.smul_apply] at hb
    exact hb
  ext a; exact congrArg (fun u : EuclideanSpace ℂ (Fin (dB * dC)) ↦ u.ofLp a) hvec

/-- Reindexed partial-alignment majorization on `Fin (dB * dC)`:
`B₁^↓ ⊗ C₁ + B₂^↓ ⊗ C₂ ⪯ B₁^↓ ⊗ C₁^↓ + B₂^↓ ⊗ C₂^↓` for positive semidefinite `B₁, B₂` and
Hermitian `C₁, C₂`. -/
theorem isMatrixMajorizedBy_one_factor_aligned_reindex {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian) :
    IsMatrixMajorizedBy
      ((alignmentMap B₁ ⊗ₖ C₁ + alignmentMap B₂ ⊗ₖ C₂).reindex finProdFinEquiv finProdFinEquiv)
      ((alignmentMap B₁ ⊗ₖ alignmentMap C₁ + alignmentMap B₂ ⊗ₖ alignmentMap C₂).reindex
        finProdFinEquiv finProdFinEquiv) := by
  have hL : ((alignmentMap B₁ ⊗ₖ C₁ + alignmentMap B₂ ⊗ₖ C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian :=
    (((isHermitian_alignmentMap B₁).kronecker hC₁).add
      ((isHermitian_alignmentMap B₂).kronecker hC₂)).submatrix _
  have hR : ((alignmentMap B₁ ⊗ₖ alignmentMap C₁ + alignmentMap B₂ ⊗ₖ alignmentMap C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian :=
    (((isHermitian_alignmentMap B₁).kronecker (isHermitian_alignmentMap C₁)).add
      ((isHermitian_alignmentMap B₂).kronecker (isHermitian_alignmentMap C₂))).submatrix _
  rw [isMatrixMajorizedBy_iff_of_isHermitian hL hR,
    sortedEigenvalues_reindex_alignmentMap_kronecker_add hB₁.isHermitian hB₂.isHermitian hC₁ hC₂ hL,
    sortedEigenvalues_reindex_alignmentMap_kronecker_add hB₁.isHermitian hB₂.isHermitian
      (isHermitian_alignmentMap C₁) (isHermitian_alignmentMap C₂) hR]
  let hM : ∀ i : Fin dB,
      (sortedEigenvalues hB₁.isHermitian i • C₁ +
        sortedEigenvalues hB₂.isHermitian i • C₂).IsHermitian := fun i ↦
    (isHermitian_real_smul hC₁ _).add (isHermitian_real_smul hC₂ _)
  let hN : ∀ i : Fin dB,
      (sortedEigenvalues hB₁.isHermitian i • alignmentMap C₁ +
        sortedEigenvalues hB₂.isHermitian i • alignmentMap C₂).IsHermitian := fun i ↦
    (isHermitian_real_smul (isHermitian_alignmentMap C₁) _).add
      (isHermitian_real_smul (isHermitian_alignmentMap C₂) _)
  have hblk : ∀ i : Fin dB, ∃ D ∈ doublyStochastic ℝ (Fin dC),
      sortedEigenvalues (hM i) = D *ᵥ sortedEigenvalues (hN i) := fun i ↦
    TauCeti.majorizedBy_iff_exists_doublyStochastic.mp <|
      (isMatrixMajorizedBy_iff_of_isHermitian (hM i) (hN i)).mp <|
        kyFan_majorization_conic hC₁ hC₂
          (sortedEigenvalues_nonneg_of_posSemidef hB₁ i)
          (sortedEigenvalues_nonneg_of_posSemidef hB₂ i)
  choose D hD_ds hD_eq using hblk
  let μM : Fin (dB * dC) → ℝ := fun t ↦
    sortedEigenvalues (hM (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  let μN : Fin (dB * dC) → ℝ := fun t ↦
    sortedEigenvalues (hN (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  have hmaj : TauCeti.MajorizedBy μM μN := by
    rw [TauCeti.majorizedBy_iff_exists_doublyStochastic]
    refine ⟨(Matrix.of fun p q : Fin dB × Fin dC ↦
      if p.1 = q.1 then D p.1 p.2 q.2 else 0).reindex finProdFinEquiv finProdFinEquiv,
      blockDiag_mem_doublyStochastic hD_ds, ?_⟩
    ext t
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, μM, μN]
    rw [← finProdFinEquiv.sum_comp (fun s : Fin (dB * dC) ↦
      (if (finProdFinEquiv.symm t).1 = (finProdFinEquiv.symm s).1 then
        D (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 (finProdFinEquiv.symm s).2
      else 0) * sortedEigenvalues (hN (finProdFinEquiv.symm s).1) (finProdFinEquiv.symm s).2)]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm t).1]
    · simp only [↓reduceIte]
      exact congrFun (hD_eq (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi', zero_mul]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  obtain ⟨σM, hσM⟩ := TauCeti.exists_perm_decSort μM
  obtain ⟨σN, hσN⟩ := TauCeti.exists_perm_decSort μN
  change TauCeti.MajorizedBy (TauCeti.decSort μM) (TauCeti.decSort μN)
  rw [hσM, hσN]; exact (hmaj.comp_perm_left σM).comp_perm_right σN

/-- Partial-alignment majorization `B₁^↓ ⊗ C₁ + B₂^↓ ⊗ C₂ ⪯ B₁^↓ ⊗ C₁^↓ + B₂^↓ ⊗ C₂^↓` on
`Fin dB × Fin dC` for positive semidefinite `B₁, B₂` and Hermitian `C₁, C₂`. -/
theorem isMatrixMajorizedBy_one_factor_aligned {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef)
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian) :
    IsMatrixMajorizedBy
      (alignmentMap B₁ ⊗ₖ C₁ + alignmentMap B₂ ⊗ₖ C₂)
      (alignmentMap B₁ ⊗ₖ alignmentMap C₁ + alignmentMap B₂ ⊗ₖ alignmentMap C₂) :=
  (isMatrixMajorizedBy_reindex_iff finProdFinEquiv _ _).mp
    (isMatrixMajorizedBy_one_factor_aligned_reindex hB₁ hB₂ hC₁ hC₂)

end OneFactorAlignedMajorization

/-! ### 3. Counterexample to Single-Factor Alignment -/

section CounterexampleOneFactor

/-- Inner product of real vectors embedded into `EuclideanSpace ℂ (Fin d)`. -/
private lemma inner_toLp_ofReal {d : ℕ} (u v : Fin d → ℝ) :
    ⟪(WithLp.toLp 2 fun k : Fin d ↦ (u k : ℂ)),
      (WithLp.toLp 2 fun k : Fin d ↦ (v k : ℂ))⟫_ℂ =
      ((∑ k : Fin d, u k * v k : ℝ) : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Sorted eigenvalues of `-A` reverse and negate `sortedEigenvalues hA`. -/
private lemma sortedEigenvalues_neg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    sortedEigenvalues hA.neg = fun i : Fin d ↦ -sortedEigenvalues hA (Fin.rev i) := by
  let V := SpectralFlag.canonical hA
  refine sortedEigenvalues_eq_of_orthonormal_eigenvectors hA.neg
    (V.orthonormal.comp Fin.rev Fin.rev_injective)
    (fun a b hab ↦ neg_le_neg (sortedEigenvalues_antitone hA (Fin.rev_anti hab))) fun i ↦ ?_
  simp [Matrix.neg_mulVec, V.mulVec_eq (Fin.rev i)]

/-- Ky Fan trace bound for an orthonormal family indexed by `Fin m`. -/
private lemma sum_re_inner_le_opKyFanSum {d m : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {u : Fin m → EuclideanSpace ℂ (Fin d)} (hu : Orthonormal ℂ u) :
    ∑ j : Fin m, RCLike.re ⟪A.toEuclideanLin (u j), u j⟫_ℂ ≤ opKyFanSum m hA := by
  have hle :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).sum_re_inner_apply_self_le_sum_eigenvalues
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)) hu
  refine hle.trans_eq ?_
  rw [opKyFanSum_def]; congr 1; ext j; simp

/-- Superposition unit vector `e = (1 / √2) (q₀ + q₁)` in `ℂ²`. -/
def ex51_e : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun _ : Fin 2 ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- First operator `B₁ = C₁ = e e^*` in the single-factor alignment counterexample. -/
def ex51_B₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.pureStateDensity ex51_e

/-- Second `B` operator `B₂ = diag(2, 1)` in the single-factor alignment counterexample. -/
def ex51_B₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ ((![2, 1] : Fin 2 → ℝ) i : ℂ)

/-- Second `C` operator `C₂ = diag(1, 0)` in the single-factor alignment counterexample. -/
def ex51_C₂ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℝ) i : ℂ)

/-- Every entry of `ex51_B₁` equals `1 / 2`. -/
@[simp]
theorem ex51_B₁_apply (i j : Fin 2) : ex51_B₁ i j = (1 / 2 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) * (Real.sqrt 2 : ℝ)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsqC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, hsq]; norm_num
  simpa [ex51_B₁, ex51_e, Matrix.pureStateDensity_apply, Complex.star_def,
    Complex.conj_ofReal] using hsqC

/-- `ex51_B₁` is Hermitian. -/
theorem isHermitian_ex51_B₁ : ex51_B₁.IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply]

/-- `ex51_B₂` is Hermitian. -/
theorem isHermitian_ex51_B₂ : ex51_B₂.IsHermitian := Matrix.isHermitian_diagonal_ofReal _

/-- `ex51_C₂` is Hermitian. -/
theorem isHermitian_ex51_C₂ : ex51_C₂.IsHermitian := Matrix.isHermitian_diagonal_ofReal _

/-- `ex51_B₁` is positive semidefinite. -/
theorem posSemidef_ex51_B₁ : ex51_B₁.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_ex51_B₁, fun x ↦ ?_⟩
  have hdot : star x ⬝ᵥ (ex51_B₁ *ᵥ x) =
      ((1 / 2 : ℝ) : ℂ) * (star (x 0 + x 1) * (x 0 + x 1)) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, ex51_B₁_apply,
      star_add]
    push_cast; ring
  rw [hdot]
  exact mul_nonneg (RCLike.ofReal_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (star_mul_self_nonneg (x 0 + x 1))

/-- `ex51_B₂` is positive semidefinite. -/
theorem posSemidef_ex51_B₂ : ex51_B₂.PosSemidef := by
  rw [ex51_B₂, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num)

/-- `ex51_C₂` is positive semidefinite. -/
theorem posSemidef_ex51_C₂ : ex51_C₂.PosSemidef := by
  rw [ex51_C₂, Matrix.posSemidef_diagonal_iff]
  intro i; fin_cases i <;> exact RCLike.ofReal_nonneg.mpr (by norm_num)

/-- Alignment of `ex51_B₁` equals `diag(1, 0)`. -/
theorem alignmentMap_ex51_B₁ :
    alignmentMap ex51_B₁ = Matrix.diagonal fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℝ) i : ℂ) := by
  rw [alignmentMap_of_isHermitian isHermitian_ex51_B₁]
  let r2 : ℝ := (Real.sqrt 2)⁻¹
  have hr2 : r2 ^ 2 = 1 / 2 := by
    dsimp [r2]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let u₀ : Fin 2 → ℝ := ![r2, r2]
  let u₁ : Fin 2 → ℝ := ![r2, -r2]
  let U2 : Fin 2 → Fin 2 → ℝ := ![u₀, u₁]
  let v : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i ↦ WithLp.toLp 2 fun k ↦ (U2 i k : ℂ)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]; intro i j; rw [inner_toLp_ofReal]
    fin_cases i <;> fin_cases j <;>
      simp [U2, u₀, u₁, Fin.sum_univ_two] <;> norm_cast <;> ring_nf <;> linarith
  have hspec : sortedEigenvalues isHermitian_ex51_B₁ = ![1, 0] := by
    refine sortedEigenvalues_eq_of_orthonormal_eigenvectors isHermitian_ex51_B₁ hv
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all) fun i ↦ ?_
    ext a; fin_cases i <;> fin_cases a <;>
      simp [v, U2, u₀, u₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ex51_B₁_apply] <;> ring
  rw [hspec]

/-- Alignment of `ex51_B₂` fixes `ex51_B₂`. -/
theorem alignmentMap_ex51_B₂ : alignmentMap ex51_B₂ = ex51_B₂ :=
  alignmentMap_diagonal_of_antitone fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp_all

/-- Exact value `s₂(B₁^↓ ⊗ C₁ + B₂^↓ ⊗ C₂) = (5 + √5) / 2` in the single-factor counterexample.
-/
theorem ex51_rhs_opKyFanSum_two
    (hR : ((alignmentMap ex51_B₁ ⊗ₖ ex51_B₁ + alignmentMap ex51_B₂ ⊗ₖ ex51_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian) :
    opKyFanSum 2 hR = (5 + Real.sqrt 5) / 2 := by
  let N : Matrix (Fin 4) (Fin 4) ℂ :=
    (alignmentMap ex51_B₁ ⊗ₖ ex51_B₁ + alignmentMap ex51_B₂ ⊗ₖ ex51_C₂).reindex
      finProdFinEquiv finProdFinEquiv
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let a : ℝ := Real.sqrt 5 - 2
  have hc_pos : 0 < 10 - 4 * Real.sqrt 5 := by
    have : (4 * Real.sqrt 5) ^ 2 < 10 ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 5]
  let c : ℝ := Real.sqrt (10 - 4 * Real.sqrt 5)
  have hcsq : c ^ 2 = 10 - 4 * Real.sqrt 5 := Real.sq_sqrt (le_of_lt hc_pos)
  have hcne : c ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc_pos)
  have hnorm_sum : c⁻¹ * c⁻¹ + (a * c⁻¹) * (a * c⁻¹) = 1 := by
    have ha_sq : 1 + a ^ 2 = c ^ 2 := by rw [hcsq]; dsimp [a]; nlinarith
    calc c⁻¹ * c⁻¹ + (a * c⁻¹) * (a * c⁻¹) = (1 + a ^ 2) / c ^ 2 := by ring
      _ = 1 := by rw [ha_sq, div_self (pow_ne_zero 2 hcne)]
  have ha₁ : ((1 / 2 : ℝ) + (1 / 2) * a) * c⁻¹ = (3 + Real.sqrt 5) / 2 * a * c⁻¹ :=
    congrArg (· * c⁻¹) (by dsimp [a]; nlinarith)
  have ha₂ : ((5 / 2 : ℝ) * (-a) + 1 / 2) * c⁻¹ = (3 - Real.sqrt 5) / 2 * (-a) * c⁻¹ :=
    congrArg (· * c⁻¹) (by dsimp [a]; nlinarith)
  let r₀ : Fin 4 → ℝ := ![c⁻¹, a * c⁻¹, 0, 0]
  let r₁ : Fin 4 → ℝ := ![0, 0, 1, 0]
  let r₂ : Fin 4 → ℝ := ![-a * c⁻¹, c⁻¹, 0, 0]
  let r₃ : Fin 4 → ℝ := ![0, 0, 0, 1]
  let Rvec : Fin 4 → (Fin 4 → ℝ) := ![r₀, r₁, r₂, r₃]
  let w : Fin 4 → EuclideanSpace ℂ (Fin 4) := fun i ↦ WithLp.toLp 2 (fun k ↦ (Rvec i k : ℂ))
  let μ : Fin 4 → ℝ := ![(3 + Real.sqrt 5) / 2, 1, (3 - Real.sqrt 5) / 2, 0]
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro i j; rw [inner_toLp_ofReal]
    fin_cases i <;> fin_cases j <;>
      simp [Rvec, r₀, r₁, r₂, r₃, Fin.sum_univ_four] <;> norm_cast <;> linarith
  have hM : ∀ i j : Fin 4, N i j =
      ((![![(5 / 2 : ℝ), 1 / 2, 0, 0], ![(1 / 2 : ℝ), 1 / 2, 0, 0],
        ![0, 0, 1, 0], ![0, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) i j : ℂ) := by
    intro x y
    rcases (finProdFinEquiv (m := 2) (n := 2)).surjective x with ⟨⟨x₁, x₂⟩, rfl⟩
    rcases (finProdFinEquiv (m := 2) (n := 2)).surjective y with ⟨⟨y₁, y₂⟩, rfl⟩
    simp only [N, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [alignmentMap_ex51_B₁, alignmentMap_ex51_B₂, finProdFinEquiv_fin2, finProdFinEquiv_fin2]
    (fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
      simp [ex51_B₁_apply, ex51_B₂, ex51_C₂]); norm_num
  have hspec : sortedEigenvalues (d := 4) hR = μ := by
    refine sortedEigenvalues_eq_of_orthonormal_eigenvectors (d := 4) hR hw_orth
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [μ] <;> linarith) fun i ↦ ?_
    change N *ᵥ (w i).ofLp = (μ i : ℂ) • (w i).ofLp
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hM, w, Pi.smul_apply, smul_eq_mul]
    norm_cast
    fin_cases i <;> fin_cases k <;>
      simp [Rvec, r₀, r₁, r₂, r₃, μ] <;> ring_nf at ha₁ ha₂ ⊢ <;> dsimp [a] at ha₁ ha₂ ⊢ <;>
      linarith
  rw [opKyFanSum_eq_sum_fin (d := 4) (by norm_num) hR, hspec, Fin.sum_univ_two]
  simp only [μ, Fin.castLE_zero, Matrix.cons_val_zero]
  change (3 + Real.sqrt 5) / 2 + 1 = (5 + Real.sqrt 5) / 2; ring

/-- Lower bound `543 / 148 ≤ s₂(B₁ ⊗ C₁ + B₂ ⊗ C₂)` in the single-factor counterexample. -/
theorem ex51_lhs_opKyFanSum_two_ge
    (hL : ((ex51_B₁ ⊗ₖ ex51_B₁ + ex51_B₂ ⊗ₖ ex51_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian) :
    (543 / 148 : ℝ) ≤ opKyFanSum 2 hL := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    (ex51_B₁ ⊗ₖ ex51_B₁ + ex51_B₂ ⊗ₖ ex51_C₂).reindex finProdFinEquiv finProdFinEquiv
  let M_r : Fin 4 → Fin 4 → ℝ := fun i j ↦ (1 / 4 : ℝ) + if i = j then (![2, 0, 1, 0] i) else 0
  have hMentry : ∀ i j : Fin 4, M i j = (M_r i j : ℂ) := fun x y ↦ by
    rcases (finProdFinEquiv (m := 2) (n := 2)).surjective x with ⟨⟨x₁, x₂⟩, rfl⟩
    rcases (finProdFinEquiv (m := 2) (n := 2)).surjective y with ⟨⟨y₁, y₂⟩, rfl⟩
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [finProdFinEquiv_fin2, finProdFinEquiv_fin2]
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
      simp [M_r, ex51_B₁_apply, ex51_B₂, ex51_C₂] <;> norm_num
  have htr : RCLike.re M.trace = 4 := by
    simp [Matrix.trace, Matrix.diag, hMentry, Fin.sum_univ_four, M_r]; norm_num
  let r37 : ℝ := (Real.sqrt 37)⁻¹; let r2 : ℝ := (Real.sqrt 2)⁻¹
  have hr37 : r37 ^ 2 = 1 / 37 := by
    dsimp [r37]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 37)]; norm_num
  have hr2 : r2 ^ 2 = 1 / 2 := by
    dsimp [r2]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let v₂ : Fin 4 → ℝ := ![r37, -4 * r37, 2 * r37, -4 * r37]
  let v₃ : Fin 4 → ℝ := ![0, r2, 0, -r2]
  let U2 : Fin 2 → Fin 4 → ℝ := ![v₂, v₃]
  let u : Fin 2 → EuclideanSpace ℂ (Fin 4) := fun i ↦ WithLp.toLp 2 fun k ↦ (U2 i k : ℂ)
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]; intro i j; rw [inner_toLp_ofReal]
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte] <;> norm_cast <;>
      simp [U2, v₂, v₃, Fin.sum_univ_four] <;> ring_nf <;> linarith
  have hquad : ∀ v : Fin 4 → ℝ,
      RCLike.re ⟪M.toEuclideanLin (WithLp.toLp 2 fun k ↦ (v k : ℂ)),
        WithLp.toLp 2 fun k ↦ (v k : ℂ)⟫_ℂ =
      ∑ i : Fin 4, (∑ j : Fin 4, M_r i j * v j) * v i := fun v ↦ by
    have hmul : M.toEuclideanLin (WithLp.toLp 2 fun k ↦ (v k : ℂ)) =
        WithLp.toLp 2 fun i ↦ ((∑ j : Fin 4, M_r i j * v j : ℝ) : ℂ) := by
      apply PiLp.ext; intro i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hMentry]
    rw [hmul, inner_toLp_ofReal]; simp
  have hquad₂ : RCLike.re ⟪M.toEuclideanLin (u 0), u 0⟫_ℂ = 49 / 148 := by
    change RCLike.re ⟪M.toEuclideanLin (WithLp.toLp 2 fun k ↦ (v₂ k : ℂ)),
      WithLp.toLp 2 fun k ↦ (v₂ k : ℂ)⟫_ℂ = 49 / 148
    rw [hquad v₂]; simp [Fin.sum_univ_four, M_r, v₂]; ring_nf; linarith
  have hquad₃ : RCLike.re ⟪M.toEuclideanLin (u 1), u 1⟫_ℂ = 0 := by
    change RCLike.re ⟪M.toEuclideanLin (WithLp.toLp 2 fun k ↦ (v₃ k : ℂ)),
      WithLp.toLp 2 fun k ↦ (v₃ k : ℂ)⟫_ℂ = 0
    rw [hquad v₃]; simp [Fin.sum_univ_four, M_r, v₃]
  have hneg_sum : opKyFanSum (d := 4) 2 hL.neg = opKyFanSum (d := 4) 2 hL - 4 := by
    rw [opKyFanSum_eq_sum_fin (d := 4) (by norm_num) hL.neg, sortedEigenvalues_neg (d := 4) hL,
      Fin.sum_univ_two, opKyFanSum_eq_sum_fin (d := 4) (by norm_num) hL, Fin.sum_univ_two]
    have hall := sum_sortedEigenvalues_eq_re_trace (d := 4) hL
    rw [Fin.sum_univ_four, htr] at hall
    change -sortedEigenvalues (d := 4) hL 3 + -sortedEigenvalues (d := 4) hL 2 =
      sortedEigenvalues (d := 4) hL 0 + sortedEigenvalues (d := 4) hL 1 - 4
    linarith
  have hky := sum_re_inner_le_opKyFanSum (d := 4) hL.neg hu_orth
  simp only [Fin.sum_univ_two, map_neg, LinearMap.neg_apply, inner_neg_left] at hky
  change -RCLike.re ⟪M.toEuclideanLin (u 0), u 0⟫_ℂ +
    -RCLike.re ⟪M.toEuclideanLin (u 1), u 1⟫_ℂ ≤ opKyFanSum (d := 4) 2 hL.neg at hky
  rw [hquad₂, hquad₃, hneg_sum] at hky; linarith

/-- Strict spectral gap `s₂(B₁^↓ ⊗ C₁ + B₂^↓ ⊗ C₂) - s₂(B₁ ⊗ C₁ + B₂ ⊗ C₂) < -0.05`. -/
theorem ex51_opKyFanSum_two_sub_lt
    (hL : ((ex51_B₁ ⊗ₖ ex51_B₁ + ex51_B₂ ⊗ₖ ex51_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian)
    (hR : ((alignmentMap ex51_B₁ ⊗ₖ ex51_B₁ + alignmentMap ex51_B₂ ⊗ₖ ex51_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian) :
    opKyFanSum 2 hR - opKyFanSum 2 hL < -(1 / 20 : ℝ) := by
  have hRval := ex51_rhs_opKyFanSum_two hR
  have hLge := ex51_lhs_opKyFanSum_two_ge hL
  have hsqrt5 : Real.sqrt 5 < 414 / 185 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-- Reindexed single-factor alignment counterexample on `Fin 4`: aligning only the first tensor
factor fails to produce majorization in general. -/
theorem ex51_not_isMatrixMajorizedBy_reindex :
    ¬ IsMatrixMajorizedBy
      ((ex51_B₁ ⊗ₖ ex51_B₁ + ex51_B₂ ⊗ₖ ex51_C₂).reindex finProdFinEquiv finProdFinEquiv)
      ((alignmentMap ex51_B₁ ⊗ₖ ex51_B₁ + alignmentMap ex51_B₂ ⊗ₖ ex51_C₂).reindex
        finProdFinEquiv finProdFinEquiv) := by
  have hL : ((ex51_B₁ ⊗ₖ ex51_B₁ + ex51_B₂ ⊗ₖ ex51_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian :=
    ((isHermitian_ex51_B₁.kronecker isHermitian_ex51_B₁).add
      (isHermitian_ex51_B₂.kronecker isHermitian_ex51_C₂)).submatrix _
  have hR : ((alignmentMap ex51_B₁ ⊗ₖ ex51_B₁ + alignmentMap ex51_B₂ ⊗ₖ ex51_C₂).reindex
      finProdFinEquiv finProdFinEquiv).IsHermitian :=
    (((isHermitian_alignmentMap ex51_B₁).kronecker isHermitian_ex51_B₁).add
      ((isHermitian_alignmentMap ex51_B₂).kronecker isHermitian_ex51_C₂)).submatrix _
  rw [isMatrixMajorizedBy_iff_kyFanSum hL hR]
  rintro ⟨hk, _⟩; have h2 := hk 2 (by norm_num)
  have hgap := ex51_opKyFanSum_two_sub_lt hL hR; linarith

/-- Aligning only the first tensor factor fails to produce majorization on `Fin 2 × Fin 2` even
when all factors are positive semidefinite. -/
theorem ex51_not_isMatrixMajorizedBy :
    ¬ IsMatrixMajorizedBy
      (ex51_B₁ ⊗ₖ ex51_B₁ + ex51_B₂ ⊗ₖ ex51_C₂)
      (alignmentMap ex51_B₁ ⊗ₖ ex51_B₁ + alignmentMap ex51_B₂ ⊗ₖ ex51_C₂) := by
  rw [← isMatrixMajorizedBy_reindex_iff finProdFinEquiv]
  exact ex51_not_isMatrixMajorizedBy_reindex

end CounterexampleOneFactor

end Papers.arxiv_2410_18254
