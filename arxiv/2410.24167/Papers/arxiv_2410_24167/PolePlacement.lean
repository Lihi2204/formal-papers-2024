module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bosso, Marco Borghesi, Andrea
   Iannelli, Giuseppe Notarstefano, Andrew R. Teel, "Derivative-Free Data-Driven Control of
   Continuous-Time Linear Time-Invariant Systems", arXiv:2410.24167,
   https://arxiv.org/abs/2410.24167. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.Cyclic
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import PaperLib.LinearAlgebra.Charpoly.Cyclic
import PaperLib.LinearAlgebra.Charpoly.Minpoly
import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Cyclic Similarity for Separable Spectra and SISO Pole Placement over Fields

Reusable linear-algebraic and control-theoretic infrastructure over an arbitrary field `K`
supporting the single-input single-output (SISO) non-minimal observer realization
(`\label{lemma:Pi}` and Section `\label{sec:output_feedback}` of `arXiv:2410.24167`):

1. **Separable characteristic polynomials and cyclic similarity**: every endomorphism with
   separable characteristic polynomial on a finite-dimensional `K`-vector space is cyclic
   (`isCyclicEnd_of_separable_charpoly`), and any two square matrices over `K` sharing a separable
   characteristic polynomial are similar (`exists_conj_eq_of_charpoly_eq_of_separable`).
2. **SISO controllability and Krylov surjectivity**: for a controllable single-input pair `(A, b)`
   over `K`, the Krylov polynomial evaluation `p ↦ p(A) *ᵥ b` is surjective
   (`surjective_aeval_mulVec_of_isControllable`), and the single-input controllability matrix
   `Matrix.controllabilityVectorMatrix A b` has full rank and invertible determinant
   (`controllabilityVectorMatrix_rank_eq_of_isControllable`,
   `controllabilityVectorMatrix_bijective_mulVec_of_isControllable`,
   `controllabilityVectorMatrix_isUnit_of_isControllable`).
3. **SISO pole placement and observer duality**: via the controller-form similarity transform built
   from the last row of the inverse controllability matrix, every controllable pair `(A, b)` admits
   a state-feedback vector `k` assigning any prescribed monic degree-`n` characteristic polynomial
   `(A + Matrix.vecMulVec b k).charpoly = p` (`exists_add_vecMulVec_charpoly_eq_of_isControllable`),
   and by transpose duality every observable pair `(A, cᵀ)` admits an output-injection vector `L`
   with `(A - Matrix.vecMulVec L c).charpoly = p`
   (`exists_sub_vecMulVec_charpoly_eq_of_isObservable`).

## Main declarations

- `Papers.arxiv_2410_24167.isCyclicEnd_of_separable_charpoly`
- `Papers.arxiv_2410_24167.exists_conj_eq_of_charpoly_eq_of_separable`
- `Papers.arxiv_2410_24167.surjective_aeval_mulVec_of_isControllable`
- `Papers.arxiv_2410_24167.controllabilityVectorMatrix_rank_eq_of_isControllable`
- `Papers.arxiv_2410_24167.controllabilityVectorMatrix_bijective_mulVec_of_isControllable`
- `Papers.arxiv_2410_24167.controllabilityVectorMatrix_isUnit_of_isControllable`
- `Papers.arxiv_2410_24167.exists_add_vecMulVec_charpoly_eq_of_isControllable`
- `Papers.arxiv_2410_24167.exists_sub_vecMulVec_charpoly_eq_of_isObservable`

## Source correspondence

- Supports `\label{lemma:Pi}` and Section `\label{sec:output_feedback}` in
  `arxiv_continuous_time_data_driven.tex`, formalized in Lean with
  standard axioms.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Polynomial

namespace Papers.arxiv_2410_24167

/-! ### 1. Separable characteristic polynomial and cyclic similarity -/

section CyclicSimilarity

/-- Over any field `K`, an endomorphism of a finite-dimensional `K`-vector space with a separable
characteristic polynomial is cyclic. -/
theorem isCyclicEnd_of_separable_charpoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {u : Module.End K V} (hu : u.charpoly.Separable) :
    Module.End.IsCyclicEnd u :=
  (Module.End.isSemisimple_and_isCyclicEnd_of_separable_charpoly hu).2

/-- Over any field `K`, two `n × n` matrices with the same separable characteristic polynomial are
similar: there exists `H` with `IsUnit H.det` such that `H * M₂ * H⁻¹ = M₁`. -/
theorem exists_conj_eq_of_charpoly_eq_of_separable {K : Type*} [Field K] {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) K} (hchar : M₁.charpoly = M₂.charpoly)
    (hsep : M₁.charpoly.Separable) :
    ∃ H : Matrix (Fin n) (Fin n) K, IsUnit H.det ∧ H * M₂ * H⁻¹ = M₁ := by
  have hcyc₁ : Module.End.IsCyclicEnd M₁.mulVecLin :=
    isCyclicEnd_of_separable_charpoly (by simpa [Matrix.charpoly_mulVecLin] using hsep)
  have hcyc₂ : Module.End.IsCyclicEnd M₂.mulVecLin :=
    isCyclicEnd_of_separable_charpoly (by simpa [Matrix.charpoly_mulVecLin, hchar] using hsep)
  have hchar_lin : M₂.mulVecLin.charpoly = M₁.mulVecLin.charpoly := by
    simp [Matrix.charpoly_mulVecLin, hchar]
  obtain ⟨e, he⟩ := (Module.End.exists_conj_eq_iff_charpoly_eq hcyc₂ hcyc₁).mpr hchar_lin
  let H : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.toLinearMap
  let H' : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hHH' : H * H' = 1 := by
    dsimp [H, H']
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  refine ⟨H, Matrix.isUnit_det_of_right_inverse hHH', ?_⟩
  have hinv : H⁻¹ = H' := Matrix.inv_eq_right_inv hHH'
  have hmat := congrArg LinearMap.toMatrix' he
  have hconj : LinearMap.toMatrix' (e.conj M₂.mulVecLin) = H * M₂ * H' := by
    change LinearMap.toMatrix' (e.toLinearMap.comp (M₂.mulVecLin.comp e.symm.toLinearMap)) = _
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, ← Matrix.mul_assoc]
    congr 1
    congr 1
    exact LinearMap.toMatrix'_toLin' M₂
  have hm₁ : LinearMap.toMatrix' M₁.mulVecLin = M₁ := LinearMap.toMatrix'_toLin' M₁
  rw [hinv]
  exact hconj.symm.trans (hmat.trans hm₁)

end CyclicSimilarity

/-! ### 2. SISO controllability and Krylov polynomial surjectivity -/

section KrylovSurjectivity

private lemma controllabilityVectorMatrix_mulVec_eq_aeval {R m : Type*} [CommRing R] [Fintype m]
    [DecidableEq m] (A : Matrix m m R) (b : m → R) (u : Fin (Fintype.card m) → R) :
    Matrix.controllabilityVectorMatrix A b *ᵥ u =
      (Polynomial.aeval A (∑ k : Fin (Fintype.card m), C (u k) * X ^ (k : ℕ))) *ᵥ b := by
  have haeval : Polynomial.aeval A (∑ k : Fin (Fintype.card m), C (u k) * X ^ (k : ℕ)) =
      ∑ k : Fin (Fintype.card m), u k • A ^ (k : ℕ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
  rw [haeval]
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.controllabilityVectorMatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Over any field `K`, if `(A, b)` is single-input controllable, then the controllability vector
matrix `Matrix.controllabilityVectorMatrix A b` has matrix rank `Fintype.card m`. -/
theorem controllabilityVectorMatrix_rank_eq_of_isControllable {K m : Type*} [Field K] [Fintype m]
    [DecidableEq m] {A : Matrix m m K} {b : m → K}
    (hctrl : Matrix.IsControllable A (Matrix.replicateCol (Fin 1) b)) :
    (Matrix.controllabilityVectorMatrix A b).rank = Fintype.card m := by
  rw [← Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix,
    Matrix.controllabilityRank_eq_card_iff_isControllable]
  exact hctrl

/-- Over any field `K`, if `(A, b)` is single-input controllable, then multiplication by
`Matrix.controllabilityVectorMatrix A b` is bijective. -/
theorem controllabilityVectorMatrix_bijective_mulVec_of_isControllable {K m : Type*} [Field K]
    [Fintype m] [DecidableEq m] {A : Matrix m m K} {b : m → K}
    (hctrl : Matrix.IsControllable A (Matrix.replicateCol (Fin 1) b)) :
    Function.Bijective (Matrix.controllabilityVectorMatrix A b).mulVec := by
  let L := (Matrix.controllabilityVectorMatrix A b).mulVecLin
  have hrank : Module.finrank K (LinearMap.range L) = Fintype.card m := by
    simpa [L, Matrix.rank] using controllabilityVectorMatrix_rank_eq_of_isControllable hctrl
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq
      (hrank.trans (Module.finrank_fintype_fun_eq_card K).symm)
  have hrn := L.finrank_range_add_finrank_ker
  rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hker : Module.finrank K (LinearMap.ker L) = 0 := by omega
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp hker
  exact ⟨hinj, hsurj⟩

/-- Over any field `K`, if `(A, b)` is single-input controllable, then the Krylov polynomial
evaluation `p ↦ (Polynomial.aeval A p) *ᵥ b` is surjective onto `Fin n → K`. -/
theorem surjective_aeval_mulVec_of_isControllable {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {b : Fin n → K}
    (hctrl : Matrix.IsControllable A (Matrix.replicateCol (Fin 1) b)) :
    ∀ v : Fin n → K, ∃ p : Polynomial K, (Polynomial.aeval A p) *ᵥ b = v := by
  intro v
  obtain ⟨u, hu⟩ := (controllabilityVectorMatrix_bijective_mulVec_of_isControllable hctrl).2 v
  refine ⟨∑ k : Fin (Fintype.card (Fin n)), C (u k) * X ^ (k : ℕ), ?_⟩
  rw [← controllabilityVectorMatrix_mulVec_eq_aeval, hu]

/-- Over any field `K`, if `(A, b)` is single-input controllable on `Fin n`, then the reindexed
square controllability matrix `(Matrix.controllabilityVectorMatrix A b).submatrix id
(finCongr (Fintype.card_fin n).symm)` has unit determinant. -/
theorem controllabilityVectorMatrix_isUnit_of_isControllable {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {b : Fin n → K}
    (hctrl : Matrix.IsControllable A (Matrix.replicateCol (Fin 1) b)) :
    IsUnit
      ((Matrix.controllabilityVectorMatrix A b).submatrix id
        (finCongr (Fintype.card_fin n).symm)).det := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let Csq : Matrix (Fin n) (Fin n) K := (Matrix.controllabilityVectorMatrix A b).submatrix id e
  have hinj_orig := (controllabilityVectorMatrix_bijective_mulVec_of_isControllable hctrl).1
  have hinj : Function.Injective Csq.mulVec := by
    intro u v huv
    have heq : (Matrix.controllabilityVectorMatrix A b) *ᵥ (u ∘ e.symm) =
        (Matrix.controllabilityVectorMatrix A b) *ᵥ (v ∘ e.symm) := by
      have hsub (w : Fin n → K) :
          (Matrix.controllabilityVectorMatrix A b) *ᵥ (w ∘ e.symm) = Csq *ᵥ w := by
        ext i
        simp only [Csq, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        exact (Equiv.sum_comp e fun k ↦
          Matrix.controllabilityVectorMatrix A b i k * (w ∘ e.symm) k).symm.trans (by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp)
      rwa [hsub u, hsub v]
    have hcomp := hinj_orig heq
    ext i
    simpa using congrFun hcomp (e i)
  exact (Matrix.isUnit_iff_isUnit_det Csq).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)

end KrylovSurjectivity

/-! ### 3. SISO pole placement and observer duality -/

section PolePlacement

private lemma dotProduct_transpose_mulVec {R m : Type*} [CommRing R] [Fintype m]
    (M : Matrix m m R) (q v : m → R) :
    (Mᵀ *ᵥ q) ⬝ᵥ v = q ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma mul_vecMulVec {R m : Type*} [CommRing R] [Fintype m]
    (T : Matrix m m R) (u v : m → R) :
    T * Matrix.vecMulVec u v = Matrix.vecMulVec (T *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma vecMulVec_mul {R m : Type*} [CommRing R] [Fintype m]
    (T : Matrix m m R) (u v : m → R) :
    Matrix.vecMulVec u v * T = Matrix.vecMulVec u (Tᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma charpoly_conj_of_isUnit_det {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    {T : Matrix m m R} (hT : IsUnit T.det) (M : Matrix m m R) :
    (T * M * T⁻¹).charpoly = M.charpoly := by
  rw [Matrix.mul_assoc T M T⁻¹, Matrix.charpoly_mul_comm T (M * T⁻¹), Matrix.mul_assoc M T⁻¹ T,
    Matrix.nonsing_inv_mul T hT, Matrix.mul_one]

/-- **SISO Pole Placement over a Field**: for any single-input controllable pair `(A, b)` on
`Fin n` over a field `K` and any monic polynomial `p` of `natDegree` `n`, there exists a feedback
vector `k : Fin n → K` such that `(A + Matrix.vecMulVec b k).charpoly = p`. -/
theorem exists_add_vecMulVec_charpoly_eq_of_isControllable {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {b : Fin n → K}
    (hctrl : Matrix.IsControllable A (Matrix.replicateCol (Fin 1) b))
    {p : Polynomial K} (hp : p.Monic) (hdeg : p.natDegree = n) :
    ∃ k : Fin n → K, (A + Matrix.vecMulVec b k).charpoly = p := by
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [Matrix.charpoly_isEmpty, Polynomial.eq_one_of_monic_natDegree_zero hp hdeg]
  | succ d =>
    let Cmat : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      (Matrix.controllabilityVectorMatrix A b).submatrix id
        (finCongr (Fintype.card_fin (d + 1)).symm)
    have hCmat_entry (i k : Fin (d + 1)) : Cmat i k = (A ^ (k : ℕ) *ᵥ b) i := by
      simp [Cmat, Matrix.controllabilityVectorMatrix_apply]
    have hCdet : IsUnit Cmat.det := controllabilityVectorMatrix_isUnit_of_isControllable hctrl
    have hCinvC : Cmat⁻¹ * Cmat = 1 := Matrix.nonsing_inv_mul Cmat hCdet
    let q : Fin (d + 1) → K := fun j ↦ Cmat⁻¹ (Fin.last d) j
    have hq_dot (k : Fin (d + 1)) :
        q ⬝ᵥ (A ^ (k : ℕ) *ᵥ b) = if Fin.last d = k then 1 else 0 := by
      have h := congrFun (congrFun hCinvC (Fin.last d)) k
      simpa [q, dotProduct, Matrix.mul_apply, hCmat_entry, Matrix.one_apply] using h
    let T : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
      Matrix.of fun i j ↦ ((Aᵀ ^ (i : ℕ)) *ᵥ q) j
    have hTC_entry (i k : Fin (d + 1)) :
        (T * Cmat) i k = q ⬝ᵥ (A ^ ((i : ℕ) + (k : ℕ)) *ᵥ b) := by
      calc
        (T * Cmat) i k = ((Aᵀ ^ (i : ℕ)) *ᵥ q) ⬝ᵥ (A ^ (k : ℕ) *ᵥ b) := by
          simp [T, dotProduct, Matrix.mul_apply, hCmat_entry]
        _ = q ⬝ᵥ ((A ^ (i : ℕ)) *ᵥ (A ^ (k : ℕ) *ᵥ b)) := by
          rw [← Matrix.transpose_pow]
          exact dotProduct_transpose_mulVec (A ^ (i : ℕ)) q (A ^ (k : ℕ) *ᵥ b)
        _ = q ⬝ᵥ (A ^ ((i : ℕ) + (k : ℕ)) *ᵥ b) := by
          rw [Matrix.mulVec_mulVec, ← pow_add]
    let revPerm : Equiv.Perm (Fin (d + 1)) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) K := ((T * Cmat)ᵀ).submatrix revPerm id
    have hM_tri : M.IsUpperTriangular := by
      intro i j hj
      have hij : (j : ℕ) < (i : ℕ) := hj
      have hsum_lt : (j : ℕ) + (Fin.rev i : ℕ) < d := by
        rw [Fin.val_rev]
        omega
      have hlt_succ : (j : ℕ) + (Fin.rev i : ℕ) < d + 1 := Nat.lt_succ_of_lt hsum_lt
      let k : Fin (d + 1) := ⟨(j : ℕ) + (Fin.rev i : ℕ), hlt_succ⟩
      have hne : Fin.last d ≠ k := by
        intro h
        have hv : d = (j : ℕ) + (Fin.rev i : ℕ) := congrArg Fin.val h
        omega
      change (T * Cmat) j (Fin.rev i) = 0
      rw [hTC_entry, show (j : ℕ) + (Fin.rev i : ℕ) = (k : ℕ) from rfl, hq_dot k,
        ite_eq_right hne]
    have hM_diag (i : Fin (d + 1)) : M i i = 1 := by
      have hsum_eq : (i : ℕ) + (Fin.rev i : ℕ) = d := by
        rw [Fin.val_rev]
        omega
      change (T * Cmat) i (Fin.rev i) = 1
      rw [hTC_entry, hsum_eq]
      simpa using hq_dot (Fin.last d)
    have hM_det : M.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hM_tri]
      simp [hM_diag]
    have hTdet : IsUnit T.det := by
      have hperm : M.det = (Equiv.Perm.sign revPerm : K) * (T.det * Cmat.det) := by
        dsimp [M]
        rw [Matrix.det_permute, Matrix.det_transpose, Matrix.det_mul]
      rw [hM_det] at hperm
      exact isUnit_iff_exists_inv.mpr ⟨(Equiv.Perm.sign revPerm : K) * Cmat.det, by
        calc
          T.det * ((Equiv.Perm.sign revPerm : K) * Cmat.det)
              = (Equiv.Perm.sign revPerm : K) * (T.det * Cmat.det) := by ring
          _ = 1 := hperm.symm⟩
    have hTA : T * A = (PaperLib.Matrix.companion (d + 1) A.charpoly)ᵀ * T := by
      have hA_char_deg : A.charpoly.degree = ((d + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree A.charpoly_monic.ne_zero, A.charpoly_natDegree_eq_dim,
          Fintype.card_fin]
      have hch : A.charpoly =
          X ^ (d + 1) + ∑ k : Fin (d + 1), C (A.charpoly.coeff (k : ℕ)) * X ^ (k : ℕ) := by
        have h1 := PaperLib.Matrix.charpoly_companion A.charpoly_monic hA_char_deg
        rw [PaperLib.Matrix.charpoly_companion_eq] at h1
        exact h1.symm
      have haeval_AT :
          Aᵀ ^ (d + 1) +
            ∑ k : Fin (d + 1), A.charpoly.coeff (k : ℕ) • Aᵀ ^ (k : ℕ) = 0 := by
        have h0 := Matrix.aeval_self_charpoly Aᵀ
        rw [Matrix.charpoly_transpose] at h0
        conv_lhs at h0 => rw [hch]
        rw [map_add, map_pow, aeval_X, map_sum] at h0
        have hsum :
            ∑ k : Fin (d + 1), Polynomial.aeval Aᵀ (C (A.charpoly.coeff (k : ℕ)) * X ^ (k : ℕ)) =
              ∑ k : Fin (d + 1), A.charpoly.coeff (k : ℕ) • Aᵀ ^ (k : ℕ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul]
        rwa [hsum] at h0
      ext i j
      have hLHS : (T * A) i j = ((Aᵀ ^ ((i : ℕ) + 1)) *ᵥ q) j := by
        calc
          (T * A) i j = ((Aᵀ ^ (i : ℕ)) *ᵥ q) ⬝ᵥ (fun r ↦ A r j) := by
            simp [T, dotProduct, Matrix.mul_apply]
          _ = ∑ r : Fin (d + 1), Aᵀ j r * ((Aᵀ ^ (i : ℕ)) *ᵥ q) r := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Matrix.transpose_apply, mul_comm]
          _ = (Aᵀ *ᵥ ((Aᵀ ^ (i : ℕ)) *ᵥ q)) j := rfl
          _ = ((Aᵀ ^ ((i : ℕ) + 1)) *ᵥ q) j := by
            rw [Matrix.mulVec_mulVec, ← pow_succ']
      rw [hLHS]
      refine Fin.lastCases ?_ (fun m ↦ ?_) i
      · simp only [Matrix.mul_apply, Matrix.transpose_apply,
          PaperLib.Matrix.companion_last_apply, Fin.val_last]
        have hpow : Aᵀ ^ (d + 1) = -∑ k : Fin (d + 1), A.charpoly.coeff (k : ℕ) • Aᵀ ^ (k : ℕ) :=
          eq_neg_of_add_eq_zero_left haeval_AT
        rw [hpow, Matrix.neg_mulVec, Matrix.sum_mulVec]
        simp only [Pi.neg_apply, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [T]
      · simp only [Matrix.mul_apply, Matrix.transpose_apply,
          PaperLib.Matrix.companion_castSucc_apply, Fin.val_castSucc]
        rw [Finset.sum_eq_single m.succ]
        · simp [T, Fin.val_succ]
        · intro r _ hrm
          simp [hrm]
        · intro hmem
          exact absurd (Finset.mem_univ m.succ) hmem
    have hTb : T *ᵥ b = Pi.single (Fin.last d) 1 := by
      ext i
      calc
        (T *ᵥ b) i = ((Aᵀ ^ (i : ℕ)) *ᵥ q) ⬝ᵥ b := by
          simp [T, Matrix.mulVec, dotProduct]
        _ = q ⬝ᵥ (A ^ (i : ℕ) *ᵥ b) := by
          rw [← Matrix.transpose_pow]
          exact dotProduct_transpose_mulVec (A ^ (i : ℕ)) q b
        _ = if Fin.last d = i then 1 else 0 := hq_dot i
        _ = (Pi.single (Fin.last d) (1 : K) : Fin (d + 1) → K) i := by
          simp only [Pi.single_apply, eq_comm]
    let k₀ : Fin (d + 1) → K := fun j ↦ A.charpoly.coeff (j : ℕ) - p.coeff (j : ℕ)
    have hcomp_add :
        (PaperLib.Matrix.companion (d + 1) A.charpoly)ᵀ + Matrix.vecMulVec (T *ᵥ b) k₀ =
          (PaperLib.Matrix.companion (d + 1) p)ᵀ := by
      rw [hTb]
      ext i j
      refine Fin.lastCases ?_ (fun m ↦ ?_) i
      · simp [Matrix.vecMulVec_apply, k₀]
        ring
      · have hne : m.castSucc ≠ Fin.last d := Fin.castSucc_ne_last m
        simp [Matrix.vecMulVec_apply, hne]
    let k : Fin (d + 1) → K := Tᵀ *ᵥ k₀
    refine ⟨k, ?_⟩
    have hconj :
        T * (A + Matrix.vecMulVec b k) * T⁻¹ = (PaperLib.Matrix.companion (d + 1) p)ᵀ := by
      calc
        T * (A + Matrix.vecMulVec b k) * T⁻¹
            = (T * A + T * Matrix.vecMulVec b (Tᵀ *ᵥ k₀)) * T⁻¹ := by
          rw [Matrix.mul_add]
        _ = ((PaperLib.Matrix.companion (d + 1) A.charpoly)ᵀ * T +
              Matrix.vecMulVec (T *ᵥ b) k₀ * T) * T⁻¹ := by
          rw [hTA, mul_vecMulVec, vecMulVec_mul]
        _ = ((PaperLib.Matrix.companion (d + 1) A.charpoly)ᵀ + Matrix.vecMulVec (T *ᵥ b) k₀) *
              (T * T⁻¹) := by
          rw [← Matrix.add_mul, Matrix.mul_assoc]
        _ = (PaperLib.Matrix.companion (d + 1) p)ᵀ := by
          rw [hcomp_add, Matrix.mul_nonsing_inv T hTdet, Matrix.mul_one]
    have hp_deg : p.degree = ((d + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]
    rw [← charpoly_conj_of_isUnit_det hTdet (A + Matrix.vecMulVec b k), hconj,
      Matrix.charpoly_transpose, PaperLib.Matrix.charpoly_companion hp hp_deg]

/-- **SISO Observer Pole Placement over a Field**: for any single-output observable pair
`(A, cᵀ)` on `Fin n` over a field `K` and any monic polynomial `p` of `natDegree` `n`, there
exists an observer gain `L : Fin n → K` such that `(A - Matrix.vecMulVec L c).charpoly = p`. -/
theorem exists_sub_vecMulVec_charpoly_eq_of_isObservable {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {c : Fin n → K}
    (hobs : Matrix.IsObservable A (Matrix.replicateRow (Fin 1) c))
    {p : Polynomial K} (hp : p.Monic) (hdeg : p.natDegree = n) :
    ∃ L : Fin n → K, (A - Matrix.vecMulVec L c).charpoly = p := by
  have hrep : (Matrix.replicateRow (Fin 1) c)ᵀ = Matrix.replicateCol (Fin 1) c := by
    ext i j
    simp
  have hctrl : Matrix.IsControllable Aᵀ (Matrix.replicateCol (Fin 1) c) :=
    hrep ▸ Matrix.isObservable_iff_isControllable_transpose_field.mp hobs
  obtain ⟨k, hk⟩ := exists_add_vecMulVec_charpoly_eq_of_isControllable hctrl hp hdeg
  refine ⟨-k, ?_⟩
  have htrans : (A - Matrix.vecMulVec (-k) c)ᵀ = Aᵀ + Matrix.vecMulVec c k := by
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg, mul_comm]
  rw [← Matrix.charpoly_transpose, htrans, hk]

end PolePlacement

end Papers.arxiv_2410_24167
