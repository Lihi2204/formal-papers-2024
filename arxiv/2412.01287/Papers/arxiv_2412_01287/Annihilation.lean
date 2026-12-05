module

/- Source paper attribution (adapted work):
Title: Linear minimum-variance approximants for noisy data
Authors: Sergio López-Ureña and Dionisio F. Yáñez
Copyright © 2024–2025 Sergio López-Ureña and Dionisio F. Yáñez (retained under CC BY 4.0)
Source: arXiv:2412.01287 (https://arxiv.org/abs/2412.01287); DOI 10.1016/j.apnum.2025.12.002
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ ; legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
Modifications: AI-generated Lean 4 formalization adapted from the source TeX manuscript.
Disclaimer: Provided without warranties (CC BY 4.0 Section 5); no endorsement is implied. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Papers.arxiv_2412_01287.Reproduction

import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Annihilation Operators, Minimum-Variance Existence, and Orthonormal Representation

This module formalizes annihilation matrices, equispaced finite-difference matrices, the affine
parametrization of reproducing approximants, existence and uniqueness of minimum-variance
approximants via unconstrained optimization and weighted minimum-norm solves, polynomial
characterization and the reduced `d × d` linear system, covariance scaling, and the orthonormal
polynomial representation from `millorLPR.tex` (lines 240–338 and
382–386).

## Main declarations

* Annihilation & equispaced finite differences: `Papers.arxiv_2412_01287.IsAnnihilationMatrix`,
  `Papers.arxiv_2412_01287.isAnnihilationMatrix_def`,
  `Papers.arxiv_2412_01287.isAnnihilationMatrix_iff`,
  `Papers.arxiv_2412_01287.IsAnnihilationMatrix.injective_transpose_mulVec`,
  `Papers.arxiv_2412_01287.isAnnihilationMatrix_of_surjective_of_le_ker`,
  `Papers.arxiv_2412_01287.exists_isAnnihilationMatrix`,
  `Papers.arxiv_2412_01287.finiteDiffMatrix`, `Papers.arxiv_2412_01287.finiteDiffMatrix_def`,
  `Papers.arxiv_2412_01287.finiteDiffMatrix_apply`,
  `Papers.arxiv_2412_01287.surjective_mulVec_finiteDiffMatrix`,
  `Papers.arxiv_2412_01287.isAnnihilationMatrix_finiteDiffMatrix`.
* Affine reproducing parametrization:
  `Papers.arxiv_2412_01287.reproducesPolyOrder_add_transpose_mulVec`,
  `Papers.arxiv_2412_01287.reproducesPolyOrder_iff_exists_annihilation_mulVec`,
  `Papers.arxiv_2412_01287.existsUnique_beta_of_reproducesPolyOrder`.
* Minimum-variance existence, uniqueness, and smoothness:
  `Papers.arxiv_2412_01287.posDef_annihilation_sandwich`, `Papers.arxiv_2412_01287.minVarBeta`,
  `Papers.arxiv_2412_01287.minVarBeta_def`, `Papers.arxiv_2412_01287.minVarFromAnnihilation`,
  `Papers.arxiv_2412_01287.minVarFromAnnihilation_def`,
  `Papers.arxiv_2412_01287.minVarFromAnnihilation_eq_add_transpose_mulVec`,
  `Papers.arxiv_2412_01287.annihilation_mul_cov_mulVec_minVar`,
  `Papers.arxiv_2412_01287.isLeast_unconstrained_minVar`,
  `Papers.arxiv_2412_01287.eq_minVarBeta_iff_unconstrained_eq`,
  `Papers.arxiv_2412_01287.isLeast_unconstrained_minVar_norm_sq`,
  `Papers.arxiv_2412_01287.eq_minVarBeta_iff_unconstrained_norm_sq_eq`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_minVarFromAnnihilation`,
  `Papers.arxiv_2412_01287.eq_of_isMinVarCoeffs`, `Papers.arxiv_2412_01287.minVarCoeffs`,
  `Papers.arxiv_2412_01287.minVarCoeffs_def`,
  `Papers.arxiv_2412_01287.isUnit_vandermondeRect_gram`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_minVarCoeffs`,
  `Papers.arxiv_2412_01287.existsUnique_isMinVarCoeffs`,
  `Papers.arxiv_2412_01287.minVarFromAnnihilation_eq_minVarCoeffs`,
  `Papers.arxiv_2412_01287.contDiff_minVarCoeffs`.
* Polynomial characterization & covariance scaling:
  `Papers.arxiv_2412_01287.exists_degreeLT_eq_mulVec_minVarCoeffs`,
  `Papers.arxiv_2412_01287.exists_degreeLT_eq_minVarCoeffs_of_smul_one`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_iff_exists_degreeLT`,
  `Papers.arxiv_2412_01287.existsUnique_d_times_d_system`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_smul_iff`,
  `Papers.arxiv_2412_01287.not_isMinVarCoeffs_neg_one_witness`.
* Orthonormal polynomial representation: `Papers.arxiv_2412_01287.weightedPolyInner`,
  `Papers.arxiv_2412_01287.weightedPolyInner_def`,
  `Papers.arxiv_2412_01287.weightedPolyInner_apply`,
  `Papers.arxiv_2412_01287.weightedPolyInner_symm`,
  `Papers.arxiv_2412_01287.weightedPolyInner_add_left`,
  `Papers.arxiv_2412_01287.weightedPolyInner_add_right`,
  `Papers.arxiv_2412_01287.weightedPolyInner_smul_left`,
  `Papers.arxiv_2412_01287.weightedPolyInner_smul_right`,
  `Papers.arxiv_2412_01287.weightedPolyInner_zero_left`,
  `Papers.arxiv_2412_01287.weightedPolyInner_zero_right`,
  `Papers.arxiv_2412_01287.orthonormalMinVarPoly`,
  `Papers.arxiv_2412_01287.orthonormalMinVarPoly_def`,
  `Papers.arxiv_2412_01287.orthonormalMinVarPoly_mem_degreeLT`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_of_orthonormal_poly`,
  `Papers.arxiv_2412_01287.eq_minVarCoeffs_of_orthonormal_poly`,
  `Papers.arxiv_2412_01287.exists_orthonormal_poly`,
  `Papers.arxiv_2412_01287.minVarCoeffs_one_eq_sum_orthonormal`.

## Source correspondence

`millorLPR.tex` (lines 240–338, 382–386):
* Annihilation operator Equation (4) & finite-difference Toeplitz matrix
  (`millorLPR.tex:240-245`): `Papers.arxiv_2412_01287.IsAnnihilationMatrix`,
  `Papers.arxiv_2412_01287.exists_isAnnihilationMatrix`,
  `Papers.arxiv_2412_01287.finiteDiffMatrix`,
  `Papers.arxiv_2412_01287.surjective_mulVec_finiteDiffMatrix`,
  `Papers.arxiv_2412_01287.isAnnihilationMatrix_finiteDiffMatrix`.
* Proposition 9 (Equation (5), `millorLPR.tex:246-260`):
  `Papers.arxiv_2412_01287.reproducesPolyOrder_add_transpose_mulVec`,
  `Papers.arxiv_2412_01287.reproducesPolyOrder_iff_exists_annihilation_mulVec`,
  `Papers.arxiv_2412_01287.existsUnique_beta_of_reproducesPolyOrder`.
* Theorem 10 (Equation (6), `millorLPR.tex:263-278`) & Remark 11 (`millorLPR.tex:280-282`):
  `Papers.arxiv_2412_01287.posDef_annihilation_sandwich`, `Papers.arxiv_2412_01287.minVarBeta`,
  `Papers.arxiv_2412_01287.minVarFromAnnihilation`,
  `Papers.arxiv_2412_01287.annihilation_mul_cov_mulVec_minVar`,
  `Papers.arxiv_2412_01287.isLeast_unconstrained_minVar`,
  `Papers.arxiv_2412_01287.isLeast_unconstrained_minVar_norm_sq`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_minVarFromAnnihilation`,
  `Papers.arxiv_2412_01287.eq_of_isMinVarCoeffs`, `Papers.arxiv_2412_01287.minVarCoeffs`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_minVarCoeffs`,
  `Papers.arxiv_2412_01287.existsUnique_isMinVarCoeffs`,
  `Papers.arxiv_2412_01287.minVarFromAnnihilation_eq_minVarCoeffs`,
  `Papers.arxiv_2412_01287.contDiff_minVarCoeffs`.
* Corollary 12 (Equation (7), `millorLPR.tex:285-295`):
  `Papers.arxiv_2412_01287.exists_degreeLT_eq_mulVec_minVarCoeffs`,
  `Papers.arxiv_2412_01287.exists_degreeLT_eq_minVarCoeffs_of_smul_one`.
* Theorem 13 (`millorLPR.tex:299-304`) & reduced `d × d` system (Equation (8),
  `millorLPR.tex:308-312`): `Papers.arxiv_2412_01287.isMinVarCoeffs_iff_exists_degreeLT`,
  `Papers.arxiv_2412_01287.existsUnique_d_times_d_system`.
* Covariance scaling remark (`millorLPR.tex:306`):
  `Papers.arxiv_2412_01287.isMinVarCoeffs_smul_iff`,
  `Papers.arxiv_2412_01287.not_isMinVarCoeffs_neg_one_witness`.
* Theorem 14 (`millorLPR.tex:317-337`) & unweighted specialization (`millorLPR.tex:382-385`):
  `Papers.arxiv_2412_01287.weightedPolyInner`, `Papers.arxiv_2412_01287.orthonormalMinVarPoly`,
  `Papers.arxiv_2412_01287.isMinVarCoeffs_of_orthonormal_poly`,
  `Papers.arxiv_2412_01287.eq_minVarCoeffs_of_orthonormal_poly`,
  `Papers.arxiv_2412_01287.exists_orthonormal_poly`,
  `Papers.arxiv_2412_01287.minVarCoeffs_one_eq_sum_orthonormal`.

## Formalization notes

* `millorLPR.tex:306` states that a minimum-variance coefficient
  vector remains minimum-variance for `λ Ωhat` for any `λ ∈ ℝ \ {0}`. For `λ < 0`, `λ Ωhat`
  fails to be positive definite and the quadratic objective becomes unbounded below whenever the
  reproducing affine space has positive dimension (`d < N`). The sharp invariance holds for
  `0 < λ` (`Papers.arxiv_2412_01287.isMinVarCoeffs_smul_iff`), and
  `Papers.arxiv_2412_01287.not_isMinVarCoeffs_neg_one_witness` exhibits the `N = 2`, `d = 1`,
  `λ = -1` counterexample.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Nat Polynomial

namespace Papers.arxiv_2412_01287

/-! ### Annihilation Operators and Finite-Difference Toeplitz Matrix -/

section AnnihilationOperators

private lemma injective_transpose_mulVec_of_surjective {m n : ℕ} {D : Matrix (Fin m) (Fin n) ℝ}
    (hsurj : Function.Surjective D.mulVec) : Function.Injective Dᵀ.mulVec := by
  change Function.Injective Dᵀ.mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨w, hw⟩ := hsurj v
  have hdot : v ⬝ᵥ v = 0 := by
    calc v ⬝ᵥ v = (D *ᵥ w) ⬝ᵥ v := by rw [hw]
      _ = (w ᵥ* Dᵀ) ⬝ᵥ v := by rw [Matrix.vecMul_transpose]
      _ = w ⬝ᵥ (Dᵀ *ᵥ v) := (Matrix.dotProduct_mulVec w Dᵀ v).symm
      _ = w ⬝ᵥ 0 := by rw [show Dᵀ *ᵥ v = 0 from hv]
      _ = 0 := dotProduct_zero w
  ext i
  have hsum : ∑ j : Fin m, v j * v j = 0 := hdot
  have hsq : v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hsum i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hsq

private lemma inner_toLp_eq_dotProduct {N : ℕ} (u v : Fin N → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm]

/-- A matrix `D : Matrix (Fin (N - d)) (Fin N) ℝ` is an annihilation matrix of order `d` on the
grid `x : Fin N → ℝ` if `D.mulVec` is surjective and `ker D.mulVecLin = polyEvalSubspace d x`. -/
def IsAnnihilationMatrix {N : ℕ} (d : ℕ) (x : Fin N → ℝ)
    (D : Matrix (Fin (N - d)) (Fin N) ℝ) : Prop :=
  Function.Surjective D.mulVec ∧ LinearMap.ker D.mulVecLin = polyEvalSubspace d x

/-- Definitional equation for `Papers.arxiv_2412_01287.IsAnnihilationMatrix`. -/
theorem isAnnihilationMatrix_def {N : ℕ} (d : ℕ) (x : Fin N → ℝ)
    (D : Matrix (Fin (N - d)) (Fin N) ℝ) :
    IsAnnihilationMatrix d x D =
      (Function.Surjective D.mulVec ∧ LinearMap.ker D.mulVecLin = polyEvalSubspace d x) := rfl

/-- Characterization of `Papers.arxiv_2412_01287.IsAnnihilationMatrix`. -/
@[simp, grind =]
theorem isAnnihilationMatrix_iff {N : ℕ} (d : ℕ) (x : Fin N → ℝ)
    (D : Matrix (Fin (N - d)) (Fin N) ℝ) :
    IsAnnihilationMatrix d x D ↔
      Function.Surjective D.mulVec ∧ LinearMap.ker D.mulVecLin = polyEvalSubspace d x := Iff.rfl

/-- The transpose `Dᵀ` of an annihilation matrix acts injectively by matrix-vector
multiplication. -/
theorem IsAnnihilationMatrix.injective_transpose_mulVec {N d : ℕ} {x : Fin N → ℝ}
    {D : Matrix (Fin (N - d)) (Fin N) ℝ} (hD : IsAnnihilationMatrix d x D) :
    Function.Injective Dᵀ.mulVec :=
  injective_transpose_mulVec_of_surjective hD.1

/-- On an injective grid `x : Fin N → ℝ` with `d ≤ N`, a surjective matrix `D` whose kernel
contains `polyEvalSubspace d x` is an annihilation matrix. -/
theorem isAnnihilationMatrix_of_surjective_of_le_ker {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) {D : Matrix (Fin (N - d)) (Fin N) ℝ}
    (hsurj : Function.Surjective D.mulVec)
    (hle : polyEvalSubspace d x ≤ LinearMap.ker D.mulVecLin) :
    IsAnnihilationMatrix d x D := by
  refine ⟨hsurj, (Submodule.eq_of_le_of_finrank_le hle ?_).symm⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have hrange : LinearMap.range D.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hrn
  rw [finrank_polyEvalSubspace hd hx]
  omega

/-- On any injective grid `x : Fin N → ℝ` with `d ≤ N`, there exists an annihilation matrix of
order `d`. -/
theorem exists_isAnnihilationMatrix {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) :
    ∃ D : Matrix (Fin (N - d)) (Fin N) ℝ, IsAnnihilationMatrix d x D := by
  let e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] (Fin N → ℝ) := WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
    (polyEvalSubspace d x).map e.symm.toLinearMap
  have hS_fin : Module.finrank ℝ S = d :=
    (e.symm.finrank_map_eq (polyEvalSubspace d x)).trans (finrank_polyEvalSubspace hd hx)
  have horth_sum : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = N := by
    rw [S.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
  have hdim : Module.finrank ℝ Sᗮ = N - d := by omega
  let b : OrthonormalBasis (Fin (N - d)) ℝ Sᗮ :=
    (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hdim)
  let D : Matrix (Fin (N - d)) (Fin N) ℝ := Matrix.of fun k j ↦ e (b k).1 j
  refine ⟨D, isAnnihilationMatrix_of_surjective_of_le_ker hd hx ?_ ?_⟩
  · intro y
    let v : EuclideanSpace ℝ (Fin N) := ∑ k : Fin (N - d), y k • (b k).1
    refine ⟨e v, funext fun k' ↦ ?_⟩
    have hmul : (D *ᵥ e v) k' = ⟪(b k').1, v⟫_ℝ := by
      have hid := inner_toLp_eq_dotProduct (e (b k').1) (e v)
      simpa [D, Matrix.mulVec, e] using hid.symm
    rw [hmul, inner_sum]
    simp_rw [inner_smul_right]
    rw [Finset.sum_eq_single k']
    · have hunit : ‖(b k').1‖ = 1 := b.orthonormal.1 k'
      rw [real_inner_self_eq_norm_sq, hunit, one_pow, mul_one]
    · intro k _ hk
      have horth : ⟪(b k').1, (b k).1⟫_ℝ = 0 := b.orthonormal.2 hk.symm
      rw [horth, mul_zero]
    · intro hk'
      exact absurd (Finset.mem_univ k') hk'
  · intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext k
    have huS : e.symm u ∈ S := Submodule.mem_map_of_mem hu
    have horth : ⟪(b k).1, e.symm u⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' S (b k).1).mp (b k).2 (e.symm u) huS
    have hmul : (D *ᵥ u) k = ⟪(b k).1, e.symm u⟫_ℝ := by
      have hid := inner_toLp_eq_dotProduct (e (b k).1) u
      simpa [D, Matrix.mulVec, e] using hid.symm
    rw [hmul, horth, Pi.zero_apply]

/-- Equispaced forward finite-difference Toeplitz matrix of order `d` on `N` nodes, whose `(k, j)`
entry is `(-1)^(j - k) * choose d (j - k)` for `k ≤ j ≤ k + d` and `0` otherwise. -/
def finiteDiffMatrix (d N : ℕ) : Matrix (Fin (N - d)) (Fin N) ℝ :=
  Matrix.of fun k j ↦
    if (k : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (k : ℕ) + d then
      (-1 : ℝ) ^ ((j : ℕ) - (k : ℕ)) * (Nat.choose d ((j : ℕ) - (k : ℕ)) : ℝ)
    else 0

/-- Definitional equation for `Papers.arxiv_2412_01287.finiteDiffMatrix`. -/
theorem finiteDiffMatrix_def (d N : ℕ) :
    finiteDiffMatrix d N =
      Matrix.of fun (k : Fin (N - d)) (j : Fin N) ↦
        if (k : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (k : ℕ) + d then
          (-1 : ℝ) ^ ((j : ℕ) - (k : ℕ)) * (Nat.choose d ((j : ℕ) - (k : ℕ)) : ℝ)
        else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2412_01287.finiteDiffMatrix`. -/
@[simp, grind =]
theorem finiteDiffMatrix_apply (d N : ℕ) (k : Fin (N - d)) (j : Fin N) :
    finiteDiffMatrix d N k j =
      if (k : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (k : ℕ) + d then
        (-1 : ℝ) ^ ((j : ℕ) - (k : ℕ)) * (Nat.choose d ((j : ℕ) - (k : ℕ)) : ℝ)
      else 0 := rfl

/-- Multiplication by `finiteDiffMatrix d N` is surjective for all `d` and `N`. -/
theorem surjective_mulVec_finiteDiffMatrix (d N : ℕ) :
    Function.Surjective (finiteDiffMatrix d N).mulVec := by
  let M : Matrix (Fin (N - d)) (Fin (N - d)) ℝ :=
    (finiteDiffMatrix d N).submatrix id (Fin.castLE (Nat.sub_le N d))
  have htri : M.IsUpperTriangular := by
    intro i j hij
    have hnot : ¬ (i : ℕ) ≤ (j : ℕ) := Nat.not_le_of_lt hij
    simp [M, finiteDiffMatrix_apply, hnot]
  have hdiag : ∀ k : Fin (N - d), M k k = 1 := fun k ↦ by
    simp [M, finiteDiffMatrix_apply]
  have hunit : IsUnit M.det := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [hdiag]
  intro y
  let u : Fin (N - d) → ℝ := M⁻¹ *ᵥ y
  have hu : M *ᵥ u = y := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let a : Fin N → ℝ := fun j ↦ if hj : (j : ℕ) < N - d then u ⟨j, hj⟩ else 0
  refine ⟨a, funext fun k ↦ ?_⟩
  let S : Finset (Fin N) := Finset.univ.image (Fin.castLE (Nat.sub_le N d))
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin N)), j ∉ S →
      finiteDiffMatrix d N k j * a j = 0 := fun j _ hjS ↦ by
    have hnot : ¬ (j : ℕ) < N - d := fun hlt ↦
      hjS (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [a, hnot]
  calc (finiteDiffMatrix d N *ᵥ a) k
      = ∑ j : Fin N, finiteDiffMatrix d N k j * a j := rfl
    _ = ∑ j ∈ S, finiteDiffMatrix d N k j * a j :=
        (Finset.sum_subset (Finset.subset_univ S) hzero).symm
    _ = ∑ j' : Fin (N - d), M k j' * u j' := by
        rw [Finset.sum_image fun j₁ _ j₂ _ hj ↦ Fin.castLE_injective (Nat.sub_le N d) hj]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        simp [M, a]
    _ = y k := congrFun hu k

private def fwdDiffSeq (f : ℕ → ℝ) (n : ℕ) : ℝ := f n - f (n + 1)

private lemma fwdDiffSeq_iterate_eq_sum :
    ∀ (d : ℕ) (f : ℕ → ℝ) (k : ℕ),
      (fwdDiffSeq^[d] f) k =
        ∑ m ∈ Finset.range (d + 1), (-1 : ℝ) ^ m * (Nat.choose d m : ℝ) * f (k + m)
  | 0, f, k => by simp
  | d + 1, f, k => by
    rw [Function.iterate_succ_apply']
    change (fwdDiffSeq^[d] f) k - (fwdDiffSeq^[d] f) (k + 1) = _
    rw [fwdDiffSeq_iterate_eq_sum d f k, fwdDiffSeq_iterate_eq_sum d f (k + 1)]
    rw [Finset.sum_range_succ' (fun m ↦ (-1 : ℝ) ^ m * (Nat.choose d m : ℝ) * f (k + m)) d]
    rw [Finset.sum_range_succ (fun m ↦ (-1 : ℝ) ^ m * (Nat.choose d m : ℝ) * f (k + 1 + m)) d]
    symm
    rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ _ d]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, add_zero,
      Nat.choose_self]
    have hshift :
        ∑ m ∈ Finset.range d, (-1 : ℝ) ^ m * (Nat.choose d m : ℝ) * f (k + 1 + m) =
          ∑ m ∈ Finset.range d, (-1 : ℝ) ^ m * (Nat.choose d m : ℝ) * f (k + (m + 1)) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [show k + 1 + m = k + (m + 1) by omega]
    have hmid :
        ∑ m ∈ Finset.range d,
            ((-1 : ℝ) ^ (m + 1) * (Nat.choose (d + 1) (m + 1) : ℝ) * f (k + (m + 1))) =
          ∑ m ∈ Finset.range d,
              ((-1 : ℝ) ^ (m + 1) * (Nat.choose d (m + 1) : ℝ) * f (k + (m + 1))) -
            ∑ m ∈ Finset.range d,
              ((-1 : ℝ) ^ m * (Nat.choose d m : ℝ) * f (k + (m + 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring
    rw [hshift, hmid, pow_succ, show k + 1 + d = k + (d + 1) by omega]
    ring

private lemma sub_comp_X_add_C_mem_degreeLT (d : ℕ) (h : ℝ) {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLT ℝ (d + 1)) :
    P - P.comp (Polynomial.X + Polynomial.C h) ∈ Polynomial.degreeLT ℝ d := by
  have hPsum : P = ∑ m ∈ Finset.range (d + 1), Polynomial.C (P.coeff m) * Polynomial.X ^ m := by
    have hdeg : P.natDegree < d + 1 := by
      by_cases h0 : P = 0
      · simp [h0]
      · have hlt := Polynomial.mem_degreeLT.mp hP
        rw [Polynomial.degree_eq_natDegree h0] at hlt
        exact WithBot.coe_lt_coe.mp hlt
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' P (d + 1) hdeg
  have hcomp :
      P - P.comp (Polynomial.X + Polynomial.C h) =
        ∑ m ∈ Finset.range (d + 1),
          Polynomial.C (P.coeff m) *
            (Polynomial.X ^ m - (Polynomial.X + Polynomial.C h) ^ m) := by
    nth_rw 1 2 [hPsum]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [Polynomial.mul_comp, Polynomial.pow_comp, mul_sub]
  rw [hcomp]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hdiff :
      Polynomial.X ^ m - (Polynomial.X + Polynomial.C h) ^ m ∈ Polynomial.degreeLT ℝ d := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    rw [sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub, neg_mem_iff]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hj_lt : j < d := (Finset.mem_range.mp hj).trans_le hm_le
    refine Polynomial.mem_degreeLT.mpr ?_
    have hdeg1 : (Polynomial.X ^ j : ℝ[X]).degree ≤ ((j : ℕ) : WithBot ℕ) := by simp
    have hdeg2 :
        (Polynomial.X ^ j * Polynomial.C h ^ (m - j) *
            (Nat.choose m j : ℝ[X])).degree ≤
          ((j : ℕ) : WithBot ℕ) := by
      have hC : (Polynomial.C h ^ (m - j) * (Nat.choose m j : ℝ[X])).degree ≤ 0 := by
        rw [← map_pow, ← map_natCast Polynomial.C, ← map_mul]
        exact Polynomial.degree_C_le
      calc (Polynomial.X ^ j * Polynomial.C h ^ (m - j) * (Nat.choose m j : ℝ[X])).degree
          = (Polynomial.X ^ j *
              (Polynomial.C h ^ (m - j) * (Nat.choose m j : ℝ[X]))).degree := by
              rw [mul_assoc]
        _ ≤ (Polynomial.X ^ j : ℝ[X]).degree +
              (Polynomial.C h ^ (m - j) * (Nat.choose m j : ℝ[X])).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ ((j : ℕ) : WithBot ℕ) + 0 := add_le_add hdeg1 hC
        _ = ((j : ℕ) : WithBot ℕ) := add_zero _
    exact lt_of_le_of_lt hdeg2 (WithBot.coe_lt_coe.mpr hj_lt)
  rw [Polynomial.C_mul']
  exact Submodule.smul_mem _ _ hdiff

private lemma fwdDiffSeq_iterate_poly_eq_zero :
    ∀ (d : ℕ) (x₀ h : ℝ) (P : ℝ[X]), P ∈ Polynomial.degreeLT ℝ d → ∀ k : ℕ,
      (fwdDiffSeq^[d] (fun n : ℕ ↦ P.eval (x₀ + (n : ℝ) * h))) k = 0
  | 0, x₀, h, P, hP, k => by
    have h0 : P = 0 := by simpa [Polynomial.mem_degreeLT] using hP
    simp [h0]
  | d + 1, x₀, h, P, hP, k => by
    rw [Function.iterate_succ_apply]
    have hseq :
        fwdDiffSeq (fun n : ℕ ↦ P.eval (x₀ + (n : ℝ) * h)) =
          fun n : ℕ ↦ (P - P.comp (Polynomial.X + Polynomial.C h)).eval (x₀ + (n : ℝ) * h) := by
      ext n
      simp only [fwdDiffSeq, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_one]
      rw [show x₀ + ((n : ℝ) + 1) * h = x₀ + (n : ℝ) * h + h by ring]
    rw [hseq]
    exact fwdDiffSeq_iterate_poly_eq_zero d x₀ h _ (sub_comp_X_add_C_mem_degreeLT d h hP) k

/-- On an equispaced grid `x j = x₀ + j * h` with `h ≠ 0` and `d ≤ N`, `finiteDiffMatrix d N`
is an annihilation matrix of order `d`. -/
theorem isAnnihilationMatrix_finiteDiffMatrix {d N : ℕ} (hd : d ≤ N) (x₀ : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    IsAnnihilationMatrix d (fun j : Fin N ↦ x₀ + (j : ℝ) * h) (finiteDiffMatrix d N) := by
  let x : Fin N → ℝ := fun j ↦ x₀ + (j : ℝ) * h
  have hx : Function.Injective x := fun i j hij ↦ by
    have hmul : (i : ℝ) * h = (j : ℝ) * h := add_left_cancel hij
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hh hmul))
  refine isAnnihilationMatrix_of_surjective_of_le_ker hd hx
    (surjective_mulVec_finiteDiffMatrix d N) ?_
  intro u hu
  obtain ⟨P, hP, rfl⟩ := mem_polyEvalSubspace_iff.mp hu
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  ext k
  have hk_bound : (k : ℕ) + d < N := by
    have hk : (k : ℕ) < N - d := k.isLt
    omega
  let S : Finset (Fin N) :=
    (Finset.range (d + 1)).image fun m ↦ ⟨min (N - 1) ((k : ℕ) + m), by omega⟩
  have hzero : ∀ j ∈ (Finset.univ : Finset (Fin N)), j ∉ S →
      finiteDiffMatrix d N k j * polyEvalVec x P j = 0 := fun j _ hjS ↦ by
    have hnot : ¬ ((k : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) ≤ (k : ℕ) + d) := by
      rintro ⟨hkj, hjd⟩
      apply hjS
      refine Finset.mem_image.mpr ⟨(j : ℕ) - (k : ℕ), Finset.mem_range.mpr (by omega), ?_⟩
      ext
      dsimp
      omega
    simp [finiteDiffMatrix_apply, hnot]
  calc (finiteDiffMatrix d N *ᵥ polyEvalVec x P) k
      = ∑ j : Fin N, finiteDiffMatrix d N k j * polyEvalVec x P j := rfl
    _ = ∑ j ∈ S, finiteDiffMatrix d N k j * polyEvalVec x P j :=
        (Finset.sum_subset (Finset.subset_univ S) hzero).symm
    _ = ∑ m ∈ Finset.range (d + 1),
          (-1 : ℝ) ^ m * (Nat.choose d m : ℝ) * P.eval (x₀ + ((k : ℕ) + m : ℕ) * h) := by
        symm
        refine Finset.sum_nbij (fun m ↦ ⟨min (N - 1) ((k : ℕ) + m), by omega⟩)
          (fun m hm ↦ Finset.mem_image_of_mem _ hm) ?_ ?_ ?_
        · intro m₁ hm₁ m₂ hm₂ heq
          have hm₁' : m₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
          have hm₂' : m₂ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₂)
          have hval := congrArg Fin.val heq
          dsimp at hval
          omega
        · intro j hj
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
          exact ⟨m, hm, rfl⟩
        · intro m hm
          have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hmin : min (N - 1) ((k : ℕ) + m) = (k : ℕ) + m := by omega
          simp [finiteDiffMatrix_apply, polyEvalVec_apply, x, hmin, hm_le]
    _ = (fwdDiffSeq^[d] (fun n : ℕ ↦ P.eval (x₀ + (n : ℝ) * h))) k :=
        (fwdDiffSeq_iterate_eq_sum d (fun n : ℕ ↦ P.eval (x₀ + (n : ℝ) * h)) k).symm
    _ = 0 := fwdDiffSeq_iterate_poly_eq_zero d x₀ h P hP k

end AnnihilationOperators

/-! ### Affine Parametrization of Reproducing Approximants -/

section AffineParametrization

/-- Adding `Dᵀ *ᵥ β` for any `β : Fin (N - d) → ℝ` to a reproducing coefficient vector `a₀`
preserves polynomial reproduction of degree `< d` when `D` is an annihilation matrix. -/
theorem reproducesPolyOrder_add_transpose_mulVec {N d : ℕ} {x : Fin N → ℝ}
    {D : Matrix (Fin (N - d)) (Fin N) ℝ} {a₀ : Fin N → ℝ} {t₀ : ℝ}
    (hD : IsAnnihilationMatrix d x D)
    (ha₀ : ReproducesPolyOrder (dotProductLin a₀) d x t₀) (β : Fin (N - d) → ℝ) :
    ReproducesPolyOrder (dotProductLin (a₀ + Dᵀ *ᵥ β)) d x t₀ := by
  intro P hP
  have hmem : polyEvalVec x P ∈ LinearMap.ker D.mulVecLin := by
    rw [hD.2]
    exact mem_polyEvalSubspace_iff.mpr ⟨P, hP, rfl⟩
  have hD_P : D *ᵥ polyEvalVec x P = 0 := LinearMap.mem_ker.mp hmem
  have hcross : (Dᵀ *ᵥ β) ⬝ᵥ polyEvalVec x P = 0 := by
    calc (Dᵀ *ᵥ β) ⬝ᵥ polyEvalVec x P
        = polyEvalVec x P ⬝ᵥ (Dᵀ *ᵥ β) := dotProduct_comm _ _
      _ = (polyEvalVec x P ᵥ* Dᵀ) ⬝ᵥ β := Matrix.dotProduct_mulVec _ _ _
      _ = (D *ᵥ polyEvalVec x P) ⬝ᵥ β := by rw [Matrix.vecMul_transpose]
      _ = 0 := by rw [hD_P, zero_dotProduct]
  rw [dotProductLin_apply, add_dotProduct, hcross, add_zero]
  exact ha₀ P hP

/-- Under an annihilation matrix `D` and a base reproducing coefficient vector `a₀`, a vector `a`
reproduces polynomials of degree `< d` at `(x, t₀)` if and only if `a = a₀ + Dᵀ *ᵥ β` for some
`β : Fin (N - d) → ℝ`. -/
theorem reproducesPolyOrder_iff_exists_annihilation_mulVec {N d : ℕ} {x : Fin N → ℝ}
    {D : Matrix (Fin (N - d)) (Fin N) ℝ} {a₀ a : Fin N → ℝ} {t₀ : ℝ}
    (hD : IsAnnihilationMatrix d x D)
    (ha₀ : ReproducesPolyOrder (dotProductLin a₀) d x t₀) :
    ReproducesPolyOrder (dotProductLin a) d x t₀ ↔
      ∃ β : Fin (N - d) → ℝ, a = a₀ + Dᵀ *ᵥ β := by
  constructor
  · intro ha
    let e : EuclideanSpace ℝ (Fin N) ≃ₗ[ℝ] (Fin N → ℝ) := WithLp.linearEquiv 2 ℝ (Fin N → ℝ)
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
      (LinearMap.ker D.mulVecLin).map e.symm.toLinearMap
    let R : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
      (LinearMap.range Dᵀ.mulVecLin).map e.symm.toLinearMap
    have hRK : R ≤ Kᗮ := by
      rintro _ ⟨_, ⟨β, rfl⟩, rfl⟩
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨u, hu, rfl⟩
      have hDu : D *ᵥ u = 0 := LinearMap.mem_ker.mp hu
      have hdot : (Dᵀ *ᵥ β) ⬝ᵥ u = 0 := by
        calc (Dᵀ *ᵥ β) ⬝ᵥ u = u ⬝ᵥ (Dᵀ *ᵥ β) := dotProduct_comm _ _
          _ = (u ᵥ* Dᵀ) ⬝ᵥ β := Matrix.dotProduct_mulVec _ _ _
          _ = (D *ᵥ u) ⬝ᵥ β := by rw [Matrix.vecMul_transpose]
          _ = 0 := by rw [hDu, zero_dotProduct]
      have hid : ⟪e.symm (Dᵀ *ᵥ β), e.symm u⟫_ℝ = (Dᵀ *ᵥ β) ⬝ᵥ u :=
        inner_toLp_eq_dotProduct (Dᵀ *ᵥ β) u
      exact hid.trans hdot
    have hrn := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    have hrange : LinearMap.range D.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr hD.1
    rw [hrange, finrank_top, Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hrn
    have hK_fin : Module.finrank ℝ K = Module.finrank ℝ (LinearMap.ker D.mulVecLin) :=
      e.symm.finrank_map_eq (LinearMap.ker D.mulVecLin)
    have hK_orth : Module.finrank ℝ K + Module.finrank ℝ Kᗮ = N := by
      rw [K.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
    have hR_fin : Module.finrank ℝ R = N - d := by
      rw [e.symm.finrank_map_eq, LinearMap.finrank_range_of_inj hD.injective_transpose_mulVec,
        Module.finrank_fin_fun ℝ]
    have hReq : R = Kᗮ := Submodule.eq_of_le_of_finrank_le hRK (by omega)
    have hdiff_mem : e.symm (a - a₀) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨u, hu, rfl⟩
      rw [hD.2] at hu
      obtain ⟨P, hP, rfl⟩ := mem_polyEvalSubspace_iff.mp hu
      have hdot : (a - a₀) ⬝ᵥ polyEvalVec x P = 0 := by
        rw [sub_dotProduct, ← dotProductLin_apply a, ← dotProductLin_apply a₀,
          ha P hP, ha₀ P hP, sub_self]
      simpa [e] using (inner_toLp_eq_dotProduct (a - a₀) (polyEvalVec x P)).trans hdot
    rw [← hReq] at hdiff_mem
    obtain ⟨v, ⟨β, hv⟩, heq⟩ := hdiff_mem
    have hβ : Dᵀ *ᵥ β = a - a₀ := by
      have hv' : Dᵀ *ᵥ β = v := hv
      rw [hv']
      exact e.symm.injective heq
    exact ⟨β, eq_add_of_sub_eq' hβ.symm⟩
  · rintro ⟨β, rfl⟩
    exact reproducesPolyOrder_add_transpose_mulVec hD ha₀ β

/-- Under an annihilation matrix `D` and a base reproducing coefficient vector `a₀`, every
reproducing coefficient vector `a` admits a unique parameter `β : Fin (N - d) → ℝ` such that
`a = a₀ + Dᵀ *ᵥ β`. -/
theorem existsUnique_beta_of_reproducesPolyOrder {N d : ℕ} {x : Fin N → ℝ}
    {D : Matrix (Fin (N - d)) (Fin N) ℝ} {a₀ a : Fin N → ℝ} {t₀ : ℝ}
    (hD : IsAnnihilationMatrix d x D)
    (ha₀ : ReproducesPolyOrder (dotProductLin a₀) d x t₀)
    (ha : ReproducesPolyOrder (dotProductLin a) d x t₀) :
    ∃! β : Fin (N - d) → ℝ, a = a₀ + Dᵀ *ᵥ β := by
  obtain ⟨β, hβ⟩ := (reproducesPolyOrder_iff_exists_annihilation_mulVec hD ha₀).mp ha
  refine ⟨β, hβ, fun β' hβ' ↦ ?_⟩
  apply hD.injective_transpose_mulVec
  exact add_left_cancel (hβ'.symm.trans hβ)

end AffineParametrization

/-! ### Existence, Uniqueness, and Smoothness of Minimum-Variance Approximants -/

section MinimumVarianceExistence

/-- If `Ωhat` is positive definite and `D` is an annihilation matrix, then `D * Ωhat * Dᵀ` is
positive definite. -/
theorem posDef_annihilation_sandwich {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ}
    (hΩhat : Ωhat.PosDef) (hD : IsAnnihilationMatrix d x D) :
    (D * Ωhat * Dᵀ).PosDef := by
  have hvec : Function.Injective D.vecMul := by
    have heq : D.vecMul = Dᵀ.mulVec := funext fun v ↦ (Matrix.mulVec_transpose D v).symm
    rw [heq]
    exact hD.injective_transpose_mulVec
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΩhat.mul_mul_conjTranspose_same hvec

/-- Optimal unconstrained parameter `β* := -((D * Ωhat * Dᵀ)⁻¹ *ᵥ ((D * Ωhat) *ᵥ a₀))` solving
the affine minimum-variance problem. -/
noncomputable def minVarBeta {N d : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (D : Matrix (Fin (N - d)) (Fin N) ℝ) (a₀ : Fin N → ℝ) : Fin (N - d) → ℝ :=
  -((D * Ωhat * Dᵀ)⁻¹ *ᵥ ((D * Ωhat) *ᵥ a₀))

/-- Definitional equation for `Papers.arxiv_2412_01287.minVarBeta`. -/
theorem minVarBeta_def {N d : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (D : Matrix (Fin (N - d)) (Fin N) ℝ) (a₀ : Fin N → ℝ) :
    minVarBeta Ωhat D a₀ = -((D * Ωhat * Dᵀ)⁻¹ *ᵥ ((D * Ωhat) *ᵥ a₀)) := rfl

/-- Minimum-variance coefficient vector expressed via an annihilation matrix `D` and base vector
`a₀`: `(1 - Dᵀ * (D * Ωhat * Dᵀ)⁻¹ * D * Ωhat) *ᵥ a₀`. -/
noncomputable def minVarFromAnnihilation {N d : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (D : Matrix (Fin (N - d)) (Fin N) ℝ) (a₀ : Fin N → ℝ) : Fin N → ℝ :=
  (1 - Dᵀ * (D * Ωhat * Dᵀ)⁻¹ * D * Ωhat) *ᵥ a₀

/-- Definitional equation for `Papers.arxiv_2412_01287.minVarFromAnnihilation`. -/
theorem minVarFromAnnihilation_def {N d : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (D : Matrix (Fin (N - d)) (Fin N) ℝ) (a₀ : Fin N → ℝ) :
    minVarFromAnnihilation Ωhat D a₀ =
      (1 - Dᵀ * (D * Ωhat * Dᵀ)⁻¹ * D * Ωhat) *ᵥ a₀ := rfl

/-- The annihilation formula `minVarFromAnnihilation Ωhat D a₀` equals
`a₀ + Dᵀ *ᵥ minVarBeta Ωhat D a₀`. -/
theorem minVarFromAnnihilation_eq_add_transpose_mulVec {N d : ℕ}
    (Ωhat : Matrix (Fin N) (Fin N) ℝ) (D : Matrix (Fin (N - d)) (Fin N) ℝ) (a₀ : Fin N → ℝ) :
    minVarFromAnnihilation Ωhat D a₀ = a₀ + Dᵀ *ᵥ minVarBeta Ωhat D a₀ := by
  rw [minVarFromAnnihilation_def, minVarBeta_def]
  calc (1 - Dᵀ * (D * Ωhat * Dᵀ)⁻¹ * D * Ωhat) *ᵥ a₀
      = a₀ - (Dᵀ * (D * Ωhat * Dᵀ)⁻¹ * (D * Ωhat)) *ᵥ a₀ := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.mul_assoc (Dᵀ * (D * Ωhat * Dᵀ)⁻¹) D Ωhat]
    _ = a₀ + Dᵀ *ᵥ (-((D * Ωhat * Dᵀ)⁻¹ *ᵥ ((D * Ωhat) *ᵥ a₀))) := by
          rw [sub_eq_add_neg, Matrix.mulVec_neg, Matrix.mul_assoc Dᵀ,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Normal-equation identity `(D * Ωhat) *ᵥ minVarFromAnnihilation Ωhat D a₀ = 0` when `Ωhat` is
positive definite and `D` is an annihilation matrix. -/
theorem annihilation_mul_cov_mulVec_minVar {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ}
    (hΩhat : Ωhat.PosDef) (hD : IsAnnihilationMatrix d x D) (a₀ : Fin N → ℝ) :
    (D * Ωhat) *ᵥ minVarFromAnnihilation Ωhat D a₀ = 0 := by
  have hG : (D * Ωhat * Dᵀ).PosDef := posDef_annihilation_sandwich hΩhat hD
  have hG_det : IsUnit (D * Ωhat * Dᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [minVarFromAnnihilation_eq_add_transpose_mulVec, minVarBeta_def, Matrix.mulVec_add,
    Matrix.mulVec_neg, Matrix.mulVec_neg]
  calc (D * Ωhat) *ᵥ a₀ +
          -((D * Ωhat) *ᵥ (Dᵀ *ᵥ ((D * Ωhat * Dᵀ)⁻¹ *ᵥ ((D * Ωhat) *ᵥ a₀))))
      = (D * Ωhat) *ᵥ a₀ +
          -(((D * Ωhat * Dᵀ) * (D * Ωhat * Dᵀ)⁻¹) *ᵥ ((D * Ωhat) *ᵥ a₀)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = 0 := by rw [Matrix.mul_nonsing_inv _ hG_det, Matrix.one_mulVec, add_neg_cancel]

private lemma unconstrained_quad_decomp {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ}
    (hΩhat : Ωhat.PosDef) (hD : IsAnnihilationMatrix d x D) (a₀ : Fin N → ℝ)
    (γ : Fin (N - d) → ℝ) :
    let aStar := minVarFromAnnihilation Ωhat D a₀
    let βStar := minVarBeta Ωhat D a₀
    let δ := γ - βStar
    (a₀ + Dᵀ *ᵥ γ) ⬝ᵥ (Ωhat *ᵥ (a₀ + Dᵀ *ᵥ γ)) =
      aStar ⬝ᵥ (Ωhat *ᵥ aStar) + δ ⬝ᵥ ((D * Ωhat * Dᵀ) *ᵥ δ) := by
  intro aStar βStar δ
  have haStar_eq : a₀ + Dᵀ *ᵥ γ = aStar + Dᵀ *ᵥ δ := by
    rw [show aStar = a₀ + Dᵀ *ᵥ βStar from
      minVarFromAnnihilation_eq_add_transpose_mulVec Ωhat D a₀]
    rw [add_assoc, ← Matrix.mulVec_add, add_sub_cancel]
  have hsymm : Ωhatᵀ = Ωhat := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΩhat.isHermitian.eq
  have hDa : (D * Ωhat) *ᵥ aStar = 0 := annihilation_mul_cov_mulVec_minVar hΩhat hD a₀
  have hcross1 : (Dᵀ *ᵥ δ) ⬝ᵥ (Ωhat *ᵥ aStar) = 0 := by
    calc (Dᵀ *ᵥ δ) ⬝ᵥ (Ωhat *ᵥ aStar)
        = (Ωhat *ᵥ aStar) ⬝ᵥ (Dᵀ *ᵥ δ) := dotProduct_comm _ _
      _ = ((Ωhat *ᵥ aStar) ᵥ* Dᵀ) ⬝ᵥ δ := Matrix.dotProduct_mulVec _ _ _
      _ = (D *ᵥ (Ωhat *ᵥ aStar)) ⬝ᵥ δ := by rw [Matrix.vecMul_transpose]
      _ = ((D * Ωhat) *ᵥ aStar) ⬝ᵥ δ := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hDa, zero_dotProduct]
  have hcross2 : aStar ⬝ᵥ (Ωhat *ᵥ (Dᵀ *ᵥ δ)) = 0 := by
    calc aStar ⬝ᵥ (Ωhat *ᵥ (Dᵀ *ᵥ δ))
        = (aStar ᵥ* Ωhat) ⬝ᵥ (Dᵀ *ᵥ δ) := Matrix.dotProduct_mulVec _ _ _
      _ = (Ωhatᵀ *ᵥ aStar) ⬝ᵥ (Dᵀ *ᵥ δ) := by rw [← Matrix.mulVec_transpose]
      _ = (Ωhat *ᵥ aStar) ⬝ᵥ (Dᵀ *ᵥ δ) := by rw [hsymm]
      _ = (Dᵀ *ᵥ δ) ⬝ᵥ (Ωhat *ᵥ aStar) := dotProduct_comm _ _
      _ = 0 := hcross1
  have hquad : (Dᵀ *ᵥ δ) ⬝ᵥ (Ωhat *ᵥ (Dᵀ *ᵥ δ)) = δ ⬝ᵥ ((D * Ωhat * Dᵀ) *ᵥ δ) := by
    calc (Dᵀ *ᵥ δ) ⬝ᵥ (Ωhat *ᵥ (Dᵀ *ᵥ δ))
        = ((Dᵀ *ᵥ δ) ᵥ* Ωhat) ⬝ᵥ (Dᵀ *ᵥ δ) := Matrix.dotProduct_mulVec _ _ _
      _ = ((δ ᵥ* D) ᵥ* Ωhat) ⬝ᵥ (Dᵀ *ᵥ δ) := by rw [Matrix.mulVec_transpose]
      _ = (δ ᵥ* (D * Ωhat)) ⬝ᵥ (Dᵀ *ᵥ δ) := by rw [Matrix.vecMul_vecMul]
      _ = δ ⬝ᵥ ((D * Ωhat) *ᵥ (Dᵀ *ᵥ δ)) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = δ ⬝ᵥ ((D * Ωhat * Dᵀ) *ᵥ δ) := by rw [Matrix.mulVec_mulVec]
  rw [haStar_eq, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hcross1, hcross2, hquad, add_zero, zero_add]

/-- Unconstrained variational optimality: `minVarBeta Ωhat D a₀` minimizes
`β ↦ (a₀ + Dᵀ *ᵥ β) ⬝ᵥ (Ωhat *ᵥ (a₀ + Dᵀ *ᵥ β))` over `Fin (N - d) → ℝ`. -/
theorem isLeast_unconstrained_minVar {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ}
    (hΩhat : Ωhat.PosDef) (hD : IsAnnihilationMatrix d x D) (a₀ : Fin N → ℝ) :
    IsLeast
      (Set.range fun β : Fin (N - d) → ℝ ↦
        (a₀ + Dᵀ *ᵥ β) ⬝ᵥ (Ωhat *ᵥ (a₀ + Dᵀ *ᵥ β)))
      ((a₀ + Dᵀ *ᵥ minVarBeta Ωhat D a₀) ⬝ᵥ
        (Ωhat *ᵥ (a₀ + Dᵀ *ᵥ minVarBeta Ωhat D a₀))) := by
  refine ⟨⟨minVarBeta Ωhat D a₀, rfl⟩, ?_⟩
  rintro _ ⟨β, rfl⟩
  dsimp only
  have hdecomp := unconstrained_quad_decomp hΩhat hD a₀ β
  dsimp only at hdecomp
  rw [minVarFromAnnihilation_eq_add_transpose_mulVec] at hdecomp
  rw [hdecomp]
  have hG : (D * Ωhat * Dᵀ).PosDef := posDef_annihilation_sandwich hΩhat hD
  have hnonneg : 0 ≤ (β - minVarBeta Ωhat D a₀) ⬝ᵥ
      ((D * Ωhat * Dᵀ) *ᵥ (β - minVarBeta Ωhat D a₀)) := by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg (β - minVarBeta Ωhat D a₀)
  exact le_add_of_nonneg_right hnonneg

/-- Uniqueness of the unconstrained minimizer: `β` achieves the minimum quadratic value at
`minVarBeta Ωhat D a₀` if and only if `β = minVarBeta Ωhat D a₀`. -/
theorem eq_minVarBeta_iff_unconstrained_eq {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ}
    (hΩhat : Ωhat.PosDef) (hD : IsAnnihilationMatrix d x D) (a₀ : Fin N → ℝ)
    (β : Fin (N - d) → ℝ) :
    (a₀ + Dᵀ *ᵥ β) ⬝ᵥ (Ωhat *ᵥ (a₀ + Dᵀ *ᵥ β)) =
        (a₀ + Dᵀ *ᵥ minVarBeta Ωhat D a₀) ⬝ᵥ
          (Ωhat *ᵥ (a₀ + Dᵀ *ᵥ minVarBeta Ωhat D a₀)) ↔
      β = minVarBeta Ωhat D a₀ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdecomp := unconstrained_quad_decomp hΩhat hD a₀ β
  dsimp only at hdecomp
  rw [minVarFromAnnihilation_eq_add_transpose_mulVec] at hdecomp
  rw [heq] at hdecomp
  have hzero : (β - minVarBeta Ωhat D a₀) ⬝ᵥ
      ((D * Ωhat * Dᵀ) *ᵥ (β - minVarBeta Ωhat D a₀)) = 0 := by linarith
  by_contra hne
  have hG : (D * Ωhat * Dᵀ).PosDef := posDef_annihilation_sandwich hΩhat hD
  have hpos : 0 < (β - minVarBeta Ωhat D a₀) ⬝ᵥ
      ((D * Ωhat * Dᵀ) *ᵥ (β - minVarBeta Ωhat D a₀)) := by
    simpa using hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  exact hpos.ne' hzero

/-- Cholesky Euclidean-norm unconstrained optimality: when `Ωᵀ * Ω = Ωhat` and `Ωhat` is positive
definite, `minVarBeta Ωhat D a₀` minimizes `β ↦ ‖WithLp.toLp 2 (Ω *ᵥ (a₀ + Dᵀ *ᵥ β))‖ ^ 2`. -/
theorem isLeast_unconstrained_minVar_norm_sq {N d : ℕ} {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ}
    (hΩ : Ωᵀ * Ω = Ωhat) (hΩhat : Ωhat.PosDef) (hD : IsAnnihilationMatrix d x D)
    (a₀ : Fin N → ℝ) :
    IsLeast
      (Set.range fun β : Fin (N - d) → ℝ ↦
        ‖WithLp.toLp 2 (Ω *ᵥ (a₀ + Dᵀ *ᵥ β))‖ ^ 2)
      (‖WithLp.toLp 2 (Ω *ᵥ (a₀ + Dᵀ *ᵥ minVarBeta Ωhat D a₀))‖ ^ 2) := by
  simpa only [dotProduct_mulVec_eq_norm_sq hΩ] using
    isLeast_unconstrained_minVar hΩhat hD a₀

/-- Uniqueness for the Cholesky Euclidean-norm unconstrained problem: when `Ωᵀ * Ω = Ωhat` and
`Ωhat` is positive definite, `‖WithLp.toLp 2 (Ω *ᵥ (a₀ + Dᵀ *ᵥ β))‖ ^ 2` attains its minimum at
`minVarBeta Ωhat D a₀` if and only if `β = minVarBeta Ωhat D a₀`. -/
theorem eq_minVarBeta_iff_unconstrained_norm_sq_eq {N d : ℕ}
    {Ω Ωhat : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ}
    (hΩ : Ωᵀ * Ω = Ωhat) (hΩhat : Ωhat.PosDef) (hD : IsAnnihilationMatrix d x D)
    (a₀ : Fin N → ℝ) (β : Fin (N - d) → ℝ) :
    ‖WithLp.toLp 2 (Ω *ᵥ (a₀ + Dᵀ *ᵥ β))‖ ^ 2 =
        ‖WithLp.toLp 2 (Ω *ᵥ (a₀ + Dᵀ *ᵥ minVarBeta Ωhat D a₀))‖ ^ 2 ↔
      β = minVarBeta Ωhat D a₀ := by
  simpa only [dotProduct_mulVec_eq_norm_sq hΩ] using
    eq_minVarBeta_iff_unconstrained_eq hΩhat hD a₀ β

/-- When `Ωhat` is positive definite, `D` is an annihilation matrix, and `a₀` reproduces
`Π_{d-1}` at `(x, t₀)`, the vector `minVarFromAnnihilation Ωhat D a₀` is minimum-variance. -/
theorem isMinVarCoeffs_minVarFromAnnihilation {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ} {a₀ : Fin N → ℝ} {t₀ : ℝ}
    (hΩhat : Ωhat.PosDef) (hD : IsAnnihilationMatrix d x D)
    (ha₀ : ReproducesPolyOrder (dotProductLin a₀) d x t₀) :
    IsMinVarCoeffs Ωhat x t₀ d (minVarFromAnnihilation Ωhat D a₀) := by
  rw [isMinVarCoeffs_iff, minVarFromAnnihilation_eq_add_transpose_mulVec]
  refine ⟨reproducesPolyOrder_add_transpose_mulVec hD ha₀ (minVarBeta Ωhat D a₀), ?_⟩
  intro b hb
  obtain ⟨β, rfl⟩ := (reproducesPolyOrder_iff_exists_annihilation_mulVec hD ha₀).mp hb
  exact (isLeast_unconstrained_minVar hΩhat hD a₀).2 ⟨β, rfl⟩

/-- Uniqueness of minimum-variance coefficient vectors by strict convexity: whenever `Ωhat` is
positive definite, any two minimum-variance coefficient vectors coincide. -/
theorem eq_of_isMinVarCoeffs {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {t₀ : ℝ} {a₁ a₂ : Fin N → ℝ}
    (hΩhat : Ωhat.PosDef) (ha₁ : IsMinVarCoeffs Ωhat x t₀ d a₁)
    (ha₂ : IsMinVarCoeffs Ωhat x t₀ d a₂) : a₁ = a₂ := by
  have ha₁' := (isMinVarCoeffs_iff Ωhat x t₀ d a₁).mp ha₁
  have ha₂' := (isMinVarCoeffs_iff Ωhat x t₀ d a₂).mp ha₂
  let m : Fin N → ℝ := (1 / 2 : ℝ) • (a₁ + a₂)
  have hm : ReproducesPolyOrder (dotProductLin m) d x t₀ := by
    intro P hP
    rw [dotProductLin_apply, show m = (1 / 2 : ℝ) • (a₁ + a₂) from rfl, smul_dotProduct,
      add_dotProduct, smul_eq_mul, ← dotProductLin_apply a₁, ← dotProductLin_apply a₂,
      ha₁'.1 P hP, ha₂'.1 P hP]
    ring
  have h12 : a₁ ⬝ᵥ (Ωhat *ᵥ a₁) = a₂ ⬝ᵥ (Ωhat *ᵥ a₂) :=
    le_antisymm (ha₁'.2 a₂ ha₂'.1) (ha₂'.2 a₁ ha₁'.1)
  have hle : a₁ ⬝ᵥ (Ωhat *ᵥ a₁) ≤ m ⬝ᵥ (Ωhat *ᵥ m) := ha₁'.2 m hm
  have hsymm : Ωhatᵀ = Ωhat := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΩhat.isHermitian.eq
  have hcross : a₁ ⬝ᵥ (Ωhat *ᵥ a₂) = a₂ ⬝ᵥ (Ωhat *ᵥ a₁) := by
    calc a₁ ⬝ᵥ (Ωhat *ᵥ a₂)
        = (a₁ ᵥ* Ωhat) ⬝ᵥ a₂ := Matrix.dotProduct_mulVec _ _ _
      _ = (Ωhatᵀ *ᵥ a₁) ⬝ᵥ a₂ := by rw [← Matrix.mulVec_transpose]
      _ = (Ωhat *ᵥ a₁) ⬝ᵥ a₂ := by rw [hsymm]
      _ = a₂ ⬝ᵥ (Ωhat *ᵥ a₁) := dotProduct_comm _ _
  have hpara :
      m ⬝ᵥ (Ωhat *ᵥ m) + (1 / 4 : ℝ) * ((a₁ - a₂) ⬝ᵥ (Ωhat *ᵥ (a₁ - a₂))) =
        (1 / 2 : ℝ) * (a₁ ⬝ᵥ (Ωhat *ᵥ a₁)) + (1 / 2 : ℝ) * (a₂ ⬝ᵥ (Ωhat *ᵥ a₂)) := by
    simp only [m, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, smul_dotProduct,
      dotProduct_smul, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul,
      hcross]
    ring
  have hdiff_le : (a₁ - a₂) ⬝ᵥ (Ωhat *ᵥ (a₁ - a₂)) ≤ 0 := by linarith
  by_contra hne
  have hpos : 0 < (a₁ - a₂) ⬝ᵥ (Ωhat *ᵥ (a₁ - a₂)) := by
    simpa using hΩhat.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Canonical minimum-variance coefficient vector defined via the weighted minimum-norm solve
`Matrix.weightedMinNormSol Ωhat⁻¹ (vandermondeRect d x) (fun s : Fin d ↦ t₀ ^ (s : ℕ))`. -/
noncomputable def minVarCoeffs {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (t₀ : ℝ) (d : ℕ) : Fin N → ℝ :=
  Matrix.weightedMinNormSol Ωhat⁻¹ (vandermondeRect d x) (fun s : Fin d ↦ t₀ ^ (s : ℕ))

/-- Definitional equation for `Papers.arxiv_2412_01287.minVarCoeffs`. -/
theorem minVarCoeffs_def {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (t₀ : ℝ) (d : ℕ) :
    minVarCoeffs Ωhat x t₀ d =
      Matrix.weightedMinNormSol Ωhat⁻¹ (vandermondeRect d x) (fun s : Fin d ↦ t₀ ^ (s : ℕ)) :=
  rfl

/-- On an injective grid `x : Fin N → ℝ` with `d ≤ N` and positive-definite `Ωhat`, the Gram
matrix `vandermondeRect d x * Ωhat⁻¹ * (vandermondeRect d x)ᵀ` is invertible. -/
theorem isUnit_vandermondeRect_gram {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} (hΩhat : Ωhat.PosDef) (hd : d ≤ N) (hx : Function.Injective x) :
    IsUnit (vandermondeRect d x * Ωhat⁻¹ * (vandermondeRect d x)ᵀ) := by
  have hvec : Function.Injective (vandermondeRect d x).vecMul := by
    have heq : (vandermondeRect d x).vecMul = (vandermondeRect d x)ᵀ.mulVec :=
      funext fun v ↦ (Matrix.mulVec_transpose (vandermondeRect d x) v).symm
    rw [heq]
    exact injective_transpose_mulVec_of_surjective (surjective_mulVec_vandermondeRect hd hx)
  have hpos : (vandermondeRect d x * Ωhat⁻¹ * (vandermondeRect d x)ᵀ).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΩhat.inv.mul_mul_conjTranspose_same hvec
  exact hpos.isUnit

/-- When `Ωhat` is positive definite, `d ≤ N`, and `x` is injective, `minVarCoeffs Ωhat x t₀ d`
is a minimum-variance coefficient vector. -/
theorem isMinVarCoeffs_minVarCoeffs {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} (hΩhat : Ωhat.PosDef) (hd : d ≤ N) (hx : Function.Injective x) (t₀ : ℝ) :
    IsMinVarCoeffs Ωhat x t₀ d (minVarCoeffs Ωhat x t₀ d) := by
  let C : Matrix (Fin d) (Fin N) ℝ := vandermondeRect d x
  let rhs : Fin d → ℝ := fun s ↦ t₀ ^ (s : ℕ)
  have hW : (Ωhat⁻¹).PosDef := hΩhat.inv
  have hCW : IsUnit (C * Ωhat⁻¹ * Cᵀ) := isUnit_vandermondeRect_gram hΩhat hd hx
  have hrange : ∃ v : Fin N → ℝ, C *ᵥ v = rhs := surjective_mulVec_vandermondeRect hd hx rhs
  have hsol_eq : minVarCoeffs Ωhat x t₀ d = Matrix.weightedMinNormSolPinv Ωhat⁻¹ C rhs := by
    rw [minVarCoeffs_def]
    exact (Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hCW rhs).symm
  have hleast := Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hW C hrange
  have hdet : IsUnit Ωhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hΩhat.isUnit
  have hWinv : (Ωhat⁻¹)⁻¹ = Ωhat := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hdet)
  rw [isMinVarCoeffs_iff, hsol_eq]
  refine ⟨reproducesPolyOrder_iff_vandermonde.mpr
      (Matrix.mulVec_weightedMinNormSolPinv hW hrange), fun b hb ↦ ?_⟩
  have hb_mem : b ∈ {p : Fin N → ℝ | C *ᵥ p = rhs} :=
    reproducesPolyOrder_iff_vandermonde.mp hb
  simpa only [hWinv] using hleast.2 ⟨b, hb_mem, rfl⟩

/-- When `Ωhat` is positive definite, `d ≤ N`, and `x` is injective, there exists a unique
minimum-variance coefficient vector. -/
theorem existsUnique_isMinVarCoeffs {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} (hΩhat : Ωhat.PosDef) (hd : d ≤ N) (hx : Function.Injective x) (t₀ : ℝ) :
    ∃! a : Fin N → ℝ, IsMinVarCoeffs Ωhat x t₀ d a :=
  ⟨minVarCoeffs Ωhat x t₀ d, isMinVarCoeffs_minVarCoeffs hΩhat hd hx t₀,
    fun _ ha ↦ eq_of_isMinVarCoeffs hΩhat ha (isMinVarCoeffs_minVarCoeffs hΩhat hd hx t₀)⟩

/-- Independence of `a₀` and `D`: for any annihilation matrix `D` and base reproducing vector
`a₀`, `minVarFromAnnihilation Ωhat D a₀` equals `minVarCoeffs Ωhat x t₀ d`. -/
theorem minVarFromAnnihilation_eq_minVarCoeffs {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {D : Matrix (Fin (N - d)) (Fin N) ℝ} {a₀ : Fin N → ℝ} {t₀ : ℝ}
    (hΩhat : Ωhat.PosDef) (hd : d ≤ N) (hx : Function.Injective x)
    (hD : IsAnnihilationMatrix d x D)
    (ha₀ : ReproducesPolyOrder (dotProductLin a₀) d x t₀) :
    minVarFromAnnihilation Ωhat D a₀ = minVarCoeffs Ωhat x t₀ d :=
  eq_of_isMinVarCoeffs hΩhat (isMinVarCoeffs_minVarFromAnnihilation hΩhat hD ha₀)
    (isMinVarCoeffs_minVarCoeffs hΩhat hd hx t₀)

/-- The canonical minimum-variance coefficient map `t₀ ↦ minVarCoeffs Ωhat x t₀ d` is `C^∞` as a
function of `t₀`. -/
theorem contDiff_minVarCoeffs {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (d : ℕ) :
    ContDiff ℝ ⊤ fun t₀ : ℝ ↦ minVarCoeffs Ωhat x t₀ d := by
  simp only [minVarCoeffs_def, Matrix.weightedMinNormSol_def]
  rw [contDiff_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun s _ ↦ contDiff_const.mul (contDiff_id.pow (s : ℕ))

end MinimumVarianceExistence

/-! ### Polynomial Structure of Minimum-Variance Approximants -/

section PolynomialStructure

/-- If `a` is minimum-variance for positive-definite `Ωhat` on an injective grid `x`, then
`Ωhat *ᵥ a` agrees with the grid evaluation of some polynomial `Q` of degree `< d`. -/
theorem exists_degreeLT_eq_mulVec_minVarCoeffs {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {t₀ : ℝ} {a : Fin N → ℝ}
    (hΩhat : Ωhat.PosDef) (ha : IsMinVarCoeffs Ωhat x t₀ d a) (hx : Function.Injective x) :
    ∃ Q ∈ Polynomial.degreeLT ℝ d, Ωhat *ᵥ a = polyEvalVec x Q := by
  by_cases hd : d ≤ N
  · obtain ⟨D, hD⟩ := exists_isAnnihilationMatrix hd hx
    have ha_eq : a = minVarFromAnnihilation Ωhat D a :=
      eq_of_isMinVarCoeffs hΩhat ha
        (isMinVarCoeffs_minVarFromAnnihilation hΩhat hD
          ((isMinVarCoeffs_iff Ωhat x t₀ d a).mp ha).1)
    have hker : Ωhat *ᵥ a ∈ LinearMap.ker D.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ha_eq]
      exact annihilation_mul_cov_mulVec_minVar hΩhat hD a
    rw [hD.2, mem_polyEvalSubspace_iff] at hker
    obtain ⟨Q, hQ, hQeq⟩ := hker
    exact ⟨Q, hQ, hQeq.symm⟩
  · have htop : polyEvalSubspace N x = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_polyEvalSubspace le_rfl hx, Module.finrank_fin_fun ℝ]
    have hmem : Ωhat *ᵥ a ∈ polyEvalSubspace N x := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨Q, hQ, hQeq⟩ := mem_polyEvalSubspace_iff.mp hmem
    have hNd : N ≤ d := le_of_not_ge hd
    have hQd : Q ∈ Polynomial.degreeLT ℝ d :=
      Polynomial.mem_degreeLT.mpr
        (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hQ) (WithBot.coe_le_coe.mpr hNd))
    exact ⟨Q, hQd, hQeq.symm⟩

/-- For uncorrelated equal-variance noise `Ωhat = c • 1` (`0 < c`) on an injective grid `x`, a
minimum-variance coefficient vector `a` itself agrees with the grid evaluation of some
polynomial `Q` of degree `< d`. -/
theorem exists_degreeLT_eq_minVarCoeffs_of_smul_one {N d : ℕ} {c : ℝ} (hc : 0 < c)
    {x : Fin N → ℝ} {t₀ : ℝ} {a : Fin N → ℝ}
    (ha : IsMinVarCoeffs (c • (1 : Matrix (Fin N) (Fin N) ℝ)) x t₀ d a)
    (hx : Function.Injective x) :
    ∃ Q ∈ Polynomial.degreeLT ℝ d, a = polyEvalVec x Q := by
  have hpos : (c • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef := by
    simpa using (Matrix.PosDef.one (n := Fin N) (R := ℝ)).smul hc
  obtain ⟨Q, hQ, hQeq⟩ := exists_degreeLT_eq_mulVec_minVarCoeffs hpos ha hx
  refine ⟨c⁻¹ • Q, Submodule.smul_mem _ _ hQ, ?_⟩
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hQeq
  rw [polyEvalVec_smul, ← hQeq, inv_smul_smul₀ hc.ne']

end PolynomialStructure

/-! ### Characterization, Reduced `d × d` System, and Covariance Scaling -/

section CharacterizationAndScaling

private lemma isMinVarCoeffs_of_reproducesPolyOrder_of_eq_inv_mulVec {N d : ℕ}
    {Ωhat : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} {t₀ : ℝ} {a : Fin N → ℝ}
    (hΩhat : Ωhat.PosDef) (ha : ReproducesPolyOrder (dotProductLin a) d x t₀)
    {Q : ℝ[X]} (hQ : Q ∈ Polynomial.degreeLT ℝ d) (haQ : a = Ωhat⁻¹ *ᵥ polyEvalVec x Q) :
    IsMinVarCoeffs Ωhat x t₀ d a := by
  rw [isMinVarCoeffs_iff]
  refine ⟨ha, fun b hb ↦ ?_⟩
  have hdet : IsUnit Ωhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hΩhat.isUnit
  have hΩa : Ωhat *ᵥ a = polyEvalVec x Q := by
    rw [haQ, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsymm : Ωhatᵀ = Ωhat := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hΩhat.isHermitian.eq
  have horth1 : (b - a) ⬝ᵥ (Ωhat *ᵥ a) = 0 := by
    rw [hΩa, sub_dotProduct, ← dotProductLin_apply b, ← dotProductLin_apply a,
      hb Q hQ, ha Q hQ, sub_self]
  have horth2 : a ⬝ᵥ (Ωhat *ᵥ (b - a)) = 0 := by
    calc a ⬝ᵥ (Ωhat *ᵥ (b - a))
        = (a ᵥ* Ωhat) ⬝ᵥ (b - a) := Matrix.dotProduct_mulVec _ _ _
      _ = (Ωhatᵀ *ᵥ a) ⬝ᵥ (b - a) := by rw [← Matrix.mulVec_transpose]
      _ = (Ωhat *ᵥ a) ⬝ᵥ (b - a) := by rw [hsymm]
      _ = (b - a) ⬝ᵥ (Ωhat *ᵥ a) := dotProduct_comm _ _
      _ = 0 := horth1
  have hb_eq : b = a + (b - a) := (add_sub_cancel a b).symm
  have hdecomp :
      b ⬝ᵥ (Ωhat *ᵥ b) = a ⬝ᵥ (Ωhat *ᵥ a) + (b - a) ⬝ᵥ (Ωhat *ᵥ (b - a)) := by
    conv_lhs => rw [hb_eq]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2,
      add_zero, zero_add]
  rw [hdecomp]
  have hnonneg : 0 ≤ (b - a) ⬝ᵥ (Ωhat *ᵥ (b - a)) := by
    simpa using hΩhat.posSemidef.dotProduct_mulVec_nonneg (b - a)
  exact le_add_of_nonneg_right hnonneg

/-- Characterization of optimality: a reproducing coefficient vector `a` is minimum-variance for
positive-definite `Ωhat` on an injective grid `x` if and only if `a = Ωhat⁻¹ *ᵥ polyEvalVec x Q`
for some polynomial `Q` of degree `< d`. -/
theorem isMinVarCoeffs_iff_exists_degreeLT {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} {t₀ : ℝ} {a : Fin N → ℝ}
    (hΩhat : Ωhat.PosDef) (hx : Function.Injective x)
    (ha : ReproducesPolyOrder (dotProductLin a) d x t₀) :
    IsMinVarCoeffs Ωhat x t₀ d a ↔
      ∃ Q ∈ Polynomial.degreeLT ℝ d, a = Ωhat⁻¹ *ᵥ polyEvalVec x Q := by
  constructor
  · intro hmin
    obtain ⟨Q, hQ, hQeq⟩ := exists_degreeLT_eq_mulVec_minVarCoeffs hΩhat hmin hx
    have hdet : IsUnit Ωhat.det := (Matrix.isUnit_iff_isUnit_det _).mp hΩhat.isUnit
    refine ⟨Q, hQ, ?_⟩
    calc a = 1 *ᵥ a := (Matrix.one_mulVec a).symm
      _ = (Ωhat⁻¹ * Ωhat) *ᵥ a := by rw [Matrix.nonsing_inv_mul _ hdet]
      _ = Ωhat⁻¹ *ᵥ (Ωhat *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Ωhat⁻¹ *ᵥ polyEvalVec x Q := by rw [hQeq]
  · rintro ⟨Q, hQ, haQ⟩
    exact isMinVarCoeffs_of_reproducesPolyOrder_of_eq_inv_mulVec hΩhat ha hQ haQ

/-- Reduced `d × d` linear system: when `Ωhat` is positive definite, `d ≤ N`, and `x` is
injective, there exists a unique `c : Fin d → ℝ` solving
`(vandermondeRect d x * Ωhat⁻¹ * (vandermondeRect d x)ᵀ) *ᵥ c = fun s : Fin d ↦ t₀ ^ (s : ℕ)`,
and for this `c`, `Ωhat⁻¹ *ᵥ ((vandermondeRect d x)ᵀ *ᵥ c) = minVarCoeffs Ωhat x t₀ d`. -/
theorem existsUnique_d_times_d_system {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} (hΩhat : Ωhat.PosDef) (hd : d ≤ N) (hx : Function.Injective x) (t₀ : ℝ) :
    (∃! c : Fin d → ℝ,
        (vandermondeRect d x * Ωhat⁻¹ * (vandermondeRect d x)ᵀ) *ᵥ c =
          fun s : Fin d ↦ t₀ ^ (s : ℕ)) ∧
      ∀ c : Fin d → ℝ,
        (vandermondeRect d x * Ωhat⁻¹ * (vandermondeRect d x)ᵀ) *ᵥ c =
            (fun s : Fin d ↦ t₀ ^ (s : ℕ)) →
          Ωhat⁻¹ *ᵥ ((vandermondeRect d x)ᵀ *ᵥ c) = minVarCoeffs Ωhat x t₀ d := by
  let G : Matrix (Fin d) (Fin d) ℝ := vandermondeRect d x * Ωhat⁻¹ * (vandermondeRect d x)ᵀ
  let rhs : Fin d → ℝ := fun s ↦ t₀ ^ (s : ℕ)
  have hG : IsUnit G := isUnit_vandermondeRect_gram hΩhat hd hx
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have huniq : ∀ c : Fin d → ℝ, G *ᵥ c = rhs → c = G⁻¹ *ᵥ rhs := fun c hc ↦ by
    calc c = 1 *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (G⁻¹ * G) *ᵥ c := by rw [Matrix.nonsing_inv_mul _ hG_det]
      _ = G⁻¹ *ᵥ (G *ᵥ c) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = G⁻¹ *ᵥ rhs := by rw [hc]
  refine ⟨⟨G⁻¹ *ᵥ rhs, ?_, huniq⟩, fun c hc ↦ ?_⟩
  · change G *ᵥ (G⁻¹ *ᵥ rhs) = rhs
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG_det, Matrix.one_mulVec]
  · rw [huniq c hc, minVarCoeffs_def, Matrix.weightedMinNormSol_def]
    simp only [G, rhs, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Positive covariance scaling invariance: for `0 < lam`, `a` is minimum-variance for
`lam • Ωhat` if and only if it is minimum-variance for `Ωhat`. -/
theorem isMinVarCoeffs_smul_iff {N d : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (Ωhat : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (t₀ : ℝ) (a : Fin N → ℝ) :
    IsMinVarCoeffs (lam • Ωhat) x t₀ d a ↔ IsMinVarCoeffs Ωhat x t₀ d a := by
  simp only [isMinVarCoeffs_iff, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    mul_le_mul_iff_right₀ hlam]

/-- Counterexample for negative covariance scaling (`λ = -1`): on `x = ![0, 1]` with `Ωhat = 1`
and `d = 1`, `(-1 : ℝ) • Ωhat` is not positive definite and no coefficient vector `a : Fin 2 → ℝ`
satisfies `IsMinVarCoeffs ((-1 : ℝ) • Ωhat) x 0 1 a`. -/
theorem not_isMinVarCoeffs_neg_one_witness :
    let x : Fin 2 → ℝ := ![0, 1]
    let Ωhat : Matrix (Fin 2) (Fin 2) ℝ := 1
    ¬ ((-1 : ℝ) • Ωhat).PosDef ∧
      ∀ a : Fin 2 → ℝ, ¬ IsMinVarCoeffs ((-1 : ℝ) • Ωhat) x 0 1 a := by
  intro x Ωhat
  refine ⟨?_, ?_⟩
  · intro hpos
    have hdot := hpos.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ by
      have h0 := congrFun h 0
      simp at h0)
    simp [Ωhat, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two] at hdot
    norm_num at hdot
  · intro a ha
    have hmin := (isMinVarCoeffs_iff ((-1 : ℝ) • Ωhat) x 0 1 a).mp ha
    let t : ℝ := a 0 ^ 2 + a 1 ^ 2 + 1
    let b : Fin 2 → ℝ := ![1 - t, t]
    have hb : ReproducesPolyOrder (dotProductLin b) 1 x 0 := by
      rw [reproducesPolyOrder_iff_vandermonde]
      ext s
      fin_cases s
      simp [b, x, Matrix.mulVec, dotProduct, vandermondeRect_apply, Fin.sum_univ_two]
    have hle := hmin.2 b hb
    simp only [Ωhat, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
    have hpos_t : 1 ≤ t := by
      dsimp [t]
      nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
    nlinarith [sq_nonneg (1 - t)]

end CharacterizationAndScaling

/-! ### Orthonormal Polynomial Representation -/

section OrthonormalPolynomials

open scoped MatrixOrder

/-- Weighted polynomial inner product `(P, Q) := polyEvalVec x P ⬝ᵥ (Ωhat⁻¹ *ᵥ polyEvalVec x Q)`
induced by `Ωhat⁻¹` on the grid `x`. -/
noncomputable def weightedPolyInner {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (P Q : ℝ[X]) : ℝ :=
  polyEvalVec x P ⬝ᵥ (Ωhat⁻¹ *ᵥ polyEvalVec x Q)

/-- Definitional equation for `Papers.arxiv_2412_01287.weightedPolyInner`. -/
theorem weightedPolyInner_def {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (P Q : ℝ[X]) :
    weightedPolyInner Ωhat x P Q = polyEvalVec x P ⬝ᵥ (Ωhat⁻¹ *ᵥ polyEvalVec x Q) := rfl

/-- Evaluation formula for `Papers.arxiv_2412_01287.weightedPolyInner`. -/
@[simp, grind =]
theorem weightedPolyInner_apply {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (P Q : ℝ[X]) :
    weightedPolyInner Ωhat x P Q = polyEvalVec x P ⬝ᵥ (Ωhat⁻¹ *ᵥ polyEvalVec x Q) := rfl

/-- Symmetry of `weightedPolyInner` when `Ωhat` is symmetric. -/
theorem weightedPolyInner_symm {N : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    (hΩhat : Ωhat.IsSymm) (x : Fin N → ℝ) (P Q : ℝ[X]) :
    weightedPolyInner Ωhat x P Q = weightedPolyInner Ωhat x Q P := by
  have hinv_symm : (Ωhat⁻¹)ᵀ = Ωhat⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hΩhat.eq]
  simp only [weightedPolyInner_apply]
  calc polyEvalVec x P ⬝ᵥ (Ωhat⁻¹ *ᵥ polyEvalVec x Q)
      = (polyEvalVec x P ᵥ* Ωhat⁻¹) ⬝ᵥ polyEvalVec x Q := Matrix.dotProduct_mulVec _ _ _
    _ = ((Ωhat⁻¹)ᵀ *ᵥ polyEvalVec x P) ⬝ᵥ polyEvalVec x Q := by rw [← Matrix.mulVec_transpose]
    _ = (Ωhat⁻¹ *ᵥ polyEvalVec x P) ⬝ᵥ polyEvalVec x Q := by rw [hinv_symm]
    _ = polyEvalVec x Q ⬝ᵥ (Ωhat⁻¹ *ᵥ polyEvalVec x P) := dotProduct_comm _ _

/-- Left additivity of `weightedPolyInner`. -/
theorem weightedPolyInner_add_left {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (P₁ P₂ Q : ℝ[X]) :
    weightedPolyInner Ωhat x (P₁ + P₂) Q =
      weightedPolyInner Ωhat x P₁ Q + weightedPolyInner Ωhat x P₂ Q := by
  simp only [weightedPolyInner_apply, polyEvalVec_add, add_dotProduct]

/-- Right additivity of `weightedPolyInner`. -/
theorem weightedPolyInner_add_right {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (P Q₁ Q₂ : ℝ[X]) :
    weightedPolyInner Ωhat x P (Q₁ + Q₂) =
      weightedPolyInner Ωhat x P Q₁ + weightedPolyInner Ωhat x P Q₂ := by
  simp only [weightedPolyInner_apply, polyEvalVec_add, Matrix.mulVec_add, dotProduct_add]

/-- Left homogeneity of `weightedPolyInner`. -/
theorem weightedPolyInner_smul_left {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (c : ℝ) (P Q : ℝ[X]) :
    weightedPolyInner Ωhat x (c • P) Q = c * weightedPolyInner Ωhat x P Q := by
  simp only [weightedPolyInner_apply, polyEvalVec_smul, smul_dotProduct, smul_eq_mul]

/-- Right homogeneity of `weightedPolyInner`. -/
theorem weightedPolyInner_smul_right {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (c : ℝ) (P Q : ℝ[X]) :
    weightedPolyInner Ωhat x P (c • Q) = c * weightedPolyInner Ωhat x P Q := by
  simp only [weightedPolyInner_apply, polyEvalVec_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul]

/-- Left zero vanishing of `weightedPolyInner`. -/
theorem weightedPolyInner_zero_left {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (Q : ℝ[X]) :
    weightedPolyInner Ωhat x 0 Q = 0 := by
  simp [weightedPolyInner_apply, polyEvalVec_def]

/-- Right zero vanishing of `weightedPolyInner`. -/
theorem weightedPolyInner_zero_right {N : ℕ} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (P : ℝ[X]) :
    weightedPolyInner Ωhat x P 0 = 0 := by
  have h0 : polyEvalVec x (0 : ℝ[X]) = 0 := by ext i; simp
  rw [weightedPolyInner_apply, h0, Matrix.mulVec_zero, dotProduct_zero]

private lemma weightedPolyInner_sum_left {N : ℕ} {ι : Type*} (Ωhat : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (s : Finset ι) (f : ι → ℝ[X]) (Q : ℝ[X]) :
    weightedPolyInner Ωhat x (∑ j ∈ s, f j) Q =
      ∑ j ∈ s, weightedPolyInner Ωhat x (f j) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedPolyInner_apply, polyEvalVec_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, weightedPolyInner_add_left, ih, Finset.sum_insert ha]

/-- Generating polynomial `∑ j : Fin d, Polynomial.C ((P j).eval t₀) * P j` associated with a
family `P : Fin d → ℝ[X]`. -/
noncomputable def orthonormalMinVarPoly {d : ℕ} (P : Fin d → ℝ[X]) (t₀ : ℝ) : ℝ[X] :=
  ∑ j : Fin d, Polynomial.C ((P j).eval t₀) * P j

/-- Definitional equation for `Papers.arxiv_2412_01287.orthonormalMinVarPoly`. -/
theorem orthonormalMinVarPoly_def {d : ℕ} (P : Fin d → ℝ[X]) (t₀ : ℝ) :
    orthonormalMinVarPoly P t₀ = ∑ j : Fin d, Polynomial.C ((P j).eval t₀) * P j := rfl

/-- If every `P j` lies in `Polynomial.degreeLT ℝ d`, then so does `orthonormalMinVarPoly P t₀`.
-/
theorem orthonormalMinVarPoly_mem_degreeLT {d : ℕ} {P : Fin d → ℝ[X]}
    (hP : ∀ j : Fin d, P j ∈ Polynomial.degreeLT ℝ d) (t₀ : ℝ) :
    orthonormalMinVarPoly P t₀ ∈ Polynomial.degreeLT ℝ d := by
  rw [orthonormalMinVarPoly_def]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Polynomial.C_mul']
  exact Submodule.smul_mem _ _ (hP j)

/-- For any positive-definite `Ωhat` and family `P : Fin d → ℝ[X]` satisfying `P s ∈ degreeLE ℝ s`
and `weightedPolyInner Ωhat x (P j) (P s) = δ_{js}`, the vector
`Ωhat⁻¹ *ᵥ polyEvalVec x (orthonormalMinVarPoly P t₀)` is minimum-variance for `(Ωhat, x, t₀, d)`.
-/
theorem isMinVarCoeffs_of_orthonormal_poly {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} (hΩhat : Ωhat.PosDef) {P : Fin d → ℝ[X]}
    (hP_deg : ∀ s : Fin d, P s ∈ Polynomial.degreeLE ℝ (s : ℕ))
    (hP_orth : ∀ j s : Fin d, weightedPolyInner Ωhat x (P j) (P s) = if j = s then 1 else 0)
    (t₀ : ℝ) :
    IsMinVarCoeffs Ωhat x t₀ d (Ωhat⁻¹ *ᵥ polyEvalVec x (orthonormalMinVarPoly P t₀)) := by
  have hP_lt : ∀ s : Fin d, P s ∈ Polynomial.degreeLT ℝ d := fun s ↦
    Polynomial.mem_degreeLT.mpr
      (lt_of_le_of_lt (Polynomial.mem_degreeLE.mp (hP_deg s)) (WithBot.coe_lt_coe.mpr s.isLt))
  have hQ_lt : orthonormalMinVarPoly P t₀ ∈ Polynomial.degreeLT ℝ d :=
    orthonormalMinVarPoly_mem_degreeLT hP_lt t₀
  let Psub : Fin d → ↥(Polynomial.degreeLT ℝ d) := fun s ↦ ⟨P s, hP_lt s⟩
  have hlin : LinearIndependent ℝ Psub := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hc_poly : ∑ j : Fin d, c j • P j = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [Psub] using hval
    have hinner : weightedPolyInner Ωhat x (∑ j : Fin d, c j • P j) (P s) = 0 := by
      rw [hc_poly]
      simp [weightedPolyInner_apply, polyEvalVec_def]
    rw [weightedPolyInner_sum_left] at hinner
    simp_rw [weightedPolyInner_smul_left, hP_orth] at hinner
    simpa using hinner
  have hfin : FiniteDimensional ℝ ↥(Polynomial.degreeLT ℝ d) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv ℝ d).symm
  have hspan : Submodule.span ℝ (Set.range Psub) = ⊤ :=
    hlin.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, finrank_degreeLT_real])
  have hΩ_symm : Ωhat.IsSymm := by
    simpa only [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΩhat.isHermitian.eq
  let a : Fin N → ℝ := Ωhat⁻¹ *ᵥ polyEvalVec x (orthonormalMinVarPoly P t₀)
  have ha_basis : ∀ s : Fin d, dotProductLin a (polyEvalVec x (P s)) = (P s).eval t₀ := by
    intro s
    calc dotProductLin a (polyEvalVec x (P s))
        = (Ωhat⁻¹ *ᵥ polyEvalVec x (orthonormalMinVarPoly P t₀)) ⬝ᵥ polyEvalVec x (P s) := rfl
      _ = polyEvalVec x (P s) ⬝ᵥ (Ωhat⁻¹ *ᵥ polyEvalVec x (orthonormalMinVarPoly P t₀)) :=
          dotProduct_comm _ _
      _ = weightedPolyInner Ωhat x (P s) (orthonormalMinVarPoly P t₀) := rfl
      _ = weightedPolyInner Ωhat x (orthonormalMinVarPoly P t₀) (P s) :=
          weightedPolyInner_symm hΩ_symm x _ _
      _ = ∑ j : Fin d,
            (P j).eval t₀ * weightedPolyInner Ωhat x (P j) (P s) := by
          rw [orthonormalMinVarPoly_def, weightedPolyInner_sum_left]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.C_mul', weightedPolyInner_smul_left]
      _ = (P s).eval t₀ := by
          simp_rw [hP_orth]
          simp
  have ha_repro : ReproducesPolyOrder (dotProductLin a) d x t₀ := by
    intro R hR
    have hR_mem : (⟨R, hR⟩ : ↥(Polynomial.degreeLT ℝ d)) ∈ Submodule.span ℝ (Set.range Psub) := by
      rw [hspan]
      exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun Q _ ↦ dotProductLin a (polyEvalVec x Q.1) = Q.1.eval t₀)
      ?_ ?_ ?_ ?_ hR_mem
    · rintro _ ⟨s, rfl⟩
      exact ha_basis s
    · simp [polyEvalVec_def]
    · intro R₁ R₂ _ _ h₁ h₂
      change dotProductLin a (polyEvalVec x (R₁.1 + R₂.1)) = (R₁.1 + R₂.1).eval t₀
      rw [polyEvalVec_add, map_add, Polynomial.eval_add, h₁, h₂]
    · intro c R₁ _ h₁
      change dotProductLin a (polyEvalVec x (c • R₁.1)) = (c • R₁.1).eval t₀
      rw [polyEvalVec_smul, map_smul, smul_eq_mul, Polynomial.eval_smul, smul_eq_mul, h₁]
  exact isMinVarCoeffs_of_reproducesPolyOrder_of_eq_inv_mulVec hΩhat ha_repro hQ_lt rfl

/-- When `Ωhat` is positive definite, `d ≤ N`, and `x` is injective, the orthonormal polynomial
formula `Ωhat⁻¹ *ᵥ polyEvalVec x (orthonormalMinVarPoly P t₀)` coincides with
`minVarCoeffs Ωhat x t₀ d`. -/
theorem eq_minVarCoeffs_of_orthonormal_poly {N d : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ}
    {x : Fin N → ℝ} (hΩhat : Ωhat.PosDef) (hd : d ≤ N) (hx : Function.Injective x)
    {P : Fin d → ℝ[X]} (hP_deg : ∀ s : Fin d, P s ∈ Polynomial.degreeLE ℝ (s : ℕ))
    (hP_orth : ∀ j s : Fin d, weightedPolyInner Ωhat x (P j) (P s) = if j = s then 1 else 0)
    (t₀ : ℝ) :
    Ωhat⁻¹ *ᵥ polyEvalVec x (orthonormalMinVarPoly P t₀) = minVarCoeffs Ωhat x t₀ d :=
  eq_of_isMinVarCoeffs hΩhat (isMinVarCoeffs_of_orthonormal_poly hΩhat hP_deg hP_orth t₀)
    (isMinVarCoeffs_minVarCoeffs hΩhat hd hx t₀)

/-- Existence of an orthonormal polynomial family `P : Fin N → ℝ[X]` with `P s ∈ degreeLE ℝ s`
for the weighted inner product `weightedPolyInner Ωhat x` whenever `Ωhat` is positive definite and
`x` is injective. -/
theorem exists_orthonormal_poly {N : ℕ} {Ωhat : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ}
    (hΩhat : Ωhat.PosDef) (hx : Function.Injective x) :
    ∃ P : Fin N → ℝ[X],
      (∀ s : Fin N, P s ∈ Polynomial.degreeLE ℝ (s : ℕ)) ∧
        ∀ j s : Fin N, weightedPolyInner Ωhat x (P j) (P s) = if j = s then 1 else 0 := by
  classical
  let hΩinv_pos : Ωhat⁻¹.PosDef := hΩhat.inv
  let Smat : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt Ωhat⁻¹
  have hS_unit : IsUnit Smat := hΩinv_pos.isStrictlyPositive.isUnit_cfcSqrt Ωhat⁻¹
  have hS_det : IsUnit Smat.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hS_symm : Smatᵀ = Smat := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg Ωhat⁻¹)).isHermitian.eq
  have hS_sq : Smatᵀ * Smat = Ωhat⁻¹ := by
    rw [hS_symm]
    exact CFC.sqrt_mul_sqrt_self Ωhat⁻¹ hΩinv_pos.posSemidef.nonneg
  have hS_inj : Function.Injective Smat.mulVec := by
    intro u v huv
    have hmul := congrArg (Smat⁻¹ *ᵥ ·) huv
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec] using
      hmul
  let E := NumericalAnalysis.polyEvalLinearEquiv x hx
  have hmon_lt : ∀ s : Fin N, (Polynomial.X ^ (s : ℕ) : ℝ[X]) ∈
      Polynomial.degreeLT ℝ (Fintype.card (Fin N)) := fun s ↦ by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr s.isLt
  let mon : Fin N → ↥(Polynomial.degreeLT ℝ (Fintype.card (Fin N))) :=
    fun s ↦ ⟨Polynomial.X ^ (s : ℕ), hmon_lt s⟩
  have hmon_indep : LinearIndependent ℝ mon := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have hc_poly : ∑ j : Fin N, c j • (Polynomial.X ^ (j : ℕ) : ℝ[X]) = 0 := by
      have hval := congrArg Subtype.val hc
      simpa [mon] using hval
    have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff (s : ℕ)) hc_poly
    rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Fin.val_inj, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Polynomial.coeff_zero] at hcoeff
    exact hcoeff
  let toEuc : (Fin N → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm
  let Slin : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Smat.mulVecLin
  let Φ : ↥(Polynomial.degreeLT ℝ (Fintype.card (Fin N))) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    toEuc.toLinearMap.comp (Slin.comp E.toLinearMap)
  have hΦ_inj : Function.Injective Φ :=
    toEuc.injective.comp (hS_inj.comp E.injective)
  let f : Fin N → EuclideanSpace ℝ (Fin N) := fun s ↦ Φ (mon s)
  have hf_indep : LinearIndependent ℝ f := hmon_indep.map' Φ (LinearMap.ker_eq_bot.mpr hΦ_inj)
  let g : Fin N → EuclideanSpace ℝ (Fin N) := InnerProductSpace.gramSchmidtNormed ℝ f
  have hg_orth : Orthonormal ℝ g := InnerProductSpace.gramSchmidtNormed_orthonormal hf_indep
  let invLin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ↥(Polynomial.degreeLT ℝ (Fintype.card (Fin N))) :=
    E.symm.toLinearMap.comp (Smat⁻¹.mulVecLin.comp toEuc.symm.toLinearMap)
  have hinv_Φ : ∀ q : ↥(Polynomial.degreeLT ℝ (Fintype.card (Fin N))), invLin (Φ q) = q := by
    intro q
    change E.symm (Smat⁻¹ *ᵥ (Smat *ᵥ E q)) = q
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mulVec,
      E.symm_apply_apply]
  let P : Fin N → ℝ[X] := fun s ↦ (invLin (g s)).1
  have hS_inner : ∀ u v : Fin N → ℝ,
      ⟪toEuc (Smat *ᵥ u), toEuc (Smat *ᵥ v)⟫_ℝ = u ⬝ᵥ (Ωhat⁻¹ *ᵥ v) := by
    intro u v
    calc ⟪toEuc (Smat *ᵥ u), toEuc (Smat *ᵥ v)⟫_ℝ
        = (Smat *ᵥ u) ⬝ᵥ (Smat *ᵥ v) := by
          simpa [toEuc, WithLp.linearEquiv_symm_apply] using
            inner_toLp_eq_dotProduct (Smat *ᵥ u) (Smat *ᵥ v)
      _ = ((Smat *ᵥ u) ᵥ* Smat) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = (u ᵥ* (Smatᵀ * Smat)) ⬝ᵥ v := by
          rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
      _ = u ⬝ᵥ (Ωhat⁻¹ *ᵥ v) := by rw [hS_sq, ← Matrix.dotProduct_mulVec]
  refine ⟨P, fun s ↦ ?_, fun j s ↦ ?_⟩
  · have hg_span : InnerProductSpace.gramSchmidt ℝ f s ∈ Submodule.span ℝ (f '' Set.Iic s) :=
      InnerProductSpace.gramSchmidt_mem_span ℝ f le_rfl
    have hgn_span : g s ∈ Submodule.span ℝ (f '' Set.Iic s) := by
      dsimp [g, InnerProductSpace.gramSchmidtNormed]
      exact Submodule.smul_mem _ _ hg_span
    have hP_span : invLin (g s) ∈ Submodule.span ℝ (mon '' Set.Iic s) := by
      have hmap := Submodule.mem_map_of_mem (f := invLin) hgn_span
      rw [Submodule.map_span, Set.image_image] at hmap
      have himg : (fun k ↦ invLin (f k)) '' Set.Iic s = mon '' Set.Iic s := by
        ext q
        simp [f, hinv_Φ]
      rwa [himg] at hmap
    refine Submodule.span_induction
      (p := fun q _ ↦ q.1 ∈ Polynomial.degreeLE ℝ (s : ℕ))
      ?_ ?_ ?_ ?_ hP_span
    · rintro _ ⟨k, hk, rfl⟩
      rw [Polynomial.mem_degreeLE]
      change (Polynomial.X ^ (k : ℕ) : ℝ[X]).degree ≤ ((s : ℕ) : WithBot ℕ)
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_le_coe.mpr hk
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      exact Submodule.smul_mem _ c ha
  · have hP_eval : ∀ k : Fin N, polyEvalVec x (P k) = Smat⁻¹ *ᵥ toEuc.symm (g k) := by
      intro k
      have heq := E.apply_symm_apply (Smat⁻¹ *ᵥ toEuc.symm (g k))
      ext i
      simpa [P, invLin, E, NumericalAnalysis.polyEvalLinearEquiv_apply, polyEvalVec_apply] using
        congrFun heq i
    have hS_P : ∀ k : Fin N, Smat *ᵥ polyEvalVec x (P k) = toEuc.symm (g k) := fun k ↦ by
      rw [hP_eval, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_det, Matrix.one_mulVec]
    calc weightedPolyInner Ωhat x (P j) (P s)
        = polyEvalVec x (P j) ⬝ᵥ (Ωhat⁻¹ *ᵥ polyEvalVec x (P s)) := rfl
      _ = ⟪toEuc (Smat *ᵥ polyEvalVec x (P j)), toEuc (Smat *ᵥ polyEvalVec x (P s))⟫_ℝ :=
          (hS_inner _ _).symm
      _ = ⟪g j, g s⟫_ℝ := by simp [hS_P]
      _ = if j = s then 1 else 0 := by
          by_cases hjs : j = s
          · subst hjs
            simp [hg_orth.1 j]
          · simp [hjs, hg_orth.2 hjs]

/-- Unweighted specialization (`Ωhat = 1`): for an orthonormal polynomial family `P : Fin d → ℝ[X]`
with `P s ∈ degreeLE ℝ s` and `weightedPolyInner 1 x (P j) (P s) = δ_{js}`, the minimum-variance
coefficients satisfy `minVarCoeffs 1 x t₀ d i = ∑ j : Fin d, (P j).eval t₀ * (P j).eval (x i)`.
-/
theorem minVarCoeffs_one_eq_sum_orthonormal {N d : ℕ} {x : Fin N → ℝ}
    (hd : d ≤ N) (hx : Function.Injective x) {P : Fin d → ℝ[X]}
    (hP_deg : ∀ s : Fin d, P s ∈ Polynomial.degreeLE ℝ (s : ℕ))
    (hP_orth : ∀ j s : Fin d,
      weightedPolyInner (1 : Matrix (Fin N) (Fin N) ℝ) x (P j) (P s) = if j = s then 1 else 0)
    (t₀ : ℝ) (i : Fin N) :
    minVarCoeffs 1 x t₀ d i = ∑ j : Fin d, (P j).eval t₀ * (P j).eval (x i) := by
  have heq := eq_minVarCoeffs_of_orthonormal_poly (Matrix.PosDef.one (n := Fin N) (R := ℝ))
    hd hx hP_deg hP_orth t₀
  have hi := congrFun heq.symm i
  rw [inv_one, Matrix.one_mulVec, polyEvalVec_apply, orthonormalMinVarPoly_def,
    Polynomial.eval_finsetSum] at hi
  simpa [Polynomial.eval_mul, Polynomial.eval_C] using hi

end OrthonormalPolynomials

end Papers.arxiv_2412_01287
