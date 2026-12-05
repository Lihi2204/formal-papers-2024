module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2408_08294.Decomposition
public import Papers.arxiv_2408_08294.DimensionMonotonicity
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rank-One Eigenvalue Interlacing and Column-Addition Pseudoinverse Monotonicity

Formalizes the rank-one Hermitian eigenvalue interlacing theorem and subtraction corollary, the
identification of `‖A‖` with the largest singular value and `‖A.pinv‖` with the reciprocal smallest
nonzero singular value, the column-addition smallest singular value comparison theorem, and the
deterministic column-monotonicity bounds of the main theorem (`arXiv:2408.08294`, Sections 2.3.3–
2.3.4). Asymptotic strong-law convergence and Gaussian expectation rates live in `Asymptotics.lean`.

## Main declarations

- `Papers.«arxiv-2408.08294».eigenvalues₀_le_eigenvalues₀_add_of_posSemidef`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_add_succ_le_of_posSemidef_rank_le_one`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_interlace_add`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_sub_le_of_posSemidef`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_succ_le_eigenvalues₀_sub_of_posSemidef_rank_le_one`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_interlace_sub`: rank-one positive-semidefinite
  eigenvalue interlacing for `Φ + C` and `Φ - C`.
- `Papers.«arxiv-2408.08294».l2_opNorm_eq_singularValues_zero`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_eq_zero_of_rank_zero`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_eq_inv_smallest_singularValue`: identification of
  `‖A‖` with `σ₀(A)` and `‖A.pinv‖` with `σ_{rank(A) - 1}(A)⁻¹`.
- `Papers.«arxiv-2408.08294».appendCol`,
  `Papers.«arxiv-2408.08294».smallest_singularValue_appendCol_le_of_rank_lt`,
  `Papers.«arxiv-2408.08294».le_smallest_singularValue_appendCol_of_rank_eq`,
  `Papers.«arxiv-2408.08294».add_column_inverse_norm`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_appendCol_ge_of_not_mem`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_appendCol_le_of_mem`: column-addition singular-value
  and pseudoinverse-norm monotonicity.
- `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_ge_of_not_mem`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_le_of_mem`,
  `Papers.«arxiv-2408.08294».l2_opNorm_aliasing_prefixMatrix_bound_mono_of_mem`: deterministic
  column-monotonicity parts of `thm:main` and monotonicity of `‖M_TM⁺‖ * ‖M_TU‖`.
- `Papers.«arxiv-2408.08294».erratum_add_column_strict_ineq_counterexample`: non-degenerate `2 × 1`
  counterexample verifying that `σ̃_{r+1} = σ_r` can hold in the rank-increase case.

## Source correspondence

- Section `\ref{sec:error}` (`‖M‖ = σ_max(M)`):
  `Papers.«arxiv-2408.08294».l2_opNorm_eq_singularValues_zero`.
- Theorem `\label{thm:interlaced-eigenvalues}` and Corollary (Section `\ref{sec:math:A}`):
  `Papers.«arxiv-2408.08294».eigenvalues₀_le_eigenvalues₀_add_of_posSemidef`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_add_succ_le_of_posSemidef_rank_le_one`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_interlace_add`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_sub_le_of_posSemidef`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_succ_le_eigenvalues₀_sub_of_posSemidef_rank_le_one`,
  `Papers.«arxiv-2408.08294».eigenvalues₀_interlace_sub`.
- Theorem `\label{thm:add-column-inverse-norm}`:
  `Papers.«arxiv-2408.08294».smallest_singularValue_appendCol_le_of_rank_lt`,
  `Papers.«arxiv-2408.08294».le_smallest_singularValue_appendCol_of_rank_eq`,
  `Papers.«arxiv-2408.08294».add_column_inverse_norm`.
- Theorem `\label{thm:main}` (deterministic column monotonicity) and `\label{eq:bbA}` norm bound:
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_ge_of_not_mem`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_le_of_mem`,
  `Papers.«arxiv-2408.08294».l2_opNorm_aliasing_prefixMatrix_bound_mono_of_mem`.

## Formalization notes

- Section `\ref{sec:math:A}` (proof of `\label{thm:add-column-inverse-norm}`): the proof asserts
  the strict inequality `σ_r > σ̃_{r+1}` in the rank-increase case, whereas the theorem statement
  correctly states `σ̃_min ≤ σ_r`. Equality holds whenever the adjoined column is orthogonal to
  all columns of `X` with norm `σ_r`; see
  `Papers.«arxiv-2408.08294».erratum_add_column_strict_ineq_counterexample`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2408_08294

/-! ### 1. Rank-One PSD Hermitian Eigenvalue Interlacing -/

section RankOneInterlacing

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma re_inner_toEuclideanLin_nonneg_of_posSemidef {C : Matrix ι ι 𝕜}
    (hC : C.PosSemidef) (x : EuclideanSpace 𝕜 ι) :
    0 ≤ RCLike.re ⟪C.toEuclideanLin x, x⟫_𝕜 := by
  have h0 : 0 ≤ RCLike.re (star x.ofLp ⬝ᵥ (C *ᵥ x.ofLp)) :=
    (RCLike.nonneg_iff.mp (hC.dotProduct_mulVec_nonneg x.ofLp)).1
  have heq : ⟪x, C.toEuclideanLin x⟫_𝕜 = star x.ofLp ⬝ᵥ (C *ᵥ x.ofLp) := by
    simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, mul_comm]
  have hconj : RCLike.re ⟪C.toEuclideanLin x, x⟫_𝕜 = RCLike.re ⟪x, C.toEuclideanLin x⟫_𝕜 := by
    rw [← inner_conj_symm, RCLike.conj_re]
  rw [hconj, heq]
  exact h0

/-- **Loewner eigenvalue monotonicity**: adding a positive-semidefinite matrix `C` to a Hermitian
matrix `Φ` cannot decrease any decreasingly ordered eigenvalue. -/
theorem eigenvalues₀_le_eigenvalues₀_add_of_posSemidef {Φ C : Matrix ι ι 𝕜}
    (hΦ : Φ.IsHermitian) (hC : C.PosSemidef) (i : Fin (Fintype.card ι)) :
    hΦ.eigenvalues₀ i ≤ (hΦ.add hC.isHermitian).eigenvalues₀ i := by
  have hTΦ := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΦ
  have hTΞ := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hΦ.add hC.isHermitian)
  refine LinearMap.IsSymmetric.eigenvalue_mono hTΦ hTΞ finrank_euclideanSpace
    (fun x ↦ ?_) i
  rw [map_add, LinearMap.add_apply, inner_add_left, map_add]
  exact le_add_of_nonneg_right (re_inner_toEuclideanLin_nonneg_of_posSemidef hC x)

/-- **Rank-one Hermitian eigenvalue interlacing**: for Hermitian `Φ` and positive-semidefinite `C`
of rank at most `1`, the decreasing eigenvalues of `Ξ = Φ + C` interlace those of `Φ`:
`β_{i+1} ≤ α_i` (complementing `α_i ≤ β_i`). -/
theorem eigenvalues₀_add_succ_le_of_posSemidef_rank_le_one {Φ C : Matrix ι ι 𝕜}
    (hΦ : Φ.IsHermitian) (hC : C.PosSemidef) (hCrank : C.rank ≤ 1)
    {i : Fin (Fintype.card ι)} (hi : (i : ℕ) + 1 < Fintype.card ι) :
    (hΦ.add hC.isHermitian).eigenvalues₀ ⟨i.1 + 1, hi⟩ ≤ hΦ.eigenvalues₀ i := by
  refine (hΦ.add hC.isHermitian).eigenvalues₀_le_of_rank_sub_le hΦ ?_ le_rfl
  simpa only [add_sub_cancel_left] using hCrank

/-- Bundled interlacing chain for `Ξ = Φ + C`: `α_i ≤ β_i` for all `i` and `β_{i+1} ≤ α_i`
for `i + 1 < n`. -/
theorem eigenvalues₀_interlace_add {Φ C : Matrix ι ι 𝕜}
    (hΦ : Φ.IsHermitian) (hC : C.PosSemidef) (hCrank : C.rank ≤ 1) :
    (∀ i : Fin (Fintype.card ι),
        hΦ.eigenvalues₀ i ≤ (hΦ.add hC.isHermitian).eigenvalues₀ i) ∧
      ∀ (i : Fin (Fintype.card ι)) (hi : (i : ℕ) + 1 < Fintype.card ι),
        (hΦ.add hC.isHermitian).eigenvalues₀ ⟨i.1 + 1, hi⟩ ≤ hΦ.eigenvalues₀ i :=
  ⟨eigenvalues₀_le_eigenvalues₀_add_of_posSemidef hΦ hC,
    fun _ hi ↦ eigenvalues₀_add_succ_le_of_posSemidef_rank_le_one hΦ hC hCrank hi⟩

/-- For Hermitian `Φ` and positive-semidefinite `C`, the eigenvalues of `D = Φ - C` satisfy
`δ_i ≤ α_i`. -/
theorem eigenvalues₀_sub_le_of_posSemidef {Φ C : Matrix ι ι 𝕜}
    (hΦ : Φ.IsHermitian) (hC : C.PosSemidef) (i : Fin (Fintype.card ι)) :
    (hΦ.sub hC.isHermitian).eigenvalues₀ i ≤ hΦ.eigenvalues₀ i := by
  have h := eigenvalues₀_le_eigenvalues₀_add_of_posSemidef (hΦ.sub hC.isHermitian) hC i
  have hcongr : ((hΦ.sub hC.isHermitian).add hC.isHermitian).eigenvalues₀ = hΦ.eigenvalues₀ := by
    congr 1; exact sub_add_cancel Φ C
  simpa only [hcongr] using h

/-- For Hermitian `Φ` and positive-semidefinite `C` of rank at most `1`, the eigenvalues of
`D = Φ - C` satisfy `α_{i+1} ≤ δ_i`. -/
theorem eigenvalues₀_succ_le_eigenvalues₀_sub_of_posSemidef_rank_le_one {Φ C : Matrix ι ι 𝕜}
    (hΦ : Φ.IsHermitian) (hC : C.PosSemidef) (hCrank : C.rank ≤ 1)
    {i : Fin (Fintype.card ι)} (hi : (i : ℕ) + 1 < Fintype.card ι) :
    hΦ.eigenvalues₀ ⟨i.1 + 1, hi⟩ ≤ (hΦ.sub hC.isHermitian).eigenvalues₀ i := by
  have h := eigenvalues₀_add_succ_le_of_posSemidef_rank_le_one
    (hΦ.sub hC.isHermitian) hC hCrank hi
  have hcongr : ((hΦ.sub hC.isHermitian).add hC.isHermitian).eigenvalues₀ = hΦ.eigenvalues₀ := by
    congr 1; exact sub_add_cancel Φ C
  simpa only [hcongr] using h

/-- Bundled interlacing chain for `D = Φ - C`: `δ_i ≤ α_i` for all `i` and `α_{i+1} ≤ δ_i`
for `i + 1 < n`. -/
theorem eigenvalues₀_interlace_sub {Φ C : Matrix ι ι 𝕜}
    (hΦ : Φ.IsHermitian) (hC : C.PosSemidef) (hCrank : C.rank ≤ 1) :
    (∀ i : Fin (Fintype.card ι),
        (hΦ.sub hC.isHermitian).eigenvalues₀ i ≤ hΦ.eigenvalues₀ i) ∧
      ∀ (i : Fin (Fintype.card ι)) (hi : (i : ℕ) + 1 < Fintype.card ι),
        hΦ.eigenvalues₀ ⟨i.1 + 1, hi⟩ ≤ (hΦ.sub hC.isHermitian).eigenvalues₀ i :=
  ⟨eigenvalues₀_sub_le_of_posSemidef hΦ hC,
    fun _ hi ↦ eigenvalues₀_succ_le_eigenvalues₀_sub_of_posSemidef_rank_le_one hΦ hC hCrank hi⟩

end RankOneInterlacing

/-! ### 2. Spectral Norm, Pseudoinverse Operator Norm, and Singular Values -/

section PseudoinverseNorm

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `ℓ²` operator (spectral) norm of any finite matrix `A` equals its largest singular value
`σ₀(A)`. -/
theorem l2_opNorm_eq_singularValues_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) 𝕜) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hA0 : A = 0 := by ext i j; exact Fin.elim0 j
    have h0 : (0 : Matrix (Fin n) (Fin 0) 𝕜).toEuclideanLin = 0 := LinearEquiv.map_zero _
    rw [hA0, norm_zero, h0, LinearMap.singularValues_zero]; rfl
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hsq : ‖A‖ ^ 2 =
        (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self A
    have hadj : LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin =
        (Aᴴ * A).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have h1 := A.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace
      (i := 0) (by simp only [Fintype.card_fin]; exact hm)
    have heig : A.toEuclideanLin.singularValues 0 ^ 2 =
        (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_conjTranspose_mul_self A))]
      rfl
    rw [← heig] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (LinearMap.singularValues_nonneg _ _)).mp hsq

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- On Euclidean space, the matrix Moore–Penrose pseudoinverse `A.pinv` induces
`A.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_pinv (A : Matrix m n 𝕜) :
    A.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse := by
  have hmp : A.toEuclideanLin.IsMoorePenroseInverse A.pinv.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
      (Matrix.isMoorePenroseInverse_pinv A).1
      (Matrix.isMoorePenroseInverse_pinv A).2.1
      (Matrix.isMoorePenroseInverse_pinv A).2.2.1
      (Matrix.isMoorePenroseInverse_pinv A).2.2.2
  exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp hmp

omit [DecidableEq n] in
/-- When `A.rank = 0`, `A = 0` and `‖A.pinv‖ = 0`. -/
theorem l2_opNorm_pinv_eq_zero_of_rank_zero {A : Matrix m n 𝕜} (hr : A.rank = 0) :
    ‖A.pinv‖ = 0 := by
  classical
  have hA : A = 0 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot] at hr
    apply Matrix.toEuclideanLin.injective
    rw [hr, map_zero]
  rw [hA, Matrix.pinv_zero, norm_zero]

/-- For any matrix `A` of rank `r ≥ 1`, `‖A.pinv‖` equals the reciprocal of the smallest nonzero
singular value `σ_{r - 1}(A)`. -/
theorem l2_opNorm_pinv_eq_inv_smallest_singularValue {A : Matrix m n 𝕜} (hr : 0 < A.rank) :
    ‖A.pinv‖ = (A.toEuclideanLin.singularValues (A.rank - 1))⁻¹ := by
  classical
  set T := A.toEuclideanLin
  have hfin : Module.finrank 𝕜 (LinearMap.range T) = A.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin A).symm
  have hr_le : A.rank ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
    rw [← hfin]
    exact LinearMap.finrank_range_le T
  have hσ_pos : 0 < T.singularValues (A.rank - 1) := by
    rw [T.singularValues_pos_iff_lt_finrank_range, hfin]
    omega
  have hc_nonneg : 0 ≤ (T.singularValues (A.rank - 1))⁻¹ := inv_nonneg.mpr hσ_pos.le
  rw [Matrix.l2_opNorm_def A.pinv]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hc_nonneg fun y ↦ ?_
    change ‖A.pinv.toEuclideanLin y‖ ≤ (T.singularValues (A.rank - 1))⁻¹ * ‖y‖
    rw [toEuclideanLin_pinv]
    have hsq :
        ‖T.moorePenroseInverse y‖ ^ 2 ≤ ((T.singularValues (A.rank - 1))⁻¹ * ‖y‖) ^ 2 := by
      have hexp : T.moorePenroseInverse y =
          ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
            (((T.singularValues i ^ 2 : ℝ) : 𝕜)⁻¹ *
              ((T.singularValues i : ℝ) : 𝕜) * ⟪T.leftSingularVector i, y⟫_𝕜) •
              T.rightSingularBasis i := by
        rw [T.moorePenroseInverse_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [T.apply_rightSingularBasis, inner_smul_left, RCLike.conj_ofReal, smul_smul,
          mul_assoc]
      have hnorm_sq : ‖T.moorePenroseInverse y‖ ^ 2 =
          ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
            ‖(((T.singularValues i ^ 2 : ℝ) : 𝕜)⁻¹ *
              ((T.singularValues i : ℝ) : 𝕜) * ⟪T.leftSingularVector i, y⟫_𝕜)‖ ^ 2 := by
        rw [hexp, ← (T.rightSingularBasis).repr.norm_map, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcoord :
            (T.rightSingularBasis.repr
              (∑ j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
                (((T.singularValues j ^ 2 : ℝ) : 𝕜)⁻¹ *
                  ((T.singularValues j : ℝ) : 𝕜) * ⟪T.leftSingularVector j, y⟫_𝕜) •
                  T.rightSingularBasis j)) i =
            (((T.singularValues i ^ 2 : ℝ) : 𝕜)⁻¹ *
              ((T.singularValues i : ℝ) : 𝕜) * ⟪T.leftSingularVector i, y⟫_𝕜) := by
          simp [map_sum, map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
        rw [hcoord]
      rw [hnorm_sq, mul_pow]
      calc ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
            ‖(((T.singularValues i ^ 2 : ℝ) : 𝕜)⁻¹ *
              ((T.singularValues i : ℝ) : 𝕜) * ⟪T.leftSingularVector i, y⟫_𝕜)‖ ^ 2
          ≤ ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
              (T.singularValues (A.rank - 1))⁻¹ ^ 2 * ‖⟪T.leftSingularVector i, y⟫_𝕜‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hi : (i : ℕ) < A.rank
            · have hi_pos : 0 < T.singularValues i := by
                rw [T.singularValues_pos_iff_lt_finrank_range, hfin]; exact hi
              have hi_le : T.singularValues (A.rank - 1) ≤ T.singularValues i :=
                T.singularValues_antitone (by omega)
              have hscalar : ‖(((T.singularValues i ^ 2 : ℝ) : 𝕜)⁻¹ *
                  ((T.singularValues i : ℝ) : 𝕜) * ⟪T.leftSingularVector i, y⟫_𝕜)‖ =
                  (T.singularValues i)⁻¹ * ‖⟪T.leftSingularVector i, y⟫_𝕜‖ := by
                rw [norm_mul, norm_mul, norm_inv, RCLike.norm_ofReal, RCLike.norm_ofReal,
                  abs_of_pos (pow_pos hi_pos 2), abs_of_pos hi_pos]
                congr 1
                field_simp [hi_pos.ne']
              rw [hscalar, mul_pow]
              gcongr
            · have hi_zero : T.singularValues i = 0 :=
                (T.singularValues_eq_zero_iff_le_finrank_range).mpr (by rw [hfin]; omega)
              simp only [hi_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
                RCLike.ofReal_zero, inv_zero, zero_mul, norm_zero]
              positivity
        _ = (T.singularValues (A.rank - 1))⁻¹ ^ 2 *
              ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
                ‖⟪T.leftSingularVector i, y⟫_𝕜‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ (T.singularValues (A.rank - 1))⁻¹ ^ 2 * ‖y‖ ^ 2 := by
            gcongr
            exact T.sum_norm_inner_leftSingularVector_sq_le y
    exact le_of_sq_le_sq hsq (mul_nonneg hc_nonneg (norm_nonneg y))
  · let i₀ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨A.rank - 1, by omega⟩
    let y₀ := T.leftSingularVector i₀
    have hy₀_norm : ‖y₀‖ = 1 := by
      have hsq1 : (‖y₀‖ ^ 2 : 𝕜) = (1 : ℝ) := by
        rw [← inner_self_eq_norm_sq_to_K, T.inner_leftSingularVector i₀ i₀]
        simp [i₀, hσ_pos.ne']
      have hsq1_real : ‖y₀‖ ^ 2 = 1 := by exact_mod_cast hsq1
      exact (sq_eq_one_iff.mp hsq1_real).resolve_right fun h ↦ by linarith [norm_nonneg y₀]
    have happly : T.moorePenroseInverse y₀ =
        ((T.singularValues i₀ : ℝ) : 𝕜)⁻¹ • T.rightSingularBasis i₀ := by
      rw [T.moorePenroseInverse_apply]
      have hterm : ∀ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)),
          ((T.singularValues i ^ 2 : ℝ) : 𝕜)⁻¹ • ⟪T (T.rightSingularBasis i), y₀⟫_𝕜 •
            T.rightSingularBasis i =
          if i = i₀ then ((T.singularValues i₀ : ℝ) : 𝕜)⁻¹ • T.rightSingularBasis i₀ else 0 := by
        intro i
        rw [T.apply_rightSingularBasis, inner_smul_left, RCLike.conj_ofReal,
          T.inner_leftSingularVector i i₀]
        by_cases h : i = i₀
        · subst h
          have hσ0 : ((T.singularValues i₀ : ℝ) : 𝕜) ≠ 0 := by simpa using hσ_pos.ne'
          simp only [↓reduceIte]
          split_ifs with h2
          · rw [mul_one, smul_smul]
            congr 1
            change ((T.singularValues i₀ ^ 2 : ℝ) : 𝕜)⁻¹ * ((T.singularValues i₀ : ℝ) : 𝕜) =
              ((T.singularValues i₀ : ℝ) : 𝕜)⁻¹
            push_cast
            field_simp [hσ0]
          · exact False.elim (h2 ⟨trivial, hσ_pos.ne'⟩)
        · simp [h]
      simp_rw [hterm]
      simp
    have hnorm_apply :
        ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap) A.pinv y₀‖ =
          (T.singularValues (A.rank - 1))⁻¹ := by
      change ‖A.pinv.toEuclideanLin y₀‖ = _
      rw [toEuclideanLin_pinv, happly, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hσ_pos, (T.rightSingularBasis).norm_eq_one i₀, mul_one]
    have hle :=
      (((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap) A.pinv).le_opNorm y₀
    rw [hy₀_norm, mul_one, hnorm_apply] at hle
    exact hle

end PseudoinverseNorm

/-! ### 3. Column Addition, Singular Value Monotonicity, and `thm:main` -/

section ColumnAddition

/-- Adjoin column `φ : Fin n → 𝕜` to the right of `X : Matrix (Fin n) (Fin m) 𝕜`. -/
def appendCol {𝕜 : Type*} {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜) :
    Matrix (Fin n) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j ↦ Fin.lastCases (φ i) (fun k ↦ X i k) j

theorem appendCol_def {𝕜 : Type*} {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜) :
    appendCol X φ = Matrix.of fun i j ↦ Fin.lastCases (φ i) (fun k ↦ X i k) j := rfl

@[simp]
theorem appendCol_castSucc {𝕜 : Type*} {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜)
    (φ : Fin n → 𝕜) (i : Fin n) (k : Fin m) :
    appendCol X φ i k.castSucc = X i k := by
  change Fin.lastCases (φ i) (fun k ↦ X i k) k.castSucc = X i k
  simp

@[simp]
theorem appendCol_last {𝕜 : Type*} {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜)
    (φ : Fin n → 𝕜) (i : Fin n) :
    appendCol X φ i (Fin.last m) = φ i := by
  change Fin.lastCases (φ i) (fun k ↦ X i k) (Fin.last m) = φ i
  simp

section RCLikeCol

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Gram expansion `(X̃) (X̃)ᴴ = X Xᴴ + φ φᴴ` when adjoining column `φ`. -/
theorem appendCol_mul_conjTranspose {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜) :
    appendCol X φ * (appendCol X φ)ᴴ = X * Xᴴ + Matrix.vecMulVec φ (star φ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [appendCol_castSucc, appendCol_last]

/-- The rank-one outer product `vecMulVec φ (star φ)` has rank at most `1`. -/
theorem rank_vecMulVec_le_one {n : ℕ} (φ : Fin n → 𝕜) :
    (Matrix.vecMulVec φ (star φ)).rank ≤ 1 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  have hle : LinearMap.range (Matrix.vecMulVec φ (star φ)).toEuclideanLin ≤
      Submodule.span 𝕜 ({WithLp.toLp 2 φ} : Set (EuclideanSpace 𝕜 (Fin n))) := by
    rintro _ ⟨x, rfl⟩
    have heq : (Matrix.vecMulVec φ (star φ)).toEuclideanLin x =
        (∑ j : Fin n, star (φ j) * x.ofLp j) •
          (WithLp.toLp 2 φ : EuclideanSpace 𝕜 (Fin n)) := by
      apply WithLp.ofLp_injective 2
      ext i
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply, Pi.star_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_toLp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by simp))

/-- The range of `[X | φ]` equals `range(X) ⊔ span {φ}`. -/
theorem range_appendCol {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜) :
    LinearMap.range (appendCol X φ).toEuclideanLin =
      LinearMap.range X.toEuclideanLin ⊔
        Submodule.span 𝕜 ({WithLp.toLp 2 φ} : Set (EuclideanSpace 𝕜 (Fin n))) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    let x' : EuclideanSpace 𝕜 (Fin m) := WithLp.toLp 2 fun k : Fin m ↦ x k.castSucc
    have hsplit : (appendCol X φ).toEuclideanLin x =
        X.toEuclideanLin x' +
          x (Fin.last m) • (WithLp.toLp 2 φ : EuclideanSpace 𝕜 (Fin n)) := by
      apply WithLp.ofLp_injective 2
      ext i
      change ((appendCol X φ) *ᵥ x.ofLp) i = (X *ᵥ x'.ofLp) i + x (Fin.last m) * φ i
      dsimp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc]
      simp [x', mul_comm]
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x', rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  · refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨embedPrefix (𝕜 := 𝕜) m x, ?_⟩
      apply WithLp.ofLp_injective 2
      ext i
      change ((appendCol X φ) *ᵥ (embedPrefix (𝕜 := 𝕜) m x).ofLp) i = (X *ᵥ x.ofLp) i
      dsimp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc]
      simp
    · rw [Submodule.span_le]
      rintro _ rfl
      refine ⟨WithLp.toLp 2 (Pi.single (Fin.last m) (1 : 𝕜)), ?_⟩
      apply WithLp.ofLp_injective 2
      ext i
      change ((appendCol X φ) *ᵥ Pi.single (Fin.last m) (1 : 𝕜)) i = φ i
      dsimp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_ne_last]

/-- Rank monotonicity `rank(X) ≤ rank([X | φ]) ≤ rank(X) + 1`. -/
theorem rank_le_rank_appendCol {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜) :
    X.rank ≤ (appendCol X φ).rank ∧ (appendCol X φ).rank ≤ X.rank + 1 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
    Matrix.rank_eq_finrank_range_toEuclideanLin, range_appendCol]
  refine ⟨Submodule.finrank_mono le_sup_left, ?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range X.toEuclideanLin)
    (Submodule.span 𝕜 ({WithLp.toLp 2 φ} : Set (EuclideanSpace 𝕜 (Fin n))))
  have hspan : Module.finrank 𝕜
      (Submodule.span 𝕜 ({WithLp.toLp 2 φ} : Set (EuclideanSpace 𝕜 (Fin n)))) ≤ 1 :=
    (finrank_span_le_card _).trans (by simp)
  omega

/-- `rank([X | φ]) = rank(X)` if and only if `φ` lies in the column space of `X`. -/
theorem rank_appendCol_eq_iff {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜) :
    (appendCol X φ).rank = X.rank ↔
      (WithLp.toLp 2 φ : EuclideanSpace 𝕜 (Fin n)) ∈ LinearMap.range X.toEuclideanLin := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
    Matrix.rank_eq_finrank_range_toEuclideanLin, range_appendCol]
  constructor
  · intro hdim
    have hle : LinearMap.range X.toEuclideanLin ≤ LinearMap.range X.toEuclideanLin ⊔
        Submodule.span 𝕜 ({WithLp.toLp 2 φ} : Set (EuclideanSpace 𝕜 (Fin n))) := le_sup_left
    have heq := Submodule.eq_of_le_of_finrank_eq hle hdim.symm
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  · intro hmem
    have hsup : LinearMap.range X.toEuclideanLin ⊔
        Submodule.span 𝕜 ({WithLp.toLp 2 φ} : Set (EuclideanSpace 𝕜 (Fin n))) =
        LinearMap.range X.toEuclideanLin :=
      sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hmem))
    rw [hsup]

/-- When `φ` is linearly independent of the columns of `X`, `rank([X | φ]) = rank(X) + 1`. -/
theorem rank_appendCol_eq_succ_of_not_mem {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜)
    (hnot : (WithLp.toLp 2 φ : EuclideanSpace 𝕜 (Fin n)) ∉ LinearMap.range X.toEuclideanLin) :
    (appendCol X φ).rank = X.rank + 1 := by
  have hne : (appendCol X φ).rank ≠ X.rank := fun h ↦
    hnot ((rank_appendCol_eq_iff X φ).mp h)
  obtain ⟨h1, h2⟩ := rank_le_rank_appendCol X φ
  omega

/-- **Column-addition smallest singular value bound (rank-increase case)**: if `rank(X) = r ≥ 1`
and `rank([X | φ]) > rank(X)`, then `0 < σ̃_min ≤ σ_r`. -/
theorem smallest_singularValue_appendCol_le_of_rank_lt {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜) (hr : 0 < X.rank)
    (hlt : X.rank < (appendCol X φ).rank) :
    0 < (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) ∧
      (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) ≤
        X.toEuclideanLin.singularValues (X.rank - 1) := by
  have hnot : (WithLp.toLp 2 φ : EuclideanSpace 𝕜 (Fin n)) ∉ LinearMap.range X.toEuclideanLin :=
    fun hmem ↦ hlt.ne ((rank_appendCol_eq_iff X φ).mpr hmem).symm
  have hr_succ : (appendCol X φ).rank = X.rank + 1 := rank_appendCol_eq_succ_of_not_mem X φ hnot
  have hle_n : (appendCol X φ).rank ≤ n := by
    simpa only [Fintype.card_fin] using (appendCol X φ).rank_le_card_height
  have hr_lt_n : X.rank < n := by omega
  have hfinX : Module.finrank 𝕜 (LinearMap.range X.toEuclideanLin) = X.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin X).symm
  have hfinX' : Module.finrank 𝕜 (LinearMap.range (appendCol X φ).toEuclideanLin) =
      (appendCol X φ).rank := (Matrix.rank_eq_finrank_range_toEuclideanLin (appendCol X φ)).symm
  have hσ_tilde_pos :
      0 < (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range, hfinX']; omega
  refine ⟨hσ_tilde_pos, ?_⟩
  have hσ_nonneg : 0 ≤ X.toEuclideanLin.singularValues (X.rank - 1) :=
    X.toEuclideanLin.singularValues_nonneg _
  have hsq_X : X.toEuclideanLin.singularValues (X.rank - 1) ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨X.rank - 1, by simp only [Fintype.card_fin]; omega⟩ := by
    have hadj : X.toEuclideanLin.comp (LinearMap.adjoint X.toEuclideanLin) =
        (X * Xᴴ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have h1 := X.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace (i := X.rank - 1) (by simp only [Fintype.card_fin]; omega)
    rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_mul_conjTranspose_self X))]
    rfl
  have hsq_X_tilde : (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self (appendCol X φ)).eigenvalues₀
        ⟨X.rank, by simp only [Fintype.card_fin]; exact hr_lt_n⟩ := by
    rw [hr_succ, Nat.add_sub_cancel]
    have hadj : (appendCol X φ).toEuclideanLin.comp
        (LinearMap.adjoint (appendCol X φ).toEuclideanLin) =
        ((appendCol X φ) * (appendCol X φ)ᴴ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have h1 := (appendCol X φ).toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace (i := X.rank) (by simpa only [Fintype.card_fin] using hr_lt_n)
    rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_mul_conjTranspose_self (appendCol X φ)))]
    rfl
  have hinter :
      (Matrix.isHermitian_mul_conjTranspose_self (appendCol X φ)).eigenvalues₀
        ⟨X.rank, by simp only [Fintype.card_fin]; exact hr_lt_n⟩ ≤
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨X.rank - 1, by simp only [Fintype.card_fin]; omega⟩ := by
    have hC := Matrix.posSemidef_vecMulVec_self_star φ
    have hCr := rank_vecMulVec_le_one φ
    have hsub : (X.rank - 1) + 1 = X.rank := Nat.sub_add_cancel hr
    have hi := eigenvalues₀_add_succ_le_of_posSemidef_rank_le_one
      (Matrix.isHermitian_mul_conjTranspose_self X) hC hCr
      (i := ⟨X.rank - 1, by simp only [Fintype.card_fin]; omega⟩)
      (by simp only [Fintype.card_fin]; omega)
    have hcongr :
        ((Matrix.isHermitian_mul_conjTranspose_self X).add hC.isHermitian).eigenvalues₀ =
          (Matrix.isHermitian_mul_conjTranspose_self (appendCol X φ)).eigenvalues₀ := by
      congr 1; exact (appendCol_mul_conjTranspose X φ).symm
    rw [hcongr] at hi; simpa only [hsub] using hi
  rw [← hsq_X_tilde, ← hsq_X] at hinter
  exact (sq_le_sq₀ hσ_tilde_pos.le hσ_nonneg).mp hinter

/-- **Column-addition smallest singular value bound (rank-preserving case)**: if `rank(X) = r ≥ 1`
and `rank([X | φ]) = rank(X)`, then `0 < σ_r ≤ σ̃_min`. -/
theorem le_smallest_singularValue_appendCol_of_rank_eq {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜) (hr : 0 < X.rank)
    (heq : (appendCol X φ).rank = X.rank) :
    0 < X.toEuclideanLin.singularValues (X.rank - 1) ∧
      X.toEuclideanLin.singularValues (X.rank - 1) ≤
        (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) := by
  have hle_n : X.rank ≤ n := by simpa only [Fintype.card_fin] using X.rank_le_card_height
  have hfinX : Module.finrank 𝕜 (LinearMap.range X.toEuclideanLin) = X.rank :=
    (Matrix.rank_eq_finrank_range_toEuclideanLin X).symm
  have hσ_pos : 0 < X.toEuclideanLin.singularValues (X.rank - 1) := by
    rw [LinearMap.singularValues_pos_iff_lt_finrank_range, hfinX]; omega
  refine ⟨hσ_pos, ?_⟩
  have hσ_tilde_nonneg :
      0 ≤ (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) :=
    (appendCol X φ).toEuclideanLin.singularValues_nonneg _
  have hsq_X : X.toEuclideanLin.singularValues (X.rank - 1) ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self X).eigenvalues₀
        ⟨X.rank - 1, by simp only [Fintype.card_fin]; omega⟩ := by
    have hadj : X.toEuclideanLin.comp (LinearMap.adjoint X.toEuclideanLin) =
        (X * Xᴴ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have h1 := X.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace (i := X.rank - 1) (by simp only [Fintype.card_fin]; omega)
    rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_mul_conjTranspose_self X))]
    rfl
  have hsq_X_tilde : (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self (appendCol X φ)).eigenvalues₀
        ⟨X.rank - 1, by simp only [Fintype.card_fin]; omega⟩ := by
    rw [heq]
    have hadj : (appendCol X φ).toEuclideanLin.comp
        (LinearMap.adjoint (appendCol X φ).toEuclideanLin) =
        ((appendCol X φ) * (appendCol X φ)ᴴ).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have h1 := (appendCol X φ).toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace (i := X.rank - 1) (by simp only [Fintype.card_fin]; omega)
    rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_mul_conjTranspose_self (appendCol X φ)))]
    rfl
  have hmono := eigenvalues₀_le_eigenvalues₀_add_of_posSemidef
    (Matrix.isHermitian_mul_conjTranspose_self X) (Matrix.posSemidef_vecMulVec_self_star φ)
    ⟨X.rank - 1, by simp only [Fintype.card_fin]; omega⟩
  have hcongr :
      ((Matrix.isHermitian_mul_conjTranspose_self X).add
        (Matrix.posSemidef_vecMulVec_self_star φ).isHermitian).eigenvalues₀ =
        (Matrix.isHermitian_mul_conjTranspose_self (appendCol X φ)).eigenvalues₀ := by
    congr 1; exact (appendCol_mul_conjTranspose X φ).symm
  rw [hcongr, ← hsq_X, ← hsq_X_tilde] at hmono
  exact (sq_le_sq₀ hσ_pos.le hσ_tilde_nonneg).mp hmono

/-- **Combined column-addition singular-value comparison**: comparison for the smallest nonzero
singular value when adjoining a column `φ` to `X` of rank `r > 0`. -/
theorem add_column_inverse_norm {n m : ℕ} (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜)
    (hr : 0 < X.rank) :
    (X.rank < (appendCol X φ).rank →
      0 < (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) ∧
        (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1) ≤
          X.toEuclideanLin.singularValues (X.rank - 1)) ∧
    ((appendCol X φ).rank = X.rank →
      0 < X.toEuclideanLin.singularValues (X.rank - 1) ∧
        X.toEuclideanLin.singularValues (X.rank - 1) ≤
          (appendCol X φ).toEuclideanLin.singularValues ((appendCol X φ).rank - 1)) :=
  ⟨smallest_singularValue_appendCol_le_of_rank_lt X φ hr,
    le_smallest_singularValue_appendCol_of_rank_eq X φ hr⟩

/-- Adjoining a column `φ` linearly independent of `X` cannot decrease `‖X.pinv‖`
(including when `X = 0`). -/
theorem l2_opNorm_pinv_appendCol_ge_of_not_mem {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜)
    (hnot : (WithLp.toLp 2 φ : EuclideanSpace 𝕜 (Fin n)) ∉ LinearMap.range X.toEuclideanLin) :
    ‖X.pinv‖ ≤ ‖(appendCol X φ).pinv‖ := by
  rcases Nat.eq_zero_or_pos X.rank with hr0 | hr_pos
  · rw [l2_opNorm_pinv_eq_zero_of_rank_zero hr0]; exact norm_nonneg _
  · have hr_succ := rank_appendCol_eq_succ_of_not_mem X φ hnot
    have hlt : X.rank < (appendCol X φ).rank := by omega
    obtain ⟨hσ_tilde_pos, hle⟩ := smallest_singularValue_appendCol_le_of_rank_lt X φ hr_pos hlt
    rw [l2_opNorm_pinv_eq_inv_smallest_singularValue hr_pos,
      l2_opNorm_pinv_eq_inv_smallest_singularValue (by omega)]
    exact inv_anti₀ hσ_tilde_pos hle

/-- Adjoining a column `φ` in the column space of `X` cannot increase `‖X.pinv‖`
(including when `X = 0`). -/
theorem l2_opNorm_pinv_appendCol_le_of_mem {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) 𝕜) (φ : Fin n → 𝕜)
    (hmem : (WithLp.toLp 2 φ : EuclideanSpace 𝕜 (Fin n)) ∈ LinearMap.range X.toEuclideanLin) :
    ‖(appendCol X φ).pinv‖ ≤ ‖X.pinv‖ := by
  have heq : (appendCol X φ).rank = X.rank := (rank_appendCol_eq_iff X φ).mpr hmem
  rcases Nat.eq_zero_or_pos X.rank with hr0 | hr_pos
  · rw [l2_opNorm_pinv_eq_zero_of_rank_zero hr0,
      l2_opNorm_pinv_eq_zero_of_rank_zero (heq.trans hr0)]
  · obtain ⟨hσ_pos, hle⟩ := le_smallest_singularValue_appendCol_of_rank_eq X φ hr_pos heq
    rw [l2_opNorm_pinv_eq_inv_smallest_singularValue hr_pos,
      l2_opNorm_pinv_eq_inv_smallest_singularValue (by omega)]
    exact inv_anti₀ hσ_pos hle

end RCLikeCol

end ColumnAddition

/-! ### 4. Deterministic Column Monotonicity and Erratum Counterexample -/

section PrefixMonotonicity

/-- Stepping `prefixMatrix` from `m` to `m + 1` adjoins column `φ m`. -/
theorem prefixMatrix_succ_eq_appendCol {𝕜 : Type*} (n : ℕ) (φ : ℕ → Fin n → 𝕜) (m : ℕ) :
    prefixMatrix n φ (m + 1) = appendCol (prefixMatrix n φ m) (φ m) := by
  ext i j; induction j using Fin.lastCases <;> simp [prefixMatrix_apply]

variable {𝕜 : Type*} [RCLike 𝕜]

/-- When the added column `φ m` is linearly independent of the previous columns of `M_TM(m)`,
`‖M_TM(m)⁺‖ ≤ ‖M_TM(m + 1)⁺‖`. -/
theorem l2_opNorm_pinv_prefixMatrix_ge_of_not_mem (n : ℕ) (φ : ℕ → Fin n → 𝕜) (m : ℕ)
    (hnot : (WithLp.toLp 2 (φ m) : EuclideanSpace 𝕜 (Fin n)) ∉
      LinearMap.range (prefixMatrix n φ m).toEuclideanLin) :
    ‖(prefixMatrix n φ m).pinv‖ ≤ ‖(prefixMatrix n φ (m + 1)).pinv‖ := by
  rw [prefixMatrix_succ_eq_appendCol]
  exact l2_opNorm_pinv_appendCol_ge_of_not_mem (prefixMatrix n φ m) (φ m) hnot

/-- When the added column `φ m` is linearly dependent on the previous columns of `M_TM(m)`,
`‖M_TM(m + 1)⁺‖ ≤ ‖M_TM(m)⁺‖`. -/
theorem l2_opNorm_pinv_prefixMatrix_le_of_mem (n : ℕ) (φ : ℕ → Fin n → 𝕜) (m : ℕ)
    (hmem : (WithLp.toLp 2 (φ m) : EuclideanSpace 𝕜 (Fin n)) ∈
      LinearMap.range (prefixMatrix n φ m).toEuclideanLin) :
    ‖(prefixMatrix n φ (m + 1)).pinv‖ ≤ ‖(prefixMatrix n φ m).pinv‖ := by
  rw [prefixMatrix_succ_eq_appendCol]
  exact l2_opNorm_pinv_appendCol_le_of_mem (prefixMatrix n φ m) (φ m) hmem

/-- **Monotonicity of the aliasing norm upper bound**: whenever the added column `φ m` is linearly
dependent on `M_TM(m)`, the product bound `‖M_TM(m)⁺‖ * ‖M_TU(m)‖` cannot increase. -/
theorem l2_opNorm_aliasing_prefixMatrix_bound_mono_of_mem (n N : ℕ) (φ : ℕ → Fin n → 𝕜) (m : ℕ)
    (hmem : (WithLp.toLp 2 (φ m) : EuclideanSpace 𝕜 (Fin n)) ∈
      LinearMap.range (prefixMatrix n φ m).toEuclideanLin) :
    ‖(prefixMatrix n φ (m + 1)).pinv‖ * ‖tailMatrix n φ N (m + 1)‖ ≤
      ‖(prefixMatrix n φ m).pinv‖ * ‖tailMatrix n φ N m‖ :=
  mul_le_mul (l2_opNorm_pinv_prefixMatrix_le_of_mem n φ m hmem)
    (l2_opNorm_tailMatrix_antitone n φ N (Nat.le_succ m)) (norm_nonneg _) (norm_nonneg _)

/-- **Counterexample to strict inequality in column-addition singular value comparison**:
for `X = [1, 0]ᵀ` and `φ = [0, 1]ᵀ`, `rank(X) = 1 < 2 = rank([X | φ])`, yet
`σ̃_min([X | φ]) = 1 = σ_r(X)`, disproving the strict inequality `σ_r > σ̃_{r+1}`. -/
theorem erratum_add_column_strict_ineq_counterexample :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let φ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    X.rank = 1 ∧ (appendCol X φ).rank = 2 ∧
      X.toEuclideanLin.singularValues 0 = 1 ∧
      (appendCol X φ).toEuclideanLin.singularValues 1 = 1 := by
  intro X φ
  have hX_inj : Function.Injective X.toEuclideanLin := by
    intro x y hxy
    have h0 : (X.toEuclideanLin x) 0 = (X.toEuclideanLin y) 0 := congrArg (fun v ↦ v 0) hxy
    simp only [X, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, one_mul] at h0
    apply WithLp.ofLp_injective 2; ext j; fin_cases j; exact h0
  have hX_rank : X.rank = 1 := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin, LinearMap.finrank_range_of_inj hX_inj,
      finrank_euclideanSpace_fin]
  have happend : appendCol X φ = 1 := by
    have h00 : appendCol X φ 0 (Fin.castSucc 0) = 1 := by rw [appendCol_castSucc]; simp [X]
    have h01 : appendCol X φ 0 (Fin.last 1) = 0 := by rw [appendCol_last]; simp [φ]
    have h10 : appendCol X φ 1 (Fin.castSucc 0) = 0 := by rw [appendCol_castSucc]; simp [X]
    have h11 : appendCol X φ 1 (Fin.last 1) = 1 := by rw [appendCol_last]; simp [φ]
    ext i j; fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simpa using h10
    · simpa using h11
  have hXtilde_rank : (appendCol X φ).rank = 2 := by
    rw [happend, Matrix.rank_one, Fintype.card_fin]
  have hone1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = LinearMap.id := by
    refine LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_; simp [Matrix.toEuclideanLin]
  have hone2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin = LinearMap.id := by
    refine LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_; simp [Matrix.toEuclideanLin]
  have hσ_X : X.toEuclideanLin.singularValues 0 = 1 := by
    have hadj : LinearMap.adjoint X.toEuclideanLin ∘ₗ X.toEuclideanLin = LinearMap.id := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      have hgram : Xᴴ * X = 1 := by ext i j; fin_cases i; fin_cases j; simp [X, Matrix.mul_apply]
      rw [← hone1, ← hgram]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    have h1 := X.toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace (i := 0) (by simp)
    have heig : (LinearMap.IsSymmetric.id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1))).eigenvalues
        finrank_euclideanSpace = fun _ ↦ 1 :=
      (LinearMap.IsSymmetric.id).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace
        (EuclideanSpace.basisFun (Fin 1) ℝ) (fun _ _ _ ↦ le_rfl) fun k ↦ by simp
    have hsq1 : X.toEuclideanLin.singularValues 0 ^ 2 = 1 := by
      rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _ LinearMap.IsSymmetric.id, heig]
    exact (sq_eq_one_iff.mp hsq1).resolve_right fun h ↦ by
      linarith [X.toEuclideanLin.singularValues_nonneg 0]
  have hσ_Xtilde : (appendCol X φ).toEuclideanLin.singularValues 1 = 1 := by
    have hadj : LinearMap.adjoint (appendCol X φ).toEuclideanLin ∘ₗ
        (appendCol X φ).toEuclideanLin = LinearMap.id := by
      rw [happend, hone2, LinearMap.adjoint_id, LinearMap.comp_id]
    have h1 := (appendCol X φ).toEuclideanLin.sq_singularValues_of_lt finrank_euclideanSpace
      (i := 1) (by simp)
    have heig : (LinearMap.IsSymmetric.id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))).eigenvalues
        finrank_euclideanSpace = fun _ ↦ 1 :=
      (LinearMap.IsSymmetric.id).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace
        (EuclideanSpace.basisFun (Fin 2) ℝ) (fun _ _ _ ↦ le_rfl) fun k ↦ by simp
    have hsq1 : (appendCol X φ).toEuclideanLin.singularValues 1 ^ 2 = 1 := by
      rw [h1, LinearMap.IsSymmetric.eigenvalues_congr hadj _ LinearMap.IsSymmetric.id, heig]
    exact (sq_eq_one_iff.mp hsq1).resolve_right fun h ↦ by
      linarith [(appendCol X φ).toEuclideanLin.singularValues_nonneg 1]
  exact ⟨hX_rank, hXtilde_rank, hσ_X, hσ_Xtilde⟩

end PrefixMonotonicity

end Papers.arxiv_2408_08294
