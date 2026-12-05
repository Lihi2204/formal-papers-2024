module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import Papers.arxiv_2404_00864.Defs

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Papers.arxiv_2404_00864.CharFunInversion
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.Polar
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Polar Uniqueness, Canonical Block Factorization, and Cluster Merging

This module formalizes the polar uniqueness lemma (Lemma `lem:B=BP`, `Convolt.tex` lines
1863–1866), Gram-factor orthogonal ambiguity, existence and uniqueness of parameter matrices with
symmetric positive (semi)definite diagonal blocks (Theorem `Thm:XiExists`, `Convolt.tex` lines
738–755), Assumption `assu:AtMostOneGaussian` (`Convolt.tex` lines 692–695), Gaussian cluster
merging, and Cauchy non-merging from Hansen and Tong (`arXiv:2404.00864v1`, Section 3.1 and
Appendix) under standard Lean axioms.

## Main declarations

* `eq_of_posDef_mul_orthogonal`: **Lemma `lem:B=BP`** (`Convolt.tex` lines 1863–1866) — if
  `Pᵀ * P = 1` and both `B` and `B * P` are symmetric positive definite, then `B * P = B` and
  `P = 1`.
* `exists_orthogonal_mul_eq_of_mul_transpose_eq`, `eq_of_mul_eq_of_injective`: Gram-factor
  orthogonal ambiguity (`A * Aᵀ = B * Bᵀ` implies `B = A * P` for orthogonal `P`) and
  full-column-rank uniqueness.
* `orthogonalizer_posDef_of_det_ne_zero`, `exists_orthogonal_mul_posSemidef`,
  `exists_posSemidef_diag_blocks_of_gram`, `eq_of_colBlock_mul_transpose_eq_of_posDef_subBlock`,
  `eq_of_colBlock_mul_transpose_eq_of_posDef_of_posSemidef`,
  `exists_posSemidef_diag_blocks_of_gram_and_unique`: **Theorem `Thm:XiExists`** (`Convolt.tex`
  lines 738–755) — existence of $\Xi$ with symmetric positive semidefinite diagonal blocks via
  `canonicalFullSVD` (plus explicit `posSemidefRpow (-1/2)` construction for invertible diagonal
  blocks) and sharp uniqueness assuming invertibility (`det ≠ 0`) on one factor's diagonal
  blocks.
* `AtMostOneGaussian`, `convTMeasure_merge_gaussian`,
  `two_indep_cauchy_ne_tOrGaussianMeasure_one`: **Assumption `assu:AtMostOneGaussian`**
  (`Convolt.tex` lines 692–695), Gaussian cluster merging, and Cauchy non-merging.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2404_00864

/-! ### 1. Polar Uniqueness and Gram-Factor Orthogonal Ambiguity -/

section PolarAndGram

theorem inner_toEuclideanLin_symm {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ α) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  have hH : A.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  conv_lhs => rw [← hH.eq]
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_comm]

/-- **Lemma `lem:B=BP`** (`Convolt.tex` lines 1863–1866): polar uniqueness for positive definite
factors — if `P` is orthogonal (`Pᵀ * P = 1`) and both `B` and `B * P` are symmetric positive
definite, then `B * P = B` and `P = 1`. -/
theorem eq_of_posDef_mul_orthogonal {α : Type*} [Fintype α] [DecidableEq α]
    {B P : Matrix α α ℝ} (hP : Pᵀ * P = 1) (hB : B.PosDef) (hBP : (B * P).PosDef) :
    B * P = B ∧ P = 1 := by
  let A : GL α ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero (B * P) hBP.det_pos.ne'
  have hPu : P ∈ Matrix.unitaryGroup α ℝ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP
  let U : Matrix.unitaryGroup α ℝ := ⟨P, hPu⟩
  have h1 : (B * P, (1 : Matrix.unitaryGroup α ℝ)).1.PosDef ∧
      (B * P, (1 : Matrix.unitaryGroup α ℝ)).1 *
        ((B * P, (1 : Matrix.unitaryGroup α ℝ)).2 : Matrix α α ℝ) = (A : Matrix α α ℝ) := by
    simp [A, hBP]
  have h2 : (B, U).1.PosDef ∧
      (B, U).1 * ((B, U).2 : Matrix α α ℝ) = (A : Matrix α α ℝ) := by
    simp [A, hB, U]
  have heq := (Matrix.GeneralLinearGroup.existsUnique_posDef_mul_unitary A).unique h1 h2
  exact ⟨congrArg Prod.fst heq, (congrArg Subtype.val (congrArg Prod.snd heq)).symm⟩

private lemma transpose_toEuclideanLin_inner_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {A B : Matrix m n ℝ} (hAB : A * Aᵀ = B * Bᵀ) (x y : EuclideanSpace ℝ m) :
    ⟪Aᵀ.toEuclideanLin x, Aᵀ.toEuclideanLin y⟫ = ⟪Bᵀ.toEuclideanLin x, Bᵀ.toEuclideanLin y⟫ := by
  classical
  have step (M : Matrix m n ℝ) :
      ⟪Mᵀ.toEuclideanLin x, Mᵀ.toEuclideanLin y⟫ = ⟪x, (M * Mᵀ).toEuclideanLin y⟫ := by
    nth_rw 1 [← Matrix.conjTranspose_eq_transpose_of_trivial M,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [LinearMap.adjoint_inner_left]
    congr 1
    change (Matrix.toLpLin 2 2 M ∘ₗ Matrix.toLpLin 2 2 Mᵀ) y = Matrix.toLpLin 2 2 (M * Mᵀ) y
    rw [← Matrix.toLpLin_mul_same]
  rw [step A, step B, hAB]

/-- Gram-factor orthogonal ambiguity: if `A, B : Matrix m n ℝ` satisfy `A * Aᵀ = B * Bᵀ`, then
there exists an orthogonal matrix `P : Matrix n n ℝ` (`Pᵀ * P = 1`) such that `B = A * P`. -/
theorem exists_orthogonal_mul_eq_of_mul_transpose_eq {m n : Type*}
    [Finite m] [Fintype n] [DecidableEq n] {A B : Matrix m n ℝ} (hAB : A * Aᵀ = B * Bᵀ) :
    ∃ P : Matrix n n ℝ, Pᵀ * P = 1 ∧ B = A * P := by
  classical
  have : Fintype m := Fintype.ofFinite m
  by_cases hn : IsEmpty n
  · exact ⟨1, by simp, by ext i j; exact (hn.false j).elim⟩
  have : Nonempty n := not_isEmpty_iff.mp hn
  let E := EuclideanSpace ℝ n; let M := EuclideanSpace ℝ m
  let TA : M →ₗ[ℝ] E := Aᵀ.toEuclideanLin; let TB : M →ₗ[ℝ] E := Bᵀ.toEuclideanLin
  have hnorm : ∀ y : M, ‖TA y‖ = ‖TB y‖ := fun y ↦ (sq_eq_sq₀ (norm_nonneg _)
    (norm_nonneg _)).mp (by simpa only [real_inner_self_eq_norm_sq] using
      transpose_toEuclideanLin_inner_eq hAB y y)
  have hker : LinearMap.ker TA = LinearMap.ker TB := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← norm_eq_zero (a := TA y),
      ← norm_eq_zero (a := TB y), hnorm y]
  let S₁ := LinearMap.range TA; let S₂ := LinearMap.range TB
  have hdim_range : Module.finrank ℝ S₁ = Module.finrank ℝ S₂ := by
    have h1 : Module.finrank ℝ S₁ + Module.finrank ℝ (LinearMap.ker TA) =
        Module.finrank ℝ M := LinearMap.finrank_range_add_finrank_ker TA
    have h2 : Module.finrank ℝ S₂ + Module.finrank ℝ (LinearMap.ker TB) =
        Module.finrank ℝ M := LinearMap.finrank_range_add_finrank_ker TB
    rw [hker] at h1
    omega
  have hdim_orth : Module.finrank ℝ S₁ᗮ = Module.finrank ℝ S₂ᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal S₁
    have h2 := Submodule.finrank_add_finrank_orthogonal S₂
    omega
  let r := Module.finrank ℝ S₁; let d := Module.finrank ℝ S₁ᗮ
  have hcard : Fintype.card (Fin r ⊕ Fin d) = Module.finrank ℝ E := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Submodule.finrank_add_finrank_orthogonal S₁
  have hpos_rd : 0 < r + d := by
    have hcp : 0 < Fintype.card n := Fintype.card_pos
    rw [← Fintype.card_fin r, ← Fintype.card_fin d, ← Fintype.card_sum, hcard,
      finrank_euclideanSpace]; exact hcp
  have : Nonempty (Fin r ⊕ Fin d) :=
    if hr : 0 < r then ⟨Sum.inl ⟨0, hr⟩⟩ else ⟨Sum.inr ⟨0, by omega⟩⟩
  let b₁ := stdOrthonormalBasis ℝ S₁
  let c₁ := stdOrthonormalBasis ℝ S₁ᗮ
  let c₂ := stdOrthonormalBasis ℝ S₂ᗮ
  let y_vec : Fin r → M := fun i ↦ (LinearMap.mem_range.mp (b₁ i).2).choose
  have hy_spec : ∀ i : Fin r, TA (y_vec i) = (b₁ i : E) :=
    fun i ↦ (LinearMap.mem_range.mp (b₁ i).2).choose_spec
  let v₁ : Fin r ⊕ Fin d → E := Sum.elim (fun i ↦ (b₁ i : E)) (fun j ↦ (c₁ j : E))
  let v₂ : Fin r ⊕ Fin d → E :=
    Sum.elim (fun i ↦ TB (y_vec i)) (fun j ↦ (c₂ (Fin.cast hdim_orth j) : E))
  have hv₁ : Orthonormal ℝ v₁ := by
    rw [orthonormal_iff_ite]; rintro (i₁ | j₁) (i₂ | j₂)
    · simpa [v₁] using (orthonormal_iff_ite.mp b₁.orthonormal) i₁ i₂
    · simp only [v₁, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (b₁ i₁).2 (c₁ j₂).2
    · simp only [v₁, Sum.elim_inr, Sum.elim_inl, Sum.inr_ne_inl, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (b₁ i₂).2 (c₁ j₁).2
    · simpa [v₁] using (orthonormal_iff_ite.mp c₁.orthonormal) j₁ j₂
  have hv₂ : Orthonormal ℝ v₂ := by
    rw [orthonormal_iff_ite]; rintro (i₁ | j₁) (i₂ | j₂)
    · simp only [v₂, Sum.elim_inl, Sum.inl.injEq]
      rw [← transpose_toEuclideanLin_inner_eq hAB (y_vec i₁) (y_vec i₂), hy_spec i₁, hy_spec i₂]
      exact (orthonormal_iff_ite.mp b₁.orthonormal) i₁ i₂
    · simp only [v₂, Sum.elim_inl, Sum.elim_inr, Sum.inl_ne_inr, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self TB (y_vec i₁)) (c₂ (Fin.cast hdim_orth j₂)).2
    · simp only [v₂, Sum.elim_inr, Sum.elim_inl, Sum.inr_ne_inl, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal
        (LinearMap.mem_range_self TB (y_vec i₂)) (c₂ (Fin.cast hdim_orth j₁)).2
    · simpa [v₂, Fin.cast_inj] using (orthonormal_iff_ite.mp c₂.orthonormal)
        (Fin.cast hdim_orth j₁) (Fin.cast hdim_orth j₂)
  let B₁ := (basisOfOrthonormalOfCardEqFinrank hv₁ hcard).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv₁)
  let B₂ := (basisOfOrthonormalOfCardEqFinrank hv₂ hcard).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv₂)
  let U : E ≃ₗᵢ[ℝ] E := B₁.repr.trans B₂.repr.symm
  have hU_apply : ∀ k, U (v₁ k) = v₂ k := fun k ↦ by
    have hk1 : B₁ k = v₁ k := by simp [B₁, coe_basisOfOrthonormalOfCardEqFinrank]
    have hk2 : B₂ k = v₂ k := by simp [B₂, coe_basisOfOrthonormalOfCardEqFinrank]
    simp only [U, LinearIsometryEquiv.trans_apply, ← hk1, B₁.repr_self, B₂.repr_symm_single, hk2]
  have hU_TA : ∀ z : M, U (TA z) = TB z := fun z ↦ by
    let z' : M := ∑ i : Fin r, ⟪(b₁ i : E), TA z⟫ • y_vec i
    have hrep := (b₁.sum_repr' ⟨TA z, LinearMap.mem_range_self TA z⟩).symm
    have hTAz : TA z = TA z' := by
      have hsub := congrArg Subtype.val hrep
      simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul, z', hy_spec] at hsub ⊢
      exact hsub
    have hz_ker : z - z' ∈ LinearMap.ker TB := by
      rw [← hker, LinearMap.mem_ker, map_sub, hTAz, sub_self]
    have hTBz : TB z = TB z' := sub_eq_zero.mp (by simpa [LinearMap.mem_ker] using hz_ker)
    rw [hTAz, hTBz]
    simp only [z', map_sum, map_smul, hy_spec]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; exact hU_apply (Sum.inl i)
  obtain ⟨Q, hQ⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := n) (𝕜 := ℝ) U
  have hQAt : (Q : Matrix n n ℝ) * Aᵀ = Bᵀ := by
    have hlin : ((Q : Matrix n n ℝ) * Aᵀ).toEuclideanLin = Bᵀ.toEuclideanLin := by
      rw [Matrix.toLpLin_mul_same]
      ext z i
      have h1 : (Q : Matrix n n ℝ).toEuclideanLin (TA z) = U (TA z) := by
        rw [Matrix.toLpLin_apply, ← Matrix.UnitaryGroup.toLinearIsometryEquiv_apply Q (TA z), hQ]
      change ((Q : Matrix n n ℝ).toEuclideanLin (TA z)).ofLp i = (TB z).ofLp i
      rw [h1, hU_TA z]
    ext i j
    have hv := congrArg
      (fun f : EuclideanSpace ℝ m →ₗ[ℝ] EuclideanSpace ℝ n ↦
        (f (WithLp.toLp 2 (Pi.single j 1))).ofLp i) hlin
    simpa [Matrix.toLpLin_apply, Matrix.mulVec_single, Matrix.mul_apply, Matrix.mulVec,
      dotProduct] using hv
  refine ⟨(Q : Matrix n n ℝ)ᵀ, ?_, ?_⟩
  · rw [Matrix.transpose_transpose]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp Q.2)
  · have htr := congrArg Matrix.transpose hQAt
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at htr
    exact htr.symm

/-- Full-column-rank Gram-factor uniqueness: if `A` has injective column action `A.mulVec` and
`A * P = B = A * Q`, then `P = Q`. -/
theorem eq_of_mul_eq_of_injective {m n : Type*} [Fintype n]
    {A B : Matrix m n ℝ} {P Q : Matrix n n ℝ}
    (hA : Function.Injective A.mulVec) (hP : A * P = B) (hQ : A * Q = B) : P = Q := by
  ext i j
  have hcol : A *ᵥ (fun r ↦ P r j) = A *ᵥ (fun r ↦ Q r j) := by
    ext r
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using
      (congrFun (congrFun hP r) j).trans (congrFun (congrFun hQ r) j).symm
  exact congrFun (hA hcol) i

end PolarAndGram

/-! ### 2. Canonical Symmetric-Diagonal-Block Factorization -/

section XiExists

/-- Explicit orthogonalizer `P = Dᵀ * (D * Dᵀ)^{-1/2}` for an invertible square matrix `D`:
`Pᵀ * P = 1` and `D * P = (D * Dᵀ)^{1/2}` is positive definite. -/
theorem orthogonalizer_posDef_of_det_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    {D : Matrix α α ℝ} (hD : D.det ≠ 0) :
    let S := D * Dᵀ
    let P := Dᵀ * Matrix.posSemidefRpow (-1 / 2) S
    Pᵀ * P = 1 ∧ D * P = Matrix.posSemidefRpow (1 / 2) S ∧ (D * P).PosDef := by
  intro S P
  have hS_psd : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose D
  have hS_pd : S.PosDef := hS_psd.posDef_iff_det_ne_zero.mpr (by
    simp only [S, Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hD hD)
  have hsymm : (Matrix.posSemidefRpow (-1 / 2) S)ᵀ = Matrix.posSemidefRpow (-1 / 2) S :=
    (Matrix.isSymm_posSemidefRpow (-1 / 2) S).eq
  have hP : Pᵀ * P = 1 := by
    calc Pᵀ * P
        = (Matrix.posSemidefRpow (-1 / 2) S)ᵀ * D *
            (Dᵀ * Matrix.posSemidefRpow (-1 / 2) S) := by
          simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Matrix.posSemidefRpow (-1 / 2) S * Matrix.posSemidefRpow 1 S *
            Matrix.posSemidefRpow (-1 / 2) S := by
          rw [hsymm, Matrix.posSemidefRpow_one hS_psd.isHermitian]
          simp only [S, Matrix.mul_assoc]
      _ = Matrix.posSemidefRpow (-1 / 2 + 1 + (-1 / 2)) S := by
          rw [Matrix.posSemidefRpow_mul_posSemidefRpow hS_psd,
            Matrix.posSemidefRpow_mul_posSemidefRpow hS_psd]
      _ = 1 := by rw [show (-1 / 2 + 1 + (-1 / 2) : ℝ) = 0 by ring,
          Matrix.posSemidefRpow_zero_of_posDef hS_pd]
  have hDP : D * P = Matrix.posSemidefRpow (1 / 2) S := by
    calc D * P
        = Matrix.posSemidefRpow 1 S * Matrix.posSemidefRpow (-1 / 2) S := by
          simp only [P, S, Matrix.mul_assoc, Matrix.posSemidefRpow_one hS_psd.isHermitian]
      _ = Matrix.posSemidefRpow (1 / 2) S := by
          rw [Matrix.posSemidefRpow_mul_posSemidefRpow hS_psd]; ring_nf
  exact ⟨hP, hDP, hDP ▸ Matrix.posSemidefRpow_posDef hS_pd (1 / 2)⟩

/-- General singular-value orthogonalizer via `Matrix.canonicalFullSVD`: for every square matrix
`D` (possibly rank-deficient), there exists an orthogonal matrix `P` with `Pᵀ * P = 1` such that
`D * P` is symmetric positive semidefinite. -/
theorem exists_orthogonal_mul_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    (D : Matrix α α ℝ) :
    ∃ P : Matrix α α ℝ, Pᵀ * P = 1 ∧ (D * P).PosSemidef := by
  let e := Fintype.equivFin α
  let M : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℝ := D.submatrix e.symm e.symm
  let svd := Matrix.canonicalFullSVD M
  have hsvd := Matrix.isFullSVD_canonicalFullSVD M
  have hU_orth' : svd.U * svd.Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hsvd.1
  have hV_orth : svd.Vᵀ * svd.V = 1 := (Matrix.mem_orthogonalGroup_iff' _ ℝ).mp hsvd.2.1
  let P₀ := svd.V * svd.Uᵀ
  have hP₀ : P₀ᵀ * P₀ = 1 := by
    calc P₀ᵀ * P₀ = svd.U * (svd.Vᵀ * svd.V) * svd.Uᵀ := by
          simp only [P₀, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hV_orth, Matrix.mul_one, hU_orth']
  have hMP₀ : (M * P₀).PosSemidef := by
    have hMP_eq : M * P₀ = svd.U * svd.sigmaMatrix * svd.Uᵀ := by
      calc M * P₀ = (svd.U * svd.sigmaMatrix * svd.Vᵀ) * (svd.V * svd.Uᵀ) := by
            nth_rw 1 [hsvd.2.2.2.2]
            rfl
        _ = svd.U * svd.sigmaMatrix * (svd.Vᵀ * svd.V) * svd.Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = svd.U * svd.sigmaMatrix * svd.Uᵀ := by rw [hV_orth, Matrix.mul_one]
    have hsig : svd.sigmaMatrix = Matrix.diagonal fun i : Fin (Fintype.card α) ↦
        svd.s ⟨i.1, Nat.lt_min.2 ⟨i.2, i.2⟩⟩ := by
      ext i j; simp only [Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply, Fin.ext_iff]
      split_ifs <;> rfl
    have hdiag : svd.sigmaMatrix.PosSemidef := by
      rw [hsig]; exact Matrix.PosSemidef.diagonal fun i ↦ hsvd.2.2.1 _
    rw [hMP_eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.mul_mul_conjTranspose_same svd.U
  refine ⟨P₀.submatrix e e, ?_, ?_⟩
  · rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv P₀ᵀ P₀ e e e, hP₀]
    ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
  · have hDP : D * P₀.submatrix e e = (M * P₀).submatrix e e := by
      rw [← Matrix.submatrix_mul_equiv M P₀ e e e]
      congr 1; ext i j; simp [M]
    rw [hDP]; exact hMP₀.submatrix e

/-- Existence part of **Theorem `Thm:XiExists`** (`Convolt.tex` lines 738–755): given positive
semidefinite matrices `Ω k` with `(Ω k).rank ≤ Fintype.card (ι k)` for all `k`, there exists a
block-structured square matrix `Ξ` with `colBlock Ξ k * (colBlock Ξ k)ᵀ = Ω k` and
`(subBlock Ξ k k).PosSemidef` for every `k`. -/
theorem exists_posSemidef_diag_blocks_of_gram {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ω : κ → Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ)
    (hΩ : ∀ k, (Ω k).PosSemidef ∧ (Ω k).rank ≤ Fintype.card (ι k)) :
    ∃ Ξ : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ,
      (∀ k, colBlock Ξ k * (colBlock Ξ k)ᵀ = Ω k) ∧ (∀ k, (subBlock Ξ k k).PosSemidef) := by
  have hgram : ∀ k, ∃ X : Matrix ((j : κ) × ι j) (ι k) ℝ, X * Xᵀ = Ω k := fun k ↦ by
    obtain ⟨A, hA⟩ := (hΩ k).1.exists_eq_conjTranspose_mul_self_of_rank_le (hΩ k).2
    exact ⟨Aᵀ, by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose] using hA.symm⟩
  let Xtilde := fun k ↦ (hgram k).choose
  let Ξtilde : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ :=
    Matrix.of fun p q ↦ Xtilde q.1 p q.2
  have hP_ex : ∀ k, ∃ P : Matrix (ι k) (ι k) ℝ,
      Pᵀ * P = 1 ∧ (subBlock Ξtilde k k * P).PosSemidef :=
    fun k ↦ exists_orthogonal_mul_posSemidef (subBlock Ξtilde k k)
  let P := fun k ↦ (hP_ex k).choose
  have hP_orth' : ∀ k, P k * (P k)ᵀ = 1 :=
    fun k ↦ (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (ι k))).mp (hP_ex k).choose_spec.1
  let Ξ := Ξtilde * Matrix.blockDiagonal' P
  have hcol : ∀ k, colBlock Ξ k = Xtilde k * P k := fun k ↦ by
    ext p i
    simp only [colBlock_apply, Ξ, Matrix.mul_apply]
    rw [Fintype.sum_sigma (fun q : (j : κ) × ι j ↦ Ξtilde p q * Matrix.blockDiagonal' P q ⟨k, i⟩)]
    rw [Finset.sum_eq_single k]
    · simp [Matrix.blockDiagonal'_apply_eq, Ξtilde]
    · intro j _ hjk
      exact Finset.sum_eq_zero fun i' _ ↦ by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hjk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hsub : ∀ k, subBlock Ξ k k = subBlock Ξtilde k k * P k := fun k ↦ by
    ext i j
    simp only [subBlock_apply]
    rw [← colBlock_apply Ξ k ⟨k, i⟩ j, hcol k, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [Xtilde, Ξtilde]
  refine ⟨Ξ, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hcol k, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P k), hP_orth' k,
      Matrix.one_mul, (hgram k).choose_spec]
  · rw [hsub k]; exact (hP_ex k).choose_spec.2

/-- Uniqueness helper for **Theorem `Thm:XiExists`** (`Convolt.tex` lines 738–755): if `Ξ` and
`Ξ'` produce the same cluster Gram matrices
`colBlock Ξ k * (colBlock Ξ k)ᵀ = colBlock Ξ' k * (colBlock Ξ' k)ᵀ` and have positive definite
diagonal blocks `subBlock Ξ k k` and `subBlock Ξ' k k`, then `Ξ = Ξ'`. -/
theorem eq_of_colBlock_mul_transpose_eq_of_posDef_subBlock {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {Ξ Ξ' : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ}
    (hgram : ∀ k, colBlock Ξ k * (colBlock Ξ k)ᵀ = colBlock Ξ' k * (colBlock Ξ' k)ᵀ)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) (hpd' : ∀ k, (subBlock Ξ' k k).PosDef) : Ξ = Ξ' := by
  have hcol : ∀ k, colBlock Ξ' k = colBlock Ξ k := fun k ↦ by
    obtain ⟨P, hP_orth, hcol_eq⟩ := exists_orthogonal_mul_eq_of_mul_transpose_eq (hgram k)
    have hsub_eq : subBlock Ξ' k k = subBlock Ξ k k * P := by
      ext i j
      simp only [subBlock_apply, Matrix.mul_apply]
      rw [← colBlock_apply Ξ' k ⟨k, i⟩ j, hcol_eq, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [colBlock_apply]
    have hP1 : P = 1 := (eq_of_posDef_mul_orthogonal hP_orth (hpd k) (hsub_eq ▸ hpd' k)).2
    rw [hcol_eq, hP1, Matrix.mul_one]
  ext p ⟨k, i⟩
  simpa only [colBlock_apply] using (congrFun (congrFun (hcol k) p) i).symm

/-- Sharp uniqueness part of **Theorem `Thm:XiExists`** (`Convolt.tex` lines 738–755): if `Ξ` and
`Ξ'` have the same cluster Gram matrices
`colBlock Ξ k * (colBlock Ξ k)ᵀ = colBlock Ξ' k * (colBlock Ξ' k)ᵀ`, both have symmetric positive
semidefinite diagonal blocks, and `subBlock Ξ k k` is invertible (`det ≠ 0`) for every `k`, then
`Ξ = Ξ'`. -/
theorem eq_of_colBlock_mul_transpose_eq_of_posDef_of_posSemidef {κ : Type*} [Fintype κ]
    [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {Ξ Ξ' : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ}
    (hgram : ∀ k, colBlock Ξ k * (colBlock Ξ k)ᵀ = colBlock Ξ' k * (colBlock Ξ' k)ᵀ)
    (hpsd : ∀ k, (subBlock Ξ k k).PosSemidef)
    (hdet : ∀ k, (subBlock Ξ k k).det ≠ 0)
    (hpsd' : ∀ k, (subBlock Ξ' k k).PosSemidef) : Ξ = Ξ' := by
  have hpd : ∀ k, (subBlock Ξ k k).PosDef := fun k ↦
    (hpsd k).posDef_iff_det_ne_zero.mpr (hdet k)
  have hpd' : ∀ k, (subBlock Ξ' k k).PosDef := fun k ↦ by
    obtain ⟨P, hP_orth, hcol_eq⟩ := exists_orthogonal_mul_eq_of_mul_transpose_eq (hgram k)
    have hsub_eq : subBlock Ξ' k k = subBlock Ξ k k * P := by
      ext i j
      simp only [subBlock_apply, Matrix.mul_apply]
      rw [← colBlock_apply Ξ' k ⟨k, i⟩ j, hcol_eq, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [colBlock_apply]
    have hP_det_ne : P.det ≠ 0 := fun h0 ↦ by
      have h := congrArg Matrix.det hP_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0, mul_zero] at h
      exact one_ne_zero h.symm
    have hdet' : (subBlock Ξ' k k).det ≠ 0 := by
      rw [hsub_eq, Matrix.det_mul]
      exact mul_ne_zero (hdet k) hP_det_ne
    exact (hpsd' k).posDef_iff_det_ne_zero.mpr hdet'
  exact eq_of_colBlock_mul_transpose_eq_of_posDef_subBlock ι hgram hpd hpd'

/-- Combined existence and sharp uniqueness (**Theorem `Thm:XiExists`**, `Convolt.tex` lines
738–755): given positive semidefinite matrices `Ω k` with `(Ω k).rank ≤ Fintype.card (ι k)` for
all `k`, there exists a block-structured square matrix `Ξ` with
`colBlock Ξ k * (colBlock Ξ k)ᵀ = Ω k` and `(subBlock Ξ k k).PosSemidef` for every `k`; moreover,
if `(subBlock Ξ k k).det ≠ 0` for all `k`, then any other `Ξ'` satisfying
`colBlock Ξ' k * (colBlock Ξ' k)ᵀ = Ω k` and `(subBlock Ξ' k k).PosSemidef` for all `k`
equals `Ξ`. -/
theorem exists_posSemidef_diag_blocks_of_gram_and_unique {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ω : κ → Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ)
    (hΩ : ∀ k, (Ω k).PosSemidef ∧ (Ω k).rank ≤ Fintype.card (ι k)) :
    ∃ Ξ : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ,
      (∀ k, colBlock Ξ k * (colBlock Ξ k)ᵀ = Ω k) ∧
      (∀ k, (subBlock Ξ k k).PosSemidef) ∧
      (∀ Ξ', (∀ k, colBlock Ξ' k * (colBlock Ξ' k)ᵀ = Ω k) →
        (∀ k, (subBlock Ξ' k k).PosSemidef) →
        (∀ k, (subBlock Ξ k k).det ≠ 0) → Ξ = Ξ') := by
  obtain ⟨Ξ, hgram, hpsd⟩ := exists_posSemidef_diag_blocks_of_gram ι Ω hΩ
  exact ⟨Ξ, hgram, hpsd, fun Ξ' hgram' hpsd' hdet ↦
    eq_of_colBlock_mul_transpose_eq_of_posDef_of_posSemidef ι
      (fun k ↦ (hgram k).trans (hgram' k).symm) hpsd hdet hpsd'⟩

end XiExists

/-! ### 3. Gaussian Merging and Cauchy Non-Merging -/

section Merging

/-- **Assumption `assu:AtMostOneGaussian`** (`Convolt.tex` lines 692–695): at most one cluster in
the convolution-$t$ representation is Gaussian (`ν k = ⊤`). -/
def AtMostOneGaussian {κ : Type*} (ν : κ → WithTop ℝ) : Prop :=
  ∀ i j, ν i = ⊤ → ν j = ⊤ → i = j

theorem atMostOneGaussian_def {κ : Type*} (ν : κ → WithTop ℝ) :
    AtMostOneGaussian ν ↔ ∀ i j, ν i = ⊤ → ν j = ⊤ → i = j := Iff.rfl

/-- Merged cluster dimensions obtained by combining two clusters `i ≠ j` into `ι i ⊕ ι j`. -/
@[expose] def mergedClusterDim {κ : Type*} (ι : κ → Type*) (i j : κ) :
    Option {k : κ // k ≠ i ∧ k ≠ j} → Type _
  | none => ι i ⊕ ι j
  | some k => ι k.1

instance instFintypeMergedClusterDim {κ : Type*} (ι : κ → Type*)
    [∀ k, Fintype (ι k)] (i j : κ) : (k' : Option {k : κ // k ≠ i ∧ k ≠ j}) →
    Fintype (mergedClusterDim ι i j k')
  | none => instFintypeSum (ι i) (ι j)
  | some k => ‹∀ k, Fintype (ι k)› k.1

instance instDecidableEqMergedClusterDim {κ : Type*} (ι : κ → Type*)
    [∀ k, DecidableEq (ι k)] (i j : κ) : (k' : Option {k : κ // k ≠ i ∧ k ≠ j}) →
    DecidableEq (mergedClusterDim ι i j k')
  | none => instDecidableEqSum
  | some k => ‹∀ k, DecidableEq (ι k)› k.1

/-- Merged degrees-of-freedom vector setting the combined cluster to Gaussian (`⊤`). -/
def mergedNu {κ : Type*} (ν : κ → WithTop ℝ) (i j : κ) :
    Option {k : κ // k ≠ i ∧ k ≠ j} → WithTop ℝ
  | none => ⊤
  | some k => ν k.1

/-- Merged loading matrix concatenating `colBlock Ξ i` and `colBlock Ξ j` into cluster `none`. -/
def mergedXi {α κ : Type*} {ι : κ → Type*} (Ξ : Matrix α ((k : κ) × ι k) ℝ) (i j : κ) :
    Matrix α ((k' : Option {k : κ // k ≠ i ∧ k ≠ j}) × mergedClusterDim ι i j k') ℝ :=
  Matrix.of fun a q ↦ match q with
    | ⟨none, Sum.inl x⟩ => Ξ a ⟨i, x⟩
    | ⟨none, Sum.inr y⟩ => Ξ a ⟨j, y⟩
    | ⟨some k, x⟩ => Ξ a ⟨k.1, x⟩

theorem inner_colBlock_mul_transpose_nonneg {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) (k : κ) (u : EuclideanSpace ℝ α) :
    0 ≤ ⟪u, (colBlock Ξ k * (colBlock Ξ k)ᵀ).toEuclideanLin u⟫ := by
  have hq := Matrix.inner_toEuclideanLin_toEuclideanLin (colBlock Ξ k)ᵀ
    (1 : Matrix (ι k) (ι k) ℝ) u
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_one] at hq
  rw [← hq]; exact sq_nonneg _

/-- Gaussian cluster merging: two independent Gaussian clusters `ν i = ⊤` and `ν j = ⊤` (`i ≠ j`)
combine into a single Gaussian cluster of dimension `nᵢ + nⱼ` with loading block `[Ξᵢ, Ξⱼ]`
without changing `convTMeasure`. -/
theorem convTMeasure_merge_gaussian {α κ : Type*} [Finite α]
    [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ) {ν : κ → WithTop ℝ}
    (hν : ∀ k, 0 < ν k) {i j : κ} (hij : i ≠ j) (hi : ν i = ⊤) (hj : ν j = ⊤) :
    convTMeasure (mergedClusterDim ι i j) μ (mergedXi Ξ i j) (mergedNu ν i j) =
      convTMeasure ι μ Ξ ν := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hν' : ∀ k', 0 < mergedNu ν i j k' := by
    rintro (_ | k)
    · exact WithTop.coe_lt_top 0
    · exact hν k.1
  have := isProbabilityMeasure_convTMeasure (mergedClusterDim ι i j) μ (mergedXi Ξ i j) hν'
  have := isProbabilityMeasure_convTMeasure ι μ Ξ hν
  refine Measure.ext_of_charFun (funext fun r ↦ ?_)
  rw [charFun_convTMeasure (mergedClusterDim ι i j) μ (mergedXi Ξ i j) hν' r,
    charFun_convTMeasure ι μ Ξ hν r]
  congr 1
  let q_fn : κ → ℝ := fun k ↦ ⟪r, (colBlock Ξ k * (colBlock Ξ k)ᵀ).toEuclideanLin r⟫
  have hq_nonneg : ∀ k, 0 ≤ q_fn k := fun k ↦ inner_colBlock_mul_transpose_nonneg Ξ k r
  have hgram_none :
      colBlock (mergedXi Ξ i j) none * (colBlock (mergedXi Ξ i j) none)ᵀ =
        colBlock Ξ i * (colBlock Ξ i)ᵀ + colBlock Ξ j * (colBlock Ξ j)ᵀ := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, colBlock_apply, Matrix.add_apply]
    change (∑ x : ι i ⊕ ι j, mergedXi Ξ i j a ⟨none, x⟩ * mergedXi Ξ i j b ⟨none, x⟩) = _
    rw [Fintype.sum_sum_type]; simp [mergedXi]
  have hgram_some : ∀ k : {k : κ // k ≠ i ∧ k ≠ j},
      colBlock (mergedXi Ξ i j) (some k) * (colBlock (mergedXi Ξ i j) (some k))ᵀ =
        colBlock Ξ k.1 * (colBlock Ξ k.1)ᵀ := fun k ↦ by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, colBlock_apply, mergedXi,
      Matrix.of_apply]
    rfl
  have hq_none :
      ⟪r, (colBlock (mergedXi Ξ i j) none *
          (colBlock (mergedXi Ξ i j) none)ᵀ).toEuclideanLin r⟫ = q_fn i + q_fn j := by
    rw [hgram_none, map_add, LinearMap.add_apply, inner_add_right]
  have htop_none :
      (hurstCF (mergedNu ν i j none)
          (√⟪r, (colBlock (mergedXi Ξ i j) none *
            (colBlock (mergedXi Ξ i j) none)ᵀ).toEuclideanLin r⟫) : ℂ) =
        (hurstCF (ν i) (√(q_fn i)) : ℂ) * (hurstCF (ν j) (√(q_fn j)) : ℂ) := by
    rw [hq_none, mergedNu, hi, hj]
    simp only [hurstCF_top, Real.sq_sqrt (add_nonneg (hq_nonneg i) (hq_nonneg j)),
      Real.sq_sqrt (hq_nonneg i), Real.sq_sqrt (hq_nonneg j), ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2; ring
  rw [Fintype.prod_option, htop_none]
  have hrhs_split :
      (∏ k : κ, (hurstCF (ν k) (√(q_fn k)) : ℂ)) =
        (hurstCF (ν i) (√(q_fn i)) : ℂ) * (hurstCF (ν j) (√(q_fn j)) : ℂ) *
          ∏ k : {k : κ // k ≠ i ∧ k ≠ j}, (hurstCF (ν k.1) (√(q_fn k.1)) : ℂ) := by
    let f : κ → ℂ := fun k ↦ (hurstCF (ν k) (√(q_fn k)) : ℂ)
    change (∏ k : κ, f k) = f i * f j * ∏ k : {k : κ // k ≠ i ∧ k ≠ j}, f k.1
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) f
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc]
    congr 1
    refine Finset.prod_bij (fun k _ ↦ k.1)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨k.2.2, Finset.mem_erase.mpr ⟨k.2.1, Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl) |>.symm
    rcases Finset.mem_erase.mp hk with ⟨hkj, hki'⟩
    exact ⟨⟨k, (Finset.mem_erase.mp hki').1, hkj⟩, Finset.mem_univ _, rfl⟩
  rw [hrhs_split]
  congr 1
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hgram_some k, mergedNu]

/-- Cauchy non-merging: two independent univariate Cauchy random variables (`ν = (1, 1)`,
`Ξ = I₂`) cannot equal any single bivariate `t₁(m, Ω)` distribution. -/
theorem two_indep_cauchy_ne_tOrGaussianMeasure_one
    (m : EuclideanSpace ℝ (Fin 2)) {Ω : Matrix (Fin 2) (Fin 2) ℝ} (hΩ : Ω.PosSemidef) :
    convTMeasure (fun _ : Fin 2 ↦ Unit) (0 : EuclideanSpace ℝ (Fin 2))
        (Matrix.of fun (i : Fin 2) (p : (_ : Fin 2) × Unit) ↦ if i = p.1 then 1 else 0)
        (fun _ ↦ (1 : WithTop ℝ)) ≠
      tOrGaussianMeasure m Ω (1 : WithTop ℝ) := by
  intro heq
  let Ξ₁ : Matrix (Fin 2) ((_ : Fin 2) × Unit) ℝ :=
    Matrix.of fun (i : Fin 2) (p : (_ : Fin 2) × Unit) ↦ if i = p.1 then 1 else 0
  have h1 : (0 : WithTop ℝ) < 1 := by simp
  have hnorm_lhs : ∀ r : EuclideanSpace ℝ (Fin 2),
      ‖charFun (convTMeasure (fun _ : Fin 2 ↦ Unit) 0 Ξ₁ (fun _ ↦ 1)) r‖ =
        Real.exp (-|r 0|) * Real.exp (-|r 1|) := fun r ↦ by
    rw [charFun_convTMeasure (fun _ : Fin 2 ↦ Unit) 0 Ξ₁ (fun _ ↦ h1) r]
    simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Fin.prod_univ_two, hurstCF_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (Real.exp_pos _).le]
    have hq (k : Fin 2) :
        √⟪r, (colBlock Ξ₁ k * (colBlock Ξ₁ k)ᵀ).toEuclideanLin r⟫ = |r k| := by
      have hcol : colBlock Ξ₁ k * (colBlock Ξ₁ k)ᵀ =
          Matrix.of fun a b : Fin 2 ↦ if a = k ∧ b = k then 1 else 0 := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, colBlock_apply, Ξ₁, Matrix.of_apply]
        split_ifs <;> simp_all
      have hquad : ⟪r, (Matrix.of fun a b : Fin 2 ↦
          if a = k ∧ b = k then (1 : ℝ) else 0).toEuclideanLin r⟫ = r k ^ 2 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Matrix.of_apply]
        fin_cases k <;> simp [Fin.sum_univ_two] <;> ring
      rw [hcol, hquad, Real.sqrt_sq_eq_abs]
    rw [hq 0, hq 1, abs_abs, abs_abs]
  have hnorm_rhs : ∀ r : EuclideanSpace ℝ (Fin 2),
      ‖charFun (tOrGaussianMeasure m Ω 1) r‖ = Real.exp (-√⟪r, Ω.toEuclideanLin r⟫) := fun r ↦ by
    rw [charFun_tOrGaussianMeasure m r hΩ h1, norm_mul,
      show (Complex.I * ↑⟪r, m⟫) = (↑⟪r, m⟫ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, hurstCF_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hval : ∀ r : EuclideanSpace ℝ (Fin 2), ⟪r, Ω.toEuclideanLin r⟫ = (|r 0| + |r 1|) ^ 2 := by
    intro r
    have h := (hnorm_lhs r).symm.trans ((congrArg (fun μ ↦ ‖charFun μ r‖) heq).trans
      (hnorm_rhs r))
    rw [← Real.exp_add] at h
    have hex := Real.exp_injective h
    have hnn : 0 ≤ ⟪r, Ω.toEuclideanLin r⟫ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
        dotProduct_comm] using hΩ.dotProduct_mulVec_nonneg r.ofLp
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2)
      (by linarith : √⟪r, Ω.toEuclideanLin r⟫ = |r 0| + |r 1|)
    dsimp only at hsq
    rwa [Real.sq_sqrt hnn] at hsq
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h00 := hval e0; have h11 := hval e1; have hp := hval (e0 + e1); have hm := hval (e0 - e1)
  have hsym : ⟪e1, Ω.toEuclideanLin e0⟫ = ⟪e0, Ω.toEuclideanLin e1⟫ :=
    inner_toEuclideanLin_symm hΩ.isHermitian.isSymm e1 e0
  have hquad_p : ⟪e0 + e1, Ω.toEuclideanLin (e0 + e1)⟫ =
      ⟪e0, Ω.toEuclideanLin e0⟫ + 2 * ⟪e0, Ω.toEuclideanLin e1⟫ +
        ⟪e1, Ω.toEuclideanLin e1⟫ := by
    simp only [map_add, inner_add_left, inner_add_right]; linarith
  have hquad_m : ⟪e0 - e1, Ω.toEuclideanLin (e0 - e1)⟫ =
      ⟪e0, Ω.toEuclideanLin e0⟫ - 2 * ⟪e0, Ω.toEuclideanLin e1⟫ +
        ⟪e1, Ω.toEuclideanLin e1⟫ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; linarith
  have hs0 : (|e0 0| + |e0 1|) ^ 2 = 1 := by simp [e0]
  have hs1 : (|e1 0| + |e1 1|) ^ 2 = 1 := by simp [e1]
  have hsp : (|(e0 + e1) 0| + |(e0 + e1) 1|) ^ 2 = 4 := by
    simp [e0, e1]; norm_num
  have hsm : (|(e0 - e1) 0| + |(e0 - e1) 1|) ^ 2 = 4 := by
    simp [e0, e1]; norm_num
  linarith

end Merging

/-! ### 4. Quadratic-Form and Block-Kernel Linear Algebra -/

section BlockLinearAlgebra

theorem eq_of_symm_quadForm_eq {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hquad : ∀ u : EuclideanSpace ℝ α, ⟪u, A.toEuclideanLin u⟫ = ⟪u, B.toEuclideanLin u⟫) :
    A = B := by
  have hbilin : ∀ u v : EuclideanSpace ℝ α,
      ⟪u, A.toEuclideanLin v⟫ = ⟪u, B.toEuclideanLin v⟫ := fun u v ↦ by
    have hAp : ⟪u + v, A.toEuclideanLin (u + v)⟫ =
        ⟪u, A.toEuclideanLin u⟫ + 2 * ⟪u, A.toEuclideanLin v⟫ + ⟪v, A.toEuclideanLin v⟫ := by
      have hs := inner_toEuclideanLin_symm hA v u
      simp only [map_add, inner_add_left, inner_add_right]; linarith
    have hBp : ⟪u + v, B.toEuclideanLin (u + v)⟫ =
        ⟪u, B.toEuclideanLin u⟫ + 2 * ⟪u, B.toEuclideanLin v⟫ + ⟪v, B.toEuclideanLin v⟫ := by
      have hs := inner_toEuclideanLin_symm hB v u
      simp only [map_add, inner_add_left, inner_add_right]; linarith
    linarith [hquad (u + v), hquad u, hquad v]
  ext i j
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec_single] using
    hbilin (WithLp.toLp 2 (Pi.single i 1)) (WithLp.toLp 2 (Pi.single j 1))

theorem transpose_toEuclideanLin_bijective {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {Ξ : Matrix α β ℝ} (hΞ : Function.Bijective Ξ.toEuclideanLin) :
    Function.Bijective Ξᵀ.toEuclideanLin := by
  have hinj : Function.Injective Ξᵀ.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]; intro r hr; obtain ⟨y, hy⟩ := hΞ.surjective r
    have h0 : ⟪r, r⟫ = 0 := by
      calc ⟪r, r⟫ = ⟪r, Ξ.toEuclideanLin y⟫ := by rw [hy]
        _ = ⟪Ξᵀ.toEuclideanLin r, y⟫ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial Ξ,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        _ = 0 := by rw [hr, inner_zero_left]
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
  have h1 := LinearMap.finrank_le_finrank_of_injective hΞ.injective
  have h2 := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [finrank_euclideanSpace] at h1 h2
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ α) = Module.finrank ℝ (EuclideanSpace ℝ β) := by
    simp [finrank_euclideanSpace, le_antisymm h1 h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

theorem toEuclideanLin_transpose_colBlock {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) (k : κ) (v : EuclideanSpace ℝ α) :
    (colBlock Ξ k)ᵀ.toEuclideanLin v =
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin (Ξᵀ.toEuclideanLin v) := by
  rw [colBlock_def, Matrix.transpose_mul, Matrix.toLpLin_mul_same]; rfl

theorem norm_transpose_colBlock_eq {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) (k : κ) (r : EuclideanSpace ℝ α) :
    ‖(colBlock Ξ k)ᵀ.toEuclideanLin r‖ =
      √⟪r, (colBlock Ξ k * (colBlock Ξ k)ᵀ).toEuclideanLin r⟫ := by
  have hq := Matrix.inner_toEuclideanLin_toEuclideanLin (colBlock Ξ k)ᵀ
    (1 : Matrix (ι k) (ι k) ℝ) r
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
    Matrix.mul_one] at hq
  rw [← hq, Real.sqrt_sq (norm_nonneg _)]

theorem surj_transpose_colBlock_of_bijective {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    {Ξ : Matrix α ((k : κ) × ι k) ℝ} (hΞt : Function.Bijective Ξᵀ.toEuclideanLin) :
    (∀ k : κ, Function.Surjective (colBlock Ξ k)ᵀ.toEuclideanLin) ∧
      (∀ k : κ, Fintype.card (ι k) = (colBlock Ξ k * (colBlock Ξ k)ᵀ).rank) := by
  have hsurj : ∀ k : κ, Function.Surjective (colBlock Ξ k)ᵀ.toEuclideanLin := fun k y ↦ by
    obtain ⟨u, hu⟩ := hΞt.surjective ((eBlock (ι := ι) k).toEuclideanLin y)
    refine ⟨u, ?_⟩; rw [toEuclideanLin_transpose_colBlock, hu]
    change (Matrix.toLpLin 2 2 (eBlock (ι := ι) k)ᵀ ∘ₗ
      Matrix.toLpLin 2 2 (eBlock (ι := ι) k)) y = y
    rw [← Matrix.toLpLin_mul_same, transpose_eBlock_mul_self, Matrix.toLpLin_one,
      LinearMap.id_apply]
  refine ⟨hsurj, fun k ↦ ?_⟩
  have h1 : (colBlock Ξ k * (colBlock Ξ k)ᵀ).rank = (colBlock Ξ k).rank := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.rank_self_mul_conjTranspose (colBlock Ξ k)
  rw [h1, (colBlock Ξ k).rank_transpose.symm,
    (colBlock Ξ k)ᵀ.rank_eq_finrank_range_toEuclideanLin,
    LinearMap.range_eq_top.mpr (hsurj k), finrank_top, finrank_euclideanSpace]

theorem ker_colBlock_not_le {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    [∀ k, Nonempty (ι k)] {Ξ : Matrix α ((k : κ) × ι k) ℝ}
    (hΞt : Function.Bijective Ξᵀ.toEuclideanLin) {k₁ k₂ : κ} (hne : k₁ ≠ k₂) :
    ¬ LinearMap.ker (colBlock Ξ k₁)ᵀ.toEuclideanLin ≤
      LinearMap.ker (colBlock Ξ k₂)ᵀ.toEuclideanLin := by
  intro hle
  obtain ⟨i₂⟩ := ‹∀ k, Nonempty (ι k)› k₂
  obtain ⟨u, hu⟩ := hΞt.surjective (WithLp.toLp 2 (Pi.single (⟨k₂, i₂⟩ : (j : κ) × ι j) 1))
  have hu1 : u ∈ LinearMap.ker (colBlock Ξ k₁)ᵀ.toEuclideanLin := by
    rw [LinearMap.mem_ker, toEuclideanLin_transpose_colBlock, hu]
    ext i₁; simp only [toEuclideanLin_transpose_eBlock, WithLp.ofLp_toLp, Pi.single_apply,
      WithLp.ofLp_zero, Pi.zero_apply]
    simp [show (⟨k₁, i₁⟩ : (j : κ) × ι j) ≠ ⟨k₂, i₂⟩ from fun h ↦ hne (congrArg Sigma.fst h)]
  have hu2 : (colBlock Ξ k₂)ᵀ.toEuclideanLin u ≠ 0 := fun h0 ↦ by
    have h0i := congrArg (fun v : EuclideanSpace ℝ (ι k₂) ↦ v.ofLp i₂) h0
    simp only [toEuclideanLin_transpose_colBlock, hu, toEuclideanLin_transpose_eBlock,
      WithLp.ofLp_toLp, Pi.single_eq_same, WithLp.ofLp_zero, Pi.zero_apply] at h0i
    exact one_ne_zero h0i
  exact hu2 (hle hu1)

theorem transpose_eBlock_mul_JBlock_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] {j k : κ} (hjk : j ≠ k) :
    (eBlock (ι := ι) j)ᵀ * JBlock (ι := ι) k = 0 := by
  ext i q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply, JBlock_apply,
    Matrix.zero_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs with h1 h2
  · exact False.elim (hjk ((congrArg Sigma.fst h1).symm.trans h2.2))
  · ring
  · ring
  · ring

theorem transpose_eBlock_mul_JBlock_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (k : κ) :
    (eBlock (ι := ι) k)ᵀ * JBlock (ι := ι) k = (eBlock (ι := ι) k)ᵀ := by
  ext i q; simp only [Matrix.mul_apply, Matrix.transpose_apply, eBlock_apply, JBlock_apply]
  rw [Finset.sum_eq_single (⟨k, i⟩ : (j : κ) × ι j)]
  · simp [eq_comm]
  · intro p _ hp; simp [hp]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

theorem bijective_toEuclideanLin_of_submatrix_det_ne_zero
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (e : α ≃ β) (hdet : (M.submatrix id e).det ≠ 0) :
    Function.Bijective M.toEuclideanLin := by
  let cle := (M.submatrix id e).toEuclideanCLE hdet
  let e_lin : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x.ofLp (e i))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have he_apply (x : EuclideanSpace ℝ β) (i : α) : (e_lin x).ofLp i = x.ofLp (e i) := rfl
  have he_bij : Function.Bijective e_lin :=
    ⟨fun x y h ↦ by
       ext j; simpa only [he_apply, Equiv.apply_symm_apply] using
         congrArg (fun v : EuclideanSpace ℝ α ↦ v.ofLp (e.symm j)) h,
     fun y ↦ ⟨WithLp.toLp 2 (fun j ↦ y.ofLp (e.symm j)), by
       ext i; simp only [he_apply, Equiv.symm_apply_apply]⟩⟩
  have hcomp :
      M.toEuclideanLin = (cle : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ α) ∘ₗ e_lin := by
    ext x i
    change (M.toEuclideanLin x).ofLp i =
      ((M.submatrix id e).toEuclideanCLE hdet (e_lin x)).ofLp i
    rw [Matrix.toEuclideanCLE_apply]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      he_apply]
    exact (Equiv.sum_comp e fun b ↦ M i b * x.ofLp b).symm
  rw [hcomp]; exact cle.bijective.comp he_bij

end BlockLinearAlgebra

end Papers.arxiv_2404_00864
