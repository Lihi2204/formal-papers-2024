module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Sergazinov, Armeen Taeb, Irina
   Gaynanova, "A spectral method for multi-view subspace learning using the product of
   projections", arXiv:2410.19125 (v1), https://arxiv.org/abs/2410.19125. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19125.Defs

import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.Projection.SpectralPerturbation

/-!
# Deterministic Spectrum and Subspace Perturbation for Product of Projections

Formalizes the deterministic spectral perturbation analysis of the product of two orthogonal
projection matrices from `arXiv:2410.19125v1`:

* Singular value bounds for orthogonally-related matrix sums (`max_singularValue_le_add`,
  `singularValue_zero_add_sq_le`),
* Exact algebraic perturbation identities for `prodProj`, `symmProdProj`, and `jointResidual`,
  together with `epsOne ≤ epsTwo`,
* Deterministic three-cluster singular value bounds for `prodProj (orthProj C₁hat) (orthProj C₂hat)`
  and exact joint-rank recovery (`spectrum_product_projections`,
  `spectrum_product_projections_colSubspace`, `estJointRank_separation`,
  `estJointRank_eq_finrank_joint`),
* Symmetric Davis–Kahan top-eigenspace perturbation (`davis_kahan_top_eigenspace`,
  `davis_kahan_top_eigenspace_bases`),
* Joint and individual subspace estimation error bounds (`joint_subspace_est_error`,
  `indiv_subspace_est_error_general`, `indiv_subspace_est_error`, `indiv_subspace_est_error_right`,
  `subspace_est_joint_and_indiv`).

## Main declarations

* `Papers.«arxiv-2410.19125».max_singularValue_le_add`,
  `Papers.«arxiv-2410.19125».singularValue_zero_add_sq_le`
* `Papers.«arxiv-2410.19125».prodProj_sub_eq_jointResidual`,
  `Papers.«arxiv-2410.19125».mul_jointResidual_mul`,
  `Papers.«arxiv-2410.19125».epsOne_le_epsTwo`,
  `Papers.«arxiv-2410.19125».symmProdProj_sub_eq`
* `Papers.«arxiv-2410.19125».spectrum_product_projections`,
  `Papers.«arxiv-2410.19125».spectrum_product_projections_colSubspace`,
  `Papers.«arxiv-2410.19125».estJointRank_separation`,
  `Papers.«arxiv-2410.19125».estJointRank_eq_finrank_joint`
* `Papers.«arxiv-2410.19125».davis_kahan_top_eigenspace`,
  `Papers.«arxiv-2410.19125».davis_kahan_top_eigenspace_bases`
* `Papers.«arxiv-2410.19125».joint_subspace_est_error`,
  `Papers.«arxiv-2410.19125».indiv_subspace_est_error_general`,
  `Papers.«arxiv-2410.19125».indiv_subspace_est_error`,
  `Papers.«arxiv-2410.19125».indiv_subspace_est_error_right`,
  `Papers.«arxiv-2410.19125».subspace_est_joint_and_indiv`

## Source correspondence

* `supplement1_technical_details_v0_arxiv_R1.tex`:
  - `lemma:singularbounds` (lines 6–11): `max_singularValue_le_add`,
    `singularValue_zero_add_sq_le`
  - `lemma_kahan` (lines 82–84): `davis_kahan_top_eigenspace`,
    `davis_kahan_top_eigenspace_bases`
* `paper_arxiv_R1.tex`:
  - `theorem:main` (lines 230–239): `spectrum_product_projections`,
    `spectrum_product_projections_colSubspace`, `estJointRank_separation`,
    `estJointRank_eq_finrank_joint`
  - `thm:subspace_est` (lines 255–260): `joint_subspace_est_error`, `indiv_subspace_est_error`,
    `indiv_subspace_est_error_right`, `subspace_est_joint_and_indiv`
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19125

open ContinuousLinearMap
open scoped BigOperators InnerProductSpace Matrix NNReal

section PrivateHelpers

private theorem mul_toEuclideanLin_eq {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem inner_toEuclideanLin_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem isSymmetric_of_transpose_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = A) : A.toEuclideanLin.IsSymmetric := fun x y ↦ by
  rw [inner_toEuclideanLin_transpose, hA]

private theorem adjoint_toEuclideanLin_eq_transpose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private theorem toEuclideanLin_orthProj_mem {n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    (orthProj S).toEuclideanLin x ∈ S := by
  rw [toEuclideanLin_orthProj]; exact S.starProjection_apply_mem x

private theorem toEuclideanLin_orthProj_eq_self {n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) :
    (orthProj S).toEuclideanLin x = x := by
  rw [toEuclideanLin_orthProj]; exact Submodule.starProjection_eq_self_iff.mpr hx

private theorem toEuclideanLin_orthProj_eq_zero_of_mem_orth {n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Sᗮ) :
    (orthProj S).toEuclideanLin x = 0 := by
  rw [toEuclideanLin_orthProj]; exact (S.starProjection_apply_eq_zero_iff).mpr hx

private theorem orthProj_mul_eq_zero {n : ℕ}
    {S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : S ⟂ T) :
    orthProj S * orthProj T = 0 :=
  (orthProj_mul_eq_zero_iff S T).mpr h

private theorem isSymmetric_mem_orthogonal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.toEuclideanLin.IsSymmetric) {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hV : ∀ v ∈ V, S.toEuclideanLin v ∈ V) :
    ∀ w ∈ Vᗮ, S.toEuclideanLin w ∈ Vᗮ := fun w hw v hv ↦ by
  rw [← hS v w]; exact hw _ (hV v hv)

private theorem isOrtho_joint_nonOrth {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    J ⟂ N₁ ∧ J ⟂ N₂ := by
  rw [isTwoViewDecomp_def] at hdec
  exact ⟨hdec.2.2.1.mono_right le_sup_left, hdec.2.2.2.1.mono_right le_sup_left⟩

private theorem jointSubspace_eq_of_isTwoViewDecomp {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    jointSubspace C₁ C₂ = J := by
  rw [isTwoViewDecomp_def] at hdec
  rcases hdec with ⟨hC₁, hC₂, hJN₁O₁, hJN₂O₂, hN₁O₁, hN₁O₂, hN₂O₁, hN₂O₂, hO₁₂, hN₁₂, -⟩
  rw [jointSubspace_def]
  refine le_antisymm ?_ (le_inf (hC₁ ▸ le_sup_left) (hC₂ ▸ le_sup_left))
  intro x hx
  obtain ⟨j₁, hj₁, u₁, hu₁, rfl⟩ := Submodule.mem_sup.mp (hC₁ ▸ hx.1)
  obtain ⟨j₂, hj₂, u₂, hu₂, hEq⟩ := Submodule.mem_sup.mp (hC₂ ▸ hx.2)
  have hj_eq : j₁ - j₂ = u₂ - u₁ :=
    sub_eq_sub_iff_add_eq_add.mpr (hEq.symm.trans (add_comm j₂ u₂))
  have hj_orth : ⟪j₁ - j₂, j₁ - j₂⟫_ℝ = 0 := by
    nth_rw 2 [hj_eq]
    rw [inner_sub_right, hJN₂O₂.inner_eq (sub_mem hj₁ hj₂) hu₂,
      hJN₁O₁.inner_eq (sub_mem hj₁ hj₂) hu₁, sub_self]
  have hj12 : j₁ = j₂ := sub_eq_zero.mp (inner_self_eq_zero.mp hj_orth)
  have hu12 : u₁ = u₂ := add_left_cancel (hj12 ▸ hEq).symm
  obtain ⟨n₁, hn₁, o₁, ho₁, rfl⟩ := Submodule.mem_sup.mp hu₁
  obtain ⟨n₂, hn₂, o₂, ho₂, huEq⟩ := Submodule.mem_sup.mp (hu12 ▸ hu₂)
  have hn_eq : n₁ - n₂ = o₂ - o₁ :=
    sub_eq_sub_iff_add_eq_add.mpr (huEq.symm.trans (add_comm n₂ o₂))
  have hn_orth : ⟪n₁ - n₂, n₁ - n₂⟫_ℝ = 0 := by
    nth_rw 2 [hn_eq]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hN₁O₂.inner_eq hn₁ ho₂,
      hN₁O₁.inner_eq hn₁ ho₁, hN₂O₂.inner_eq hn₂ ho₂, hN₂O₁.inner_eq hn₂ ho₁]
    ring
  have hn12 : n₁ = n₂ := sub_eq_zero.mp (inner_self_eq_zero.mp hn_orth)
  have ho12 : o₁ = o₂ := add_left_cancel (hn12 ▸ huEq).symm
  have hn0 : n₁ = 0 := by
    have hmem : n₁ ∈ N₁ ⊓ N₂ := ⟨hn₁, hn12 ▸ hn₂⟩
    rwa [hN₁₂, Submodule.mem_bot] at hmem
  have ho0 : o₁ = 0 := inner_self_eq_zero.mp (hO₁₂.inner_eq ho₁ (ho12 ▸ ho₂))
  rw [hn0, ho0, add_zero, add_zero]; exact hj₁

private theorem indivSubspace_eq_of_decomp {n : ℕ}
    {C J I : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hC : C = J ⊔ I) (hJI : J ⟂ I) :
    C ⊓ Jᗮ = I := by
  rw [hC]
  refine le_antisymm ?_ (le_inf le_sup_right fun u hu j hj ↦ hJI.inner_eq hj hu)
  intro x ⟨hx, hxJ⟩
  obtain ⟨j, hj, u, hu, rfl⟩ := Submodule.mem_sup.mp hx
  have hj_orth : j ∈ Jᗮ := fun y hy ↦ by
    have h0 := hxJ y hy
    rw [inner_add_right, hJI.inner_eq hy hu, add_zero] at h0; exact h0
  simpa [inner_self_eq_zero.mp (hj_orth j hj)] using hu

private theorem combineOrthonormalBasis_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n r s : ℕ} (hrs : r + s = n) {S T : Submodule ℝ E}
    (hST : S ⟂ T) (b₁ : OrthonormalBasis (Fin r) ℝ S) (b₂ : OrthonormalBasis (Fin s) ℝ T) :
    Orthonormal ℝ fun k : Fin n ↦
      if hk : (k : ℕ) < r then (b₁ ⟨k, hk⟩ : E) else (b₂ ⟨k - r, by omega⟩ : E) := by
  rw [orthonormal_iff_ite]; intro i j
  by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp only [hi, hj, ↓reduceDIte]
  · rw [← Submodule.coe_inner]
    simpa [Fin.ext_iff] using (orthonormal_iff_ite.mp b₁.orthonormal) ⟨i, hi⟩ ⟨j, hj⟩
  · have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simpa [hne] using hST.inner_eq (b₁ ⟨i, hi⟩).2 (b₂ ⟨j - r, by omega⟩).2
  · have hne : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    simpa [hne] using hST.symm.inner_eq (b₂ ⟨i - r, by omega⟩).2 (b₁ ⟨j, hj⟩).2
  · rw [← Submodule.coe_inner]
    have hij : (⟨(i : ℕ) - r, by omega⟩ : Fin s) = ⟨(j : ℕ) - r, by omega⟩ ↔ i = j := by
      simp only [Fin.ext_iff]; omega
    simpa [hij] using (orthonormal_iff_ite.mp b₂.orthonormal) ⟨i - r, by omega⟩ ⟨j - r, by omega⟩

private def combineOrthonormalBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n r s : ℕ} (hE : Module.finrank ℝ E = n) (hrs : r + s = n)
    {S T : Submodule ℝ E} (hST : S ⟂ T) (b₁ : OrthonormalBasis (Fin r) ℝ S)
    (b₂ : OrthonormalBasis (Fin s) ℝ T) : OrthonormalBasis (Fin n) ℝ E :=
  let v : Fin n → E := fun k ↦
    if hk : (k : ℕ) < r then (b₁ ⟨k, hk⟩ : E) else (b₂ ⟨k - r, by omega⟩ : E)
  have hv : Orthonormal ℝ v := combineOrthonormalBasis_orthonormal hrs hST b₁ b₂
  OrthonormalBasis.mk hv <| le_of_eq (Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, hE]).symm

private theorem combineOrthonormalBasis_apply_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n r s : ℕ} (hE : Module.finrank ℝ E = n)
    (hrs : r + s = n) {S T : Submodule ℝ E} (hST : S ⟂ T)
    (b₁ : OrthonormalBasis (Fin r) ℝ S) (b₂ : OrthonormalBasis (Fin s) ℝ T)
    {k : Fin n} (hk : (k : ℕ) < r) :
    combineOrthonormalBasis hE hrs hST b₁ b₂ k = (b₁ ⟨k, hk⟩ : E) := by
  simp [combineOrthonormalBasis, hk]

private theorem combineOrthonormalBasis_apply_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n r s : ℕ} (hE : Module.finrank ℝ E = n)
    (hrs : r + s = n) {S T : Submodule ℝ E} (hST : S ⟂ T)
    (b₁ : OrthonormalBasis (Fin r) ℝ S) (b₂ : OrthonormalBasis (Fin s) ℝ T)
    {k : Fin n} (hk : r ≤ (k : ℕ)) :
    combineOrthonormalBasis hE hrs hST b₁ b₂ k = (b₂ ⟨k - r, by omega⟩ : E) := by
  simp [combineOrthonormalBasis, show ¬ (k : ℕ) < r by omega]

private theorem norm_coe_orthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] {S : Submodule ℝ E}
    (b : OrthonormalBasis ι ℝ S) (j : ι) : ‖(b j : E)‖ = 1 :=
  (Submodule.norm_coe (b j)).trans (b.orthonormal.norm_eq_one j)

private theorem singularValue_orthProj_eq_one {n k : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hk : k < Module.finrank ℝ S) :
    (orthProj S).singularValue k = 1 := by
  classical
  let r := Module.finrank ℝ S; let s := Module.finrank ℝ Sᗮ
  have hrs : r + s = n := by
    simpa [r, s, finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S
  let b₁ : OrthonormalBasis (Fin r) ℝ S := (stdOrthonormalBasis ℝ S).reindex (finCongr rfl)
  let b₂ : OrthonormalBasis (Fin s) ℝ Sᗮ := (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr rfl)
  let b := combineOrthonormalBasis finrank_euclideanSpace_fin hrs
    (Submodule.isOrtho_orthogonal_right S) b₁ b₂
  let μ : Fin n → ℝ := fun i ↦ if (i : ℕ) < r then 1 else 0
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    dsimp only [μ]; by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp [hi, hj]
    omega
  have heig : ∀ i : Fin n,
      (LinearMap.adjoint (orthProj S).toEuclideanLin ∘ₗ (orthProj S).toEuclideanLin) (b i) =
        μ i • b i := fun i ↦ by
    rw [LinearMap.comp_apply, adjoint_toEuclideanLin_eq_transpose, orthProj_transpose,
      ← mul_toEuclideanLin_eq, orthProj_mul_self]
    by_cases hi : (i : ℕ) < r
    · simp only [μ, hi, ↓reduceIte, one_smul]
      rw [combineOrthonormalBasis_apply_lt finrank_euclideanSpace_fin hrs _ b₁ b₂ hi,
        toEuclideanLin_orthProj_eq_self (b₁ _).2]
    · simp only [μ, hi, ↓reduceIte, zero_smul]
      rw [combineOrthonormalBasis_apply_ge finrank_euclideanSpace_fin hrs _ b₁ b₂ (by omega),
        toEuclideanLin_orthProj_eq_zero_of_mem_orth (b₂ _).2]
  have hsq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (orthProj S).toEuclideanLin b hμ_anti heig ⟨k, lt_of_lt_of_le hk (by omega)⟩
  dsimp only [μ] at hsq
  rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk)), ← Matrix.singularValue_def] at hsq
  nlinarith [(orthProj S).singularValue_nonneg k]

end PrivateHelpers

/-! ### 1. Singular Value Bounds for Orthogonal Matrix Sums (`lemma:singularbounds`) -/

section SingularBounds

/-- For `X, Y : Matrix (Fin n) (Fin n) ℝ` satisfying `Xᵀ * Y = 0` or `X * Yᵀ = 0`, every singular
value of `X + Y` dominates both `X.singularValue r` and `Y.singularValue r`. -/
theorem max_singularValue_le_add {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (h : Xᵀ * Y = 0 ∨ X * Yᵀ = 0) (r : ℕ) :
    max (X.singularValue r) (Y.singularValue r) ≤ (X + Y).singularValue r := by
  have hleft : ∀ {A B : Matrix (Fin n) (Fin n) ℝ}, Aᵀ * B = 0 →
      ∀ r : ℕ, max (A.singularValue r) (B.singularValue r) ≤ (A + B).singularValue r := by
    intro A B hAB k
    have hsum : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖(A + B).toEuclideanLin x‖ ^ 2 =
          ‖A.toEuclideanLin x‖ ^ 2 + ‖B.toEuclideanLin x‖ ^ 2 := fun x ↦ by
      have horth : ⟪A.toEuclideanLin x, B.toEuclideanLin x⟫_ℝ = 0 := by
        rw [inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq, hAB, map_zero,
          LinearMap.zero_apply, inner_zero_right]
      rw [map_add, LinearMap.add_apply, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        real_inner_add_add_self, horth]; ring
    have hA : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖A.toEuclideanLin x‖ ≤ 1 * ‖(A + B).toEuclideanLin x‖ := fun x ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hsum x]; exact le_add_of_nonneg_right (sq_nonneg _)
    have hB : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖B.toEuclideanLin x‖ ≤ 1 * ‖(A + B).toEuclideanLin x‖ := fun x ↦ by
      rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [hsum x]; exact le_add_of_nonneg_left (sq_nonneg _)
    refine max_le ?_ ?_
    · simpa [Matrix.singularValue_def] using LinearMap.singularValues_le_mul_of_norm_apply_le hA k
    · simpa [Matrix.singularValue_def] using LinearMap.singularValues_le_mul_of_norm_apply_le hB k
  rcases h with hXY | hXYt
  · exact hleft hXY r
  · have hT : (Xᵀ)ᵀ * Yᵀ = 0 := by simpa using hXYt
    simpa only [← Matrix.transpose_add, Matrix.singularValue_transpose] using hleft hT r

/-- For `X, Y : Matrix (Fin n) (Fin n) ℝ` satisfying `Xᵀ * Y = 0` or `X * Yᵀ = 0`, the squared
largest singular value satisfies `(X + Y).singularValue 0 ^ 2 ≤ X.singularValue 0 ^ 2 +
Y.singularValue 0 ^ 2`. -/
theorem singularValue_zero_add_sq_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (h : Xᵀ * Y = 0 ∨ X * Yᵀ = 0) :
    (X + Y).singularValue 0 ^ 2 ≤ X.singularValue 0 ^ 2 + Y.singularValue 0 ^ 2 := by
  simp only [Matrix.singularValue_zero_eq_spectralNorm]
  rcases h with hXY | hXYt
  · have hYX : Yᵀ * X = 0 := by simpa using congrArg Matrix.transpose hXY
    rw [← Matrix.spectralNorm_transpose_mul_self (X + Y),
      ← Matrix.spectralNorm_transpose_mul_self X, ← Matrix.spectralNorm_transpose_mul_self Y,
      show (X + Y)ᵀ * (X + Y) = Xᵀ * X + Yᵀ * Y by
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hXY, hYX,
          add_zero, zero_add]]
    exact Matrix.spectralNorm_add_le _ _
  · have hYXt : Y * Xᵀ = 0 := by simpa using congrArg Matrix.transpose hXYt
    rw [← Matrix.spectralNorm_mul_transpose_self (X + Y),
      ← Matrix.spectralNorm_mul_transpose_self X, ← Matrix.spectralNorm_mul_transpose_self Y,
      show (X + Y) * (X + Y)ᵀ = X * Xᵀ + Y * Yᵀ by
        rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hXYt, hYXt,
          add_zero, zero_add]]
    exact Matrix.spectralNorm_add_le _ _

end SingularBounds

/-! ### 2. Perturbation Identities and `epsOne ≤ epsTwo` -/

section PerturbationIdentities

/-- Exact algebraic residual identity `prodProj P₁ P₂ - prodProj P₁hat P₂hat =
jointResidual P₁ P₂ P₁hat P₂hat`. -/
theorem prodProj_sub_eq_jointResidual {n : ℕ} (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    prodProj P₁ P₂ - prodProj P₁hat P₂hat = jointResidual P₁ P₂ P₁hat P₂hat := by
  rw [prodProj_def, prodProj_def, jointResidual_def, deltaMat_def, deltaMat_def]; noncomm_ring

/-- For idempotent matrices `P₁, P₂`, left-right compression of `jointResidual` yields
`P₁ * (Δ₁ + Δ₂ - Δ₁ * Δ₂) * P₂`. -/
theorem mul_jointResidual_mul {n : ℕ} {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ}
    (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂) (P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    P₁ * jointResidual P₁ P₂ P₁hat P₂hat * P₂ =
      P₁ * (deltaMat P₁ P₁hat + deltaMat P₂ P₂hat -
        deltaMat P₁ P₁hat * deltaMat P₂ P₂hat) * P₂ := by
  rw [jointResidual_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P₁ P₁ (deltaMat P₂ P₂hat * P₂), hP₁, hP₂,
    ← Matrix.mul_assoc P₁ (deltaMat P₁ P₁hat) P₂, add_comm (P₁ * (deltaMat P₂ P₂hat * P₂))]

/-- For orthogonal projection matrices `P₁ = orthProj C₁`, `P₂ = orthProj C₂`, the joint
perturbation bound satisfies `epsOne ≤ epsTwo`. -/
theorem epsOne_le_epsTwo {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    epsOne (orthProj C₁) (orthProj C₂) P₁hat P₂hat ≤
      epsTwo (orthProj C₁) (orthProj C₂) P₁hat P₂hat := by
  rw [epsOne_def, epsTwo_def, ← jointResidual_def,
    ← mul_jointResidual_mul (orthProj_mul_self C₁) (orthProj_mul_self C₂)]
  refine (Matrix.spectralNorm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (spectralNorm_orthProj_le_one C₂)
    (Matrix.spectralNorm_nonneg _)).trans ?_
  rw [mul_one]
  refine (Matrix.spectralNorm_mul_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (spectralNorm_orthProj_le_one C₁)
    (Matrix.spectralNorm_nonneg _)).trans_eq (one_mul _)

/-- Exact symmetrized perturbation identity for symmetric projection matrices:
`symmProdProj P₁ P₂ - symmProdProj P₁hat P₂hat = (1 / 2) • (R + Rᵀ)` where
`R = jointResidual P₁ P₂ P₁hat P₂hat`. -/
theorem symmProdProj_sub_eq {n : ℕ} {P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : P₁ᵀ = P₁) (h₂ : P₂ᵀ = P₂) (h₁hat : P₁hatᵀ = P₁hat) (h₂hat : P₂hatᵀ = P₂hat) :
    symmProdProj P₁ P₂ - symmProdProj P₁hat P₂hat =
      (1 / 2 : ℝ) •
        (jointResidual P₁ P₂ P₁hat P₂hat + (jointResidual P₁ P₂ P₁hat P₂hat)ᵀ) := by
  have hR : jointResidual P₁ P₂ P₁hat P₂hat = P₁ * P₂ - P₁hat * P₂hat := by
    rw [← prodProj_sub_eq_jointResidual, prodProj_def, prodProj_def]
  have hRt : (jointResidual P₁ P₂ P₁hat P₂hat)ᵀ = P₂ * P₁ - P₂hat * P₁hat := by
    rw [hR, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, h₁, h₂, h₁hat,
      h₂hat]
  rw [symmProdProj_def, symmProdProj_def, hRt, hR, ← smul_sub]
  congr 1; abel

end PerturbationIdentities

/-! ### 3. Spectrum of the Product of Projections (`theorem:main`) -/

section SpectrumMain

private theorem prodProj_eq_orthProj_joint_add_nonOrth {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    orthProj C₁ * orthProj C₂ = orthProj J + orthProj N₁ * orthProj N₂ := by
  rw [isTwoViewDecomp_def] at hdec
  rcases hdec with ⟨hC₁, hC₂, hJN₁O₁, hJN₂O₂, hN₁O₁, hN₁O₂, hN₂O₁, hN₂O₂, hO₁₂, -, -⟩
  have hP₁ : orthProj C₁ = orthProj J + orthProj N₁ + orthProj O₁ := by
    rw [hC₁, orthProj_sup_of_isOrtho hJN₁O₁, orthProj_sup_of_isOrtho hN₁O₁, add_assoc]
  have hP₂ : orthProj C₂ = orthProj J + orthProj N₂ + orthProj O₂ := by
    rw [hC₂, orthProj_sup_of_isOrtho hJN₂O₂, orthProj_sup_of_isOrtho hN₂O₂, add_assoc]
  rw [hP₁, hP₂]; simp only [Matrix.add_mul, Matrix.mul_add]
  rw [orthProj_mul_self J, orthProj_mul_eq_zero (hJN₂O₂.mono_right le_sup_left),
    orthProj_mul_eq_zero (hJN₂O₂.mono_right le_sup_right),
    orthProj_mul_eq_zero (hJN₁O₁.mono_right le_sup_left).symm, orthProj_mul_eq_zero hN₁O₂,
    orthProj_mul_eq_zero (hJN₁O₁.mono_right le_sup_right).symm,
    orthProj_mul_eq_zero hN₂O₁.symm, orthProj_mul_eq_zero hO₁₂]
  abel

private theorem singularValues_prodProj_exact {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂) :
    let M := orthProj C₁ * orthProj C₂
    let M₀ := orthProj N₁ * orthProj N₂
    let rJ := Module.finrank ℝ J
    M₀.rank ≤ n - rJ ∧
      ∀ k : ℕ, M.singularValue k = if k < rJ then 1 else M₀.singularValue (k - rJ) := by
  classical
  let M := orthProj C₁ * orthProj C₂; let M₀ := orthProj N₁ * orthProj N₂
  let rJ := Module.finrank ℝ J; let s := Module.finrank ℝ Jᗮ
  have hrs : rJ + s = n := by
    simpa [rJ, s, finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal J
  have hM_eq : M = orthProj J + M₀ := prodProj_eq_orthProj_joint_add_nonOrth hdec
  obtain ⟨hJ_N₁, hJ_N₂⟩ := isOrtho_joint_nonOrth hdec
  have hM₀t_mem_Jp : ∀ x : EuclideanSpace ℝ (Fin n), (M₀ᵀ * M₀).toEuclideanLin x ∈ Jᗮ :=
    fun x ↦ by
      have hM₀t : M₀ᵀ = orthProj N₂ * orthProj N₁ := by
        simp [M₀, Matrix.transpose_mul, orthProj_transpose]
      rw [mul_toEuclideanLin_eq, hM₀t, mul_toEuclideanLin_eq]
      exact fun y hy ↦ hJ_N₂.inner_eq hy (toEuclideanLin_orthProj_mem N₂ _)
  let T₀ : Jᗮ →ₗ[ℝ] Jᗮ := (M₀ᵀ * M₀).toEuclideanLin.restrict fun x _ ↦ hM₀t_mem_Jp x
  have hT₀ : T₀.IsSymmetric := fun x y ↦ by
    rw [Submodule.coe_inner, Submodule.coe_inner]
    change ⟪(M₀ᵀ * M₀).toEuclideanLin ↑x, ↑y⟫_ℝ = ⟪↑x, (M₀ᵀ * M₀).toEuclideanLin ↑y⟫_ℝ
    rw [mul_toEuclideanLin_eq M₀ᵀ M₀, mul_toEuclideanLin_eq M₀ᵀ M₀,
      inner_toEuclideanLin_transpose, Matrix.transpose_transpose, ← inner_toEuclideanLin_transpose]
  have hdims : Module.finrank ℝ Jᗮ = s := rfl
  let bJp := hT₀.eigenvectorBasis hdims; let μ₀ := hT₀.eigenvalues hdims
  have hinner (j : Fin s) : μ₀ j = ‖M₀.toEuclideanLin (bJp j : _)‖ ^ 2 := by
    have hi : ⟪T₀ (bJp j), bJp j⟫_ℝ = μ₀ j := by
      rw [hT₀.apply_eigenvectorBasis hdims j, real_inner_smul_left,
        real_inner_self_eq_norm_sq, bJp.orthonormal.norm_eq_one j, one_pow, mul_one]; simp [μ₀]
    rw [← hi, Submodule.coe_inner]
    change ⟪(M₀ᵀ * M₀).toEuclideanLin (bJp j : _), (bJp j : _)⟫_ℝ = _
    rw [mul_toEuclideanLin_eq, inner_toEuclideanLin_transpose, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq]
  have hμ₀_nonneg : ∀ j : Fin s, 0 ≤ μ₀ j := fun j ↦ by rw [hinner j]; exact sq_nonneg _
  have hμ₀_le_one : ∀ j : Fin s, μ₀ j ≤ 1 := fun j ↦ by
    rw [hinner j, sq_le_one_iff₀ (norm_nonneg _), mul_toEuclideanLin_eq,
      toEuclideanLin_orthProj, toEuclideanLin_orthProj]
    exact ((N₁.norm_starProjection_apply_le _).trans
      (N₂.norm_starProjection_apply_le _)).trans_eq (norm_coe_orthonormalBasis bJp j)
  let bJ : OrthonormalBasis (Fin rJ) ℝ J := (stdOrthonormalBasis ℝ J).reindex (finCongr rfl)
  have hM₀_apply_J : ∀ v ∈ J, M₀.toEuclideanLin v = 0 := fun v hv ↦ by
    rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj_eq_zero_of_mem_orth (S := N₂)
      (fun w hw ↦ by rw [real_inner_comm]; exact hJ_N₂.inner_eq hv hw), map_zero]
  have hM₀tM₀_apply_Jp : ∀ j : Fin s,
      (M₀ᵀ * M₀).toEuclideanLin (bJp j : EuclideanSpace ℝ (Fin n)) =
        μ₀ j • (bJp j : EuclideanSpace ℝ (Fin n)) := fun j ↦
    congrArg Subtype.val (hT₀.apply_eigenvectorBasis hdims j)
  let b_bot := combineOrthonormalBasis finrank_euclideanSpace_fin (by omega : s + rJ = n)
    (Submodule.isOrtho_orthogonal_left J) bJp bJ
  let ν_bot : Fin n → ℝ := fun k ↦ if hk : (k : ℕ) < s then μ₀ ⟨k, hk⟩ else 0
  have hM₀_sq : ∀ k : Fin n, M₀.singularValue k ^ 2 = ν_bot k := fun k ↦ by
    simpa [Matrix.singularValue_def] using
      LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis M₀.toEuclideanLin b_bot
        (fun i j hij ↦ by
          dsimp only [ν_bot]; by_cases hi : (i : ℕ) < s <;> by_cases hj : (j : ℕ) < s <;>
            simp only [hi, hj, ↓reduceDIte]
          · exact hT₀.eigenvalues_antitone hdims (Fin.mk_le_mk.mpr hij)
          · exact hμ₀_nonneg _
          · omega
          · exact le_rfl)
        (fun k ↦ by
          rw [LinearMap.comp_apply, adjoint_toEuclideanLin_eq_transpose, ← mul_toEuclideanLin_eq]
          by_cases hk : (k : ℕ) < s
          · simp only [ν_bot, hk, ↓reduceDIte]
            rw [combineOrthonormalBasis_apply_lt finrank_euclideanSpace_fin _ _ bJp bJ hk]
            exact hM₀tM₀_apply_Jp ⟨k, hk⟩
          · simp only [ν_bot, hk, ↓reduceDIte, RCLike.ofReal_zero, zero_smul]
            rw [combineOrthonormalBasis_apply_ge finrank_euclideanSpace_fin _ _ bJp bJ (by omega),
              mul_toEuclideanLin_eq, hM₀_apply_J _ (bJ _).2, map_zero])
        k
  have hrN_le : M₀.rank ≤ s := by
    by_cases hsn : s < n
    · by_contra hgt
      have h0 := hM₀_sq ⟨s, hsn⟩
      have hpos := Matrix.singularValue_pos_of_lt_rank (by omega : s < M₀.rank)
      simp only [ν_bot, lt_irrefl s, ↓reduceDIte] at h0; nlinarith
    · have hrn : M₀.rank ≤ n := by
        rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
      omega
  let b_top := combineOrthonormalBasis finrank_euclideanSpace_fin hrs
    (Submodule.isOrtho_orthogonal_right J) bJ bJp
  let ν_top : Fin n → ℝ := fun k ↦ if hk : (k : ℕ) < rJ then 1 else μ₀ ⟨k - rJ, by omega⟩
  have hM_sq : ∀ k : Fin n, M.singularValue k ^ 2 = ν_top k := fun k ↦ by
    simpa [Matrix.singularValue_def] using
      LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis M.toEuclideanLin b_top
        (fun i j hij ↦ by
          dsimp only [ν_top]; by_cases hi : (i : ℕ) < rJ <;> by_cases hj : (j : ℕ) < rJ <;>
            simp only [hi, hj, ↓reduceDIte]
          · exact le_rfl
          · exact hμ₀_le_one _
          · omega
          · exact hT₀.eigenvalues_antitone hdims (Fin.mk_le_mk.mpr (by omega)))
        (fun k ↦ by
          have hJM₀ : orthProj J * M₀ = 0 := by
            rw [← Matrix.mul_assoc, orthProj_mul_eq_zero hJ_N₁, Matrix.zero_mul]
          have hM₀tJ : M₀ᵀ * orthProj J = 0 := by
            simpa [Matrix.transpose_mul, orthProj_transpose] using congrArg Matrix.transpose hJM₀
          have hMtM : Mᵀ * M = orthProj J + M₀ᵀ * M₀ := by
            rw [hM_eq, Matrix.transpose_add, orthProj_transpose, Matrix.add_mul, Matrix.mul_add,
              Matrix.mul_add, orthProj_mul_self, hJM₀, hM₀tJ, add_zero, zero_add]
          rw [LinearMap.comp_apply, adjoint_toEuclideanLin_eq_transpose, ← mul_toEuclideanLin_eq,
            hMtM, map_add, LinearMap.add_apply]
          by_cases hk : (k : ℕ) < rJ
          · simp only [ν_top, hk, ↓reduceDIte, RCLike.ofReal_one, one_smul]
            rw [combineOrthonormalBasis_apply_lt finrank_euclideanSpace_fin hrs _ bJ bJp hk,
              toEuclideanLin_orthProj_eq_self (bJ _).2, mul_toEuclideanLin_eq,
              hM₀_apply_J _ (bJ _).2, map_zero, add_zero]
          · simp only [ν_top, hk, ↓reduceDIte]
            rw [combineOrthonormalBasis_apply_ge finrank_euclideanSpace_fin hrs _ bJ bJp (by omega),
              toEuclideanLin_orthProj_eq_zero_of_mem_orth (bJp _).2, zero_add]
            exact hM₀tM₀_apply_Jp _)
        k
  have hrank_le : (orthProj N₁ * orthProj N₂).rank ≤ n - Module.finrank ℝ J := by
    dsimp only [M₀, rJ, s] at hrN_le hrs; omega
  refine ⟨hrank_le, fun k ↦ ?_⟩
  by_cases hk : k < rJ
  · have hsq := hM_sq ⟨k, by omega⟩
    simp only [ν_top, hk, ↓reduceDIte] at hsq
    have hnn := M.singularValue_nonneg k
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)]; nlinarith
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk h)]
    by_cases hkn : k < n
    · have h1 := hM_sq ⟨k, hkn⟩; have h2 := hM₀_sq ⟨k - rJ, by omega⟩
      simp only [ν_top, ν_bot, hk, show k - rJ < s by omega, ↓reduceDIte] at h1 h2
      have hnn1 := M.singularValue_nonneg k; have hnn2 := M₀.singularValue_nonneg (k - rJ)
      nlinarith
    · have hMrank : M.rank ≤ k := by
        have hle : M.rank ≤ n := by
          rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
          exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
        omega
      rw [Matrix.singularValue_eq_zero_of_rank_le hMrank,
        Matrix.singularValue_eq_zero_of_rank_le (by omega)]

/-- **Theorem `theorem:main` (deterministic spectrum clustering of the product of projections)**:
under `IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂` and arbitrary estimated subspaces `C₁hat, C₂hat`, the
singular values of `Mhat = prodProj (orthProj C₁hat) (orthProj C₂hat)` partition into three groups:
joint directions `[max (1 - ε₁) 0, 1]`, non-orthogonal individual directions
`[max (τ_min - ε₁) 0, min (τ_max + ε₂) 1]`, and remaining directions `[0, min ε₂ 1]`. -/
theorem spectrum_product_projections {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    (C₁hat C₂hat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    let P₁ := orthProj C₁
    let P₂ := orthProj C₂
    let P₁hat := orthProj C₁hat
    let P₂hat := orthProj C₂hat
    let Mhat := prodProj P₁hat P₂hat
    let ε₁ := epsOne P₁ P₂ P₁hat P₂hat
    let ε₂ := epsTwo P₁ P₂ P₁hat P₂hat
    let M₀ := orthProj N₁ * orthProj N₂
    let rJ := Module.finrank ℝ J
    let rN := M₀.rank
    let τ_min := if rN = 0 then 0 else M₀.singularValue (rN - 1)
    let τ_max := Matrix.spectralNorm M₀
    (∀ i : ℕ, i < rJ →
      max (1 - ε₁) 0 ≤ Mhat.singularValue i ∧ Mhat.singularValue i ≤ 1) ∧
    (∀ i : ℕ, rJ ≤ i → i < rJ + rN →
      max (τ_min - ε₁) 0 ≤ Mhat.singularValue i ∧
        Mhat.singularValue i ≤ min (τ_max + ε₂) 1) ∧
    (∀ i : ℕ, rJ + rN ≤ i →
      0 ≤ Mhat.singularValue i ∧ Mhat.singularValue i ≤ min ε₂ 1) := by
  intro P₁ P₂ P₁hat P₂hat Mhat ε₁ ε₂ M₀ rJ rN τ_min τ_max
  let M := P₁ * P₂
  have hMhat_le_one : ∀ i : ℕ, Mhat.singularValue i ≤ 1 := fun i ↦ by
    have h0 : Mhat.singularValue 0 ≤ 1 := by
      rw [Matrix.singularValue_zero_eq_spectralNorm]; dsimp only [Mhat]; rw [prodProj_def]
      exact (Matrix.spectralNorm_mul_le _ _).trans
        ((mul_le_mul (spectralNorm_orthProj_le_one C₁hat) (spectralNorm_orthProj_le_one C₂hat)
          (Matrix.spectralNorm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    exact (Mhat.singularValue_antitone (Nat.zero_le i)).trans h0
  have hweyl_upper : ∀ i : ℕ, Mhat.singularValue i ≤ M.singularValue i + ε₂ := fun i ↦ by
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le Mhat M i)).1
    have hdiff : Matrix.spectralNorm (Mhat - M) = ε₂ := by
      have hsub : Mhat - M = -jointResidual P₁ P₂ P₁hat P₂hat := by
        dsimp only [Mhat, M]
        rw [← prodProj_sub_eq_jointResidual P₁ P₂ P₁hat P₂hat, prodProj_def, prodProj_def, neg_sub]
      rw [hsub, Matrix.spectralNorm_neg]; dsimp only [ε₂]; rw [epsTwo_def, jointResidual_def]
    linarith
  have hlower : ∀ i : ℕ, M.singularValue i - ε₁ ≤ Mhat.singularValue i := fun i ↦ by
    let A₁ := P₁ * Mhat * P₂; let A₂ := P₁ * Mhat * (1 - P₂)
    let A₃ := (1 - P₁) * Mhat * P₂; let A₄ := (1 - P₁) * Mhat * (1 - P₂)
    have hsplit : Mhat = (A₁ + A₂) + (A₃ + A₄) := by dsimp only [A₁, A₂, A₃, A₄]; noncomm_ring
    have horth₁ : (A₁ + A₂)ᵀ * (A₃ + A₄) = 0 := by
      rw [show A₁ + A₂ = P₁ * Mhat by dsimp only [A₁, A₂]; noncomm_ring,
        show A₃ + A₄ = (1 - P₁) * Mhat by dsimp only [A₃, A₄]; noncomm_ring,
        Matrix.transpose_mul]
      dsimp only [P₁]
      rw [orthProj_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (orthProj C₁) (1 - orthProj C₁),
        Matrix.mul_sub, Matrix.mul_one, orthProj_mul_self C₁, sub_self, Matrix.zero_mul,
        Matrix.mul_zero]
    have horth₂ : A₁ * A₂ᵀ = 0 := by
      dsimp only [A₁, A₂, P₂]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        orthProj_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (orthProj C₂) (1 - orthProj C₂),
        Matrix.mul_sub, Matrix.mul_one, orthProj_mul_self C₂, sub_self, Matrix.zero_mul,
        Matrix.mul_zero]
    have hA₁_le : A₁.singularValue i ≤ Mhat.singularValue i := by
      calc A₁.singularValue i ≤ max (A₁.singularValue i) (A₂.singularValue i) := le_max_left _ _
        _ ≤ (A₁ + A₂).singularValue i := max_singularValue_le_add (Or.inr horth₂) i
        _ ≤ max ((A₁ + A₂).singularValue i) ((A₃ + A₄).singularValue i) := le_max_left _ _
        _ ≤ ((A₁ + A₂) + (A₃ + A₄)).singularValue i := max_singularValue_le_add (Or.inl horth₁) i
        _ = Mhat.singularValue i := by rw [← hsplit]
    have hA₁_diff : Matrix.spectralNorm (M - A₁) = ε₁ := by
      have hsub : M - A₁ = P₁ * jointResidual P₁ P₂ P₁hat P₂hat * P₂ := by
        have hM_id : P₁ * M * P₂ = M := by
          dsimp only [M, P₁, P₂]
          rw [Matrix.mul_assoc, Matrix.mul_assoc, orthProj_mul_self C₂, ← Matrix.mul_assoc,
            orthProj_mul_self C₁]
        rw [show M - A₁ = P₁ * (M - Mhat) * P₂ by
          dsimp only [A₁]; rw [Matrix.mul_sub, Matrix.sub_mul, hM_id]]
        congr 2; dsimp only [M, Mhat]; rw [← prodProj_def P₁ P₂, prodProj_sub_eq_jointResidual]
      rw [hsub]; dsimp only [P₁, P₂, ε₁]
      rw [mul_jointResidual_mul (orthProj_mul_self C₁) (orthProj_mul_self C₂), epsOne_def]
    have hw := (abs_sub_le_iff.mp (Matrix.abs_singularValue_sub_le M A₁ i)).1
    rw [hA₁_diff] at hw; linarith
  obtain ⟨_, hspec⟩ := singularValues_prodProj_exact hdec
  refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
  · have hMi : M.singularValue i = 1 := by
      change (orthProj C₁ * orthProj C₂).singularValue i = 1
      rw [hspec i, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hi)]
    refine ⟨max_le ?_ (Mhat.singularValue_nonneg i), hMhat_le_one i⟩; linarith [hlower i]
  · have hnot : ¬ i < rJ := by omega
    have hMi : M.singularValue i = M₀.singularValue (i - rJ) := by
      change (orthProj C₁ * orthProj C₂).singularValue i = M₀.singularValue (i - rJ)
      rw [hspec i, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
    have hτ_min_eq : τ_min = M₀.singularValue (rN - 1) := by
      dsimp only [τ_min]; rw [ite_eq_right_iff]; intro h0; omega
    have hτ_min_le : τ_min ≤ M.singularValue i := by
      rw [hτ_min_eq, hMi]; exact M₀.singularValue_antitone (by omega)
    have hle_τ_max : M.singularValue i ≤ τ_max := by
      rw [hMi, show τ_max = M₀.singularValue 0 from
        (Matrix.singularValue_zero_eq_spectralNorm M₀).symm]
      exact M₀.singularValue_antitone (Nat.zero_le _)
    refine ⟨max_le ?_ (Mhat.singularValue_nonneg i),
      le_min ((hweyl_upper i).trans (by linarith)) (hMhat_le_one i)⟩; linarith [hlower i]
  · have hnot : ¬ i < rJ := by omega
    have hMi : M.singularValue i = M₀.singularValue (i - rJ) := by
      change (orthProj C₁ * orthProj C₂).singularValue i = M₀.singularValue (i - rJ)
      rw [hspec i, ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
    have hM₀_zero : M₀.singularValue (i - rJ) = 0 := by
      apply Matrix.singularValue_eq_zero_of_rank_le; dsimp only [rN] at hi; omega
    dsimp only [M₀, rJ] at hM₀_zero; rw [hM₀_zero] at hMi
    refine ⟨Mhat.singularValue_nonneg i, le_min ?_ (hMhat_le_one i)⟩; linarith [hweyl_upper i]

/-- Column-subspace matrix specialization of `spectrum_product_projections` for direct matrices
`X₁, X₂, X₁hat, X₂hat` (`colProj`, `colSubspace`), strictly generalizing `theorem:main` by
requiring no auxiliary positivity assumption on `X₁.rank` or `X₂.rank`. -/
theorem spectrum_product_projections_colSubspace {n p₁ p₂ ph₁ ph₂ : ℕ}
    (X₁ : Matrix (Fin n) (Fin p₁) ℝ) (X₂ : Matrix (Fin n) (Fin p₂) ℝ)
    (X₁hat : Matrix (Fin n) (Fin ph₁) ℝ) (X₂hat : Matrix (Fin n) (Fin ph₂) ℝ)
    {J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp (colSubspace X₁) (colSubspace X₂) J N₁ N₂ O₁ O₂) :
    let P₁ := colProj X₁; let P₂ := colProj X₂
    let P₁hat := colProj X₁hat; let P₂hat := colProj X₂hat
    let Mhat := prodProj P₁hat P₂hat
    let ε₁ := epsOne P₁ P₂ P₁hat P₂hat; let ε₂ := epsTwo P₁ P₂ P₁hat P₂hat
    let M₀ := orthProj N₁ * orthProj N₂; let rJ := Module.finrank ℝ J; let rN := M₀.rank
    let τ_min := if rN = 0 then 0 else M₀.singularValue (rN - 1)
    let τ_max := Matrix.spectralNorm M₀
    (∀ i : ℕ, i < rJ → max (1 - ε₁) 0 ≤ Mhat.singularValue i ∧ Mhat.singularValue i ≤ 1) ∧
    (∀ i : ℕ, rJ ≤ i → i < rJ + rN →
      max (τ_min - ε₁) 0 ≤ Mhat.singularValue i ∧
        Mhat.singularValue i ≤ min (τ_max + ε₂) 1) ∧
    (∀ i : ℕ, rJ + rN ≤ i → 0 ≤ Mhat.singularValue i ∧ Mhat.singularValue i ≤ min ε₂ 1) := by
  simpa only [colProj_def] using
    spectrum_product_projections hdec (colSubspace X₁hat) (colSubspace X₂hat)

/-- Exact singular-value threshold separation for `estJointRank`: under
`ε₁ < 1 - τ_max - ε₂`, `1 - ε₁ ≤ Mhat.singularValue i` holds if and only if `(i : ℕ) < rJ`. -/
theorem estJointRank_separation {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    (C₁hat C₂hat : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hsep : epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) <
      1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂) -
        epsTwo (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat)) :
    let Mhat := prodProj (orthProj C₁hat) (orthProj C₂hat)
    let ε₁ := epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat)
    ∀ i : Fin n, (i : ℕ) < Module.finrank ℝ J ↔ 1 - ε₁ ≤ Mhat.singularValue i := by
  intro Mhat ε₁ i
  obtain ⟨h1, h2, h3⟩ := spectrum_product_projections hdec C₁hat C₂hat
  have hτ_nn : 0 ≤ Matrix.spectralNorm (orthProj N₁ * orthProj N₂) :=
    Matrix.spectralNorm_nonneg _
  constructor
  · intro hi; exact (le_max_left _ _).trans (h1 (i : ℕ) hi).1
  · intro hge; by_contra hnot
    by_cases hmid : (i : ℕ) < Module.finrank ℝ J + (orthProj N₁ * orthProj N₂).rank
    · have hle := (h2 (i : ℕ) (by omega) hmid).2.trans (min_le_left _ _); linarith
    · have hle := (h3 (i : ℕ) (by omega)).2.trans (min_le_left _ _); linarith

/-- Exact joint rank recovery: when `ε₁ < 1 - τ_max - ε₂`, `estJointRank Mhat ε₁` equals
`Module.finrank ℝ J`. -/
theorem estJointRank_eq_finrank_joint {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    (C₁hat C₂hat : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hsep : epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) <
      1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂) -
        epsTwo (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat)) :
    estJointRank (prodProj (orthProj C₁hat) (orthProj C₂hat))
      (epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat)) =
      Module.finrank ℝ J := by
  have hiff := estJointRank_separation hdec C₁hat C₂hat hsep; rw [estJointRank_def]
  have hfilter : (Finset.univ.filter fun i : Fin n ↦
      1 - epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) ≤
        (prodProj (orthProj C₁hat) (orthProj C₂hat)).singularValue i) =
      Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < Module.finrank ℝ J := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff i]
  have hrJn : Module.finrank ℝ J ≤ n := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le J
  have hbij : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < Module.finrank ℝ J) =
      Finset.univ.image (Fin.castLE hrJn) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨(i : ℕ), hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hfilter, hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hrJn), Finset.card_fin]

end SpectrumMain

/-! ### 4. Symmetric Davis–Kahan Bound (`lemma_kahan`) -/

section DavisKahan

/-- **Symmetric Davis–Kahan bound (`lemma_kahan`)** on invariant subspaces `V, Vhat`:
if `V` has dimension `s < n` with `S`-invariant Rayleigh lower bound `λ_{s-1}(S)` and `Vhat` has
dimension `s` with `Shat`-invariant orthogonal upper bound `λ_s(Shat)` and `0 < λ_{s-1}(S) -
λ_s(S)`, then `V.projectionGap Vhat ≤ 2 * spectralNorm (S - Shat) / (λ_{s-1}(S) - λ_s(S))`. -/
theorem davis_kahan_top_eigenspace {n s : ℕ}
    {S Shat : Matrix (Fin n) (Fin n) ℝ} (hsn : s < n)
    {V Vhat : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hVdim : Module.finrank ℝ V = s) (hVhatdim : Module.finrank ℝ Vhat = s)
    (hVinv : ∀ v ∈ V, S.toEuclideanLin v ∈ V)
    (hVhatinv : ∀ v ∈ Vhat, Shat.toEuclideanLin v ∈ Vhat)
    (hS : S.toEuclideanLin.IsSymmetric) (hShat : Shat.toEuclideanLin.IsSymmetric)
    (hVlow : ∀ v ∈ V,
      hS.eigenvalues finrank_euclideanSpace_fin ⟨s - 1, by omega⟩ * ‖v‖ ^ 2 ≤
        ⟪v, S.toEuclideanLin v⟫_ℝ)
    (hVhatup : ∀ w ∈ Vhatᗮ,
      ⟪w, Shat.toEuclideanLin w⟫_ℝ ≤
        hShat.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩ * ‖w‖ ^ 2)
    (hgap : 0 < hS.eigenvalues finrank_euclideanSpace_fin ⟨s - 1, by omega⟩ -
      hS.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩) :
    V.projectionGap Vhat ≤
      2 * Matrix.spectralNorm (S - Shat) /
        (hS.eigenvalues finrank_euclideanSpace_fin ⟨s - 1, by omega⟩ -
          hS.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩) := by
  set lam_sub := hS.eigenvalues finrank_euclideanSpace_fin ⟨s - 1, by omega⟩
  set lam_s := hS.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩
  set ε := Matrix.spectralNorm (S - Shat)
  by_cases hlarge : lam_sub - lam_s ≤ 2 * ε
  · exact (V.projectionGap_le_one Vhat).trans ((one_le_div hgap).mpr hlarge)
  · have hsmall : 2 * ε < lam_sub - lam_s := lt_of_not_ge hlarge
    let T := LinearMap.toContinuousLinearMap S.toEuclideanLin
    let That := LinearMap.toContinuousLinearMap Shat.toEuclideanLin
    have hnorm_diff : ‖T - That‖ = ε := by
      have hsub : T - That = LinearMap.toContinuousLinearMap (S - Shat).toEuclideanLin := by
        ext x; simp [T, That]
      rw [hsub, ← Matrix.spectralNorm_def]
    have hweyl : hShat.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩ ≤ lam_s + ε := by
      have hw := hS.abs_eigenvalues_sub_le_opNorm hShat finrank_euclideanSpace_fin ⟨s, hsn⟩
      rw [← map_sub, ← Matrix.spectralNorm_def] at hw
      linarith [(abs_sub_le_iff.mp hw).2]
    have hVpinv : ∀ w ∈ Vᗮ, T w ∈ Vᗮ := isSymmetric_mem_orthogonal hS hVinv
    have hVhatpinv : ∀ w ∈ Vhatᗮ, That w ∈ Vhatᗮ := isSymmetric_mem_orthogonal hShat hVhatinv
    have hrankp : Module.finrank ℝ Vhatᗮ = Module.finrank ℝ Vᗮ := by
      have := Submodule.finrank_add_finrank_orthogonal V
      have := Submodule.finrank_add_finrank_orthogonal Vhat; omega
    have hExt : Module.End.PointIntervalExteriorGap (That : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) Vhatᗮ (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) (Vᗮ)ᗮ (-‖That‖) (lam_s + ε) (lam_sub - (lam_s + ε)) := by
      refine Module.End.PointIntervalExteriorGap.of_re_inner_apply_self
        (fun w hw ↦ ?_) (fun v hv ↦ ?_)
      · simp only [RCLike.re_to_real]
        calc ⟪That w, w⟫_ℝ = ⟪w, Shat.toEuclideanLin w⟫_ℝ := real_inner_comm _ _
          _ ≤ hShat.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩ * ‖w‖ ^ 2 := hVhatup w hw
          _ ≤ (lam_s + ε) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hweyl (sq_nonneg _)
      · rw [Submodule.orthogonal_orthogonal] at hv
        simp only [T, RCLike.re_to_real, real_inner_comm]
        exact hVlow v hv
    have hmul := (Vhatᗮ).mul_projectionGap_le_norm_sub_of_pointIntervalExteriorGap
      hShat hS hVhatpinv hVpinv hrankp hExt
    rw [Submodule.projectionGap_orthogonal, Submodule.projectionGap_comm, hnorm_diff] at hmul
    have hprod_le : ((lam_sub - lam_s) / 2) * V.projectionGap Vhat ≤ ε :=
      (mul_le_mul_of_nonneg_right (by linarith) (V.projectionGap_nonneg Vhat)).trans hmul
    rw [le_div_iff₀ hgap]; linarith

/-- **Matrix eigenvector-basis form of Davis–Kahan (`lemma_kahan`, Vershynin Ex. 4.13)**:
if `U, Uhat : Matrix (Fin n) (Fin s) ℝ` have orthonormal columns forming the top `s` eigenvectors
of symmetric `S, Shat` (`s < n`, `0 < λ_{s-1}(S) - λ_s(S)`), then
`spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤ 2 * spectralNorm (S - Shat) / (λ_{s-1}(S) - λ_s(S))`. -/
theorem davis_kahan_top_eigenspace_bases {n s : ℕ}
    {S Shat : Matrix (Fin n) (Fin n) ℝ} (hsn : s < n)
    {U Uhat : Matrix (Fin n) (Fin s) ℝ}
    (hUorth : U.IsOrthonormalCols) (hUhatorth : Uhat.IsOrthonormalCols)
    (hS : S.toEuclideanLin.IsSymmetric) (hShat : Shat.toEuclideanLin.IsSymmetric)
    (hUeig : S * U = U * Matrix.diagonal (fun j : Fin s ↦
      hS.eigenvalues finrank_euclideanSpace_fin ⟨j, by omega⟩))
    (hUhateig : Shat * Uhat = Uhat * Matrix.diagonal (fun j : Fin s ↦
      hShat.eigenvalues finrank_euclideanSpace_fin ⟨j, by omega⟩))
    (hgap : 0 < hS.eigenvalues finrank_euclideanSpace_fin ⟨s - 1, by omega⟩ -
      hS.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩) :
    Matrix.spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
      2 * Matrix.spectralNorm (S - Shat) /
        (hS.eigenvalues finrank_euclideanSpace_fin ⟨s - 1, by omega⟩ -
          hS.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩) := by
  let V := LinearMap.range U.toEuclideanLin; let Vhat := LinearMap.range Uhat.toEuclideanLin
  rw [← orthProj_eq_mul_transpose_of_range hUorth rfl,
    ← orthProj_eq_mul_transpose_of_range hUhatorth rfl, spectralNorm_orthProj_sub V Vhat]
  have hVdim : Module.finrank ℝ V = s := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hUorth.rank_eq_card, Fintype.card_fin]
  have hVhatdim : Module.finrank ℝ Vhat = s := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hUhatorth.rank_eq_card, Fintype.card_fin]
  have hVinv : ∀ v ∈ V, S.toEuclideanLin v ∈ V := by
    rintro _ ⟨x, rfl⟩; rw [← mul_toEuclideanLin_eq, hUeig, mul_toEuclideanLin_eq]; exact ⟨_, rfl⟩
  have hVhatinv : ∀ v ∈ Vhat, Shat.toEuclideanLin v ∈ Vhat := by
    rintro _ ⟨x, rfl⟩; rw [← mul_toEuclideanLin_eq, hUhateig, mul_toEuclideanLin_eq]; exact ⟨_, rfl⟩
  have hVlow : ∀ v ∈ V,
      hS.eigenvalues finrank_euclideanSpace_fin ⟨s - 1, by omega⟩ * ‖v‖ ^ 2 ≤
        ⟪v, S.toEuclideanLin v⟫_ℝ := by
    rintro _ ⟨x, rfl⟩
    rw [show S.toEuclideanLin (U.toEuclideanLin x) = U.toEuclideanLin ((Matrix.diagonal (fun j :
      Fin s ↦ hS.eigenvalues finrank_euclideanSpace_fin ⟨j, by omega⟩)).toEuclideanLin x) by
      rw [← mul_toEuclideanLin_eq, hUeig, mul_toEuclideanLin_eq],
      inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq,
      Matrix.isOrthonormalCols_iff.mp hUorth, one_toEuclideanLin_apply, hUorth.norm_toEuclideanLin]
    have hsum : ⟪x, (Matrix.diagonal (fun j : Fin s ↦
        hS.eigenvalues finrank_euclideanSpace_fin ⟨j, by omega⟩)).toEuclideanLin x⟫_ℝ =
        ∑ j : Fin s, hS.eigenvalues finrank_euclideanSpace_fin ⟨j, by omega⟩ * x.ofLp j ^ 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]; ring
    rw [hsum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hS.eigenvalues_antitone finrank_euclideanSpace_fin
      (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)
  have hVhatup : ∀ w ∈ Vhatᗮ,
      ⟪w, Shat.toEuclideanLin w⟫_ℝ ≤
        hShat.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩ * ‖w‖ ^ 2 := by
    intro w hw; by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : EuclideanSpace ℝ (Fin n) := (‖w‖⁻¹) • w
      have hu_mem : u ∈ Vhatᗮ := Submodule.smul_mem _ _ hw
      have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hw_pos.ne']
      have hu_inner : ⟪w, Shat.toEuclideanLin w⟫_ℝ = ‖w‖ ^ 2 * ⟪u, Shat.toEuclideanLin u⟫_ℝ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hw_pos.ne']
      suffices hu_le : ⟪u, Shat.toEuclideanLin u⟫_ℝ ≤
          hShat.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩ by
        rw [hu_inner, mul_comm]; exact mul_le_mul_of_nonneg_right hu_le (sq_nonneg _)
      let cols : Fin s → EuclideanSpace ℝ (Fin n) := fun j ↦
        Uhat.toEuclideanLin (EuclideanSpace.single j 1)
      have hcols_orth : Orthonormal ℝ cols := by
        rw [orthonormal_iff_ite]; intro i j
        simp only [cols, inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq,
          Matrix.isOrthonormalCols_iff.mp hUhatorth, one_toEuclideanLin_apply,
          EuclideanSpace.inner_single_left, PiLp.ofLp_single]
        simp [Pi.single_apply]
      let f : Fin (s + 1) → EuclideanSpace ℝ (Fin n) := Fin.snoc cols u
      have hf_orth : Orthonormal ℝ f := by
        rw [orthonormal_iff_ite]; intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [f, hu_norm]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last _).ne.symm,
            ↓reduceIte, f]
          rw [real_inner_comm]; exact hu_mem (cols j') ⟨EuclideanSpace.single j' 1, rfl⟩
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, (Fin.castSucc_lt_last _).ne,
            ↓reduceIte, f]
          exact hu_mem (cols i') ⟨EuclideanSpace.single i' 1, rfl⟩
        · simp [f, Fin.castSucc_inj, orthonormal_iff_ite.mp hcols_orth i' j']
      let W' := Submodule.span ℝ (Set.range f)
      have hW'_dim : Module.finrank ℝ W' = s + 1 := by
        rw [finrank_span_eq_card hf_orth.linearIndependent, Fintype.card_fin]
      have hf'_orth : Orthonormal ℝ (fun k ↦ (⟨f k, Submodule.subset_span ⟨k, rfl⟩⟩ : W')) := by
        simpa [orthonormal_iff_ite, Submodule.coe_inner] using orthonormal_iff_ite.mp hf_orth
      let b' : OrthonormalBasis (Fin (s + 1)) ℝ W' :=
        OrthonormalBasis.mk hf'_orth (le_of_eq (Submodule.eq_top_of_finrank_eq <| by
          rw [finrank_span_eq_card hf'_orth.linearIndependent, Fintype.card_fin, hW'_dim]).symm)
      let S_op : W' →ₗ[ℝ] W' :=
        { toFun := fun x ↦ ⟨W'.starProjection (Shat.toEuclideanLin (x : _)),
            W'.starProjection_apply_mem _⟩
          map_add' := fun x y ↦ by ext; simp [map_add]
          map_smul' := fun c x ↦ by ext; simp [map_smul] }
      have hS_op_inner : ∀ x y : W',
          ⟪S_op x, y⟫_ℝ = ⟪Shat.toEuclideanLin (x : EuclideanSpace ℝ (Fin n)), (y : _)⟫_ℝ :=
        fun x y ↦ by
          rw [Submodule.coe_inner]
          have hsub :=
            Submodule.starProjection_inner_eq_zero (Shat.toEuclideanLin (x : _)) (y : _) y.2
          rw [inner_sub_left] at hsub
          change ⟪W'.starProjection (Shat.toEuclideanLin (x : _)), (y : _)⟫_ℝ = _; linarith
      have hS_op_symm : S_op.IsSymmetric := fun x y ↦ by
        rw [hS_op_inner, hShat (x : _) (y : _), real_inner_comm, ← hS_op_inner y x,
          real_inner_comm]
      have hS_sum : ∑ k : Fin (s + 1), hS_op_symm.eigenvalues hW'_dim k =
          ∑ k : Fin (s + 1), ⟪S_op (b' k), b' k⟫_ℝ := by
        let e' := hS_op_symm.eigenvectorBasis hW'_dim
        have hstep : ∀ k : Fin (s + 1), ⟪S_op (b' k), b' k⟫_ℝ = ∑ j : Fin (s + 1),
            hS_op_symm.eigenvalues hW'_dim j * (e'.repr (b' k)).ofLp j ^ 2 := fun k ↦ by
          simpa [sq] using hS_op_symm.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hW'_dim (b' k)
        simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        have hparseval : ∑ k : Fin (s + 1), (e'.repr (b' k)).ofLp j ^ 2 = 1 := by
          have hsum := b'.sum_inner_mul_inner (e' j) (e' j)
          rw [(by simp : ⟪e' j, e' j⟫_ℝ = 1)] at hsum; rw [← hsum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [OrthonormalBasis.repr_apply_apply, real_inner_comm (e' j) (b' k)]; ring
        rw [hparseval, mul_one]
      have hS_le : ∀ k : Fin (s + 1), hS_op_symm.eigenvalues hW'_dim k ≤
          hShat.eigenvalues finrank_euclideanSpace_fin ⟨k, by omega⟩ := fun k ↦
        hShat.eigenvalues_le_eigenvalues_of_isometry hS_op_symm finrank_euclideanSpace_fin
          hW'_dim W'.subtypeₗᵢ (fun x ↦ hS_op_inner x x) (by omega) k
      have htrace_lhs : ∑ k : Fin (s + 1), ⟪S_op (b' k), b' k⟫_ℝ =
          (∑ j : Fin s, hShat.eigenvalues finrank_euclideanSpace_fin ⟨j, by omega⟩) +
            ⟪u, Shat.toEuclideanLin u⟫_ℝ := by
        rw [Fin.sum_univ_castSucc, hS_op_inner, real_inner_comm,
          show (b' (Fin.last s) : EuclideanSpace ℝ (Fin n)) = u by simp [b', f]]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hS_op_inner, show (b' j.castSucc : EuclideanSpace ℝ (Fin n)) = cols j by simp [b', f]]
        have heigj : Shat.toEuclideanLin (cols j) =
            hShat.eigenvalues finrank_euclideanSpace_fin ⟨j, by omega⟩ • cols j := by
          dsimp only [cols]; rw [← mul_toEuclideanLin_eq, hUhateig, mul_toEuclideanLin_eq]
          ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [heigj, real_inner_smul_left,
          (by simpa using (orthonormal_iff_ite.mp hcols_orth) j j : ⟪cols j, cols j⟫_ℝ = 1),
          mul_one]
      have htrace_rhs : ∑ k : Fin (s + 1), hS_op_symm.eigenvalues hW'_dim k ≤
          (∑ j : Fin s, hShat.eigenvalues finrank_euclideanSpace_fin ⟨j, by omega⟩) +
            hShat.eigenvalues finrank_euclideanSpace_fin ⟨s, hsn⟩ :=
        (Finset.sum_le_sum fun k _ ↦ hS_le k).trans_eq (Fin.sum_univ_castSucc _)
      linarith
  exact davis_kahan_top_eigenspace hsn hVdim hVhatdim hVinv hVhatinv hS hShat hVlow hVhatup hgap

end DavisKahan

/-! ### 5. Joint and Individual Subspace Estimation Error (`thm:subspace_est`) -/

section SubspaceEstimation

private theorem isSymmetric_symmProdProj {n : ℕ}
    (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (symmProdProj (orthProj C₁) (orthProj C₂)).toEuclideanLin.IsSymmetric := by
  refine isSymmetric_of_transpose_eq ?_
  rw [symmProdProj_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, orthProj_transpose, orthProj_transpose, add_comm]

private theorem symmProdProj_spectrum_of_isTwoViewDecomp {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    (hτ : Matrix.spectralNorm (orthProj N₁ * orthProj N₂) < 1) :
    let P₁ := orthProj C₁
    let P₂ := orthProj C₂
    let S := symmProdProj P₁ P₂
    let M₀ := orthProj N₁ * orthProj N₂
    let τ_max := Matrix.spectralNorm M₀
    let rJ := Module.finrank ℝ J
    let hS := isSymmetric_symmProdProj C₁ C₂
    (∀ v ∈ J, S.toEuclideanLin v = v) ∧
    (∀ k : Fin n, (k : ℕ) < rJ → hS.eigenvalues finrank_euclideanSpace_fin k = 1) ∧
    (∀ k : Fin n, rJ ≤ (k : ℕ) → |hS.eigenvalues finrank_euclideanSpace_fin k| ≤ τ_max) ∧
    (1 ≤ rJ → 1 ≤ S.singularValue (rJ - 1)) := by
  classical
  intro P₁ P₂ S M₀ τ_max rJ hS
  have hP₁P₂ : P₁ * P₂ = orthProj J + M₀ := prodProj_eq_orthProj_joint_add_nonOrth hdec
  have hP₂P₁ : P₂ * P₁ = orthProj J + M₀ᵀ := by
    simpa [P₁, P₂, Matrix.transpose_mul, orthProj_transpose] using congrArg Matrix.transpose hP₁P₂
  have hS_eq : S = orthProj J + (1 / 2 : ℝ) • (M₀ + M₀ᵀ) := by
    dsimp only [S]; rw [symmProdProj_def, hP₁P₂, hP₂P₁]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  obtain ⟨hJ_N₁, hJ_N₂⟩ := isOrtho_joint_nonOrth hdec
  have hSJ : ∀ v ∈ J, S.toEuclideanLin v = v := fun v hv ↦ by
    have hvN₁ : v ∈ N₁ᗮ := fun w hw ↦ by rw [real_inner_comm]; exact hJ_N₁.inner_eq hv hw
    have hvN₂ : v ∈ N₂ᗮ := fun w hw ↦ by rw [real_inner_comm]; exact hJ_N₂.inner_eq hv hw
    have hM₀v : M₀.toEuclideanLin v = 0 := by
      rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj_eq_zero_of_mem_orth hvN₂, map_zero]
    have hM₀tv : M₀ᵀ.toEuclideanLin v = 0 := by
      have ht : M₀ᵀ = orthProj N₂ * orthProj N₁ := by
        simp [M₀, Matrix.transpose_mul, orthProj_transpose]
      rw [ht, mul_toEuclideanLin_eq, toEuclideanLin_orthProj_eq_zero_of_mem_orth hvN₁, map_zero]
    rw [hS_eq, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_add,
      LinearMap.add_apply, toEuclideanLin_orthProj_eq_self hv, hM₀v, hM₀tv, add_zero, smul_zero,
      add_zero]
  have hSJp : ∀ w ∈ Jᗮ, S.toEuclideanLin w ∈ Jᗮ :=
    isSymmetric_mem_orthogonal hS fun v hv ↦ by rw [hSJ v hv]; exact hv
  have hSnorm_Jp : ∀ w ∈ Jᗮ, ‖S.toEuclideanLin w‖ ≤ τ_max * ‖w‖ := fun w hw ↦ by
    have h1 : (orthProj J).toEuclideanLin w = 0 := toEuclideanLin_orthProj_eq_zero_of_mem_orth hw
    rw [hS_eq, map_add, LinearMap.add_apply, h1, zero_add, map_smul, LinearMap.smul_apply,
      map_add, LinearMap.add_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have ha := Matrix.norm_toEuclideanLin_le_spectralNorm M₀ w
    have hb : ‖M₀ᵀ.toEuclideanLin w‖ ≤ τ_max * ‖w‖ := by
      simpa [Matrix.spectralNorm_transpose] using Matrix.norm_toEuclideanLin_le_spectralNorm M₀ᵀ w
    linarith [norm_add_le (M₀.toEuclideanLin w) (M₀ᵀ.toEuclideanLin w)]
  let s := Module.finrank ℝ Jᗮ
  have hrs : rJ + s = n := by
    simpa [rJ, s, finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal J
  let T_S : Jᗮ →ₗ[ℝ] Jᗮ := S.toEuclideanLin.restrict fun w hw ↦ hSJp w hw
  have hTS : T_S.IsSymmetric := fun x y ↦ hS _ _
  have hdims : Module.finrank ℝ Jᗮ = s := rfl
  let bJp := hTS.eigenvectorBasis hdims; let ν := hTS.eigenvalues hdims
  have hν_abs : ∀ j : Fin s, |ν j| ≤ τ_max := fun j ↦ by
    have heig : S.toEuclideanLin (bJp j : EuclideanSpace ℝ (Fin n)) =
        ν j • (bJp j : EuclideanSpace ℝ (Fin n)) :=
      congrArg Subtype.val (hTS.apply_eigenvectorBasis hdims j)
    have hle := hSnorm_Jp (bJp j : EuclideanSpace ℝ (Fin n)) (bJp j).2
    simp only [heig, norm_smul, Real.norm_eq_abs, norm_coe_orthonormalBasis bJp j, mul_one] at hle
    exact hle
  let bJ : OrthonormalBasis (Fin rJ) ℝ J := (stdOrthonormalBasis ℝ J).reindex (finCongr rfl)
  let b := combineOrthonormalBasis finrank_euclideanSpace_fin hrs
    (Submodule.isOrtho_orthogonal_right J) bJ bJp
  let μ : Fin n → ℝ := fun k ↦ if hk : (k : ℕ) < rJ then 1 else ν ⟨k - rJ, by omega⟩
  have heig_eq : hS.eigenvalues finrank_euclideanSpace_fin = μ :=
    hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin b
      (fun i j hij ↦ by
        dsimp only [μ]; by_cases hi : (i : ℕ) < rJ <;> by_cases hj : (j : ℕ) < rJ
        · simp only [hi, hj, ↓reduceDIte]; exact le_rfl
        · simp only [hi, hj, ↓reduceDIte]; exact (le_abs_self _).trans ((hν_abs _).trans hτ.le)
        · omega
        · simp only [hi, hj, ↓reduceDIte]
          exact hTS.eigenvalues_antitone hdims (Fin.mk_le_mk.mpr (by omega)))
      (fun k ↦ by
        dsimp only [μ]; by_cases hk : (k : ℕ) < rJ
        · simp only [hk, ↓reduceDIte, RCLike.ofReal_one, one_smul]
          rw [combineOrthonormalBasis_apply_lt finrank_euclideanSpace_fin hrs _ bJ bJp hk,
            hSJ _ (bJ _).2]
        · simp only [hk, ↓reduceDIte]
          rw [combineOrthonormalBasis_apply_ge finrank_euclideanSpace_fin hrs _ bJ bJp (by omega)]
          exact congrArg Subtype.val (hTS.apply_eigenvectorBasis hdims ⟨k - rJ, by omega⟩))
  refine ⟨hSJ, fun k hk ↦ ?_, fun k hk ↦ ?_, fun hrJ ↦ ?_⟩
  · rw [heig_eq]; simp [μ, hk]
  · rw [heig_eq]; simp only [μ, show ¬ (k : ℕ) < rJ by omega, ↓reduceDIte]; exact hν_abs _
  · let rsb := S.toEuclideanLin.rightSingularBasis
    have hrJn : rJ ≤ n := by
      simpa [rJ, finrank_euclideanSpace_fin] using Submodule.finrank_le J
    let f_proj : J →ₗ[ℝ] (Fin (rJ - 1) → ℝ) :=
      { toFun := fun v i ↦
          ⟪rsb (Fin.cast finrank_euclideanSpace_fin.symm ⟨i.1, by omega⟩),
            (v : EuclideanSpace ℝ (Fin n))⟫_ℝ
        map_add' := fun u v ↦ by ext i; simp [inner_add_right]
        map_smul' := fun c u ↦ by ext i; simp [inner_smul_right] }
    have hker_ne : f_proj.ker ≠ ⊥ := by
      intro hbot; have hrk := LinearMap.finrank_range_add_finrank_ker f_proj
      rw [hbot, finrank_bot, add_zero] at hrk
      have hle : Module.finrank ℝ f_proj.range ≤ rJ - 1 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
      omega
    obtain ⟨v, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hv_span : (v.1 : EuclideanSpace ℝ (Fin n)) ∈
        rsb.spanIndices {i | rJ - 1 ≤ (i : ℕ)} := by
      rw [rsb.mem_spanIndices_iff]; intro i hi
      have hilt : (i : ℕ) < rJ - 1 := by
        simpa only [Set.mem_ofPred_eq] using not_le.mp (by simpa using hi)
      rw [rsb.repr_apply_apply]
      simpa [f_proj] using congrFun (LinearMap.mem_ker.mp hv_ne.1) ⟨(i : ℕ), hilt⟩
    have hup := S.toEuclideanLin.norm_apply_le_singularValues_mul_norm hv_span
    rw [hSJ v.1 v.2, ← Matrix.singularValue_def] at hup
    have hv_pos : 0 < ‖(v.1 : EuclideanSpace ℝ (Fin n))‖ :=
      norm_pos_iff.mpr fun h0 ↦ hv_ne.2 (Subtype.ext h0)
    nlinarith

private theorem isTopLeftSingularBasis_symm_eq_topEigenspace {n rJ : ℕ}
    (hrJ_pos : 1 ≤ rJ) (hrJ_lt : rJ < n) {Shat : Matrix (Fin n) (Fin n) ℝ}
    (hShatT : Shatᵀ = Shat) (hShat : Shat.toEuclideanLin.IsSymmetric)
    {c : ℝ} (hc_pos : 0 < c)
    (hμ_bot : ∀ k : Fin n, rJ ≤ (k : ℕ) → |hShat.eigenvalues finrank_euclideanSpace_fin k| < c)
    (hShat_sv : c < Shat.singularValue (rJ - 1))
    {U : Matrix (Fin n) (Fin rJ) ℝ} (hU : Matrix.IsTopLeftSingularBasis Shat rJ U) :
    LinearMap.range U.toEuclideanLin =
      Submodule.span ℝ (Set.range fun j : Fin rJ ↦
        hShat.eigenvectorBasis finrank_euclideanSpace_fin ⟨j.1, by omega⟩) := by
  let Jhat := LinearMap.range U.toEuclideanLin
  let b := hShat.eigenvectorBasis finrank_euclideanSpace_fin
  let μ := hShat.eigenvalues finrank_euclideanSpace_fin
  let W_top := Submodule.span ℝ (Set.range fun j : Fin rJ ↦ b ⟨j.1, by omega⟩)
  have hJhat_dim : Module.finrank ℝ Jhat = rJ := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.1.rank_eq_card, Fintype.card_fin]
  have hW_dim : Module.finrank ℝ W_top = rJ := by
    have horth : Orthonormal ℝ (fun j : Fin rJ ↦ b ⟨j.1, by omega⟩) := by
      rw [orthonormal_iff_ite]; intro i j
      simpa [Fin.ext_iff] using
        (orthonormal_iff_ite.mp b.orthonormal) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
  let T_hat : Jhat →ₗ[ℝ] Jhat := (Shat * Shatᵀ).toEuclideanLin.restrict hU.2.1
  have hThat_symm : T_hat.IsSymmetric := fun x y ↦ by
    simp only [T_hat, LinearMap.restrict_apply, Submodule.coe_inner]
    rw [mul_toEuclideanLin_eq, mul_toEuclideanLin_eq, hShatT, ← hShat _ _, ← hShat _ _]
  let e := hThat_symm.eigenvectorBasis hJhat_dim
  have hJhat_le : Jhat ≤ W_top := by
    have hspan : Jhat ≤ Submodule.span ℝ (Set.range fun j : Fin rJ ↦
        (e j : EuclideanSpace ℝ (Fin n))) := fun x hx ↦ by
      have hval : x = ∑ j : Fin rJ, ⟪e j, ⟨x, hx⟩⟫_ℝ • (e j : EuclideanSpace ℝ (Fin n)) :=
        (congrArg Subtype.val (e.sum_repr' ⟨x, hx⟩)).symm.trans (by simp)
      rw [hval]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    let v : EuclideanSpace ℝ (Fin n) := (e j : EuclideanSpace ℝ (Fin n))
    have hv_norm : ‖v‖ = 1 := norm_coe_orthonormalBasis e j
    let α := hThat_symm.eigenvalues hJhat_dim j
    have hv_eig : (Shat * Shatᵀ).toEuclideanLin v = α • v :=
      congrArg Subtype.val (hThat_symm.apply_eigenvectorBasis hJhat_dim j)
    have hα_gt : c ^ 2 < α := by
      have hlow := hU.2.2.1 v (e j).2
      have hrJ0 : rJ ≠ 0 := by omega
      simp only [hrJ0, ↓reduceIte, hv_norm, mul_one, hShatT] at hlow
      have hsv_sq : c ^ 2 < ‖Shat.toEuclideanLin v‖ ^ 2 := by
        have hlt := lt_of_lt_of_le hShat_sv hlow; nlinarith
      have hinner_sq : ‖Shat.toEuclideanLin v‖ ^ 2 = α := by
        rw [← real_inner_self_eq_norm_sq, hShat v (Shat.toEuclideanLin v), real_inner_comm,
          show Shat.toEuclideanLin (Shat.toEuclideanLin v) = (Shat * Shatᵀ).toEuclideanLin v by
            rw [hShatT, mul_toEuclideanLin_eq],
          hv_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
      linarith
    have hcoeff0 : ∀ k : Fin n, rJ ≤ (k : ℕ) → ⟪b k, v⟫_ℝ = 0 := fun k hk ↦ by
      have hbk : Shat.toEuclideanLin (b k) = μ k • b k :=
        hShat.apply_eigenvectorBasis finrank_euclideanSpace_fin k
      have hbk_sq : (Shat * Shatᵀ).toEuclideanLin (b k) = (μ k ^ 2) • b k := by
        rw [hShatT, mul_toEuclideanLin_eq, hbk, map_smul, hbk, smul_smul, ← sq]
      have heq_inner : α * ⟪b k, v⟫_ℝ = μ k ^ 2 * ⟪b k, v⟫_ℝ := by
        calc α * ⟪b k, v⟫_ℝ = ⟪b k, α • v⟫_ℝ := by rw [real_inner_smul_right]
          _ = ⟪b k, (Shat * Shatᵀ).toEuclideanLin v⟫_ℝ := by rw [hv_eig]
          _ = ⟪(Shat * Shatᵀ).toEuclideanLin (b k), v⟫_ℝ := by
              rw [mul_toEuclideanLin_eq, hShatT, ← hShat _ _, ← hShat _ _, ← mul_toEuclideanLin_eq]
          _ = μ k ^ 2 * ⟪b k, v⟫_ℝ := by rw [hbk_sq, real_inner_smul_left]
      have hlt : μ k ^ 2 < c ^ 2 := by
        have := hμ_bot k hk; rw [← sq_abs (μ k)]; nlinarith [abs_nonneg (μ k)]
      exact (mul_eq_zero.mp (by linarith : (α - μ k ^ 2) * ⟪b k, v⟫_ℝ = 0)).resolve_left
        (sub_ne_zero.mpr (by linarith))
    have hv_eq : v = ∑ i : Fin rJ, ⟪b ⟨i.1, by omega⟩, v⟫_ℝ • b ⟨i.1, by omega⟩ := by
      nth_rw 1 [← b.sum_repr' v]; symm
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin n ↦ (k : ℕ) < rJ)]
      have hzero_sum : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k : ℕ) < rJ),
          ⟪b k, v⟫_ℝ • b k = 0 := Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
        rw [hcoeff0 k hk, zero_smul]
      rw [hzero_sum, add_zero]
      exact Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩)
        (fun i _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.2)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    change v ∈ W_top; rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Submodule.eq_of_le_of_finrank_eq hJhat_le (hJhat_dim.trans hW_dim.symm)

/-- **Theorem `thm:subspace_est` (joint subspace estimation error, sign-repaired)**:
under `IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂`, separation `ε₁ < 1 - τ_max - ε₂`,
`rJhat = estJointRank Mhat ε₁`, and `IsJointSubspaceEst Shat rJhat Jhat`, we have
`Module.finrank ℝ Jhat = Module.finrank ℝ J` and
`spectralNorm (orthProj J - orthProj Jhat) ≤ spectralNorm (R_J + R_Jᵀ) / (1 - τ_max)`. -/
theorem joint_subspace_est_error {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    (C₁hat C₂hat : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (Jhat : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hsep : epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) <
      1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂) -
        epsTwo (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))
    (hJhat : IsJointSubspaceEst (symmProdProj (orthProj C₁hat) (orthProj C₂hat))
      (estJointRank (prodProj (orthProj C₁hat) (orthProj C₂hat))
        (epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))) Jhat) :
    let P₁ := orthProj C₁
    let P₂ := orthProj C₂
    let P₁hat := orthProj C₁hat
    let P₂hat := orthProj C₂hat
    let R_J := jointResidual P₁ P₂ P₁hat P₂hat
    let τ_max := Matrix.spectralNorm (orthProj N₁ * orthProj N₂)
    Module.finrank ℝ Jhat = Module.finrank ℝ J ∧
      Matrix.spectralNorm (orthProj J - orthProj Jhat) ≤
        Matrix.spectralNorm (R_J + R_Jᵀ) / (1 - τ_max) := by
  classical
  intro P₁ P₂ P₁hat P₂hat R_J τ_max
  rw [estJointRank_eq_finrank_joint hdec C₁hat C₂hat hsep, isJointSubspaceEst_def] at hJhat
  obtain ⟨U, hU_basis, hU_range⟩ := hJhat
  have hJhat_dim : Module.finrank ℝ Jhat = Module.finrank ℝ J := by
    rw [← hU_range, ← Matrix.rank_eq_finrank_range_toEuclideanLin, hU_basis.1.rank_eq_card,
      Fintype.card_fin]
  refine ⟨hJhat_dim, ?_⟩
  have hε₁_nn : 0 ≤ epsOne P₁ P₂ P₁hat P₂hat := by
    rw [epsOne_def]; exact Matrix.spectralNorm_nonneg _
  have hε₂_nn : 0 ≤ epsTwo P₁ P₂ P₁hat P₂hat := by
    rw [epsTwo_def]; exact Matrix.spectralNorm_nonneg _
  have hτ_lt : τ_max < 1 := by linarith
  have hgap_pos : 0 < 1 - τ_max := sub_pos.mpr hτ_lt
  set rJ := Module.finrank ℝ J
  by_cases hrJ0 : rJ = 0
  · rw [Submodule.finrank_eq_zero.mp hrJ0,
      Submodule.finrank_eq_zero.mp (hJhat_dim.trans hrJ0), sub_self, Matrix.spectralNorm_zero]
    exact div_nonneg (Matrix.spectralNorm_nonneg _) hgap_pos.le
  · by_cases hrJn : rJ = n
    · have hJtop : J = ⊤ :=
        Submodule.eq_top_of_finrank_eq (hrJn.trans finrank_euclideanSpace_fin.symm)
      have hJhattop : Jhat = ⊤ := Submodule.eq_top_of_finrank_eq
        (hJhat_dim.trans (hrJn.trans finrank_euclideanSpace_fin.symm))
      rw [hJtop, hJhattop, sub_self, Matrix.spectralNorm_zero]
      exact div_nonneg (Matrix.spectralNorm_nonneg _) hgap_pos.le
    · have hrJn_le : rJ ≤ n := by
        simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le J
      have hrJ_pos : 1 ≤ rJ := Nat.pos_of_ne_zero hrJ0
      have hrJ_lt : rJ < n := lt_of_le_of_ne hrJn_le hrJn
      let S := symmProdProj P₁ P₂; let Shat := symmProdProj P₁hat P₂hat
      have hSdiff : 2 * Matrix.spectralNorm (S - Shat) = Matrix.spectralNorm (R_J + R_Jᵀ) := by
        dsimp only [S, Shat, R_J]
        rw [symmProdProj_sub_eq (orthProj_transpose C₁) (orthProj_transpose C₂)
          (orthProj_transpose C₁hat) (orthProj_transpose C₂hat), Matrix.spectralNorm_smul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        ring
      rw [← hSdiff]
      by_cases hlarge : 1 - τ_max ≤ 2 * Matrix.spectralNorm (S - Shat)
      · rw [spectralNorm_orthProj_sub]
        exact (J.projectionGap_le_one Jhat).trans ((one_le_div hgap_pos).mpr hlarge)
      · have hsmall : 2 * Matrix.spectralNorm (S - Shat) < 1 - τ_max := lt_of_not_ge hlarge
        have hS := isSymmetric_symmProdProj C₁ C₂
        have hShat := isSymmetric_symmProdProj C₁hat C₂hat
        obtain ⟨hSJ, hSeig_top, hSeig_bot, hS_sv⟩ :=
          symmProdProj_spectrum_of_isTwoViewDecomp hdec hτ_lt
        set δ := Matrix.spectralNorm (S - Shat); set c := (1 + τ_max) / 2
        have hτ_nn : 0 ≤ τ_max := Matrix.spectralNorm_nonneg _
        have hc_pos : 0 < c := by positivity
        have hδ_lt : δ < (1 - τ_max) / 2 := by linarith
        let b := hShat.eigenvectorBasis finrank_euclideanSpace_fin
        let μ := hShat.eigenvalues finrank_euclideanSpace_fin
        have hμ_bot : ∀ k : Fin n, rJ ≤ (k : ℕ) → |μ k| < c := fun k hk ↦ by
          have hw := hS.abs_eigenvalues_sub_le_opNorm hShat finrank_euclideanSpace_fin k
          rw [← map_sub, ← Matrix.spectralNorm_def] at hw
          have habs := abs_le.mp (hSeig_bot k hk)
          have h1 := (abs_sub_le_iff.mp hw).1; have h2 := (abs_sub_le_iff.mp hw).2
          dsimp only [μ, c]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
        have hShat_sv : c < Shat.singularValue (rJ - 1) := by
          have hw := Matrix.abs_singularValue_sub_le S Shat (rJ - 1)
          have hsv := hS_sv hrJ_pos; have h1 := (abs_sub_le_iff.mp hw).1; dsimp only [c]; linarith
        have hShatT : Shatᵀ = Shat := by
          dsimp only [Shat]
          rw [symmProdProj_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
            Matrix.transpose_mul, orthProj_transpose, orthProj_transpose, add_comm]
        have hJhat_eq_W : Jhat = Submodule.span ℝ (Set.range fun j : Fin rJ ↦
            b ⟨j.1, by omega⟩) :=
          hU_range.symm.trans (isTopLeftSingularBasis_symm_eq_topEigenspace hrJ_pos hrJ_lt hShatT
            hShat hc_pos hμ_bot hShat_sv hU_basis)
        have hJ_inv : ∀ v ∈ J, S.toEuclideanLin v ∈ J := fun v hv ↦ by rw [hSJ v hv]; exact hv
        have hJhat_inv : ∀ v ∈ Jhat, Shat.toEuclideanLin v ∈ Jhat := by
          rw [hJhat_eq_W]; intro v hv; refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb ↦ map_add Shat.toEuclideanLin _ _ ▸ add_mem ha hb)
            (fun d _ _ ha ↦ map_smul Shat.toEuclideanLin _ _ ▸ Submodule.smul_mem _ _ ha) hv
          rintro _ ⟨j, rfl⟩; rw [hShat.apply_eigenvectorBasis finrank_euclideanSpace_fin _]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hJ_low : ∀ v ∈ J,
            hS.eigenvalues finrank_euclideanSpace_fin ⟨rJ - 1, by omega⟩ * ‖v‖ ^ 2 ≤
              ⟪v, S.toEuclideanLin v⟫_ℝ := fun v hv ↦ by
          rw [hSeig_top ⟨rJ - 1, by omega⟩ (by simp; omega), hSJ v hv, one_mul,
            real_inner_self_eq_norm_sq]
        have hJhat_up : ∀ w ∈ Jhatᗮ,
            ⟪w, Shat.toEuclideanLin w⟫_ℝ ≤
              hShat.eigenvalues finrank_euclideanSpace_fin ⟨rJ, hrJ_lt⟩ * ‖w‖ ^ 2 := by
          rw [hJhat_eq_W]; intro w hw
          have hw_span : w ∈ b.spanIndices {k : Fin n | rJ ≤ (k : ℕ)} := by
            rw [b.mem_spanIndices_iff]; intro k hk
            have hklt : (k : ℕ) < rJ := by
              simpa only [Set.mem_ofPred_eq] using not_le.mp (by simpa using hk)
            have hmem : b k ∈ Submodule.span ℝ (Set.range fun j : Fin rJ ↦ b ⟨j.1, by omega⟩) :=
              Submodule.subset_span ⟨⟨k.1, hklt⟩, rfl⟩
            rw [b.repr_apply_apply]; exact Submodule.inner_right_of_mem_orthogonal hmem hw
          simpa [RCLike.re_to_real, real_inner_comm] using
            hShat.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace_fin
              (fun k hk ↦ hShat.eigenvalues_antitone finrank_euclideanSpace_fin
                (Fin.mk_le_mk.mpr (by simpa only [Set.mem_ofPred_eq] using hk))) hw_span
        have hdenom : 1 - τ_max ≤
            hS.eigenvalues finrank_euclideanSpace_fin ⟨rJ - 1, by omega⟩ -
              hS.eigenvalues finrank_euclideanSpace_fin ⟨rJ, hrJ_lt⟩ := by
          rw [hSeig_top ⟨rJ - 1, by omega⟩ (by simp; omega)]
          linarith [(abs_le.mp (hSeig_bot ⟨rJ, hrJ_lt⟩ le_rfl)).2]
        rw [spectralNorm_orthProj_sub]
        exact (davis_kahan_top_eigenspace hrJ_lt rfl hJhat_dim hJ_inv hJhat_inv hS hShat
          hJ_low hJhat_up (lt_of_lt_of_le hgap_pos hdenom)).trans
          (div_le_div_of_nonneg_left (mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _))
            hgap_pos hdenom)

/-- General individual-subspace perturbation bound: for any decomposition `C = J ⊔ I_true` with
`J ⟂ I_true` and estimated subspace `Chat` with `Module.finrank ℝ Chat = Module.finrank ℝ C`,
if `Ihat` satisfies `IsIndivSubspaceEst (orthProj Chat) (orthProj Jhat) (finrank Chat) (finrank J)
Ihat`, then `spectralNorm (orthProj I_true - orthProj Ihat) ≤ 2 * spectralNorm (indivResidual
(orthProj J) (orthProj C) (orthProj Jhat) (orthProj Chat))`. -/
theorem indiv_subspace_est_error_general {n : ℕ}
    {C J I_true Chat Jhat Ihat : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hCJ : C = J ⊔ I_true) (hperp : J ⟂ I_true)
    (hr : Module.finrank ℝ Chat = Module.finrank ℝ C)
    (hIhat : IsIndivSubspaceEst (orthProj Chat) (orthProj Jhat)
      (Module.finrank ℝ Chat) (Module.finrank ℝ J) Ihat) :
    Matrix.spectralNorm (orthProj I_true - orthProj Ihat) ≤
      2 * Matrix.spectralNorm
        (indivResidual (orthProj J) (orthProj C) (orthProj Jhat) (orthProj Chat)) := by
  classical
  let PJ := orthProj J; let P := orthProj C; let PJhat := orthProj Jhat; let Phat := orthProj Chat
  have hP_eq : P = PJ + orthProj I_true := by
    dsimp only [P, PJ]; rw [hCJ, orthProj_sup_of_isOrtho hperp]
  have hA_eq : P * (1 - PJ) = orthProj I_true := by
    rw [hP_eq, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_one, orthProj_mul_self J, sub_self,
      zero_add, Matrix.mul_sub, Matrix.mul_one, orthProj_mul_eq_zero hperp.symm, sub_zero]
  have hrC : Module.finrank ℝ C = Module.finrank ℝ J + Module.finrank ℝ I_true := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq J I_true
    rw [← hCJ, hperp.disjoint.eq_bot, finrank_bot, add_zero] at hsup; omega
  set r := Module.finrank ℝ I_true
  have hr_sub : Module.finrank ℝ Chat - Module.finrank ℝ J = r := by omega
  rw [isIndivSubspaceEst_def, hr_sub] at hIhat
  obtain ⟨Uhat, hUhat_basis, hUhat_range⟩ := hIhat
  by_cases hr0 : r = 0
  · have hIhat_bot : Ihat = ⊥ := by
      rw [← hUhat_range]; ext x; simp only [LinearMap.mem_range, Submodule.mem_bot]
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨0, map_zero _⟩⟩
      rw [← hy, show y = 0 by ext i; exact Fin.elim0 (Fin.cast hr0 i), map_zero]
    rw [Submodule.finrank_eq_zero.mp hr0, hIhat_bot, sub_self, Matrix.spectralNorm_zero]
    exact mul_nonneg zero_le_two (Matrix.spectralNorm_nonneg _)
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    let A := P * (1 - PJ); let Ahat := Phat * (1 - PJhat)
    have hA_orth : A = orthProj I_true := hA_eq
    have hA_rank : A.rank = r := by rw [hA_orth, rank_orthProj]
    let bI : OrthonormalBasis (Fin r) ℝ I_true :=
      (stdOrthonormalBasis ℝ I_true).reindex (finCongr rfl)
    let U : Matrix (Fin n) (Fin r) ℝ :=
      Matrix.of fun i j ↦ (bI j : EuclideanSpace ℝ (Fin n)).ofLp i
    have hUorth : U.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff]; ext i j; rw [Matrix.one_apply]
      have hinner : (Uᵀ * U) i j = ⟪bI i, bI j⟫_ℝ := by
        rw [Submodule.coe_inner]
        simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hinner, orthonormal_iff_ite.mp bI.orthonormal]
    have hUrange : LinearMap.range U.toEuclideanLin = I_true := by
      have hcol : ∀ j : Fin r,
          U.toEuclideanLin (EuclideanSpace.single j 1) = (bI j : EuclideanSpace ℝ (Fin n)) :=
        fun j ↦ by ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, U]
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨y, rfl⟩
        rw [show y = ∑ j : Fin r, y.ofLp j • EuclideanSpace.single j (1 : ℝ) by
          ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
        exact Submodule.sum_mem _ fun j _ ↦ by
          rw [map_smul, hcol j]; exact Submodule.smul_mem _ _ (bI j).2
      · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hUorth.rank_eq_card, Fintype.card_fin]
    have hPU : U * Uᵀ = orthProj I_true :=
      (orthProj_eq_mul_transpose_of_range hUorth hUrange).symm
    have hU_basis : Matrix.IsTopLeftSingularBasis A r U :=
      (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hA_rank U).mpr
        ⟨hUorth, by rw [hPU, hA_orth, orthProj_mul_self]⟩
    have hPUhat : Uhat * Uhatᵀ = orthProj Ihat :=
      (orthProj_eq_mul_transpose_of_range hUhat_basis.1 hUhat_range).symm
    have hdk := Matrix.spectralNorm_proj_sub_le_two_mul_div hr_pos hA_rank hU_basis hUhat_basis
    have hA_sv : A.singularValue (r - 1) = 1 := by
      rw [hA_orth]; exact singularValue_orthProj_eq_one I_true (by omega)
    have hdiff_norm : Matrix.spectralNorm (Ahat - A) =
        Matrix.spectralNorm (indivResidual PJ P PJhat Phat) := by
      have htrans : (Ahat - A)ᵀ = -indivResidual PJ P PJhat Phat := by
        dsimp only [A, Ahat, PJ, P, PJhat, Phat]
        simp only [indivResidual_def, deltaMat_def, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.transpose_one, orthProj_transpose]; noncomm_ring
      rw [← Matrix.spectralNorm_transpose (Ahat - A), htrans, Matrix.spectralNorm_neg]
    rw [hPU, hPUhat, hA_sv, div_one, hdiff_norm] at hdk; exact hdk

/-- **Theorem `thm:subspace_est` (view-1 individual subspace estimation error)**:
under `IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂` and exact view-1 rank `finrank C₁hat = finrank C₁`,
for `I₁ = indivSubspace C₁ C₂` and any `IsIndivSubspaceEst (orthProj C₁hat) (orthProj Jhat)
(finrank C₁hat) (finrank J) Ihat₁`,
`spectralNorm (orthProj I₁ - orthProj Ihat₁) ≤ 2 * spectralNorm (indivResidual (orthProj J)
(orthProj C₁) (orthProj Jhat) (orthProj C₁hat))`. -/
theorem indiv_subspace_est_error {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    (C₁hat Jhat Ihat₁ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hr₁ : Module.finrank ℝ C₁hat = Module.finrank ℝ C₁)
    (hIhat₁ : IsIndivSubspaceEst (orthProj C₁hat) (orthProj Jhat)
      (Module.finrank ℝ C₁hat) (Module.finrank ℝ J) Ihat₁) :
    Matrix.spectralNorm (orthProj (indivSubspace C₁ C₂) - orthProj Ihat₁) ≤
      2 * Matrix.spectralNorm
        (indivResidual (orthProj J) (orthProj C₁) (orthProj Jhat) (orthProj C₁hat)) := by
  have hJ : jointSubspace C₁ C₂ = J := jointSubspace_eq_of_isTwoViewDecomp hdec
  rw [isTwoViewDecomp_def] at hdec
  rcases hdec with ⟨hC₁, -, hJN₁O₁, -⟩
  have hI₁ : indivSubspace C₁ C₂ = N₁ ⊔ O₁ := by
    rw [indivSubspace_def, hJ]; exact indivSubspace_eq_of_decomp hC₁ hJN₁O₁
  exact indiv_subspace_est_error_general (hC₁.trans (by rw [hI₁])) (hI₁ ▸ hJN₁O₁) hr₁ hIhat₁

/-- **Theorem `thm:subspace_est` (view-2 individual subspace estimation error)**:
symmetric counterpart of `indiv_subspace_est_error` for view 2 (`I₂ = indivSubspace C₂ C₁`). -/
theorem indiv_subspace_est_error_right {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    (C₂hat Jhat Ihat₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hr₂ : Module.finrank ℝ C₂hat = Module.finrank ℝ C₂)
    (hIhat₂ : IsIndivSubspaceEst (orthProj C₂hat) (orthProj Jhat)
      (Module.finrank ℝ C₂hat) (Module.finrank ℝ J) Ihat₂) :
    Matrix.spectralNorm (orthProj (indivSubspace C₂ C₁) - orthProj Ihat₂) ≤
      2 * Matrix.spectralNorm
        (indivResidual (orthProj J) (orthProj C₂) (orthProj Jhat) (orthProj C₂hat)) := by
  have hJ : jointSubspace C₂ C₁ = J := by
    rw [jointSubspace_def, inf_comm, ← jointSubspace_def]
    exact jointSubspace_eq_of_isTwoViewDecomp hdec
  rw [isTwoViewDecomp_def] at hdec
  rcases hdec with ⟨-, hC₂, -, hJN₂O₂, -⟩
  have hI₂ : indivSubspace C₂ C₁ = N₂ ⊔ O₂ := by
    rw [indivSubspace_def, hJ]; exact indivSubspace_eq_of_decomp hC₂ hJN₂O₂
  exact indiv_subspace_est_error_general (hC₂.trans (by rw [hI₂])) (hI₂ ▸ hJN₂O₂) hr₂ hIhat₂

/-- **Combined Theorem `thm:subspace_est` (sign-repaired)**: under `IsTwoViewDecomp`, separation
`ε₁ < 1 - τ_max - ε₂`, `rJhat = estJointRank Mhat ε₁`, and exact marginal ranks
`finrank C₁hat = finrank C₁`, `finrank C₂hat = finrank C₂`, establishes both the joint subspace
bound and the two individual subspace bounds simultaneously. -/
theorem subspace_est_joint_and_indiv {n : ℕ}
    {C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hdec : IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂)
    (C₁hat C₂hat Jhat Ihat₁ Ihat₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hsep : epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat) <
      1 - Matrix.spectralNorm (orthProj N₁ * orthProj N₂) -
        epsTwo (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))
    (hr₁ : Module.finrank ℝ C₁hat = Module.finrank ℝ C₁)
    (hr₂ : Module.finrank ℝ C₂hat = Module.finrank ℝ C₂)
    (hJhat : IsJointSubspaceEst (symmProdProj (orthProj C₁hat) (orthProj C₂hat))
      (estJointRank (prodProj (orthProj C₁hat) (orthProj C₂hat))
        (epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))) Jhat)
    (hIhat₁ : IsIndivSubspaceEst (orthProj C₁hat) (orthProj Jhat)
      (Module.finrank ℝ C₁hat)
      (estJointRank (prodProj (orthProj C₁hat) (orthProj C₂hat))
        (epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))) Ihat₁)
    (hIhat₂ : IsIndivSubspaceEst (orthProj C₂hat) (orthProj Jhat)
      (Module.finrank ℝ C₂hat)
      (estJointRank (prodProj (orthProj C₁hat) (orthProj C₂hat))
        (epsOne (orthProj C₁) (orthProj C₂) (orthProj C₁hat) (orthProj C₂hat))) Ihat₂) :
    let P₁ := orthProj C₁
    let P₂ := orthProj C₂
    let P₁hat := orthProj C₁hat
    let P₂hat := orthProj C₂hat
    let R_J := jointResidual P₁ P₂ P₁hat P₂hat
    let τ_max := Matrix.spectralNorm (orthProj N₁ * orthProj N₂)
    Module.finrank ℝ Jhat = Module.finrank ℝ J ∧
      Matrix.spectralNorm (orthProj J - orthProj Jhat) ≤
        Matrix.spectralNorm (R_J + R_Jᵀ) / (1 - τ_max) ∧
      Matrix.spectralNorm (orthProj (indivSubspace C₁ C₂) - orthProj Ihat₁) ≤
        2 * Matrix.spectralNorm (indivResidual (orthProj J) P₁ (orthProj Jhat) P₁hat) ∧
      Matrix.spectralNorm (orthProj (indivSubspace C₂ C₁) - orthProj Ihat₂) ≤
        2 * Matrix.spectralNorm (indivResidual (orthProj J) P₂ (orthProj Jhat) P₂hat) := by
  have hrJhat := estJointRank_eq_finrank_joint hdec C₁hat C₂hat hsep
  rw [hrJhat] at hIhat₁ hIhat₂
  obtain ⟨hdim, hJerr⟩ := joint_subspace_est_error hdec C₁hat C₂hat Jhat hsep hJhat
  exact ⟨hdim, hJerr, indiv_subspace_est_error hdec C₁hat Jhat Ihat₁ hr₁ hIhat₁,
    indiv_subspace_est_error_right hdec C₂hat Jhat Ihat₂ hr₂ hIhat₂⟩

end SubspaceEstimation

end Papers.arxiv_2410_19125
