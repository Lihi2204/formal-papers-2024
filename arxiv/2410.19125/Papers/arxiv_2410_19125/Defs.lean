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

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Data.Fintype.Card

/-!
# Definitions for Multi-View Product of Projections Decomposition

Canonical carriers, orthogonal projections, subspace decomposition predicates, perturbation
quantities, subspace estimators, product Marchenko–Pastur edges, evaluation metrics, and
multi-view / Gaussian model definitions for `arXiv:2410.19125v1`.

## Main declarations

* `Papers.«arxiv-2410.19125».orthProj`, `colSubspace`, `colProj`: orthogonal projection matrices
  and column subspaces backed by `Submodule.starProjection` and `Matrix.toEuclideanLin`.
* `Papers.«arxiv-2410.19125».jointSubspace`, `indivSubspace`, `orthIndivSubspace`,
  `nonOrthIndivSubspace`, `IsTwoViewDecomp`: three-part two-view subspace decomposition
  (Section 2.2, Lemma `lemma:identifiability`).
* `Papers.«arxiv-2410.19125».prodProj`, `symmProdProj`, `sumAvgProj`, `deltaMat`, `epsOne`,
  `epsTwo`, `epsOneLiteral`, `epsTwoLiteral`, `estJointRank`, `estJointRankLiteral`,
  `jointResidual`, `jointResidualLiteral`, `indivResidual`: product-of-projections operators,
  perturbation bounds, and residual estimators (Section 3.2).
* `Papers.«arxiv-2410.19125».IsJointSubspaceEst`, `IsIndivSubspaceEst`: spectral subspace
  estimator predicates (Eq. `(eqn:estimated_subspaces)` and Section 3.3).
* `Papers.«arxiv-2410.19125».productMpLowerEdge`, `productMpUpperEdge`, `productMpDensity`,
  `subspaceTPP`, `subspaceFDP`, `subspaceFScore`: random matrix noise bounds (`eqn:noise_bound`)
  and subspace F-score metrics (`eqn:fdr`).
* `Papers.«arxiv-2410.19125».IsMultiViewDecomp`, `multiViewSymmProdProj`,
  `multiViewFactor`, `multiViewIndivResidualLiteral`: multi-view definitions (Appendix A.5).
* `Papers.«arxiv-2410.19125».HasIIDGaussianEntries`, `HasIIDGaussianVarEntries`,
  `SignalToNoiseCondition`: Gaussian noise and SNR assumptions (Section 3.3).

## Source correspondence

* `paper_arxiv_R1.tex` (Sections 2–5),
  `supplement1_technical_details_v0_arxiv_R1.tex` (Appendix A).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2410_19125

private theorem mul_toEuclideanLin_eq {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  exact congrFun (Matrix.one_mulVec x.ofLp) i

section OrthogonalProjectionBridge

variable {n : ℕ}

/-- The matrix in the standard basis of `EuclideanSpace ℝ (Fin n)` representing the orthogonal
projection `S.starProjection` onto a submodule `S`. -/
def orthProj (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (S.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n))

theorem orthProj_def (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    orthProj S = Matrix.toEuclideanLin.symm (S.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) := by rfl

@[simp]
theorem toEuclideanLin_orthProj (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (orthProj S).toEuclideanLin = (S.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem toEuclideanCLM_orthProj (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    LinearMap.toContinuousLinearMap (orthProj S).toEuclideanLin = S.starProjection := by
  ext x
  simp

/-- The column space of `A : Matrix (Fin n) (Fin p) ℝ` inside `EuclideanSpace ℝ (Fin n)`. -/
def colSubspace {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range A.toEuclideanLin

theorem colSubspace_def {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    colSubspace A = LinearMap.range A.toEuclideanLin := by rfl

/-- The orthogonal projection matrix onto the column space of `A`. -/
def colProj {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  orthProj (colSubspace A)

theorem colProj_def {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    colProj A = orthProj (colSubspace A) := by rfl

@[simp]
theorem orthProj_transpose (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (orthProj S)ᵀ = orthProj S := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  refine ext_inner_left ℝ fun y ↦ ?_
  have hsymm : (orthProj S).toEuclideanLin.IsSymmetric := by
    rw [toEuclideanLin_orthProj]
    exact S.starProjection_isSymmetric
  have hconj : (orthProj S)ᵀ = (orthProj S)ᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  calc ⟪y, (orthProj S)ᵀ.toEuclideanLin x⟫_ℝ
      = ⟪(orthProj S).toEuclideanLin y, x⟫_ℝ := by
          rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            LinearMap.adjoint_inner_right]
    _ = ⟪y, (orthProj S).toEuclideanLin x⟫_ℝ := hsymm y x

@[simp]
theorem orthProj_mul_self (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    orthProj S * orthProj S = orthProj S := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)]

@[simp]
theorem orthProj_orthogonal (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    orthProj Sᗮ = 1 - orthProj S := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_orthProj, toEuclideanLin_orthProj,
    one_toEuclideanLin_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_orthogonal_val]

@[simp]
theorem orthProj_bot : orthProj (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = 0 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  simp

@[simp]
theorem orthProj_top : orthProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) = 1 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [toEuclideanLin_orthProj, one_toEuclideanLin_apply, ContinuousLinearMap.coe_coe,
    Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]

theorem orthProj_mul_eq_zero_iff (S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    orthProj S * orthProj T = 0 ↔ S ⟂ T := by
  constructor
  · intro h
    rw [← Submodule.starProjection_comp_starProjection_eq_zero_iff]
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.toEuclideanLin x) h
    rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj, toEuclideanLin_orthProj, map_zero,
      LinearMap.zero_apply] at hx
    exact hx
  · intro h
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj, toEuclideanLin_orthProj, map_zero,
      LinearMap.zero_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
    have hcomp := congrArg (fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ f x)
      (Submodule.starProjection_comp_starProjection_eq_zero_iff.mpr h)
    exact hcomp

theorem orthProj_sup_of_isOrtho {S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : S ⟂ T) :
    orthProj (S ⊔ T) = orthProj S + orthProj T := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [map_add, LinearMap.add_apply, toEuclideanLin_orthProj, toEuclideanLin_orthProj,
    toEuclideanLin_orthProj]
  have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := S ⊔ T) x
  have hS : S ≤ S ⊔ T := le_sup_left
  have hT : T ≤ S ⊔ T := le_sup_right
  have hST : ∀ y ∈ S ⊔ T,
      ((S ⊔ T).starProjection y : EuclideanSpace ℝ (Fin n)) =
        S.starProjection y + T.starProjection y := by
    intro y hy
    rw [Submodule.starProjection_eq_self_iff.mpr hy]
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
    have hs0 : T.starProjection s = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff T).mpr (h hs)
    have ht0 : S.starProjection t = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff S).mpr (h.symm ht)
    simp [map_add, Submodule.starProjection_eq_self_iff.mpr hs,
      Submodule.starProjection_eq_self_iff.mpr ht, hs0, ht0]
  have h0 : ∀ z ∈ (S ⊔ T)ᗮ,
      (S.starProjection z : EuclideanSpace ℝ (Fin n)) + T.starProjection z = 0 := fun z hz ↦ by
    have hzS : z ∈ Sᗮ := Submodule.orthogonal_le hS hz
    have hzT : z ∈ Tᗮ := Submodule.orthogonal_le hT hz
    rw [(Submodule.starProjection_apply_eq_zero_iff S).mpr hzS,
      (Submodule.starProjection_apply_eq_zero_iff T).mpr hzT, add_zero]
  change ((S ⊔ T).starProjection x : EuclideanSpace ℝ (Fin n)) =
    S.starProjection x + T.starProjection x
  have hsum := hST _ ((S ⊔ T).starProjection_apply_mem x)
  rw [Submodule.starProjection_eq_self_iff.mpr ((S ⊔ T).starProjection_apply_mem x)] at hsum
  have hzero := h0 _ ((S ⊔ T)ᗮ.starProjection_apply_mem x)
  conv_rhs => rw [← h1, map_add, map_add]
  rw [add_add_add_comm, ← hsum, hzero, add_zero]

theorem spectralNorm_orthProj_le_one (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix.spectralNorm (orthProj S) ≤ 1 := by
  rw [Matrix.spectralNorm_def, toEuclideanCLM_orthProj]
  exact Submodule.starProjection_norm_le S

theorem spectralNorm_orthProj_sub (S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Matrix.spectralNorm (orthProj S - orthProj T) = S.projectionGap T := by
  rw [Matrix.spectralNorm_def, map_sub, map_sub, toEuclideanCLM_orthProj, toEuclideanCLM_orthProj,
    Submodule.projectionGap_def]

theorem rank_orthProj (S : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (orthProj S).rank = Module.finrank ℝ S := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, toEuclideanLin_orthProj]
  have hrange : LinearMap.range (S.starProjection : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) = S := by
    ext x
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ S.starProjection_apply_mem y,
      fun hx ↦ ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩⟩
  rw [hrange]

theorem rank_colProj {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) :
    (colProj A).rank = A.rank := by
  rw [colProj_def, rank_orthProj, colSubspace_def, ← Matrix.rank_eq_finrank_range_toEuclideanLin]

theorem orthProj_eq_mul_transpose_of_range {r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) {S : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hS : LinearMap.range U.toEuclideanLin = S) :
    orthProj S = U * Uᵀ := by
  subst hS
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.toContinuousLinearMap.injective
  rw [toEuclideanCLM_orthProj, hU.toEuclideanLin_mul_transpose_eq_starProjection]

theorem orthProj_mul_eq_self_of_le {S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : S ≤ T) :
    orthProj T * orthProj S = orthProj S := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [mul_toEuclideanLin_eq, toEuclideanLin_orthProj, toEuclideanLin_orthProj]
  exact Submodule.starProjection_eq_self_iff.mpr (h (S.starProjection_apply_mem x))

theorem orthProj_mul_eq_self_right_of_le {S T : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (h : S ≤ T) : orthProj S * orthProj T = orthProj S := by
  have ht := congrArg Matrix.transpose (orthProj_mul_eq_self_of_le h)
  simpa only [Matrix.transpose_mul, orthProj_transpose] using ht

end OrthogonalProjectionBridge

section ModelDefinitions

variable {n : ℕ}

/-- Canonical joint subspace `𝒥 = C₁ ⊓ C₂`. -/
def jointSubspace (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  C₁ ⊓ C₂

theorem jointSubspace_def (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    jointSubspace C₁ C₂ = C₁ ⊓ C₂ := by rfl

/-- Canonical individual subspace `ℐ₁ = C₁ ⊓ (C₁ ⊓ C₂)ᗮ`. -/
def indivSubspace (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  C₁ ⊓ (jointSubspace C₁ C₂)ᗮ

theorem indivSubspace_def (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    indivSubspace C₁ C₂ = C₁ ⊓ (jointSubspace C₁ C₂)ᗮ := by rfl

/-- Canonical orthogonal individual subspace `𝒪₁ = ℐ₁ ⊓ ℐ₂ᗮ`. -/
def orthIndivSubspace (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  indivSubspace C₁ C₂ ⊓ (indivSubspace C₂ C₁)ᗮ

theorem orthIndivSubspace_def (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    orthIndivSubspace C₁ C₂ = indivSubspace C₁ C₂ ⊓ (indivSubspace C₂ C₁)ᗮ := by rfl

/-- Canonical non-orthogonal individual subspace `𝒩₁ = ℐ₁ ⊓ 𝒪₁ᗮ`. -/
def nonOrthIndivSubspace (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  indivSubspace C₁ C₂ ⊓ (orthIndivSubspace C₁ C₂)ᗮ

theorem nonOrthIndivSubspace_def (C₁ C₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    nonOrthIndivSubspace C₁ C₂ =
      indivSubspace C₁ C₂ ⊓ (orthIndivSubspace C₁ C₂)ᗮ := by rfl

/-- Three-part identifiability predicate from Lemma `lemma:identifiability`:
`C₁ = J ⊕ N₁ ⊕ O₁`, `C₂ = J ⊕ N₂ ⊕ O₂`, `J ⟂ I_k`, `N_k ⟂ O_l`, `O₁ ⟂ O₂`,
`N₁ ⊓ N₂ = ⊥`, and `N₁.maxPrincipalAngle N₂ < π / 2`. -/
def IsTwoViewDecomp (C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  C₁ = J ⊔ (N₁ ⊔ O₁) ∧
  C₂ = J ⊔ (N₂ ⊔ O₂) ∧
  J ⟂ (N₁ ⊔ O₁) ∧
  J ⟂ (N₂ ⊔ O₂) ∧
  N₁ ⟂ O₁ ∧ N₁ ⟂ O₂ ∧ N₂ ⟂ O₁ ∧ N₂ ⟂ O₂ ∧
  O₁ ⟂ O₂ ∧
  N₁ ⊓ N₂ = ⊥ ∧
  N₁.maxPrincipalAngle N₂ < Real.pi / 2

theorem isTwoViewDecomp_def (C₁ C₂ J N₁ N₂ O₁ O₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsTwoViewDecomp C₁ C₂ J N₁ N₂ O₁ O₂ ↔
      C₁ = J ⊔ (N₁ ⊔ O₁) ∧
      C₂ = J ⊔ (N₂ ⊔ O₂) ∧
      J ⟂ (N₁ ⊔ O₁) ∧
      J ⟂ (N₂ ⊔ O₂) ∧
      N₁ ⟂ O₁ ∧ N₁ ⟂ O₂ ∧ N₂ ⟂ O₁ ∧ N₂ ⟂ O₂ ∧
      O₁ ⟂ O₂ ∧
      N₁ ⊓ N₂ = ⊥ ∧
      N₁.maxPrincipalAngle N₂ < Real.pi / 2 := Iff.rfl

/-- Product of two projection matrices `P₁ * P₂`. -/
def prodProj (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P₁ * P₂

theorem prodProj_def (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) :
    prodProj P₁ P₂ = P₁ * P₂ := by rfl

/-- Symmetrized product of projections `S = (1 / 2) • (P₁ P₂ + P₂ P₁)`. -/
def symmProdProj (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (P₁ * P₂ + P₂ * P₁)

theorem symmProdProj_def (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) :
    symmProdProj P₁ P₂ = (1 / 2 : ℝ) • (P₁ * P₂ + P₂ * P₁) := by rfl

/-- Average of two projection matrices `S_sum = (1 / 2) • (P₁ + P₂)` from AJIVE (Appendix A.6). -/
def sumAvgProj (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (P₁ + P₂)

theorem sumAvgProj_def (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) :
    sumAvgProj P₁ P₂ = (1 / 2 : ℝ) • (P₁ + P₂) := by rfl

/-- Projection difference `Δ = P - Phat`. -/
def deltaMat (P Phat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P - Phat

theorem deltaMat_def (P Phat : Matrix (Fin n) (Fin n) ℝ) :
    deltaMat P Phat = P - Phat := by rfl

/-- Sign-repaired joint-signal perturbation `ε₁ = ‖P₁ (Δ₁ + Δ₂ - Δ₁ Δ₂) P₂‖₂`, matching
`P₁ (Phat₁ Phat₂ - P₁ P₂) P₂` with `Δ_k = P_k - Phat_k`. -/
def epsOne (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let Δ₁ := deltaMat P₁ P₁hat
  let Δ₂ := deltaMat P₂ P₂hat
  Matrix.spectralNorm (P₁ * (Δ₁ + Δ₂ - Δ₁ * Δ₂) * P₂)

theorem epsOne_def (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    epsOne P₁ P₂ P₁hat P₂hat =
      Matrix.spectralNorm (P₁ * (deltaMat P₁ P₁hat + deltaMat P₂ P₂hat -
        deltaMat P₁ P₁hat * deltaMat P₂ P₂hat) * P₂) := by rfl

/-- Literal-TeX `ε₁` with `+ Δ₁ Δ₂`. -/
def epsOneLiteral (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let Δ₁ := deltaMat P₁ P₁hat
  let Δ₂ := deltaMat P₂ P₂hat
  Matrix.spectralNorm (P₁ * (Δ₁ + Δ₂ + Δ₁ * Δ₂) * P₂)

theorem epsOneLiteral_def (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    epsOneLiteral P₁ P₂ P₁hat P₂hat =
      Matrix.spectralNorm (P₁ * (deltaMat P₁ P₁hat + deltaMat P₂ P₂hat +
        deltaMat P₁ P₁hat * deltaMat P₂ P₂hat) * P₂) := by rfl

/-- Sign-repaired null-space perturbation `ε₂ = ‖P₁ Δ₂ + Δ₁ P₂ - Δ₁ Δ₂‖₂ = ‖M - Mhat‖₂`. -/
def epsTwo (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let Δ₁ := deltaMat P₁ P₁hat
  let Δ₂ := deltaMat P₂ P₂hat
  Matrix.spectralNorm (P₁ * Δ₂ + Δ₁ * P₂ - Δ₁ * Δ₂)

theorem epsTwo_def (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    epsTwo P₁ P₂ P₁hat P₂hat =
      Matrix.spectralNorm (P₁ * deltaMat P₂ P₂hat + deltaMat P₁ P₁hat * P₂ -
        deltaMat P₁ P₁hat * deltaMat P₂ P₂hat) := by rfl

/-- Literal-TeX `ε₂` with `+ Δ₁ Δ₂`. -/
def epsTwoLiteral (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  let Δ₁ := deltaMat P₁ P₁hat
  let Δ₂ := deltaMat P₂ P₂hat
  Matrix.spectralNorm (P₁ * Δ₂ + Δ₁ * P₂ + Δ₁ * Δ₂)

theorem epsTwoLiteral_def (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    epsTwoLiteral P₁ P₂ P₁hat P₂hat =
      Matrix.spectralNorm (P₁ * deltaMat P₂ P₂hat + deltaMat P₁ P₁hat * P₂ +
        deltaMat P₁ P₁hat * deltaMat P₂ P₂hat) := by rfl

/-- Sign-repaired joint residual matrix `R_𝒥 = P₁ Δ₂ + Δ₁ P₂ - Δ₁ Δ₂`. -/
def jointResidual (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let Δ₁ := deltaMat P₁ P₁hat
  let Δ₂ := deltaMat P₂ P₂hat
  P₁ * Δ₂ + Δ₁ * P₂ - Δ₁ * Δ₂

theorem jointResidual_def (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    jointResidual P₁ P₂ P₁hat P₂hat =
      P₁ * deltaMat P₂ P₂hat + deltaMat P₁ P₁hat * P₂ -
        deltaMat P₁ P₁hat * deltaMat P₂ P₂hat := by rfl

/-- Literal-TeX `R_𝒥` with `+ Δ₁ Δ₂`. -/
def jointResidualLiteral (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let Δ₁ := deltaMat P₁ P₁hat
  let Δ₂ := deltaMat P₂ P₂hat
  P₁ * Δ₂ + Δ₁ * P₂ + Δ₁ * Δ₂

theorem jointResidualLiteral_def (P₁ P₂ P₁hat P₂hat : Matrix (Fin n) (Fin n) ℝ) :
    jointResidualLiteral P₁ P₂ P₁hat P₂hat =
      P₁ * deltaMat P₂ P₂hat + deltaMat P₁ P₁hat * P₂ +
        deltaMat P₁ P₁hat * deltaMat P₂ P₂hat := by rfl

/-- Individual residual matrix `R_{ℐ_k} = P_{𝒥ᗮ} Δ_k - Δ_𝒥 P_{col(X_k)} + Δ_𝒥 Δ_k`. -/
def indivResidual (PJ P PJhat Phat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let ΔJ := deltaMat PJ PJhat
  let Δ := deltaMat P Phat
  (1 - PJ) * Δ - ΔJ * P + ΔJ * Δ

theorem indivResidual_def (PJ P PJhat Phat : Matrix (Fin n) (Fin n) ℝ) :
    indivResidual PJ P PJhat Phat =
      (1 - PJ) * deltaMat P Phat - deltaMat PJ PJhat * P +
        deltaMat PJ PJhat * deltaMat P Phat := by rfl

/-- Estimated joint rank counting singular values `≥ 1 - ε₁` (handles `ε₁ = 0`). -/
def estJointRank (Mhat : Matrix (Fin n) (Fin n) ℝ) (ε₁ : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ 1 - ε₁ ≤ Mhat.singularValue i).card

theorem estJointRank_def (Mhat : Matrix (Fin n) (Fin n) ℝ) (ε₁ : ℝ) :
    estJointRank Mhat ε₁ =
      (Finset.univ.filter fun i : Fin n ↦ 1 - ε₁ ≤ Mhat.singularValue i).card := by rfl

/-- Literal-TeX estimated joint rank counting singular values strictly `> 1 - ε₁`. -/
def estJointRankLiteral (Mhat : Matrix (Fin n) (Fin n) ℝ) (ε₁ : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ 1 - ε₁ < Mhat.singularValue i).card

theorem estJointRankLiteral_def (Mhat : Matrix (Fin n) (Fin n) ℝ) (ε₁ : ℝ) :
    estJointRankLiteral Mhat ε₁ =
      (Finset.univ.filter fun i : Fin n ↦ 1 - ε₁ < Mhat.singularValue i).card := by rfl

/-- `Jhat` is a valid top-`rJhat` singular-vector joint subspace estimate from Eq.
`(eqn:estimated_subspaces)`: there exists a top-`rJhat` left singular basis `U` of `Shat`
whose column space is `Jhat`. -/
def IsJointSubspaceEst (Shat : Matrix (Fin n) (Fin n) ℝ) (rJhat : ℕ)
    (Jhat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ U : Matrix (Fin n) (Fin rJhat) ℝ,
    Matrix.IsTopLeftSingularBasis Shat rJhat U ∧ LinearMap.range U.toEuclideanLin = Jhat

theorem isJointSubspaceEst_def (Shat : Matrix (Fin n) (Fin n) ℝ) (rJhat : ℕ)
    (Jhat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsJointSubspaceEst Shat rJhat Jhat ↔
      ∃ U : Matrix (Fin n) (Fin rJhat) ℝ,
        Matrix.IsTopLeftSingularBasis Shat rJhat U ∧ LinearMap.range U.toEuclideanLin = Jhat :=
  Iff.rfl

/-- `Ihat` is a valid individual subspace estimate from Eq. `(eqn:estimated_subspaces)`:
the span of the top `rhat - rJhat` left singular vectors of `Phat * (1 - PJhat)`. -/
def IsIndivSubspaceEst (Phat PJhat : Matrix (Fin n) (Fin n) ℝ) (rhat rJhat : ℕ)
    (Ihat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ U : Matrix (Fin n) (Fin (rhat - rJhat)) ℝ,
    Matrix.IsTopLeftSingularBasis (Phat * (1 - PJhat)) (rhat - rJhat) U ∧
      LinearMap.range U.toEuclideanLin = Ihat

theorem isIndivSubspaceEst_def (Phat PJhat : Matrix (Fin n) (Fin n) ℝ) (rhat rJhat : ℕ)
    (Ihat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsIndivSubspaceEst Phat PJhat rhat rJhat Ihat ↔
      ∃ U : Matrix (Fin n) (Fin (rhat - rJhat)) ℝ,
        Matrix.IsTopLeftSingularBasis (Phat * (1 - PJhat)) (rhat - rJhat) U ∧
          LinearMap.range U.toEuclideanLin = Ihat := Iff.rfl

end ModelDefinitions

section MetricsAndRMT

/-- Lower spectral edge `λ_-` of the product of two random Haar projections with aspect ratios
`q₁, q₂` (`Eq. (eqn:noise_bound)`). -/
def productMpLowerEdge (q₁ q₂ : ℝ) : ℝ :=
  q₁ + q₂ - 2 * q₁ * q₂ - 2 * Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂))

theorem productMpLowerEdge_def (q₁ q₂ : ℝ) :
    productMpLowerEdge q₁ q₂ =
      q₁ + q₂ - 2 * q₁ * q₂ - 2 * Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂)) := by rfl

/-- Upper spectral edge `λ_+` of the product of two random Haar projections with aspect ratios
`q₁, q₂` (`Eq. (eqn:noise_bound)`). -/
def productMpUpperEdge (q₁ q₂ : ℝ) : ℝ :=
  q₁ + q₂ - 2 * q₁ * q₂ + 2 * Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂))

theorem productMpUpperEdge_def (q₁ q₂ : ℝ) :
    productMpUpperEdge q₁ q₂ =
      q₁ + q₂ - 2 * q₁ * q₂ + 2 * Real.sqrt (q₁ * q₂ * (1 - q₁) * (1 - q₂)) := by rfl

/-- Continuous bulk density `f(λ)` of squared singular values of `P_1 P_2`
(`Eq. (eqn:noise_bound)`). -/
def productMpDensity (q₁ q₂ t : ℝ) : ℝ :=
  Real.sqrt ((productMpUpperEdge q₁ q₂ - t) * (t - productMpLowerEdge q₁ q₂)) /
    (2 * Real.pi * t * (1 - t))

theorem productMpDensity_def (q₁ q₂ t : ℝ) :
    productMpDensity q₁ q₂ t =
      Real.sqrt ((productMpUpperEdge q₁ q₂ - t) * (t - productMpLowerEdge q₁ q₂)) /
        (2 * Real.pi * t * (1 - t)) := by rfl

/-- Subspace true positive proportion `TPP = tr(P_{Shat} P_S) / dim(S)` (`Eq. (eqn:fdr)`). -/
def subspaceTPP {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (orthProj Shat * orthProj S).trace / Module.finrank ℝ S

theorem subspaceTPP_def {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceTPP S Shat =
      (orthProj Shat * orthProj S).trace / Module.finrank ℝ S := by rfl

/-- Subspace false discovery proportion `FDP = tr((I - P_S) P_{Shat}) / dim(Shat)`
(`Eq. (eqn:fdr)`). -/
def subspaceFDP {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ((1 - orthProj S) * orthProj Shat).trace / Module.finrank ℝ Shat

theorem subspaceFDP_def {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceFDP S Shat =
      ((1 - orthProj S) * orthProj Shat).trace / Module.finrank ℝ Shat := by rfl

/-- Subspace F-score `2 * (1 - FDP) * TPP / (1 - FDP + TPP)` (`Eq. (eqn:fdr)`). -/
def subspaceFScore {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  let tpp := subspaceTPP S Shat
  let fdp := subspaceFDP S Shat
  2 * ((1 - fdp) * tpp) / (1 - fdp + tpp)

theorem subspaceFScore_def {n : ℕ} (S Shat : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceFScore S Shat =
      2 * ((1 - subspaceFDP S Shat) * subspaceTPP S Shat) /
        (1 - subspaceFDP S Shat + subspaceTPP S Shat) := by rfl

end MetricsAndRMT

section MultiViewAndGaussian

/-- Multi-view identifiability predicate for `K` views (Lemma `lemma:identifiability-multiview`):
`C k = J ⊔ I k`, `J ⟂ I k`, and `⨅ k, I k = ⊥`. -/
def IsMultiViewDecomp {n K : ℕ} (C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (J : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (I : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ k, C k = J ⊔ I k) ∧ (∀ k, J ⟂ I k) ∧ (⨅ k, I k) = ⊥

theorem isMultiViewDecomp_def {n K : ℕ}
    (C : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (J : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (I : Fin K → Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsMultiViewDecomp C J I ↔
      (∀ k, C k = J ⊔ I k) ∧ (∀ k, J ⟂ I k) ∧ (⨅ k, I k) = ⊥ := Iff.rfl

/-- Multi-view symmetrized product of projections
`(1 / K!) • ∑_{π ∈ Perm(Fin K)} ∏_{j} P_{π j}` (`Appendix A.5`). -/
def multiViewSymmProdProj {n K : ℕ} (P : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((Nat.factorial K : ℝ)⁻¹) •
    ∑ π : Equiv.Perm (Fin K), (List.ofFn fun j : Fin K ↦ P (π j)).prod

theorem multiViewSymmProdProj_def {n K : ℕ} (P : Fin K → Matrix (Fin n) (Fin n) ℝ) :
    multiViewSymmProdProj P =
      ((Nat.factorial K : ℝ)⁻¹) •
        ∑ π : Equiv.Perm (Fin K), (List.ofFn fun j : Fin K ↦ P (π j)).prod := by rfl

/-- Selection factor `W_k(S) = if k ∈ S then P_k else Δ_k`
(`Theorem thm:subspace_est_multiview`). -/
def multiViewFactor {n K : ℕ} (P Δ : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin K)) (k : Fin K) : Matrix (Fin n) (Fin n) ℝ :=
  if k ∈ S then P k else Δ k

theorem multiViewFactor_def {n K : ℕ} (P Δ : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin K)) (k : Fin K) :
    multiViewFactor P Δ S k = if k ∈ S then P k else Δ k := by rfl

/-- Literal-TeX multi-view `R_{ℐ_k} = P_𝒥 Δ_k - Δ_𝒥 P_{col(X_k)} + Δ_𝒥 Δ_k` (uses `PJ` instead
of `1 - PJ`). -/
def multiViewIndivResidualLiteral {n : ℕ} (PJ P PJhat Phat : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let ΔJ := deltaMat PJ PJhat
  let Δ := deltaMat P Phat
  PJ * Δ - ΔJ * P + ΔJ * Δ

theorem multiViewIndivResidualLiteral_def {n : ℕ}
    (PJ P PJhat Phat : Matrix (Fin n) (Fin n) ℝ) :
    multiViewIndivResidualLiteral PJ P PJhat Phat =
      PJ * deltaMat P Phat - deltaMat PJ PJhat * P +
        deltaMat PJ PJhat * deltaMat P Phat := by rfl

/-- A random `m × n` matrix `Z` has i.i.d. zero-mean Gaussian entries with standard deviation `δ`
(variance `δ^2`) under probability measure `μ` if its entries are mutually independent and each
entry has law `gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩`. -/
def HasIIDGaussianEntries {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) : Prop :=
  ProbabilityTheory.iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) μ ∧
    ∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ Z ω i j)
      (ProbabilityTheory.gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩) μ

theorem hasIIDGaussianEntries_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → Matrix (Fin m) (Fin n) ℝ) (δ : ℝ) :
    HasIIDGaussianEntries μ Z δ ↔
      ProbabilityTheory.iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) μ ∧
        ∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ Z ω i j)
          (ProbabilityTheory.gaussianReal 0 ⟨δ ^ 2, sq_nonneg δ⟩) μ := Iff.rfl

/-- Literal-TeX Gaussian noise with variance `τ` (`HasIIDGaussianVarEntries` with `τ ≥ 0`). -/
def HasIIDGaussianVarEntries {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → Matrix (Fin m) (Fin n) ℝ) (τ : NNReal) : Prop :=
  ProbabilityTheory.iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) μ ∧
    ∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ Z ω i j)
      (ProbabilityTheory.gaussianReal 0 τ) μ

theorem hasIIDGaussianVarEntries_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (μ : MeasureTheory.Measure Ω) (Z : Ω → Matrix (Fin m) (Fin n) ℝ) (τ : NNReal) :
    HasIIDGaussianVarEntries μ Z τ ↔
      ProbabilityTheory.iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ Z ω p.1 p.2) μ ∧
        ∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ Z ω i j)
          (ProbabilityTheory.gaussianReal 0 τ) μ := Iff.rfl

/-- Signal-to-noise ratio condition `σ_{r - 1}(X) ≥ C * δ * (√n + √p)` (0-indexed smallest
nonzero singular value, Assumption `a:signal_noise_ratio`). -/
def SignalToNoiseCondition {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (δ C : ℝ) : Prop :=
  1 ≤ X.rank ∧ C * δ * (Real.sqrt n + Real.sqrt p) ≤ X.singularValue (X.rank - 1)

theorem signalToNoiseCondition_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (δ C : ℝ) :
    SignalToNoiseCondition X δ C ↔
      1 ≤ X.rank ∧ C * δ * (Real.sqrt n + Real.sqrt p) ≤ X.singularValue (X.rank - 1) :=
  Iff.rfl

end MultiViewAndGaussian

end Papers.arxiv_2410_19125
