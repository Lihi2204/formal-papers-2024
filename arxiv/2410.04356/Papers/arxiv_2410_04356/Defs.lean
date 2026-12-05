module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.Frobenius
public import PaperLib.LinearAlgebra.TensorProduct.OuterProduct
public import PaperLib.LinearAlgebra.TensorProduct.PatternKronecker
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Models, Subspace Bases, and Composite Penalties for Categorical Association Learning

This module defines the canonical mathematical objects, subspace decomposition bases, negative
log-likelihood objectives, and block-structured regularization penalties for multivariate
categorical response regression (`arXiv:2410.04356v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2410.04356».colMajorKron`, `Papers.«arxiv-2410.04356».vecJ`,
  `Papers.«arxiv-2410.04356».tensorIsoJ`: column-major multi-mode Kronecker products, array
  vectorization, and tensor-product coordinate isomorphism.
* `Papers.«arxiv-2410.04356».IsContrastBasis`, `Papers.«arxiv-2410.04356».helmertContrast`,
  `Papers.«arxiv-2410.04356».assocOrderSpace`, `Papers.«arxiv-2410.04356».assocSpace`,
  `Papers.«arxiv-2410.04356».interactionParamCount`, `Papers.«arxiv-2410.04356».orderParamCount`,
  `Papers.«arxiv-2410.04356».interactionFactor`, `Papers.«arxiv-2410.04356».interactionBasis`,
  `Papers.«arxiv-2410.04356».stackedBasis`, `Papers.«arxiv-2410.04356».betaSlice`,
  `Papers.«arxiv-2410.04356».stackBeta`, `Papers.«arxiv-2410.04356».modelSubspace`,
  `Papers.«arxiv-2410.04356».firstRefContrast`, `Papers.«arxiv-2410.04356».lastRefContrast`,
  `Papers.«arxiv-2410.04356».cornerInteractionFactor`,
  `Papers.«arxiv-2410.04356».cornerInteractionBasis`: contrast bases, interaction index spaces,
  orthogonal subspace bases, and corner-point log-linear bases.
* `Papers.«arxiv-2410.04356».softmaxProb`, `Papers.«arxiv-2410.04356».poissonMean`,
  `Papers.«arxiv-2410.04356».multinomialUnitLoss`, `Papers.«arxiv-2410.04356».poissonUnitLoss`,
  `Papers.«arxiv-2410.04356».multinomialLoss`, `Papers.«arxiv-2410.04356».poissonLoss`,
  `Papers.«arxiv-2410.04356».reparamMultinomialLoss`,
  `Papers.«arxiv-2410.04356».reparamPoissonLoss`,
  `Papers.«arxiv-2410.04356».identifiabilitySubspace`,
  `Papers.«arxiv-2410.04356».identifiabilityProj`: multinomial and Poisson regression likelihoods
  and zero-sum identifiability projection.
* `Papers.«arxiv-2410.04356».predSubvec`, `Papers.«arxiv-2410.04356».colBlock`,
  `Papers.«arxiv-2410.04356».groupLassoPenalty`,
  `Papers.«arxiv-2410.04356».reparamGroupLassoPenalty`,
  `Papers.«arxiv-2410.04356».IsHierarchicalSpace`,
  `Papers.«arxiv-2410.04356».hierarchicalHypothesisSpace`,
  `Papers.«arxiv-2410.04356».overlapGroupLassoPenalty`,
  `Papers.«arxiv-2410.04356».reparamOverlapPenalty`: predictor block partitions, group lasso,
  hierarchical spaces, and overlapping group lasso penalties.

## Source correspondence

Corresponds to `arXivDraft_main.tex` (`arXiv:2410.04356v1`):
* `\label{sec:2subspace_learning}`, `\label{def:vec_J}`, `\label{lem:isomorphism_T}`:
  `colMajorKron`, `vecJ`, `tensorIsoJ`.
* `\label{sec:Subspace_Decomposition}`, `\label{def:H_k}`, `\label{def:H_k_prime}`:
  `IsContrastBasis`, `helmertContrast`, `assocOrderSpace`, `assocSpace`,
  `interactionParamCount`, `orderParamCount`, `interactionFactor`, `interactionBasis`,
  `stackedBasis`, `betaSlice`, `stackBeta`, `modelSubspace`, `firstRefContrast`,
  `lastRefContrast`, `cornerInteractionFactor`, `cornerInteractionBasis`.
* `\label{def:multinomial_prob}`, `\label{def:poisson_mean}`, `\label{equ:Multivariate_loss}`,
  `\label{equ:Poisson_loss}`, `\label{sec:pen_L_E}`:
  `softmaxProb`, `poissonMean`, `multinomialUnitLoss`, `poissonUnitLoss`, `multinomialLoss`,
  `poissonLoss`, `reparamMultinomialLoss`, `reparamPoissonLoss`, `identifiabilitySubspace`,
  `identifiabilityProj`.
* `\label{def:beta_GL}`, `\label{equ:Phi_def}`, `\label{def:beta_local}`,
  `\label{equ:Hierarchical_hypotheses_space}`, `\label{def:beta_OGL}`, `\label{def:theta_OGL}`:
  `predSubvec`, `colBlock`, `groupLassoPenalty`, `reparamGroupLassoPenalty`,
  `IsHierarchicalSpace`, `hierarchicalHypothesisSpace`, `overlapGroupLassoPenalty`,
  `reparamOverlapPenalty`.
-/

public section

namespace Papers.arxiv_2410_04356

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Kronecker BigOperators TensorProduct

/-! ### 1. Multi-way category vectorization, column-major Kronecker, and tensor isomorphism -/

section ColMajorAndTensor

section Kron
variable {R : Type*} [CommSemiring R] {q : ℕ} {L M N : Fin q → ℕ}

/-- Column-major multi-mode Kronecker product of matrices `A k : Matrix (Fin (M k)) (Fin (N k)) R`
over `k : Fin q`, reindexing `Matrix.modeKronOp A` along `Matrix.colMajorEquiv`. -/
def colMajorKron (A : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) R) :
    Matrix (Fin (∏ k, M k)) (Fin (∏ k, N k)) R :=
  Matrix.reindex (Matrix.colMajorEquiv M) (Matrix.colMajorEquiv N) (Matrix.modeKronOp A)
theorem colMajorKron_def (A : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) R) :
    colMajorKron A =
      Matrix.reindex (Matrix.colMajorEquiv M) (Matrix.colMajorEquiv N) (Matrix.modeKronOp A) := by
  rfl
@[simp, grind =] theorem colMajorKron_apply (A : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) R)
    (r : Fin (∏ k, M k)) (c : Fin (∏ k, N k)) :
    colMajorKron A r c =
      ∏ k : Fin q, A k ((Matrix.colMajorEquiv M).symm r k) ((Matrix.colMajorEquiv N).symm c k) := by
  simp [colMajorKron_def]
@[grind =] theorem colMajorKron_colMajorEquiv (A : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) R)
    (i : (k : Fin q) → Fin (M k)) (j : (k : Fin q) → Fin (N k)) :
    colMajorKron A (Matrix.colMajorEquiv M i) (Matrix.colMajorEquiv N j) =
      ∏ k : Fin q, A k (i k) (j k) := by simp
@[simp, grind =] theorem colMajorKron_transpose
    (A : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) R) :
    (colMajorKron A)ᵀ = colMajorKron (fun k ↦ (A k)ᵀ) := by
  rw [colMajorKron_def, Matrix.transpose_reindex, Matrix.modeKronOp_transpose]; rfl

/-- Mixed-product identity for `colMajorKron`. -/
theorem colMajorKron_mul (A : (k : Fin q) → Matrix (Fin (L k)) (Fin (M k)) R)
    (B : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) R) :
    colMajorKron A * colMajorKron B = colMajorKron (fun k ↦ A k * B k) := by
  ext a b
  obtain ⟨i, rfl⟩ := (Matrix.colMajorEquiv L).surjective a
  obtain ⟨l, rfl⟩ := (Matrix.colMajorEquiv N).surjective b
  rw [Matrix.mul_apply, ← (Matrix.colMajorEquiv M).sum_comp]
  simp only [colMajorKron_colMajorEquiv, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun k j ↦ A k (i k) j * B k j (l k)).symm

@[simp, grind =] theorem colMajorKron_one :
    colMajorKron (fun k : Fin q ↦ (1 : Matrix (Fin (M k)) (Fin (M k)) R)) = 1 := by
  ext a b
  obtain ⟨i, rfl⟩ := (Matrix.colMajorEquiv M).surjective a
  obtain ⟨j, rfl⟩ := (Matrix.colMajorEquiv M).surjective b
  rw [colMajorKron_colMajorEquiv]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Matrix.one_apply_ne ((Matrix.colMajorEquiv M).injective.ne hij)]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Matrix.one_apply_ne hk])

/-- Column-major Kronecker products preserve orthonormal columns. -/
theorem isOrthonormalCols_colMajorKron {U : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) R}
    (hU : ∀ k, (U k).IsOrthonormalCols) : (colMajorKron U).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, colMajorKron_transpose, colMajorKron_mul]
  have h1 : (fun k ↦ (U k)ᵀ * U k) = fun k ↦ 1 :=
    funext fun k ↦ Matrix.isOrthonormalCols_iff.mp (hU k)
  rw [h1, colMajorKron_one]

/-- Matrix-vector action of `colMajorKron A` on `Matrix.iteratedKroneckerVec v`. -/
theorem colMajorKron_mulVec_iteratedKroneckerVec
    (A : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) R) (v : (k : Fin q) → Fin (N k) → R) :
    colMajorKron A *ᵥ Matrix.iteratedKroneckerVec v =
      Matrix.iteratedKroneckerVec (fun k ↦ A k *ᵥ v k) := by
  ext p
  obtain ⟨i, rfl⟩ := (Matrix.colMajorEquiv M).surjective p
  rw [Matrix.iteratedKroneckerVec_colMajorEquiv]
  simp only [Matrix.mulVec, dotProduct, ← (Matrix.colMajorEquiv N).sum_comp,
    colMajorKron_colMajorEquiv, Matrix.iteratedKroneckerVec_colMajorEquiv,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun k j ↦ A k (i k) j * v k j).symm

end Kron

/-- Column-major vectorization linear isomorphism $\mathrm{vec}_{\mathbf{J}}$ between `q`-way real
arrays of shape `J` and vectors of length `∏ k, J k`. -/
def vecJ {q : ℕ} (J : Fin q → ℕ) :
    (((k : Fin q) → Fin (J k)) → ℝ) ≃ₗ[ℝ] (Fin (∏ k, J k) → ℝ) :=
  Matrix.colMajorVecEquiv ℝ J
theorem vecJ_def {q : ℕ} (J : Fin q → ℕ) : vecJ J = Matrix.colMajorVecEquiv ℝ J := by rfl
@[simp, grind =] theorem vecJ_apply {q : ℕ} (J : Fin q → ℕ) (y : ((k : Fin q) → Fin (J k)) → ℝ)
    (p : Fin (∏ k, J k)) : vecJ J y p = y ((Matrix.colMajorEquiv J).symm p) := by simp [vecJ_def]
@[simp, grind =] theorem vecJ_symm_apply {q : ℕ} (J : Fin q → ℕ) (v : Fin (∏ k, J k) → ℝ)
    (j : (k : Fin q) → Fin (J k)) : (vecJ J).symm v j = v (Matrix.colMajorEquiv J j) := by
  simp [vecJ_def]

/-- Column-major vectorization carries rank-one outer products to `Matrix.iteratedKroneckerVec`. -/
theorem vecJ_outerProd {q : ℕ} (J : Fin q → ℕ) (u : (k : Fin q) → Fin (J k) → ℝ) :
    vecJ J (Matrix.outerProd u) = Matrix.iteratedKroneckerVec u := by
  rw [vecJ_def, Matrix.colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec]

section TensorIso
open Module

private noncomputable def tprodToIteratedKron {q : ℕ} (J : Fin q → ℕ) :
    MultilinearMap (RingHom.id ℝ) (fun k : Fin q ↦ Fin (J k) → ℝ) (Fin (∏ k, J k) → ℝ) where
  toFun v := Matrix.iteratedKroneckerVec v
  map_update_add' v k x y := by
    classical
    simp only [← Matrix.colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec,
      Matrix.outerProd_update_add, map_add]
  map_update_smul' v k c x := by
    classical
    simp only [← Matrix.colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec,
      Matrix.outerProd_update_smul, map_smul, RingHom.id_apply]

/-- Canonical `ℝ`-linear isomorphism $T_{\mathbf{J}}$ between $\bigotimes_{k=1}^q \mathbb{R}^{J_k}$
and $\mathbb{R}^{\prod_k J_k}$ determined by sending standard basis pure tensors to the
column-major standard basis vectors. -/
noncomputable def tensorIsoJ {q : ℕ} (J : Fin q → ℕ) :
    (⨂[ℝ] k : Fin q, (Fin (J k) → ℝ)) ≃ₗ[ℝ] (Fin (∏ k, J k) → ℝ) :=
  (Basis.piTensorProduct fun k ↦ Pi.basisFun ℝ (Fin (J k))).equiv
    (Pi.basisFun ℝ (Fin (∏ k, J k))) (Matrix.colMajorEquiv J)
theorem tensorIsoJ_def {q : ℕ} (J : Fin q → ℕ) :
    tensorIsoJ J =
      (Basis.piTensorProduct fun k ↦ Pi.basisFun ℝ (Fin (J k))).equiv
        (Pi.basisFun ℝ (Fin (∏ k, J k))) (Matrix.colMajorEquiv J) := by rfl

private lemma tensorIsoJ_eq_lift {q : ℕ} (J : Fin q → ℕ) :
    (tensorIsoJ J : (⨂[ℝ] k : Fin q, (Fin (J k) → ℝ)) →ₗ[ℝ] (Fin (∏ k, J k) → ℝ)) =
      PiTensorProduct.lift (tprodToIteratedKron J) := by
  let b : Basis ((k : Fin q) → Fin (J k)) ℝ (⨂[ℝ] k : Fin q, (Fin (J k) → ℝ)) :=
    Basis.piTensorProduct fun k ↦ Pi.basisFun ℝ (Fin (J k))
  refine b.ext fun i ↦ ?_
  ext p; obtain ⟨j, rfl⟩ := (Matrix.colMajorEquiv J).surjective p
  change (tensorIsoJ J) (b i) (Matrix.colMajorEquiv J j) =
    (PiTensorProduct.lift (tprodToIteratedKron J)) (b i) (Matrix.colMajorEquiv J j)
  rw [tensorIsoJ_def, Basis.equiv_apply, Pi.basisFun_apply]
  simp only [b, Basis.piTensorProduct_apply, Pi.basisFun_apply, PiTensorProduct.lift.tprod,
    tprodToIteratedKron, MultilinearMap.coe_mk, Matrix.iteratedKroneckerVec_colMajorEquiv]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Pi.single_eq_of_ne (Ne.symm ((Matrix.colMajorEquiv J).injective.ne hij))]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
    exact (Finset.prod_eq_zero (Finset.mem_univ k) (Pi.single_eq_of_ne (Ne.symm hk) 1)).symm

/-- `tensorIsoJ J` sends every pure tensor `⨂ₜ[ℝ] k, v k` to `Matrix.iteratedKroneckerVec v`. -/
@[simp, grind =] theorem tensorIsoJ_tprod {q : ℕ} (J : Fin q → ℕ)
    (v : (k : Fin q) → Fin (J k) → ℝ) :
    tensorIsoJ J (⨂ₜ[ℝ] k, v k) = Matrix.iteratedKroneckerVec v := by
  change (tensorIsoJ J : _ →ₗ[ℝ] _) (⨂ₜ[ℝ] k, v k) = Matrix.iteratedKroneckerVec v
  rw [tensorIsoJ_eq_lift, PiTensorProduct.lift.tprod]
  rfl

/-- Inverse image of a standard basis vector `Pi.single p 1` under `tensorIsoJ J`. -/
@[simp, grind =] theorem tensorIsoJ_symm_single {q : ℕ} (J : Fin q → ℕ) (p : Fin (∏ k, J k)) :
    (tensorIsoJ J).symm (Pi.single p (1 : ℝ)) =
      ⨂ₜ[ℝ] k, Pi.single ((Matrix.colMajorEquiv J).symm p k) (1 : ℝ) := by
  apply (tensorIsoJ J).injective
  rw [LinearEquiv.apply_symm_apply, tensorIsoJ_tprod,
    ← Matrix.colMajorVecEquiv_outerProd_eq_iteratedKroneckerVec, Matrix.outerProd_single_one]
  ext q'; simp only [Matrix.colMajorVecEquiv_apply]
  by_cases hp : q' = p
  · subst hp; simp
  · simp [hp, (Matrix.colMajorEquiv J).symm.injective.ne hp]

end TensorIso
end ColMajorAndTensor

/-! ### 2. Contrast bases, Helmert matrices, association index spaces, and interaction bases -/

section SubspaceAndBases

/-- A real `m × r` matrix `U` is a contrast basis if its columns are orthonormal, every column sums
to zero, and `r + 1 = m` so `[m⁻¹/² 1_m, U]` forms an `m × m` orthogonal matrix. -/
def IsContrastBasis {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) : Prop :=
  U.IsOrthonormalCols ∧ (∀ j : Fin r, (∑ i : Fin m, U i j) = 0) ∧ r + 1 = m
theorem isContrastBasis_def {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    IsContrastBasis U =
      (U.IsOrthonormalCols ∧ (∀ j : Fin r, (∑ i : Fin m, U i j) = 0) ∧ r + 1 = m) := by rfl
@[simp, grind =] theorem isContrastBasis_iff {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ} :
    IsContrastBasis U ↔
      U.IsOrthonormalCols ∧ (∀ j : Fin r, (∑ i : Fin m, U i j) = 0) ∧ r + 1 = m := by rfl

/-- Normalized Helmert contrast matrix of order `m` with `m - 1` columns orthogonal to the
all-ones vector. -/
noncomputable def helmertContrast (m : ℕ) : Matrix (Fin m) (Fin (m - 1)) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin (m - 1)) ↦
    if (i : ℕ) ≤ (j : ℕ) then 1 / Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))
    else if (i : ℕ) = (j : ℕ) + 1 then
      -((j : ℕ) + 1 : ℝ) / Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))
    else 0
theorem helmertContrast_def (m : ℕ) :
    helmertContrast m = Matrix.of fun (i : Fin m) (j : Fin (m - 1)) ↦
      if (i : ℕ) ≤ (j : ℕ) then 1 / Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))
      else if (i : ℕ) = (j : ℕ) + 1 then
        -((j : ℕ) + 1 : ℝ) / Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))
      else 0 := by rfl
@[simp, grind =] theorem helmertContrast_apply (m : ℕ) (i : Fin m) (j : Fin (m - 1)) :
    helmertContrast m i j =
      if (i : ℕ) ≤ (j : ℕ) then 1 / Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))
      else if (i : ℕ) = (j : ℕ) + 1 then
        -((j : ℕ) + 1 : ℝ) / Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))
      else 0 := by rfl

/-- Order-`s` association index space $\mathcal{K}_s$ consisting of all `s`-element subsets of
`Fin q` (with `s = 0` giving `{∅}`, representing the overall effect). -/
def assocOrderSpace (q s : ℕ) : Finset (Finset (Fin q)) :=
  (Finset.univ : Finset (Fin q)).powersetCard s
theorem assocOrderSpace_def (q s : ℕ) :
    assocOrderSpace q s = (Finset.univ : Finset (Fin q)).powersetCard s := by rfl
@[simp, grind =] theorem mem_assocOrderSpace {q s : ℕ} {S : Finset (Fin q)} :
    S ∈ assocOrderSpace q s ↔ S.card = s := by simp [assocOrderSpace_def]
@[simp, grind =] theorem assocOrderSpace_zero (q : ℕ) : assocOrderSpace q 0 = {∅} := by
  simp [assocOrderSpace_def]

/-- Association index space $\mathcal{K} = \bigcup_{s=0}^d \mathcal{K}_s$ of interaction subsets of
`Fin q` of order at most `d`. -/
def assocSpace (q d : ℕ) : Finset (Finset (Fin q)) :=
  (Finset.univ : Finset (Fin q)).powerset.filter (fun S ↦ S.card ≤ d)
theorem assocSpace_def (q d : ℕ) :
    assocSpace q d = (Finset.univ : Finset (Fin q)).powerset.filter (fun S ↦ S.card ≤ d) := by rfl
@[simp, grind =] theorem mem_assocSpace {q d : ℕ} {S : Finset (Fin q)} :
    S ∈ assocSpace q d ↔ S.card ≤ d := by simp [assocSpace_def]

/-- Decomposition of `assocSpace q d` into the union of `assocOrderSpace q s` for `0 ≤ s ≤ d`. -/
theorem assocSpace_eq_biUnion_assocOrderSpace (q d : ℕ) :
    assocSpace q d = (Finset.range (d + 1)).biUnion (assocOrderSpace q) := by
  ext S; simp only [mem_assocSpace, Finset.mem_biUnion, Finset.mem_range, mem_assocOrderSpace]
  exact ⟨fun h ↦ ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨_, hs, hcard⟩ ↦ by omega⟩

/-- When `d = q`, `assocSpace q q` equals the full powerset of `Fin q`. -/
theorem assocSpace_self_eq_powerset (q : ℕ) :
    assocSpace q q = (Finset.univ : Finset (Fin q)).powerset := by
  ext S; have hcard : S.card ≤ q := by simpa using Finset.card_le_univ S
  simp [hcard]

/-- Monotonicity of `assocSpace q d` in the maximal interaction order `d`. -/
theorem assocSpace_mono {q d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) : assocSpace q d₁ ⊆ assocSpace q d₂ :=
  fun _ hS ↦ mem_assocSpace.mpr ((mem_assocSpace.mp hS).trans hd)

/-- Number of parameters $|\mathbf{k}|_{\mathbf{J}} = \prod_{k \in S} (J_k - 1)$ per predictor for
an interaction subset `S ⊆ Fin q`. -/
def interactionParamCount {q : ℕ} (J : Fin q → ℕ) (S : Finset (Fin q)) : ℕ :=
  ∏ k : Fin q, if k ∈ S then J k - 1 else 1
theorem interactionParamCount_def {q : ℕ} (J : Fin q → ℕ) (S : Finset (Fin q)) :
    interactionParamCount J S = ∏ k : Fin q, if k ∈ S then J k - 1 else 1 := by rfl
@[simp, grind =] theorem interactionParamCount_empty {q : ℕ} (J : Fin q → ℕ) :
    interactionParamCount J ∅ = 1 := by simp [interactionParamCount_def]

/-- Product-over-members formula `interactionParamCount J S = ∏ k ∈ S, (J k - 1)`. -/
theorem interactionParamCount_eq_prod_mem {q : ℕ} (J : Fin q → ℕ) (S : Finset (Fin q)) :
    interactionParamCount J S = ∏ k ∈ S, (J k - 1) := by
  rw [interactionParamCount_def, ← Finset.prod_filter]; congr 1; ext k; simp

/-- Total parameter count $L_s = \sum_{S \in \mathcal{K}_s} |\mathbf{k}|_{\mathbf{J}}$ across all
order-`s` interaction effects. -/
def orderParamCount {q : ℕ} (J : Fin q → ℕ) (s : ℕ) : ℕ :=
  ∑ S ∈ assocOrderSpace q s, interactionParamCount J S
theorem orderParamCount_def {q : ℕ} (J : Fin q → ℕ) (s : ℕ) :
    orderParamCount J s = ∑ S ∈ assocOrderSpace q s, interactionParamCount J S := by rfl
@[simp, grind =] theorem orderParamCount_zero {q : ℕ} (J : Fin q → ℕ) :
    orderParamCount J 0 = 1 := by simp [orderParamCount_def]

/-- Summing `orderParamCount J s` over `0 ≤ s ≤ d` equals the total column dimension over
`assocSpace q d`. -/
theorem sum_orderParamCount_range {q : ℕ} (J : Fin q → ℕ) (d : ℕ) :
    (∑ s ∈ Finset.range (d + 1), orderParamCount J s) =
      ∑ S ∈ assocSpace q d, interactionParamCount J S := by
  rw [assocSpace_eq_biUnion_assocOrderSpace, Finset.sum_biUnion]
  · rfl
  · intro s₁ _ s₂ _ hne; refine Finset.disjoint_left.mpr fun S h₁ h₂ ↦ hne ?_
    rw [← mem_assocOrderSpace.mp h₁, ← mem_assocOrderSpace.mp h₂]

private lemma prod_sqrt_natCast {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∏ a ∈ s, Real.sqrt (f a : ℝ)) = Real.sqrt ((∏ a ∈ s, f a : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), ih]

section InteractionBasis
variable {q : ℕ} (J : Fin q → ℕ) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)

/-- Mode-`k` factor matrix $V_k$ of the interaction basis $H_S$: equals $U_k$ when $k \in S$ and
$J_k^{-1/2} \mathbf{1}_{J_k}$ when $k \notin S$. -/
noncomputable def interactionFactor (S : Finset (Fin q)) (k : Fin q) :
    Matrix (Fin (J k)) (Fin (if k ∈ S then J k - 1 else 1)) ℝ :=
  if hk : k ∈ S then (U k).reindex (Equiv.refl _) (finCongr (by simp [hk]))
  else Matrix.of fun _ _ ↦ (Real.sqrt (J k : ℝ))⁻¹
theorem interactionFactor_def (S : Finset (Fin q)) (k : Fin q) :
    interactionFactor J U S k =
      if hk : k ∈ S then (U k).reindex (Equiv.refl _) (finCongr (by simp [hk]))
      else Matrix.of fun _ _ ↦ (Real.sqrt (J k : ℝ))⁻¹ := by rfl
@[simp, grind =] theorem interactionFactor_of_mem {S : Finset (Fin q)} {k : Fin q} (hk : k ∈ S) :
    interactionFactor J U S k = (U k).reindex (Equiv.refl _) (finCongr (by simp [hk])) := by
  simp [interactionFactor_def, hk]
@[simp, grind =] theorem interactionFactor_of_notMem {S : Finset (Fin q)} {k : Fin q}
    (hk : k ∉ S) :
    interactionFactor J U S k = Matrix.of fun _ _ ↦ (Real.sqrt (J k : ℝ))⁻¹ := by
  simp [interactionFactor_def, hk]

/-- Interaction basis matrix $\mathbf{H}_S = \bigotimes_{k=q}^1 \mathbf{V}_k$ for an interaction
subset `S : Finset (Fin q)`. -/
noncomputable def interactionBasis (S : Finset (Fin q)) :
    Matrix (Fin (∏ k, J k)) (Fin (interactionParamCount J S)) ℝ :=
  (colMajorKron (interactionFactor J U S)).reindex
    (Equiv.refl _) (finCongr (interactionParamCount_def J S).symm)
theorem interactionBasis_def (S : Finset (Fin q)) :
    interactionBasis J U S =
      (colMajorKron (interactionFactor J U S)).reindex
        (Equiv.refl _) (finCongr (interactionParamCount_def J S).symm) := by rfl
theorem interactionBasis_apply (S : Finset (Fin q))
    (r : Fin (∏ k, J k)) (c : Fin (interactionParamCount J S)) :
    interactionBasis J U S r c =
      colMajorKron (interactionFactor J U S) r (finCongr (interactionParamCount_def J S) c) := by
  rfl

/-- For the empty subset `∅`, `interactionBasis J U ∅` is the constant column vector with entries
`(Real.sqrt (∏ k, J k : ℝ))⁻¹`. -/
@[simp, grind =] theorem interactionBasis_empty_apply (r : Fin (∏ k, J k))
    (c : Fin (interactionParamCount J ∅)) :
    interactionBasis J U ∅ r c = (Real.sqrt ((∏ k, J k : ℕ) : ℝ))⁻¹ := by
  simp only [interactionBasis_apply, colMajorKron_apply, Finset.notMem_empty, not_false_eq_true,
    interactionFactor_of_notMem, Matrix.of_apply, Finset.prod_inv_distrib, prod_sqrt_natCast]

/-- Horizontally stacked basis matrix $\mathbf{H} = (\mathbf{H}_S)_{S \in \mathcal{K}}$ across all
interaction subsets `S ∈ assocSpace q d`. -/
noncomputable def stackedBasis (d : ℕ) :
    Matrix (Fin (∏ k, J k))
      (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) ℝ :=
  Matrix.of fun r sc ↦ interactionBasis J U sc.1.1 r sc.2
theorem stackedBasis_def (d : ℕ) :
    stackedBasis J U d = Matrix.of fun r sc ↦ interactionBasis J U sc.1.1 r sc.2 := by rfl
@[simp, grind =] theorem stackedBasis_apply (d : ℕ) (r : Fin (∏ k, J k))
    (sc : Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) :
    stackedBasis J U d r sc = interactionBasis J U sc.1.1 r sc.2 := by rfl

end InteractionBasis

section StackBeta
variable {q d : ℕ} {J : Fin q → ℕ} {col : Type*}

/-- Extract the `S`-th row block $\boldsymbol{\beta}_S$ of a stacked coefficient matrix `B`. -/
def betaSlice
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) col ℝ)
    (S : {S // S ∈ assocSpace q d}) : Matrix (Fin (interactionParamCount J S.1)) col ℝ :=
  Matrix.of fun c j ↦ B ⟨S, c⟩ j
theorem betaSlice_def
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) col ℝ)
    (S : {S // S ∈ assocSpace q d}) : betaSlice B S = Matrix.of fun c j ↦ B ⟨S, c⟩ j := by rfl
@[simp, grind =] theorem betaSlice_apply
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) col ℝ)
    (S : {S // S ∈ assocSpace q d}) (c : Fin (interactionParamCount J S.1)) (j : col) :
    betaSlice B S c j = B ⟨S, c⟩ j := by rfl
@[simp, grind =] theorem betaSlice_zero (S : {S // S ∈ assocSpace q d}) :
    betaSlice (0 : Matrix (Σ S : {S // S ∈ assocSpace q d},
      Fin (interactionParamCount J S.1)) col ℝ) S = 0 := by ext c j; simp
@[simp, grind =] theorem betaSlice_add
    (B₁ B₂ : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) col ℝ)
    (S : {S // S ∈ assocSpace q d}) :
    betaSlice (B₁ + B₂) S = betaSlice B₁ S + betaSlice B₂ S := by ext c j; simp
@[simp, grind =] theorem betaSlice_sub
    (B₁ B₂ : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) col ℝ)
    (S : {S // S ∈ assocSpace q d}) :
    betaSlice (B₁ - B₂) S = betaSlice B₁ S - betaSlice B₂ S := by ext c j; simp
@[simp, grind =] theorem betaSlice_smul (a : ℝ)
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) col ℝ)
    (S : {S // S ∈ assocSpace q d}) :
    betaSlice (a • B) S = a • betaSlice B S := by ext c j; simp

/-- Vertically stack a block family `β` over `assocSpace q d` into a single coefficient matrix. -/
def stackBeta
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) col ℝ :=
  Matrix.of fun sc j ↦ β sc.1 sc.2 j
theorem stackBeta_def
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    stackBeta β = Matrix.of fun sc j ↦ β sc.1 sc.2 j := by rfl
@[simp, grind =] theorem stackBeta_apply
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ)
    (sc : Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (j : col) :
    stackBeta β sc j = β sc.1 sc.2 j := by rfl
@[simp, grind =] theorem stackBeta_zero :
    stackBeta (0 : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) col ℝ) = 0 := by ext sc j; simp
@[simp, grind =] theorem stackBeta_add
    (β₁ β₂ : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    stackBeta (β₁ + β₂) = stackBeta β₁ + stackBeta β₂ := by ext sc j; simp
@[simp, grind =] theorem stackBeta_sub
    (β₁ β₂ : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    stackBeta (β₁ - β₂) = stackBeta β₁ - stackBeta β₂ := by ext sc j; simp
@[simp, grind =] theorem stackBeta_smul (a : ℝ)
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    stackBeta (a • β) = a • stackBeta β := by ext sc j; simp
@[simp, grind =] theorem betaSlice_stackBeta
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    betaSlice (stackBeta β) = β := by ext S c j; simp
@[simp, grind =] theorem stackBeta_betaSlice
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) col ℝ) :
    stackBeta (betaSlice B) = B := by ext ⟨S, c⟩ j; simp

/-- Block-matrix expansion $\mathbf{H} \boldsymbol{\beta} = \sum_{S \in \mathcal{K}} \mathbf{H}_S
\boldsymbol{\beta}_S$. -/
theorem stackedBasis_mul_stackBeta (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    stackedBasis J U d * stackBeta β =
      ∑ S : {S // S ∈ assocSpace q d}, interactionBasis J U S.1 * β S := by
  ext r j; simp only [Matrix.mul_apply, stackedBasis_apply, stackBeta_apply, Matrix.sum_apply]
  exact Fintype.sum_sigma _

@[simp, grind =] theorem betaSlice_transpose_stackedBasis_mul (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
    (Θ : Matrix (Fin (∏ k, J k)) col ℝ) (S : {S // S ∈ assocSpace q d}) :
    betaSlice ((stackedBasis J U d)ᵀ * Θ) S = (interactionBasis J U S.1)ᵀ * Θ := by
  ext c j; simp [Matrix.mul_apply]

/-- Frobenius inner-product decomposition across blocks of `stackBeta`. -/
theorem frobenius_inner_stackBeta [Fintype col]
    (β₁ β₂ : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    ⟪stackBeta β₁, stackBeta β₂⟫_ℝ = ∑ S : {S // S ∈ assocSpace q d}, ⟪β₁ S, β₂ S⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, stackBeta_apply]; exact Fintype.sum_sigma _

/-- Squared Frobenius norm decomposition across blocks of `stackBeta`. -/
theorem frobenius_norm_sq_stackBeta [Fintype col]
    (β : (S : {S // S ∈ assocSpace q d}) → Matrix (Fin (interactionParamCount J S.1)) col ℝ) :
    ‖stackBeta β‖ ^ 2 = ∑ S : {S // S ∈ assocSpace q d}, ‖β S‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]; exact frobenius_inner_stackBeta β β

end StackBeta

/-- Order-`d` hypothesis space $\mathcal{M}_H = \{\mathbf{H} B : B\}$ of parameter matrices
spanned by interaction effects in `assocSpace q d`. -/
noncomputable def modelSubspace {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) :
    Set (Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :=
  Set.range (fun B ↦ stackedBasis J U d * B)
theorem modelSubspace_def {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) :
    modelSubspace (P := P) J U d = Set.range (fun B ↦ stackedBasis J U d * B) := by rfl
@[simp, grind =] theorem mem_modelSubspace {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {d : ℕ}
    {Θ : Matrix (Fin (∏ k, J k)) (Fin P) ℝ} :
    Θ ∈ modelSubspace J U d ↔ ∃ B, stackedBasis J U d * B = Θ := by rfl

/-- Corner-point contrast matrix $U'_m = [e_2^m, \dots, e_m^m]$ taking the first category as
reference level. -/
def firstRefContrast (m : ℕ) : Matrix (Fin m) (Fin (m - 1)) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin (m - 1)) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
theorem firstRefContrast_def (m : ℕ) :
    firstRefContrast m =
      Matrix.of fun (i : Fin m) (j : Fin (m - 1)) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rfl
@[simp, grind =] theorem firstRefContrast_apply (m : ℕ) (i : Fin m) (j : Fin (m - 1)) :
    firstRefContrast m i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Corner-point contrast matrix $U''_m = [e_1^m, \dots, e_{m-1}^m]$ taking the last category as
reference level. -/
def lastRefContrast (m : ℕ) : Matrix (Fin m) (Fin (m - 1)) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin (m - 1)) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
theorem lastRefContrast_def (m : ℕ) :
    lastRefContrast m =
      Matrix.of fun (i : Fin m) (j : Fin (m - 1)) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl
@[simp, grind =] theorem lastRefContrast_apply (m : ℕ) (i : Fin m) (j : Fin (m - 1)) :
    lastRefContrast m i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

section CornerBasis
variable {q : ℕ} (J : Fin q → ℕ) (Uref : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)

/-- Mode-`k` factor matrix of an unnormalized corner-point log-linear basis: equals `Uref k` when
`k ∈ S` and the unnormalized all-ones column `1` when `k ∉ S`. -/
def cornerInteractionFactor (S : Finset (Fin q)) (k : Fin q) :
    Matrix (Fin (J k)) (Fin (if k ∈ S then J k - 1 else 1)) ℝ :=
  if hk : k ∈ S then (Uref k).reindex (Equiv.refl _) (finCongr (by simp [hk]))
  else Matrix.of fun _ _ ↦ 1
theorem cornerInteractionFactor_def (S : Finset (Fin q)) (k : Fin q) :
    cornerInteractionFactor J Uref S k =
      if hk : k ∈ S then (Uref k).reindex (Equiv.refl _) (finCongr (by simp [hk]))
      else Matrix.of fun _ _ ↦ 1 := by rfl
@[simp, grind =] theorem cornerInteractionFactor_of_mem {S : Finset (Fin q)} {k : Fin q}
    (hk : k ∈ S) :
    cornerInteractionFactor J Uref S k =
      (Uref k).reindex (Equiv.refl _) (finCongr (by simp [hk])) := by
  simp [cornerInteractionFactor_def, hk]
@[simp, grind =] theorem cornerInteractionFactor_of_notMem {S : Finset (Fin q)} {k : Fin q}
    (hk : k ∉ S) : cornerInteractionFactor J Uref S k = Matrix.of fun _ _ ↦ 1 := by
  simp [cornerInteractionFactor_def, hk]

/-- Unnormalized corner-point log-linear interaction basis $\mathbf{H}'_S$ built from reference
contrast matrices `Uref` and unnormalized all-ones vectors. -/
def cornerInteractionBasis (S : Finset (Fin q)) :
    Matrix (Fin (∏ k, J k)) (Fin (interactionParamCount J S)) ℝ :=
  (colMajorKron (cornerInteractionFactor J Uref S)).reindex
    (Equiv.refl _) (finCongr (interactionParamCount_def J S).symm)
theorem cornerInteractionBasis_def (S : Finset (Fin q)) :
    cornerInteractionBasis J Uref S =
      (colMajorKron (cornerInteractionFactor J Uref S)).reindex
        (Equiv.refl _) (finCongr (interactionParamCount_def J S).symm) := by rfl
theorem cornerInteractionBasis_apply (S : Finset (Fin q))
    (r : Fin (∏ k, J k)) (c : Fin (interactionParamCount J S)) :
    cornerInteractionBasis J Uref S r c =
      colMajorKron (cornerInteractionFactor J Uref S) r
        (finCongr (interactionParamCount_def J S) c) := by rfl
@[simp, grind =] theorem cornerInteractionBasis_empty_apply
    (r : Fin (∏ k, J k)) (c : Fin (interactionParamCount J ∅)) :
    cornerInteractionBasis J Uref ∅ r c = 1 := by
  simp only [cornerInteractionBasis_apply, colMajorKron_apply, Finset.notMem_empty,
    not_false_eq_true, cornerInteractionFactor_of_notMem, Matrix.of_apply, Finset.prod_const_one]

end CornerBasis
end SubspaceAndBases

/-! ### 3. Multinomial and Poisson likelihoods and identifiability projection -/

section LikelihoodAndIdentifiability

/-- Multinomial logistic (softmax) category probability vector $e^{\eta_k} / \sum_j e^{\eta_j}$. -/
noncomputable def softmaxProb {K : ℕ} (η : Fin K → ℝ) (k : Fin K) : ℝ :=
  Real.exp (η k) / ∑ j : Fin K, Real.exp (η j)
theorem softmaxProb_def {K : ℕ} (η : Fin K → ℝ) :
    softmaxProb η = fun k ↦ Real.exp (η k) / ∑ j : Fin K, Real.exp (η j) := by rfl
@[simp, grind =] theorem softmaxProb_apply {K : ℕ} (η : Fin K → ℝ) (k : Fin K) :
    softmaxProb η k = Real.exp (η k) / ∑ j : Fin K, Real.exp (η j) := by rfl

/-- Every coordinate of `softmaxProb η` is strictly positive. -/
theorem softmaxProb_pos {K : ℕ} (η : Fin K → ℝ) (k : Fin K) : 0 < softmaxProb η k :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun j _ ↦ Real.exp_pos (η j)) ⟨k, Finset.mem_univ k⟩)

/-- Every coordinate of `softmaxProb η` is nonnegative. -/
theorem softmaxProb_nonneg {K : ℕ} (η : Fin K → ℝ) (k : Fin K) : 0 ≤ softmaxProb η k :=
  (softmaxProb_pos η k).le

/-- When `0 < K`, the softmax probabilities sum to `1`. -/
theorem sum_softmaxProb {K : ℕ} (hK : 0 < K) (η : Fin K → ℝ) :
    (∑ k : Fin K, softmaxProb η k) = 1 := by
  have hpos : 0 < ∑ j : Fin K, Real.exp (η j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (η j)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  simp_rw [softmaxProb_apply, ← Finset.sum_div]; exact div_self hpos.ne'

/-- Poisson log-linear mean vector $\mu_k(\eta) = e^{\eta_k}$. -/
noncomputable def poissonMean {K : ℕ} (η : Fin K → ℝ) (k : Fin K) : ℝ := Real.exp (η k)
theorem poissonMean_def {K : ℕ} (η : Fin K → ℝ) : poissonMean η = fun k ↦ Real.exp (η k) := by rfl
@[simp, grind =] theorem poissonMean_apply {K : ℕ} (η : Fin K → ℝ) (k : Fin K) :
    poissonMean η k = Real.exp (η k) := by rfl

/-- Every coordinate of `poissonMean η` is strictly positive. -/
theorem poissonMean_pos {K : ℕ} (η : Fin K → ℝ) (k : Fin K) : 0 < poissonMean η k :=
  Real.exp_pos (η k)

/-- Single-observation multinomial negative log-likelihood (cross-entropy) loss
$\ell_{\mathrm{Mult}}(\eta, y) = -\langle y, \eta \rangle + (\sum_k y_k)\log(\sum_k e^{\eta_k})$. -/
noncomputable def multinomialUnitLoss {K : ℕ} (η y : Fin K → ℝ) : ℝ :=
  -(y ⬝ᵥ η) + (∑ k : Fin K, y k) * Real.log (∑ k : Fin K, Real.exp (η k))
theorem multinomialUnitLoss_def {K : ℕ} :
    @multinomialUnitLoss K = fun η y ↦
      -(y ⬝ᵥ η) + (∑ k : Fin K, y k) * Real.log (∑ k : Fin K, Real.exp (η k)) := by rfl
@[simp, grind =] theorem multinomialUnitLoss_apply {K : ℕ} (η y : Fin K → ℝ) :
    multinomialUnitLoss η y =
      -(y ⬝ᵥ η) + (∑ k : Fin K, y k) * Real.log (∑ k : Fin K, Real.exp (η k)) := by rfl

/-- Single-observation Poisson negative log-likelihood loss
$\ell_{\mathrm{Pois}}(\eta, y) = -\langle y, \eta \rangle + \sum_k e^{\eta_k}$. -/
noncomputable def poissonUnitLoss {K : ℕ} (η y : Fin K → ℝ) : ℝ :=
  -(y ⬝ᵥ η) + ∑ k : Fin K, Real.exp (η k)
theorem poissonUnitLoss_def {K : ℕ} :
    @poissonUnitLoss K = fun η y ↦ -(y ⬝ᵥ η) + ∑ k : Fin K, Real.exp (η k) := by rfl
@[simp, grind =] theorem poissonUnitLoss_apply {K : ℕ} (η y : Fin K → ℝ) :
    poissonUnitLoss η y = -(y ⬝ᵥ η) + ∑ k : Fin K, Real.exp (η k) := by rfl

/-- Empirical multinomial negative log-likelihood $L_n^{\mathrm{Mult}}(\Theta)$. -/
noncomputable def multinomialLoss {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (Θ : Matrix (Fin K) (Fin P) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialUnitLoss (Θ *ᵥ x i) (y i)
theorem multinomialLoss_def {K P n : ℕ} (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ) :
    multinomialLoss x y =
      fun Θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialUnitLoss (Θ *ᵥ x i) (y i) := by rfl
@[simp, grind =] theorem multinomialLoss_apply {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (Θ : Matrix (Fin K) (Fin P) ℝ) :
    multinomialLoss x y Θ = (n : ℝ)⁻¹ * ∑ i : Fin n, multinomialUnitLoss (Θ *ᵥ x i) (y i) := by rfl

/-- Empirical Poisson negative log-likelihood $L_n^{\mathrm{Pois}}(\Theta)$. -/
noncomputable def poissonLoss {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (Θ : Matrix (Fin K) (Fin P) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, poissonUnitLoss (Θ *ᵥ x i) (y i)
theorem poissonLoss_def {K P n : ℕ} (x : Fin n → Fin P → ℝ) (y : Fin n → Fin K → ℝ) :
    poissonLoss x y = fun Θ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, poissonUnitLoss (Θ *ᵥ x i) (y i) := by rfl
@[simp, grind =] theorem poissonLoss_apply {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (Θ : Matrix (Fin K) (Fin P) ℝ) :
    poissonLoss x y Θ = (n : ℝ)⁻¹ * ∑ i : Fin n, poissonUnitLoss (Θ *ᵥ x i) (y i) := by rfl

section ReparamLosses
variable {q d P n : ℕ} (J : Fin q → ℕ) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
  (x : Fin n → Fin P → ℝ) (y : Fin n → Fin (∏ k, J k) → ℝ)

/-- Reparameterized multinomial negative log-likelihood
$\mathcal{L}_n^{\mathrm{Mult}}(B) = L_n^{\mathrm{Mult}}(\mathbf{H} B)$. -/
noncomputable def reparamMultinomialLoss
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    ℝ :=
  multinomialLoss x y (stackedBasis J U d * B)
theorem reparamMultinomialLoss_def :
    reparamMultinomialLoss (d := d) J U x y =
      fun B ↦ multinomialLoss x y (stackedBasis J U d * B) := by rfl
@[simp, grind =] theorem reparamMultinomialLoss_apply
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    reparamMultinomialLoss J U x y B = multinomialLoss x y (stackedBasis J U d * B) := by rfl

/-- Reparameterized Poisson negative log-likelihood
$\mathcal{L}_n^{\mathrm{Pois}}(B) = L_n^{\mathrm{Pois}}(\mathbf{H} B)$. -/
noncomputable def reparamPoissonLoss
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    ℝ :=
  poissonLoss x y (stackedBasis J U d * B)
theorem reparamPoissonLoss_def :
    reparamPoissonLoss (d := d) J U x y =
      fun B ↦ poissonLoss x y (stackedBasis J U d * B) := by rfl
@[simp, grind =] theorem reparamPoissonLoss_apply
    (B : Matrix (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) (Fin P) ℝ) :
    reparamPoissonLoss J U x y B = poissonLoss x y (stackedBasis J U d * B) := by rfl

end ReparamLosses

/-- Zero-sum identifiability subspace $\mathcal{V} = \{\alpha \in \mathbb{R}^K : \sum_k \alpha_k
= 0\}$. -/
def identifiabilitySubspace (K : ℕ) : Submodule ℝ (Fin K → ℝ) where
  carrier := {α | (∑ k : Fin K, α k) = 0}
  add_mem' {a b} ha hb := by
    change (∑ k : Fin K, (a k + b k)) = 0; rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    change (∑ k : Fin K, c * a k) = 0; rw [← Finset.mul_sum, ha, mul_zero]
theorem identifiabilitySubspace_def (K : ℕ) :
    (identifiabilitySubspace K : Set (Fin K → ℝ)) = {α | (∑ k : Fin K, α k) = 0} := by rfl
@[simp, grind =] theorem mem_identifiabilitySubspace {K : ℕ} {α : Fin K → ℝ} :
    α ∈ identifiabilitySubspace K ↔ (∑ k : Fin K, α k) = 0 := by rfl

/-- Orthogonal projection matrix $\mathbf{P}_{\mathcal{V}} = I_K - K^{-1} \mathbf{1}_K
\mathbf{1}_K^\top$ onto `identifiabilitySubspace K`. -/
noncomputable def identifiabilityProj (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  1 - (K : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ))
theorem identifiabilityProj_def (K : ℕ) :
    identifiabilityProj K = 1 - (K : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin K ↦ (1 : ℝ)) := by rfl
@[simp, grind =] theorem identifiabilityProj_apply (K : ℕ) (i j : Fin K) :
    identifiabilityProj K i j = (if i = j then 1 else 0) - (K : ℝ)⁻¹ := by
  simp [identifiabilityProj_def, Matrix.one_apply]
@[simp, grind =] theorem identifiabilityProj_transpose (K : ℕ) :
    (identifiabilityProj K)ᵀ = identifiabilityProj K := by ext i j; simp [eq_comm]

/-- Action of `identifiabilityProj K` on a vector `v` subtracts its coordinate mean. -/
theorem identifiabilityProj_mulVec_apply (K : ℕ) (v : Fin K → ℝ) (i : Fin K) :
    (identifiabilityProj K *ᵥ v) i = v i - (K : ℝ)⁻¹ * ∑ j : Fin K, v j := by
  simp only [Matrix.mulVec, dotProduct, identifiabilityProj_apply, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]

/-- When `0 < K`, `identifiabilityProj K` is idempotent. -/
theorem identifiabilityProj_mul_self {K : ℕ} (hK : 0 < K) :
    identifiabilityProj K * identifiabilityProj K = identifiabilityProj K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  ext i j
  have hcol : (identifiabilityProj K * identifiabilityProj K) i j =
      (identifiabilityProj K *ᵥ fun k ↦ identifiabilityProj K k j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, identifiabilityProj_mulVec_apply]
  simp only [identifiabilityProj_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hK_pos.ne', sub_self, mul_zero, sub_zero]

/-- When `0 < K`, `identifiabilityProj K *ᵥ v` has coordinate sum zero. -/
theorem sum_identifiabilityProj_mulVec {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    (∑ k : Fin K, (identifiabilityProj K *ᵥ v) k) = 0 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simp_rw [identifiabilityProj_mulVec_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hK_pos.ne', one_mul, sub_self]

end LikelihoodAndIdentifiability

/-! ### 4. Predictor partitions, group lasso, hierarchical spaces, and overlapping group lasso -/

section Penalties

/-- Extract the `j`-th predictor subvector $x_{(j)} \in \mathbb{R}^{p_j}$ from a partitioned
predictor vector $x \in \mathbb{R}^{\sum_j p_j}$ via `finSigmaFinEquiv`. -/
def predSubvec {t : ℕ} (pBlk : Fin t → ℕ) (x : Fin (∑ j, pBlk j) → ℝ) (j : Fin t) :
    Fin (pBlk j) → ℝ :=
  fun c ↦ x (finSigmaFinEquiv ⟨j, c⟩)
theorem predSubvec_def {t : ℕ} (pBlk : Fin t → ℕ) (x : Fin (∑ j, pBlk j) → ℝ) (j : Fin t) :
    predSubvec pBlk x j = fun c ↦ x (finSigmaFinEquiv ⟨j, c⟩) := by rfl
@[simp, grind =] theorem predSubvec_apply {t : ℕ} (pBlk : Fin t → ℕ) (x : Fin (∑ j, pBlk j) → ℝ)
    (j : Fin t) (c : Fin (pBlk j)) : predSubvec pBlk x j c = x (finSigmaFinEquiv ⟨j, c⟩) := by rfl

/-- Extract the `j`-th column subblock $B_{\cdot, j}$ corresponding to predictor group `j` via
`finSigmaFinEquiv`. -/
def colBlock {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ) (B : Matrix R (Fin (∑ j, pBlk j)) ℝ)
    (j : Fin t) : Matrix R (Fin (pBlk j)) ℝ :=
  Matrix.of fun r c ↦ B r (finSigmaFinEquiv ⟨j, c⟩)
theorem colBlock_def {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ) (B : Matrix R (Fin (∑ j, pBlk j)) ℝ)
    (j : Fin t) : colBlock pBlk B j = Matrix.of fun r c ↦ B r (finSigmaFinEquiv ⟨j, c⟩) := by rfl
@[simp, grind =] theorem colBlock_apply {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ)
    (B : Matrix R (Fin (∑ j, pBlk j)) ℝ) (j : Fin t) (r : R) (c : Fin (pBlk j)) :
    colBlock pBlk B j r c = B r (finSigmaFinEquiv ⟨j, c⟩) := by rfl
@[simp, grind =] theorem colBlock_zero {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ) (j : Fin t) :
    colBlock pBlk (0 : Matrix R (Fin (∑ j, pBlk j)) ℝ) j = 0 := by ext r c; simp
@[simp, grind =] theorem colBlock_add {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ)
    (A B : Matrix R (Fin (∑ j, pBlk j)) ℝ) (j : Fin t) :
    colBlock pBlk (A + B) j = colBlock pBlk A j + colBlock pBlk B j := by ext r c; simp
@[simp, grind =] theorem colBlock_sub {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ)
    (A B : Matrix R (Fin (∑ j, pBlk j)) ℝ) (j : Fin t) :
    colBlock pBlk (A - B) j = colBlock pBlk A j - colBlock pBlk B j := by ext r c; simp
@[simp, grind =] theorem colBlock_neg {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ)
    (B : Matrix R (Fin (∑ j, pBlk j)) ℝ) (j : Fin t) :
    colBlock pBlk (-B) j = -colBlock pBlk B j := by ext r c; simp
@[simp, grind =] theorem colBlock_smul {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ) (a : ℝ)
    (B : Matrix R (Fin (∑ j, pBlk j)) ℝ) (j : Fin t) :
    colBlock pBlk (a • B) j = a • colBlock pBlk B j := by ext r c; simp

/-- Left matrix multiplication commutes with `colBlock` column extraction. -/
theorem colBlock_mul {R₁ R₂ : Type*} [Fintype R₂] {t : ℕ} (pBlk : Fin t → ℕ)
    (A : Matrix R₁ R₂ ℝ) (B : Matrix R₂ (Fin (∑ j, pBlk j)) ℝ) (j : Fin t) :
    colBlock pBlk (A * B) j = A * colBlock pBlk B j := by ext r c; simp [Matrix.mul_apply]

/-- Partitioned matrix-vector product $B x = \sum_{j=1}^t B_{\cdot, j} x_{(j)}$. -/
theorem mulVec_eq_sum_colBlock_mulVec {R : Type*} {t : ℕ} (pBlk : Fin t → ℕ)
    (B : Matrix R (Fin (∑ j, pBlk j)) ℝ) (x : Fin (∑ j, pBlk j) → ℝ) :
    B *ᵥ x = ∑ j : Fin t, colBlock pBlk B j *ᵥ predSubvec pBlk x j := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, colBlock_apply, predSubvec_apply]
  rw [← finSigmaFinEquiv.sum_comp]; exact Fintype.sum_sigma _

/-- Partitioned Frobenius inner-product decomposition across predictor column blocks. -/
theorem frobenius_inner_eq_sum_colBlock {R : Type*} [Fintype R] {t : ℕ} (pBlk : Fin t → ℕ)
    (A B : Matrix R (Fin (∑ j, pBlk j)) ℝ) :
    ⟪A, B⟫_ℝ = ∑ j : Fin t, ⟪colBlock pBlk A j, colBlock pBlk B j⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, colBlock_apply]
  have hrow : ∀ r : R,
      (∑ k : Fin (∑ j, pBlk j), A r k * B r k) =
        ∑ j : Fin t, ∑ c : Fin (pBlk j),
          A r (finSigmaFinEquiv ⟨j, c⟩) * B r (finSigmaFinEquiv ⟨j, c⟩) := fun r ↦ by
    rw [← finSigmaFinEquiv.sum_comp]; exact Fintype.sum_sigma _
  simp_rw [hrow]; exact Finset.sum_comm

/-- Partitioned squared Frobenius norm decomposition across predictor column blocks. -/
theorem frobenius_norm_sq_eq_sum_colBlock {R : Type*} [Fintype R] {t : ℕ} (pBlk : Fin t → ℕ)
    (B : Matrix R (Fin (∑ j, pBlk j)) ℝ) :
    ‖B‖ ^ 2 = ∑ j : Fin t, ‖colBlock pBlk B j‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]; exact frobenius_inner_eq_sum_colBlock pBlk B B

section OmegaPenalties
variable {q d t : ℕ} (J : Fin q → ℕ) (pBlk : Fin t → ℕ) (w : Finset (Fin q) → Fin t → ℝ)

/-- Block-partitioned weighted group lasso penalty
$\Omega_{\mathcal{G}}(\beta) = \sum_{S \in \mathcal{K}} \sum_{j=1}^t w_{S,j} \|\beta_{S,j}\|_F$. -/
noncomputable def groupLassoPenalty
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) : ℝ :=
  ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t, w S.1 j * ‖colBlock pBlk (β S) j‖
theorem groupLassoPenalty_def :
    groupLassoPenalty (d := d) J pBlk w = fun β ↦
      ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t, w S.1 j * ‖colBlock pBlk (β S) j‖ := by rfl
@[simp, grind =] theorem groupLassoPenalty_apply
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) :
    groupLassoPenalty J pBlk w β =
      ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t, w S.1 j * ‖colBlock pBlk (β S) j‖ := by rfl

/-- Hierarchical overlapping group lasso penalty
$\Omega_{\mathcal{G}}^H(\beta) = \sum_{(S, j)} w_{S,j} \sqrt{\sum_{S' \supseteq S}
\|\beta_{S',j}\|_F^2}$. -/
noncomputable def overlapGroupLassoPenalty
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) : ℝ :=
  ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t,
    w S.1 j * Real.sqrt (∑ S' : {S' // S' ∈ assocSpace q d},
      if S.1 ⊆ S'.1 then ‖colBlock pBlk (β S') j‖ ^ 2 else 0)
theorem overlapGroupLassoPenalty_def :
    overlapGroupLassoPenalty (d := d) J pBlk w = fun β ↦
      ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t,
        w S.1 j * Real.sqrt (∑ S' : {S' // S' ∈ assocSpace q d},
          if S.1 ⊆ S'.1 then ‖colBlock pBlk (β S') j‖ ^ 2 else 0) := by rfl
@[simp, grind =] theorem overlapGroupLassoPenalty_apply
    (β : (S : {S // S ∈ assocSpace q d}) →
      Matrix (Fin (interactionParamCount J S.1)) (Fin (∑ j, pBlk j)) ℝ) :
    overlapGroupLassoPenalty J pBlk w β =
      ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t,
        w S.1 j * Real.sqrt (∑ S' : {S' // S' ∈ assocSpace q d},
          if S.1 ⊆ S'.1 then ‖colBlock pBlk (β S') j‖ ^ 2 else 0) := by rfl

end OmegaPenalties

section PhiPenalties
variable {q t : ℕ} (J : Fin q → ℕ) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
  (d : ℕ) (pBlk : Fin t → ℕ) (w : Finset (Fin q) → Fin t → ℝ)

/-- Reparameterized group lasso penalty $\Phi_{\mathcal{G}}(\Theta) = \Omega_{\mathcal{G}}
(\mathbf{H}^\top \Theta)$. -/
noncomputable def reparamGroupLassoPenalty
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) : ℝ :=
  groupLassoPenalty J pBlk w (betaSlice ((stackedBasis J U d)ᵀ * Θ))
theorem reparamGroupLassoPenalty_def :
    reparamGroupLassoPenalty J U d pBlk w =
      fun Θ ↦ groupLassoPenalty J pBlk w (betaSlice ((stackedBasis J U d)ᵀ * Θ)) := by rfl
@[simp, grind =] theorem reparamGroupLassoPenalty_apply
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    reparamGroupLassoPenalty J U d pBlk w Θ =
      groupLassoPenalty J pBlk w (betaSlice ((stackedBasis J U d)ᵀ * Θ)) := by rfl

/-- Componentwise sum expansion of `reparamGroupLassoPenalty`. -/
theorem reparamGroupLassoPenalty_eq_sum
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    reparamGroupLassoPenalty J U d pBlk w Θ =
      ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t,
        w S.1 j * ‖(interactionBasis J U S.1)ᵀ * colBlock pBlk Θ j‖ := by
  simp [colBlock_mul]

/-- Reparameterized overlapping group lasso penalty
$\Phi_{\mathcal{G}}^H(\Theta) = \Omega_{\mathcal{G}}^H(\mathbf{H}^\top \Theta)$. -/
noncomputable def reparamOverlapPenalty
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) : ℝ :=
  overlapGroupLassoPenalty J pBlk w (betaSlice ((stackedBasis J U d)ᵀ * Θ))
theorem reparamOverlapPenalty_def :
    reparamOverlapPenalty J U d pBlk w =
      fun Θ ↦ overlapGroupLassoPenalty J pBlk w (betaSlice ((stackedBasis J U d)ᵀ * Θ)) := by rfl
@[simp, grind =] theorem reparamOverlapPenalty_apply
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    reparamOverlapPenalty J U d pBlk w Θ =
      overlapGroupLassoPenalty J pBlk w (betaSlice ((stackedBasis J U d)ᵀ * Θ)) := by rfl

/-- Componentwise sum expansion of `reparamOverlapPenalty`. -/
theorem reparamOverlapPenalty_eq_sum
    (Θ : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    reparamOverlapPenalty J U d pBlk w Θ =
      ∑ S : {S // S ∈ assocSpace q d}, ∑ j : Fin t,
        w S.1 j * Real.sqrt (∑ S' : {S' // S' ∈ assocSpace q d},
          if S.1 ⊆ S'.1 then ‖(interactionBasis J U S'.1)ᵀ * colBlock pBlk Θ j‖ ^ 2 else 0) := by
  simp [colBlock_mul]

end PhiPenalties

/-- A subset `N ⊆ assocSpace q d` is a hierarchical association index space if it is downward
closed under subset inclusion (`S ∈ N` and `S' ⊆ S` imply `S' ∈ N`). -/
def IsHierarchicalSpace {q : ℕ} (d : ℕ) (N : Finset (Finset (Fin q))) : Prop :=
  N ⊆ assocSpace q d ∧ ∀ S ∈ N, ∀ S' ⊆ S, S' ∈ N
theorem isHierarchicalSpace_def {q : ℕ} (d : ℕ) (N : Finset (Finset (Fin q))) :
    IsHierarchicalSpace d N = (N ⊆ assocSpace q d ∧ ∀ S ∈ N, ∀ S' ⊆ S, S' ∈ N) := by rfl
@[simp, grind =] theorem isHierarchicalSpace_iff {q : ℕ} {d : ℕ} {N : Finset (Finset (Fin q))} :
    IsHierarchicalSpace d N ↔ N ⊆ assocSpace q d ∧ ∀ S ∈ N, ∀ S' ⊆ S, S' ∈ N := by rfl

/-- Class of hierarchical hypothesis matrices whose column space equals $\sum_{S \in N}
\mathcal{R}(\mathbf{H}_S)$ for some hierarchical association index space `N`. -/
noncomputable def hierarchicalHypothesisSpace {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) :
    Set (Matrix (Fin (∏ k, J k)) (Fin P) ℝ) :=
  {Θ | ∃ N : Finset (Finset (Fin q)), IsHierarchicalSpace d N ∧
    LinearMap.range Θ.mulVecLin = ⨆ S ∈ N, LinearMap.range (interactionBasis J U S).mulVecLin}
theorem hierarchicalHypothesisSpace_def {q P : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) :
    hierarchicalHypothesisSpace (P := P) J U d =
      {Θ | ∃ N : Finset (Finset (Fin q)), IsHierarchicalSpace d N ∧
        LinearMap.range Θ.mulVecLin =
          ⨆ S ∈ N, LinearMap.range (interactionBasis J U S).mulVecLin} := by rfl
@[simp, grind =] theorem mem_hierarchicalHypothesisSpace {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {d : ℕ}
    {Θ : Matrix (Fin (∏ k, J k)) (Fin P) ℝ} :
    Θ ∈ hierarchicalHypothesisSpace J U d ↔
      ∃ N : Finset (Finset (Fin q)), IsHierarchicalSpace d N ∧
        LinearMap.range Θ.mulVecLin =
          ⨆ S ∈ N, LinearMap.range (interactionBasis J U S).mulVecLin := by rfl

end Penalties

end Papers.arxiv_2410_04356
