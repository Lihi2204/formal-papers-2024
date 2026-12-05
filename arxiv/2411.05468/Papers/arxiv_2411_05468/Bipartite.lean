module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Hofer-Szabó, Szilárd Szalay,
   "Noncommuting common causes revisited", arXiv:2411.05468 (v1),
   https://arxiv.org/abs/2411.05468v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.Decomposable
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2411_05468.DiscreteFinite
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic

/-!
# Bipartite Discrete Finite Common Cause Systems

This module formalizes bipartite discrete finite systems and Section 3.1
(`\label{sec:CCSprod.theory}`, Proposition 10 `\label{prop:prodvecCCS}`) of Gábor Hofer-Szabó and
Szilárd Szalay, *Noncommuting common causes revisited* (`arXiv:2411.05468v1`):
* bipartite local events `bipartiteLeftEvent`, `bipartiteRightEvent`, separable pure states
  (`IsSeparablePureState`), and unit tensor decomposition (`exists_unit_tmul_of_isDecomposable`);
* product atomic partitions (`IsProductAtomicPartition`), bipartite strong triviality
  (`IsBipartiteStronglyTrivialCCS`), Proposition 10
  (`isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition`), and product-partition
  commutativity (`isCommutingPartition_of_tmul`).

## Main declarations

* `Papers.arxiv_2411_05468.bipartiteLeftEvent`, `Papers.arxiv_2411_05468.bipartiteRightEvent`,
  `Papers.arxiv_2411_05468.bipartiteLeftEvent_mul_bipartiteRightEvent`,
  `Papers.arxiv_2411_05468.commute_bipartiteEvents`, `Papers.arxiv_2411_05468.projVec_tmul`.
* `Papers.arxiv_2411_05468.IsSeparablePureState`,
  `Papers.arxiv_2411_05468.exists_unit_tmul_of_isDecomposable`,
  `Papers.arxiv_2411_05468.isStarProjection_bipartiteLeftEvent`,
  `Papers.arxiv_2411_05468.isStarProjection_bipartiteRightEvent`.
* `Papers.arxiv_2411_05468.IsProductAtomicPartition`,
  `Papers.arxiv_2411_05468.IsBipartiteStronglyTrivialCCS`,
  `Papers.arxiv_2411_05468.isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition`,
  `Papers.arxiv_2411_05468.isCommutingPartition_of_tmul`.

## Source correspondence

* `2025_NoncommutingCCS.tex` (`arXiv:2411.05468v1`):
  `\label{eq:bipartite}`, `\label{sec:CCSprod.theory}`.

## Formalization Notes

None in this module.
-/

public section

open scoped ComplexOrder InnerProductSpace TensorProduct

namespace Papers.arxiv_2411_05468

section BipartiteBasic

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Left local event `A = P ⊗ I` on `H₁ ⊗[ℂ] H₂`. -/
noncomputable def bipartiteLeftEvent (P : H₁ →L[ℂ] H₁) : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) :=
  P.rTensor H₂

lemma bipartiteLeftEvent_def (P : H₁ →L[ℂ] H₁) :
    bipartiteLeftEvent (H₂ := H₂) P = P.rTensor H₂ := by rfl

@[simp]
lemma bipartiteLeftEvent_tmul (P : H₁ →L[ℂ] H₁) (x : H₁) (y : H₂) :
    bipartiteLeftEvent P (x ⊗ₜ[ℂ] y) = P x ⊗ₜ[ℂ] y := by rfl

/-- Right local event `B = I ⊗ Q` on `H₁ ⊗[ℂ] H₂`. -/
noncomputable def bipartiteRightEvent (Q : H₂ →L[ℂ] H₂) : (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂) :=
  Q.lTensor H₁

lemma bipartiteRightEvent_def (Q : H₂ →L[ℂ] H₂) :
    bipartiteRightEvent (H₁ := H₁) Q = Q.lTensor H₁ := by rfl

@[simp]
lemma bipartiteRightEvent_tmul (Q : H₂ →L[ℂ] H₂) (x : H₁) (y : H₂) :
    bipartiteRightEvent Q (x ⊗ₜ[ℂ] y) = x ⊗ₜ[ℂ] Q y := by rfl

/-- Product `bipartiteLeftEvent P * bipartiteRightEvent Q = P ⊗ Q` (`TensorProduct.mapL P Q`). -/
@[simp]
theorem bipartiteLeftEvent_mul_bipartiteRightEvent (P : H₁ →L[ℂ] H₁) (Q : H₂ →L[ℂ] H₂) :
    bipartiteLeftEvent (H₂ := H₂) P * bipartiteRightEvent (H₁ := H₁) Q =
      TensorProduct.mapL P Q := by
  rfl

/-- Local events `P ⊗ I` and `I ⊗ Q` always commute. -/
theorem commute_bipartiteEvents (P : H₁ →L[ℂ] H₁) (Q : H₂ →L[ℂ] H₂) :
    Commute (bipartiteLeftEvent (H₂ := H₂) P) (bipartiteRightEvent (H₁ := H₁) Q) := by
  rw [commute_iff_eq, bipartiteLeftEvent_def, bipartiteRightEvent_def]
  change P.rTensor H₂ ∘L Q.lTensor H₁ = Q.lTensor H₁ ∘L P.rTensor H₂
  rw [ContinuousLinearMap.rTensor_comp_lTensor, ContinuousLinearMap.lTensor_comp_rTensor]

/-- Rank-one projection of a product vector splits as a tensor product of rank-one projections
(`L612`: `|α ⊗ β⟩⟨α ⊗ β| = |α⟩⟨α| ⊗ |β⟩⟨β|`). -/
theorem projVec_tmul (α : H₁) (β : H₂) :
    projVec (α ⊗ₜ[ℂ] β) = TensorProduct.mapL (projVec α) (projVec β) := by
  apply ContinuousLinearMap.coe_inj.mp
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [projVec_apply, TensorProduct.inner_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    smul_smul, mul_comm]

/-- A pure state vector `ψ : H₁ ⊗[ℂ] H₂` is *separable* (`L613–615`) if it is a decomposable
tensor `ψ = ψ₁ ⊗ ψ₂`. -/
def IsSeparablePureState (ψ : H₁ ⊗[ℂ] H₂) : Prop :=
  TensorProduct.IsDecomposable ℂ ψ

@[simp, grind =]
lemma isSeparablePureState_iff {ψ : H₁ ⊗[ℂ] H₂} :
    IsSeparablePureState ψ ↔ TensorProduct.IsDecomposable ℂ ψ := by rfl

/-- Unit decomposable tensors factor into unit vectors `α_k` and `β_k`. -/
theorem exists_unit_tmul_of_isDecomposable {z : H₁ ⊗[ℂ] H₂} (hz : ‖z‖ = 1)
    (hdec : TensorProduct.IsDecomposable ℂ z) :
    ∃ (α : H₁) (β : H₂), ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ z = α ⊗ₜ[ℂ] β := by
  rw [TensorProduct.isDecomposable_iff] at hdec
  rcases hdec with ⟨m, n, rfl⟩
  rw [TensorProduct.norm_tmul] at hz
  have hm : ‖m‖ ≠ 0 := fun h0 ↦ by simp [h0] at hz
  refine ⟨(‖m‖⁻¹ : ℂ) • m, (‖m‖ : ℂ) • n, ?_, ?_, ?_⟩
  · simp [norm_smul, inv_mul_cancel₀ hm]
  · simp [norm_smul, hz]
  · rw [TensorProduct.smul_tmul, ← smul_assoc, smul_eq_mul]
    norm_cast
    rw [inv_mul_cancel₀ hm, one_smul]

end BipartiteBasic

section BipartiteTensorFD

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [FiniteDimensional ℂ H₂]

/-- An atomic vector family `γ : K → H₁ ⊗[ℂ] H₂` defines a *product atomic partition* (`L610–612`)
if `{|γ_k⟩⟨γ_k|}_k` is an atomic partition and each `γ_k` is decomposable. -/
def IsProductAtomicPartition {K : Type*} [Fintype K] (γ : K → H₁ ⊗[ℂ] H₂) : Prop :=
  (∀ k, ‖γ k‖ = 1) ∧ IsPartition (fun k ↦ projVec (γ k)) ∧
    ∀ k, TensorProduct.IsDecomposable ℂ (γ k)

@[simp, grind =]
lemma isProductAtomicPartition_iff {K : Type*} [Fintype K] {γ : K → H₁ ⊗[ℂ] H₂} :
    IsProductAtomicPartition γ ↔
      (∀ k, ‖γ k‖ = 1) ∧ IsPartition (fun k ↦ projVec (γ k)) ∧
        ∀ k, TensorProduct.IsDecomposable ℂ (γ k) := by rfl

/-- Remark after Proposition 10 (`L887–891`): a product atomic partition
`{C_k = |α_k ⊗ β_k⟩⟨α_k ⊗ β_k|}_k` is commuting with `P ⊗ I` and `I ⊗ Q` whenever
`[P, |α_k⟩⟨α_k|] = 0` and `[Q, |β_k⟩⟨β_k|] = 0` for all `k`. -/
theorem isCommutingPartition_of_tmul {K : Type*} {P : H₁ →L[ℂ] H₁} {Q : H₂ →L[ℂ] H₂}
    {α : K → H₁} {β : K → H₂} (hP : ∀ k, Commute P (projVec (α k)))
    (hQ : ∀ k, Commute Q (projVec (β k))) :
    IsCommutingPartition (bipartiteLeftEvent (H₂ := H₂) P) (bipartiteRightEvent (H₁ := H₁) Q)
      (fun k ↦ projVec (α k ⊗ₜ[ℂ] β k)) := by
  rw [isCommutingPartition_iff]
  intro k
  rw [commute_iff_eq, commute_iff_eq, projVec_tmul]
  have hPk := ContinuousLinearMap.ext_iff.mp (hP k).eq
  have hQk := ContinuousLinearMap.ext_iff.mp (hQ k).eq
  refine ⟨ContinuousLinearMap.coe_inj.mp <| TensorProduct.ext' fun x y ↦ ?_,
    ContinuousLinearMap.coe_inj.mp <| TensorProduct.ext' fun x y ↦ ?_⟩
  · change P (projVec (α k) x) ⊗ₜ[ℂ] projVec (β k) y =
      projVec (α k) (P x) ⊗ₜ[ℂ] projVec (β k) y
    simpa [mul_apply_eq_comp] using congrArg (· ⊗ₜ[ℂ] projVec (β k) y) (hPk x)
  · change projVec (α k) x ⊗ₜ[ℂ] Q (projVec (β k) y) =
      projVec (α k) x ⊗ₜ[ℂ] projVec (β k) (Q y)
    simpa [mul_apply_eq_comp] using congrArg (projVec (α k) x ⊗ₜ[ℂ] ·) (hQk y)

end BipartiteTensorFD

section BipartiteCompleteFD

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [FiniteDimensional ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [FiniteDimensional ℂ H₂]

/-- `P ⊗ I` is a projection whenever `P` is a projection. -/
theorem isStarProjection_bipartiteLeftEvent {P : H₁ →L[ℂ] H₁} (hP : IsStarProjection P) :
    IsStarProjection (bipartiteLeftEvent (H₂ := H₂) P) := by
  rw [bipartiteLeftEvent_def]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← ContinuousLinearMap.rTensor_mul, hP.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_rTensor,
      ← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq]

/-- `I ⊗ Q` is a projection whenever `Q` is a projection. -/
theorem isStarProjection_bipartiteRightEvent {Q : H₂ →L[ℂ] H₂} (hQ : IsStarProjection Q) :
    IsStarProjection (bipartiteRightEvent (H₁ := H₁) Q) := by
  rw [bipartiteRightEvent_def]
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← ContinuousLinearMap.lTensor_mul, hQ.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_lTensor,
      ← ContinuousLinearMap.star_eq_adjoint, hQ.isSelfAdjoint.star_eq]

/-- Strong triviality in bipartite discrete finite systems (`L599–606`, `L858–863`, `L906`): a
partition `C` screens off all correlations of all local event pairs `A = P ⊗ I`, `B = I ⊗ Q` in
every state. -/
def IsBipartiteStronglyTrivialCCS {K : Type*} [Fintype K]
    (C : K → (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)) : Prop :=
  IsPartition C ∧ ∀ ⦃P : H₁ →L[ℂ] H₁⦄ ⦃Q : H₂ →L[ℂ] H₂⦄,
    IsStarProjection P → IsStarProjection Q →
      IsWeaklyTrivialCCS (bipartiteLeftEvent (H₂ := H₂) P) (bipartiteRightEvent (H₁ := H₁) Q) C

@[simp, grind =]
lemma isBipartiteStronglyTrivialCCS_iff {K : Type*} [Fintype K]
    {C : K → (H₁ ⊗[ℂ] H₂) →L[ℂ] (H₁ ⊗[ℂ] H₂)} :
    IsBipartiteStronglyTrivialCCS C ↔
      IsPartition C ∧ ∀ ⦃P : H₁ →L[ℂ] H₁⦄ ⦃Q : H₂ →L[ℂ] H₂⦄,
        IsStarProjection P → IsStarProjection Q →
          IsWeaklyTrivialCCS (bipartiteLeftEvent (H₂ := H₂) P)
            (bipartiteRightEvent (H₁ := H₁) Q) C := by rfl

/-- Proposition 10: in bipartite discrete finite systems, every product
atomic partition screens off all correlations of all local event pairs `A = P ⊗ I`, `B = I ⊗ Q`
(`IsBipartiteStronglyTrivialCCS`). -/
theorem isBipartiteStronglyTrivialCCS_of_isProductAtomicPartition {K : Type*} [Fintype K]
    {γ : K → H₁ ⊗[ℂ] H₂} (hprod : IsProductAtomicPartition γ) :
    IsBipartiteStronglyTrivialCCS (fun k ↦ projVec (γ k)) := by
  rcases isProductAtomicPartition_iff.mp hprod with ⟨hnorm, hpart, hdec⟩
  rw [isBipartiteStronglyTrivialCCS_iff]
  refine ⟨hpart, fun P Q _ _ ↦ (isWeaklyTrivialCCS_projVec_iff hnorm hpart).mpr fun k ↦ ?_⟩
  rcases exists_unit_tmul_of_isDecomposable (hnorm k) (hdec k) with ⟨α, β, hα, hβ, hγk⟩
  rw [hγk, bipartiteLeftEvent_mul_bipartiteRightEvent]
  simp only [TensorProduct.mapL_tmul, bipartiteLeftEvent_tmul, bipartiteRightEvent_tmul,
    TensorProduct.inner_tmul, inner_self_eq_norm_sq_to_K, hα, hβ]
  norm_num

end BipartiteCompleteFD

end Papers.arxiv_2411_05468
