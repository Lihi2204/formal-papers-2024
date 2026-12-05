module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar,
   "Local Operations in Multiparty Quantum Systems", arXiv:2411.10710 (v1),
   https://arxiv.org/abs/2411.10710v1.
   Original paper copyright (c) 2024 Mithilesh Kumar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Multipartite Hilbert Tensor Products and Local Operations

This module defines the recursive heterogeneous $N$-fold Hilbert tensor product `MultiTensor H`
for an indexed family of party spaces `H : Fin N → Type u`, pure product tensors, factorwise and
single-site local linear and unitary operators, multipartite Schmidt decomposability, and complete
quantum measurements for `arXiv:2411.10710v1`.

## Main declarations

- `Papers.arxiv_2411_10710.multiTensorBundle`, `Papers.arxiv_2411_10710.MultiTensor`:
  recursive $N$-fold complex Hilbert tensor product over heterogeneous party spaces
  `H : Fin N → Type u` and its inner-product and finite-dimensional instances.
- `Papers.arxiv_2411_10710.pureMultiTensor`, `Papers.arxiv_2411_10710.factorMultiMap`,
  `Papers.arxiv_2411_10710.localMultiOp`, `Papers.arxiv_2411_10710.factorMultiUnitary`,
  `Papers.arxiv_2411_10710.localMultiUnitary`: multipartite product vectors, tensor-factor
  linear maps, single-site local operators, tensor-factor unitaries, and single-site unitaries.
- `Papers.arxiv_2411_10710.IsSchmidtDecomposable`,
  `Papers.arxiv_2411_10710.IsCompleteMeasurement`: multipartite Schmidt decomposability and
  Kraus completeness $\sum_j M_j^\dagger M_j = I$.
- `Papers.arxiv_2411_10710.norm_sq_localMultiOp_schmidt`: squared-norm formula for a local
  operation on a Schmidt-decomposable state.

## Source correspondence

- `main.tex` (`arXiv:2411.10710v1`, lines 181–209): multipartite
  setup and normalization computation for Theorem 2.
-/

public section

namespace Papers.arxiv_2411_10710

open scoped InnerProductSpace TensorProduct

section MultipartiteDefinitions

universe u

/-- Recursive bundle carrying the $N$-fold heterogeneous Hilbert tensor product type together with
its `NormedAddCommGroup` and `InnerProductSpace ℂ` structures. -/
@[expose] noncomputable def multiTensorBundle :
    ∀ {N : ℕ} (H : Fin N → Type u)
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)],
      Σ (T : Type u) (instNT : NormedAddCommGroup T),
        @InnerProductSpace ℂ T Complex.instRCLike instNT.toSeminormedAddCommGroup
  | 0, _, _, _ => ⟨PUnit.{u + 1}, inferInstance, inferInstance⟩
  | 1, H, instN, instI => ⟨H 0, instN 0, instI 0⟩
  | n + 2, H, _, _ =>
    let prev := multiTensorBundle (N := n + 1) (fun i ↦ H i.succ)
    let _ : NormedAddCommGroup prev.1 := prev.2.1
    let _ : InnerProductSpace ℂ prev.1 := prev.2.2
    ⟨H 0 ⊗[ℂ] prev.1, inferInstance, inferInstance⟩

/-- Recursive $N$-fold Hilbert tensor product of a family of complex inner product spaces
`H : Fin N → Type u`. -/
@[expose] def MultiTensor {N : ℕ} (H : Fin N → Type u)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] : Type u :=
  (multiTensorBundle H).1

/-- `NormedAddCommGroup` structure on `MultiTensor H`. -/
@[instance_reducible] noncomputable instance instNormedAddCommGroupMultiTensor
    {N : ℕ} (H : Fin N → Type u)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] :
    NormedAddCommGroup (MultiTensor H) :=
  (multiTensorBundle H).2.1

/-- Complex `InnerProductSpace` structure on `MultiTensor H`. -/
@[instance_reducible] noncomputable instance instInnerProductSpaceMultiTensor
    {N : ℕ} (H : Fin N → Type u)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)] :
    InnerProductSpace ℂ (MultiTensor H) :=
  (multiTensorBundle H).2.2

private theorem instFiniteDimensionalMultiTensorAux :
    ∀ {N : ℕ} (H : Fin N → Type u)
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
      [∀ m, FiniteDimensional ℂ (H m)],
      @FiniteDimensional ℂ (multiTensorBundle H).1 _
        (multiTensorBundle H).2.1.toAddCommGroup
        (multiTensorBundle H).2.2.toModule
  | 0, _, _, _, _ => by
    dsimp [multiTensorBundle]
    refine ⟨⟨∅, Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩⟩
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  | 1, H, _, _, instF => instF 0
  | n + 2, H, _, _, _ =>
    let prev := multiTensorBundle (N := n + 1) (fun i ↦ H i.succ)
    let _ : NormedAddCommGroup prev.1 := prev.2.1
    let _ : InnerProductSpace ℂ prev.1 := prev.2.2
    let _ : FiniteDimensional ℂ prev.1 :=
      instFiniteDimensionalMultiTensorAux (N := n + 1) (fun i ↦ H i.succ)
    Module.Finite.tensorProduct ℂ (H 0) prev.1

/-- `FiniteDimensional ℂ` structure on `MultiTensor H` when every party space is
finite-dimensional. -/
instance instFiniteDimensionalMultiTensor {N : ℕ} (H : Fin N → Type u)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    [∀ m, FiniteDimensional ℂ (H m)] :
    FiniteDimensional ℂ (MultiTensor H) :=
  instFiniteDimensionalMultiTensorAux H

/-- Pure product vector `x 0 ⊗ₜ ... ⊗ₜ x (N - 1)` in `MultiTensor H`. -/
@[expose] noncomputable def pureMultiTensor :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)],
      (∀ m, H m) → MultiTensor H
  | 0, _, _, _, _ => PUnit.unit
  | 1, _, _, _, x => x 0
  | n + 2, H, _, _, x =>
    let rhs : MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) :=
      pureMultiTensor (fun i : Fin (n + 1) ↦ x i.succ)
    (x 0 ⊗ₜ[ℂ] rhs : H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ))

/-- Tensor product of local linear operators `f 0 ⊗ ... ⊗ f (N - 1)` on `MultiTensor H`. -/
@[expose] noncomputable def factorMultiMap :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)],
      (∀ m, H m →ₗ[ℂ] H m) → (MultiTensor H →ₗ[ℂ] MultiTensor H)
  | 0, _, _, _, _ => LinearMap.id
  | 1, _, _, _, f => f 0
  | n + 2, H, _, _, f =>
    let rhs : MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) →ₗ[ℂ]
        MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) :=
      factorMultiMap (fun i : Fin (n + 1) ↦ f i.succ)
    (TensorProduct.map (f 0) rhs :
      H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) →ₗ[ℂ]
        H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ))

/-- Single-site local linear operator acting as `A` on party `p` and identity on all others. -/
@[expose] noncomputable def localMultiOp {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (p : Fin N) (A : H p →ₗ[ℂ] H p) :
    MultiTensor H →ₗ[ℂ] MultiTensor H :=
  factorMultiMap (Function.update (fun m ↦ (LinearMap.id : H m →ₗ[ℂ] H m)) p A)

/-- Definitional characterization of `localMultiOp`. -/
lemma localMultiOp_def {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (p : Fin N) (A : H p →ₗ[ℂ] H p) :
    localMultiOp p A =
      factorMultiMap (Function.update (fun m ↦ (LinearMap.id : H m →ₗ[ℂ] H m)) p A) :=
  rfl

/-- Tensor product of local unitary operators `U 0 ⊗ ... ⊗ U (N - 1)` on `MultiTensor H`. -/
@[expose] noncomputable def factorMultiUnitary :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)],
      (∀ m, H m ≃ₗᵢ[ℂ] H m) → (MultiTensor H ≃ₗᵢ[ℂ] MultiTensor H)
  | 0, H, _, _, _ => LinearIsometryEquiv.refl ℂ (MultiTensor H)
  | 1, _, _, _, U => U 0
  | n + 2, H, _, _, U =>
    let rhs : MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) ≃ₗᵢ[ℂ]
        MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) :=
      factorMultiUnitary (fun i : Fin (n + 1) ↦ U i.succ)
    (TensorProduct.congrIsometry (U 0) rhs :
      H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ) ≃ₗᵢ[ℂ]
        H 0 ⊗[ℂ] MultiTensor (fun i : Fin (n + 1) ↦ H i.succ))

/-- Single-site local unitary acting as `U` on party `p` and identity on all others. -/
@[expose] noncomputable def localMultiUnitary {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (p : Fin N) (U : H p ≃ₗᵢ[ℂ] H p) :
    MultiTensor H ≃ₗᵢ[ℂ] MultiTensor H :=
  factorMultiUnitary (Function.update (fun m ↦ LinearIsometryEquiv.refl ℂ (H m)) p U)

/-- Definitional characterization of `localMultiUnitary`. -/
lemma localMultiUnitary_def {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (p : Fin N) (U : H p ≃ₗᵢ[ℂ] H p) :
    localMultiUnitary p U =
      factorMultiUnitary (Function.update (fun m ↦ LinearIsometryEquiv.refl ℂ (H m)) p U) :=
  rfl

/-- A multipartite vector `ψ : MultiTensor H` is Schmidt decomposable if it expands as
`∑ l, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l)` with strictly positive coefficients `lam`
and partywise orthonormal families `u m`. -/
def IsSchmidtDecomposable {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (ψ : MultiTensor H) : Prop :=
  ∃ (r : ℕ) (lam : Fin r → ℝ) (u : ∀ m, Fin r → H m),
    (∀ l, 0 < lam l) ∧ (∀ m, Orthonormal ℂ (u m)) ∧
    ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l)

/-- Unfolding characterization of `IsSchmidtDecomposable`. -/
@[simp, grind =]
lemma isSchmidtDecomposable_iff {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (ψ : MultiTensor H) :
    IsSchmidtDecomposable ψ ↔
      ∃ (r : ℕ) (lam : Fin r → ℝ) (u : ∀ m, Fin r → H m),
        (∀ l, 0 < lam l) ∧ (∀ m, Orthonormal ℂ (u m)) ∧
        ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l) :=
  Iff.rfl

/-- A family of Kraus operators `M : J → (E →ₗ[ℂ] E)` forms a complete quantum measurement if
`∑ j : J, LinearMap.adjoint (M j) ∘ₗ M j = 1`. -/
def IsCompleteMeasurement {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype J] (M : J → (E →ₗ[ℂ] E)) : Prop :=
  ∑ j : J, LinearMap.adjoint (M j) ∘ₗ M j = 1

/-- Unfolding characterization of `IsCompleteMeasurement`. -/
@[simp, grind =]
lemma isCompleteMeasurement_iff {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype J] (M : J → (E →ₗ[ℂ] E)) :
    IsCompleteMeasurement M ↔ ∑ j : J, LinearMap.adjoint (M j) ∘ₗ M j = 1 :=
  Iff.rfl

/-- Inner product of two pure multipartite product tensors for `1 ≤ N`. -/
@[simp]
theorem inner_pureMultiTensor :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)],
      1 ≤ N → ∀ (x y : ∀ m, H m),
      ⟪pureMultiTensor x, pureMultiTensor y⟫_ℂ = ∏ i : Fin N, ⟪x i, y i⟫_ℂ
  | 0, _, _, _, hN, _, _ => by omega
  | 1, _, _, _, _, x, y => by
    change ⟪x 0, y 0⟫_ℂ = _
    simp
  | n + 2, _, _, _, _, x, y => by
    change ⟪x 0 ⊗ₜ[ℂ] pureMultiTensor (fun i : Fin (n + 1) ↦ x i.succ),
      y 0 ⊗ₜ[ℂ] pureMultiTensor (fun i : Fin (n + 1) ↦ y i.succ)⟫_ℂ = _
    rw [TensorProduct.inner_tmul, inner_pureMultiTensor (by omega : 1 ≤ n + 1)]
    exact (Fin.prod_univ_succ (fun i : Fin (n + 2) ↦ ⟪x i, y i⟫_ℂ)).symm

/-- Action of `factorMultiMap` on a pure product tensor for `1 ≤ N`. -/
@[simp]
theorem factorMultiMap_pureMultiTensor :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)],
      1 ≤ N → ∀ (f : ∀ m, H m →ₗ[ℂ] H m) (x : ∀ m, H m),
      factorMultiMap f (pureMultiTensor x) = pureMultiTensor (fun i ↦ f i (x i))
  | 0, _, _, _, hN, _, _ => by omega
  | 1, _, _, _, _, f, x => rfl
  | n + 2, H, _, _, _, f, x => by
    change TensorProduct.map (f 0)
        (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ) (fun i ↦ f i.succ))
        (x 0 ⊗ₜ[ℂ] pureMultiTensor (fun i : Fin (n + 1) ↦ x i.succ)) =
      f 0 (x 0) ⊗ₜ[ℂ] pureMultiTensor (fun i : Fin (n + 1) ↦ f i.succ (x i.succ))
    rw [TensorProduct.map_tmul, factorMultiMap_pureMultiTensor (by omega : 1 ≤ n + 1)]

/-- Action of `localMultiOp` on a pure product tensor for `1 ≤ N`. -/
@[simp]
theorem localMultiOp_pureMultiTensor {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (hN : 1 ≤ N) (p : Fin N) (A : H p →ₗ[ℂ] H p) (x : ∀ m, H m) :
    localMultiOp p A (pureMultiTensor x) =
      pureMultiTensor (Function.update x p (A (x p))) := by
  rw [localMultiOp_def, factorMultiMap_pureMultiTensor hN]
  congr 1
  ext i
  by_cases hi : i = p
  · subst hi; simp
  · simp [hi]

/-- Underlying linear map of `factorMultiUnitary`. -/
lemma toLinearMap_factorMultiUnitary :
    ∀ {N : ℕ} {H : Fin N → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
      (U : ∀ m, H m ≃ₗᵢ[ℂ] H m),
      (factorMultiUnitary U).toLinearMap =
        factorMultiMap (fun i ↦ (U i).toLinearMap)
  | 0, _, _, _, _ => rfl
  | 1, _, _, _, _ => rfl
  | n + 2, H, _, _, U => by
    change (TensorProduct.congrIsometry (U 0)
        (factorMultiUnitary (H := fun i : Fin (n + 1) ↦ H i.succ)
          (fun i ↦ U i.succ))).toLinearMap =
      TensorProduct.map (U 0).toLinearMap
        (factorMultiMap (H := fun i : Fin (n + 1) ↦ H i.succ)
          (fun i ↦ (U i.succ).toLinearMap))
    rw [← toLinearMap_factorMultiUnitary (fun i : Fin (n + 1) ↦ U i.succ)]
    rfl

/-- Action of `factorMultiUnitary` on a pure product tensor for `1 ≤ N`. -/
@[simp]
theorem factorMultiUnitary_pureMultiTensor {N : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (hN : 1 ≤ N) (U : ∀ m, H m ≃ₗᵢ[ℂ] H m) (x : ∀ m, H m) :
    factorMultiUnitary U (pureMultiTensor x) = pureMultiTensor (fun i ↦ U i (x i)) := by
  change (factorMultiUnitary U).toLinearMap (pureMultiTensor x) = _
  rw [toLinearMap_factorMultiUnitary, factorMultiMap_pureMultiTensor hN]
  rfl

/-- A pure product tensor vanishes whenever any factor vanishes. -/
lemma pureMultiTensor_eq_zero_of_apply_eq_zero :
    ∀ {M : ℕ} {H : Fin M → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
      (k : Fin M) (x : ∀ m, H m), x k = 0 → pureMultiTensor x = 0
  | 0, _, _, _, k, _, _ => Fin.elim0 k
  | 1, _, _, _, k, x, hxk => by
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    exact hxk
  | n + 2, H, _, _, k, x, hxk => by
    refine Fin.cases (fun h0 ↦ ?_) (fun k' hk' ↦ ?_) k hxk
    · change x 0 ⊗ₜ[ℂ] pureMultiTensor (fun i : Fin (n + 1) ↦ x i.succ) = 0
      rw [h0, TensorProduct.zero_tmul]
    · change x 0 ⊗ₜ[ℂ] pureMultiTensor (fun i : Fin (n + 1) ↦ x i.succ) = 0
      rw [pureMultiTensor_eq_zero_of_apply_eq_zero (H := fun i : Fin (n + 1) ↦ H i.succ)
        k' (fun i ↦ x i.succ) hk', TensorProduct.tmul_zero]

/-- Scalar multilinearity of `pureMultiTensor` at a single coordinate `k`. -/
lemma pureMultiTensor_update_smul :
    ∀ {M : ℕ} {H : Fin M → Type u}
      [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
      (k : Fin M) (x : ∀ m, H m) (c : ℂ) (v : H k),
      pureMultiTensor (Function.update x k (c • v)) =
        c • pureMultiTensor (Function.update x k v)
  | 0, _, _, _, k, _, _, _ => Fin.elim0 k
  | 1, _, _, _, k, x, c, v => by
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    change Function.update x 0 (c • v) 0 = c • Function.update x 0 v 0
    simp
  | n + 2, H, _, _, k, x, c, v => by
    refine Fin.cases (fun v0 ↦ ?_) (fun k' vk ↦ ?_) k v
    · change Function.update x 0 (c • v0) 0 ⊗ₜ[ℂ]
          pureMultiTensor (fun i : Fin (n + 1) ↦ Function.update x 0 (c • v0) i.succ) =
        c • (Function.update x 0 v0 0 ⊗ₜ[ℂ]
          pureMultiTensor (fun i : Fin (n + 1) ↦ Function.update x 0 v0 i.succ))
      simp [TensorProduct.smul_tmul']
    · change Function.update x k'.succ (c • vk) 0 ⊗ₜ[ℂ]
          pureMultiTensor (fun i : Fin (n + 1) ↦ Function.update x k'.succ (c • vk) i.succ) =
        c • (Function.update x k'.succ vk 0 ⊗ₜ[ℂ]
          pureMultiTensor (fun i : Fin (n + 1) ↦ Function.update x k'.succ vk i.succ))
      have hsucc (z : H k'.succ) :
          (fun i : Fin (n + 1) ↦ Function.update x k'.succ z i.succ) =
            Function.update (fun i : Fin (n + 1) ↦ x i.succ) k' z := by
        ext i; by_cases hi : i = k'
        · subst hi; simp
        · simp [hi]
      simp only [Function.update_of_ne (Fin.succ_ne_zero k').symm, hsucc,
        pureMultiTensor_update_smul (H := fun i : Fin (n + 1) ↦ H i.succ) k'
          (fun i : Fin (n + 1) ↦ x i.succ) c vk,
        TensorProduct.tmul_smul]

/-- Coordinatewise inner-product collapse for two single-site-updated Schmidt product terms when
`2 ≤ N`. -/
lemma prod_update_inner_of_orthonormal {N r : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (hN : 2 ≤ N) (p : Fin N) {u : ∀ m, Fin r → H m} (hu : ∀ m, Orthonormal ℂ (u m))
    (v₁ v₂ : H p) (l₁ l₂ : Fin r) :
    (∏ i : Fin N, ⟪Function.update (fun m ↦ u m l₁) p v₁ i,
        Function.update (fun m ↦ u m l₂) p v₂ i⟫_ℂ) =
      if l₁ = l₂ then ⟪v₁, v₂⟫_ℂ else 0 := by
  by_cases hl : l₁ = l₂
  · subst hl
    simp only [↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
    have hrest :
        (∏ i ∈ Finset.univ.erase p,
            ⟪Function.update (fun m ↦ u m l₁) p v₁ i,
              Function.update (fun m ↦ u m l₁) p v₂ i⟫_ℂ) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hip : i ≠ p := (Finset.mem_erase.mp hi).1
      have hi1 : ⟪u i l₁, u i l₁⟫_ℂ = 1 := by
        rw [orthonormal_iff_ite.mp (hu i) l₁ l₁]
        simp
      simp only [Function.update_of_ne hip, hi1]
    simp only [Function.update_self, hrest, mul_one]
  · simp only [hl, ↓reduceIte]
    have hm : ∃ m : Fin N, m ≠ p := by
      let m0 : Fin N := ⟨0, by omega⟩
      rcases eq_or_ne m0 p with rfl | h0
      · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by simp [m0])⟩
      · exact ⟨m0, h0⟩
    rcases hm with ⟨m, hmp⟩
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    simp [hmp, orthonormal_iff_ite.mp (hu m) l₁ l₂, hl]

/-- Expansion of the inner product of two real-weighted sums of pure product tensors. -/
lemma inner_schmidt_local_sum {N r : ℕ} {H : Fin N → Type u}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    (h1 : 1 ≤ N) (lam : Fin r → ℝ) (v₁ v₂ : Fin r → ∀ m, H m) :
    ⟪∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (v₁ l),
        ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (v₂ l)⟫_ℂ =
      ∑ l₁ : Fin r, ∑ l₂ : Fin r,
        (lam l₂ : ℂ) * ((lam l₁ : ℂ) * ∏ i : Fin N, ⟪v₁ l₁ i, v₂ l₂ i⟫_ℂ) := by
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_pureMultiTensor h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l₁ _ ↦ by
    rw [Finset.mul_sum]

/-- Adjoint of the rank-one linear operator `|x⟩⟨y|` is `|y⟩⟨x|`. -/
lemma adjoint_rankOne_linearMap {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (x y : E) :
    LinearMap.adjoint (InnerProductSpace.rankOne ℂ x y : E →ₗ[ℂ] E) =
      (InnerProductSpace.rankOne ℂ y x : E →ₗ[ℂ] E) := by
  refine LinearMap.ext fun z ↦ ext_inner_right ℂ fun w ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
    inner_smul_right, inner_conj_symm]
  ring

/-- Squared-norm identity for a local operator `localMultiOp p A` acting on a Schmidt-decomposable
state `ψ` when `2 ≤ N`. -/
theorem norm_sq_localMultiOp_schmidt {N r : ℕ} {H : Fin N → Type u} {ι : Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]
    [Fintype ι] (hN : 2 ≤ N) (p : Fin N) (e : OrthonormalBasis ι ℂ (H p))
    (lam : Fin r → ℝ) (u : ∀ m, Fin r → H m)
    (hu : ∀ m, Orthonormal ℂ (u m)) (A : H p →ₗ[ℂ] H p)
    {ψ : MultiTensor H}
    (hψ : ψ = ∑ l : Fin r, (lam l : ℂ) • pureMultiTensor (fun m ↦ u m l)) :
    ‖localMultiOp p A ψ‖ ^ 2 =
      ∑ k : ι, ∑ l : Fin r, lam l ^ 2 * ‖⟪e k, A (u p l)⟫_ℂ‖ ^ 2 := by
  have h1 : 1 ≤ N := by omega
  let φ := localMultiOp p A ψ
  have hφ :
      φ = ∑ l : Fin r, (lam l : ℂ) •
        pureMultiTensor (Function.update (fun m ↦ u m l) p (A (u p l))) := by
    simp only [φ, hψ, map_sum, map_smul, localMultiOp_pureMultiTensor h1]
  have hinner :
      ⟪φ, φ⟫_ℂ = ∑ l : Fin r, ((lam l ^ 2 * ‖A (u p l)‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => rw [hφ, inner_schmidt_local_sum h1]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    have hterm (l₂ : Fin r) :
        (lam l₂ : ℂ) * ((lam l₁ : ℂ) *
          ∏ i : Fin N, ⟪Function.update (fun m ↦ u m l₁) p (A (u p l₁)) i,
            Function.update (fun m ↦ u m l₂) p (A (u p l₂)) i⟫_ℂ) =
          if l₁ = l₂ then ((lam l₁ ^ 2 * ‖A (u p l₁)‖ ^ 2 : ℝ) : ℂ) else 0 := by
      rw [prod_update_inner_of_orthonormal hN p hu (A (u p l₁)) (A (u p l₂)) l₁ l₂]
      by_cases hl : l₁ = l₂
      · subst hl
        simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.coe_algebraMap]
        ring
      · simp [hl]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hnorm_sq : ‖φ‖ ^ 2 = ∑ l : Fin r, lam l ^ 2 * ‖A (u p l)‖ ^ 2 := by
    have hre := congrArg Complex.re hinner
    have hre_lhs : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      norm_cast
    rw [hre_lhs, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre
  rw [show ‖localMultiOp p A ψ‖ ^ 2 = ‖φ‖ ^ 2 from rfl, hnorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← e.sum_sq_norm_inner_right (A (u p l)), Finset.mul_sum]

end MultipartiteDefinitions

end Papers.arxiv_2411_10710
