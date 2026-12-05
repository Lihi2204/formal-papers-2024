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

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Bipartite Schmidt Decomposition and Reduced Density Operators

This module provides the finite-dimensional Hilbert-space Schmidt decomposition and partial-trace
reduced density operators used across the formalization of `arXiv:2411.10710v1`.

## Main declarations

- `Papers.arxiv_2411_10710.exists_orthonormalBasis_of_orthonormal`: extends any finite
  orthonormal family in a finite-dimensional complex Hilbert space to an orthonormal basis.
- `Papers.arxiv_2411_10710.exists_bipartite_schmidt_decomposition`: Schmidt decomposition of an
  arbitrary bipartite vector $\psi \in H_A \otimes_{\mathbb{C}} H_B$ with strictly positive
  Schmidt coefficients.
- `Papers.arxiv_2411_10710.sliceLeft`, `Papers.arxiv_2411_10710.sliceRight`: partial inner
  product contractions on $H_A \otimes_{\mathbb{C}} H_B$.
- `Papers.arxiv_2411_10710.reducedDensityRight`,
  `Papers.arxiv_2411_10710.reducedDensityLeft`: reduced density operators
  $\rho_B = \mathrm{Tr}_A(|\psi\rangle\langle\psi|)$ and
  $\rho_A = \mathrm{Tr}_B(|\psi\rangle\langle\psi|)$.
- `Papers.arxiv_2411_10710.reducedDensityRight_eq_sum_rankOne`,
  `Papers.arxiv_2411_10710.reducedDensityLeft_eq_sum_rankOne`: spectral expansions of $\rho_B$
  and $\rho_A$ in a Schmidt decomposition.
- `Papers.arxiv_2411_10710.isDensityOperator_reducedDensityRight`,
  `Papers.arxiv_2411_10710.isDensityOperator_reducedDensityLeft`: verification that $\rho_B$ and
  $\rho_A$ are density operators (`QuantumInformation.IsDensityOperator`) whenever $\psi$ is a
  normalized state.

## Source correspondence

- Background Schmidt decompositions and reduced density operators for
  `main.tex` (`arXiv:2411.10710v1`).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2411_10710

open scoped InnerProductSpace TensorProduct ComplexOrder

section OrthonormalAndSchmidt

/-- Extends a finite orthonormal family `u : Fin r → H` in a finite-dimensional complex Hilbert
space to an orthonormal basis indexed by `Fin r ⊕ Fin k`. -/
theorem exists_orthonormalBasis_of_orthonormal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {r : ℕ} {u : Fin r → H} (hu : Orthonormal ℂ u) :
    ∃ (k : ℕ) (e : OrthonormalBasis (Fin r ⊕ Fin k) ℂ H), ∀ i : Fin r, e (Sum.inl i) = u i := by
  let K : Submodule ℂ H := Submodule.span ℂ (Set.range u)
  let k : ℕ := Module.finrank ℂ Kᗮ
  let bPerp : OrthonormalBasis (Fin k) ℂ Kᗮ := stdOrthonormalBasis ℂ Kᗮ
  let f : Fin r ⊕ Fin k → H := Sum.elim u (fun j ↦ (bPerp j : H))
  have hf_orth : Orthonormal ℂ f := by
    rw [orthonormal_iff_ite]
    rintro (i₁ | j₁) (i₂ | j₂)
    · simp [f, orthonormal_iff_ite.mp hu i₁ i₂]
    · simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact (bPerp j₂).2 (u i₁) (Submodule.subset_span (Set.mem_range_self i₁))
    · simp only [f, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact inner_eq_zero_symm.mpr
        ((bPerp j₁).2 (u i₂) (Submodule.subset_span (Set.mem_range_self i₂)))
    · simpa [f] using orthonormal_iff_ite.mp bPerp.orthonormal j₁ j₂
  have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
    intro x _
    have hxK : K.starProjection x ∈ Submodule.span ℂ (Set.range f) := by
      refine Submodule.span_mono (fun y hy ↦ ?_) (K.starProjection_apply_mem x)
      rcases hy with ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩
    have hyPerp : x - K.starProjection x ∈ Kᗮ :=
      K.sub_starProjection_mem_orthogonal x
    let y : Kᗮ := ⟨x - K.starProjection x, hyPerp⟩
    have hy_eq : (y : H) = ∑ j : Fin k, bPerp.repr y j • (bPerp j : H) := by
      have hy_repr := bPerp.sum_repr y
      simpa using congrArg Subtype.val hy_repr.symm
    have hy_mem : (y : H) ∈ Submodule.span ℂ (Set.range f) := by
      rw [hy_eq]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
    have hsum : K.starProjection x + (y : H) = x := add_sub_cancel _ _
    rw [← hsum]
    exact Submodule.add_mem _ hxK hy_mem
  refine ⟨k, OrthonormalBasis.mk hf_orth hf_span, fun i ↦ ?_⟩
  simp [f]

/-- **Bipartite Schmidt Decomposition**: every vector `ψ` in the Hilbert tensor product
`H_A ⊗[ℂ] H_B` of two finite-dimensional complex inner product spaces decomposes as
`∑ i, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)` for strictly positive real Schmidt coefficients `lam`
and orthonormal families `u_A` in `H_A` and `u_B` in `H_B`. -/
theorem exists_bipartite_schmidt_decomposition
    {H_A H_B : Type*} [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    (ψ : H_A ⊗[ℂ] H_B) :
    ∃ (r : ℕ) (lam : Fin r → ℝ) (u_A : Fin r → H_A) (u_B : Fin r → H_B),
      (∀ i, 0 < lam i) ∧ Orthonormal ℂ u_A ∧ Orthonormal ℂ u_B ∧
      ψ = ∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i) := by
  classical
  let eA := stdOrthonormalBasis ℂ H_A
  let eB := stdOrthonormalBasis ℂ H_B
  let c : Fin (Module.finrank ℂ H_A) → Fin (Module.finrank ℂ H_B) → ℂ :=
    fun a b ↦ (eA.tensorProduct eB).repr ψ (a, b)
  let T : H_B →ₗ[ℂ] H_A :=
    ∑ a, ∑ b, c a b • (InnerProductSpace.rankOne ℂ (eA a) (eB b)).toLinearMap
  obtain ⟨v, w, hv, hw, hT⟩ := T.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let p : ℕ := min (Module.finrank ℂ H_B) (Module.finrank ℂ H_A)
  let wB : Fin p → H_B := fun k ↦ ∑ b, ⟪v k, eB b⟫_ℂ • eB b
  have hwB : Orthonormal ℂ wB := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    simp only [wB, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp eB.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hswap :
        ∑ x, ⟪v k₂, eB x⟫_ℂ * starRingEnd ℂ ⟪v k₁, eB x⟫_ℂ =
          ∑ x, ⟪v k₂, eB x⟫_ℂ * ⟪eB x, v k₁⟫_ℂ := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [inner_conj_symm]
    rw [hswap, eB.sum_inner_mul_inner, orthonormal_iff_ite.mp hv k₂ k₁]
    by_cases h : k₁ = k₂ <;> simp [h, Ne.symm]
  have hψ_p : ψ = ∑ k : Fin p, (T.singularValues k : ℂ) • (w k ⊗ₜ[ℂ] wB k) := by
    rw [TensorProduct.ext_iff_inner_left]
    intro x y
    have hinner_basis (a : Fin (Module.finrank ℂ H_A)) (b : Fin (Module.finrank ℂ H_B)) :
        ⟪eA a ⊗ₜ[ℂ] eB b, ∑ k : Fin p, (T.singularValues k : ℂ) • (w k ⊗ₜ[ℂ] wB k)⟫_ℂ =
          ⟪eA a ⊗ₜ[ℂ] eB b, ψ⟫_ℂ := by
      have hLHS :
          ⟪eA a ⊗ₜ[ℂ] eB b, ∑ k : Fin p, (T.singularValues k : ℂ) • (w k ⊗ₜ[ℂ] wB k)⟫_ℂ =
            ∑ k : Fin p, (T.singularValues k : ℂ) * ⟪eA a, w k⟫_ℂ * ⟪eB b, wB k⟫_ℂ := by
        simp only [inner_sum, inner_smul_right, TensorProduct.inner_tmul, mul_assoc]
      have hwB_inner (k : Fin p) : ⟪eB b, wB k⟫_ℂ = ⟪v k, eB b⟫_ℂ := by
        simp [wB, inner_sum, inner_smul_right, orthonormal_iff_ite.mp eB.orthonormal]
      have hT_inner : ⟪eA a, T (eB b)⟫_ℂ = c a b := by
        simp [T, inner_sum, inner_smul_right, orthonormal_iff_ite.mp eA.orthonormal,
          orthonormal_iff_ite.mp eB.orthonormal]
      have hT_svd :
          ⟪eA a, T (eB b)⟫_ℂ =
            ∑ k : Fin p, (T.singularValues k : ℂ) * (⟪v k, eB b⟫_ℂ * ⟪eA a, w k⟫_ℂ) := by
        conv_lhs => rw [hT]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right]
        rfl
      have hψ_inner : ⟪eA a ⊗ₜ[ℂ] eB b, ψ⟫_ℂ = c a b := by
        have hrepr := (eA.tensorProduct eB).repr_apply_apply ψ (a, b)
        simpa [c, OrthonormalBasis.tensorProduct_apply] using hrepr.symm
      rw [hLHS, hψ_inner, ← hT_inner, hT_svd]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hwB_inner, mul_assoc, mul_comm ⟪eA a, w k⟫_ℂ]
    have hx_eq : x = ∑ a, ⟪eA a, x⟫_ℂ • eA a := (eA.sum_repr' x).symm
    have hy_eq : y = ∑ b, ⟪eB b, y⟫_ℂ • eB b := (eB.sum_repr' y).symm
    conv_lhs => rw [hx_eq, hy_eq]
    conv_rhs => rw [hx_eq, hy_eq]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, inner_sum, sum_inner, inner_smul_left]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, inner_smul_left, ← Finset.mul_sum]
    congr 1
    rw [← inner_sum]
    exact (hinner_basis a b).symm
  let PosIdx := {k : Fin p // 0 < T.singularValues k}
  let r : ℕ := Fintype.card PosIdx
  let eIdx : Fin r ≃ PosIdx := (Fintype.equivFin PosIdx).symm
  refine ⟨r, fun i ↦ T.singularValues (eIdx i).1, fun i ↦ w (eIdx i).1,
    fun i ↦ wB (eIdx i).1, fun i ↦ (eIdx i).2,
    hw.comp _ (Subtype.val_injective.comp eIdx.injective),
    hwB.comp _ (Subtype.val_injective.comp eIdx.injective), ?_⟩
  rw [hψ_p, ← Fintype.sum_subtype_add_sum_subtype (fun k : Fin p ↦ 0 < T.singularValues k)]
  have hzero :
      ∑ k : {k : Fin p // ¬ 0 < T.singularValues k},
        (T.singularValues k.1 : ℂ) • (w k.1 ⊗ₜ[ℂ] wB k.1) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hσ0 : T.singularValues k.1 = 0 :=
      le_antisymm (not_lt.mp k.2) (T.singularValues_nonneg k.1)
    simp [hσ0]
  rw [hzero, add_zero]
  exact (Equiv.sum_comp eIdx (fun k : PosIdx ↦
    (T.singularValues k.1 : ℂ) • (w k.1 ⊗ₜ[ℂ] wB k.1))).symm

end OrthonormalAndSchmidt

section ReducedDensityOperators

/-- Left inner-product slice `x ⊗ₜ y ↦ ⟪z, x⟫_ℂ • y` on `H_A ⊗[ℂ] H_B`. -/
@[expose] noncomputable def sliceLeft {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] (z : H_A) :
    H_A ⊗[ℂ] H_B →ₗ[ℂ] H_B :=
  (TensorProduct.lid ℂ H_B).toLinearMap ∘ₗ LinearMap.rTensor H_B (innerₛₗ ℂ z)

/-- Evaluation of `sliceLeft` on pure tensors. -/
@[simp]
lemma sliceLeft_tmul {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] (z a : H_A) (b : H_B) :
    sliceLeft z (a ⊗ₜ[ℂ] b) = ⟪z, a⟫_ℂ • b := by
  simp [sliceLeft]

/-- Right inner-product slice `x ⊗ₜ y ↦ ⟪w, y⟫_ℂ • x` on `H_A ⊗[ℂ] H_B`. -/
@[expose] noncomputable def sliceRight {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] (w : H_B) :
    H_A ⊗[ℂ] H_B →ₗ[ℂ] H_A :=
  (TensorProduct.rid ℂ H_A).toLinearMap ∘ₗ LinearMap.lTensor H_A (innerₛₗ ℂ w)

/-- Evaluation of `sliceRight` on pure tensors. -/
@[simp]
lemma sliceRight_tmul {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] (w : H_B) (a : H_A) (b : H_B) :
    sliceRight w (a ⊗ₜ[ℂ] b) = ⟪w, b⟫_ℂ • a := by
  simp [sliceRight]

/-- Reduced density operator $\rho_B = \mathrm{Tr}_A(|\psi\rangle\langle\psi|)$ on subsystem $B$
associated with a bipartite state vector $\psi \in H_A \otimes_{\mathbb{C}} H_B$. -/
@[expose] noncomputable def reducedDensityRight {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    (ψ : H_A ⊗[ℂ] H_B) : H_B →ₗ[ℂ] H_B :=
  let eA := stdOrthonormalBasis ℂ H_A
  ∑ a, (InnerProductSpace.rankOne ℂ (sliceLeft (eA a) ψ) (sliceLeft (eA a) ψ)).toLinearMap

/-- Reduced density operator $\rho_A = \mathrm{Tr}_B(|\psi\rangle\langle\psi|)$ on subsystem $A$
associated with a bipartite state vector $\psi \in H_A \otimes_{\mathbb{C}} H_B$. -/
@[expose] noncomputable def reducedDensityLeft {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    (ψ : H_A ⊗[ℂ] H_B) : H_A →ₗ[ℂ] H_A :=
  let eB := stdOrthonormalBasis ℂ H_B
  ∑ b, (InnerProductSpace.rankOne ℂ (sliceRight (eB b) ψ) (sliceRight (eB b) ψ)).toLinearMap

/-- Definitional expansion of `reducedDensityRight`. -/
lemma reducedDensityRight_def {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    (ψ : H_A ⊗[ℂ] H_B) :
    reducedDensityRight ψ =
      let eA := stdOrthonormalBasis ℂ H_A
      ∑ a, (InnerProductSpace.rankOne ℂ (sliceLeft (eA a) ψ) (sliceLeft (eA a) ψ)).toLinearMap :=
  rfl

/-- Definitional expansion of `reducedDensityLeft`. -/
lemma reducedDensityLeft_def {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    (ψ : H_A ⊗[ℂ] H_B) :
    reducedDensityLeft ψ =
      let eB := stdOrthonormalBasis ℂ H_B
      ∑ b, (InnerProductSpace.rankOne ℂ (sliceRight (eB b) ψ) (sliceRight (eB b) ψ)).toLinearMap :=
  rfl

/-- Spectral representation of `reducedDensityRight ψ` in any Schmidt decomposition
`ψ = ∑ i, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)`. -/
theorem reducedDensityRight_eq_sum_rankOne {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    {r : ℕ} {lam : Fin r → ℝ} {u_A : Fin r → H_A} {u_B : Fin r → H_B}
    (huA : Orthonormal ℂ u_A) (ψ : H_A ⊗[ℂ] H_B)
    (hψ : ψ = ∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)) :
    reducedDensityRight ψ =
      ∑ i : Fin r, (lam i ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (u_B i) (u_B i)).toLinearMap := by
  rw [reducedDensityRight_def, hψ]
  set eA := stdOrthonormalBasis ℂ H_A
  ext z
  have hslice (a : Fin (Module.finrank ℂ H_A)) :
      sliceLeft (eA a) (∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)) =
        ∑ i : Fin r, ((lam i : ℂ) * ⟪eA a, u_A i⟫_ℂ) • u_B i := by
    simp only [map_sum, map_smul, sliceLeft_tmul, smul_smul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, hslice, sum_inner, inner_smul_left,
    Finset.smul_sum, smul_smul, map_mul, inner_conj_symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (j : Fin r) :
      (∑ x, starRingEnd ℂ (lam j : ℂ) * ⟪u_A j, eA x⟫_ℂ * ⟪u_B j, z⟫_ℂ *
          ((lam i : ℂ) * ⟪eA x, u_A i⟫_ℂ)) =
        (lam j : ℂ) * (lam i : ℂ) * ⟪u_A j, u_A i⟫_ℂ * ⟪u_B j, z⟫_ℂ := by
    have hsum :
        (∑ x, starRingEnd ℂ (lam j : ℂ) * ⟪u_A j, eA x⟫_ℂ * ⟪u_B j, z⟫_ℂ *
            ((lam i : ℂ) * ⟪eA x, u_A i⟫_ℂ)) =
          (lam j : ℂ) * (lam i : ℂ) * ⟪u_B j, z⟫_ℂ *
            ∑ x, ⟪u_A j, eA x⟫_ℂ * ⟪eA x, u_A i⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Complex.conj_ofReal]
      ring
    rw [hsum, eA.sum_inner_mul_inner]
    ring
  simp_rw [hterm, orthonormal_iff_ite.mp huA]
  simp [sq]

/-- Spectral representation of `reducedDensityLeft ψ` in any Schmidt decomposition
`ψ = ∑ i, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)`. -/
theorem reducedDensityLeft_eq_sum_rankOne {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {r : ℕ} {lam : Fin r → ℝ} {u_A : Fin r → H_A} {u_B : Fin r → H_B}
    (huB : Orthonormal ℂ u_B) (ψ : H_A ⊗[ℂ] H_B)
    (hψ : ψ = ∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)) :
    reducedDensityLeft ψ =
      ∑ i : Fin r, (lam i ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (u_A i) (u_A i)).toLinearMap := by
  rw [reducedDensityLeft_def, hψ]
  set eB := stdOrthonormalBasis ℂ H_B
  ext z
  have hslice (b : Fin (Module.finrank ℂ H_B)) :
      sliceRight (eB b) (∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)) =
        ∑ i : Fin r, ((lam i : ℂ) * ⟪eB b, u_B i⟫_ℂ) • u_A i := by
    simp only [map_sum, map_smul, sliceRight_tmul, smul_smul]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, hslice, sum_inner, inner_smul_left,
    Finset.smul_sum, smul_smul, map_mul, inner_conj_symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (j : Fin r) :
      (∑ x, starRingEnd ℂ (lam j : ℂ) * ⟪u_B j, eB x⟫_ℂ * ⟪u_A j, z⟫_ℂ *
          ((lam i : ℂ) * ⟪eB x, u_B i⟫_ℂ)) =
        (lam j : ℂ) * (lam i : ℂ) * ⟪u_B j, u_B i⟫_ℂ * ⟪u_A j, z⟫_ℂ := by
    have hsum :
        (∑ x, starRingEnd ℂ (lam j : ℂ) * ⟪u_B j, eB x⟫_ℂ * ⟪u_A j, z⟫_ℂ *
            ((lam i : ℂ) * ⟪eB x, u_B i⟫_ℂ)) =
          (lam j : ℂ) * (lam i : ℂ) * ⟪u_A j, z⟫_ℂ *
            ∑ x, ⟪u_B j, eB x⟫_ℂ * ⟪eB x, u_B i⟫_ℂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Complex.conj_ofReal]
      ring
    rw [hsum, eB.sum_inner_mul_inner]
    ring
  simp_rw [hterm, orthonormal_iff_ite.mp huB]
  simp [sq]

/-- Action of `reducedDensityRight ψ` on a Schmidt vector `u_B j`. -/
lemma reducedDensityRight_apply_schmidt {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    {r : ℕ} {lam : Fin r → ℝ} {u_A : Fin r → H_A} {u_B : Fin r → H_B}
    (huA : Orthonormal ℂ u_A) (huB : Orthonormal ℂ u_B) (ψ : H_A ⊗[ℂ] H_B)
    (hψ : ψ = ∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)) (j : Fin r) :
    reducedDensityRight ψ (u_B j) = (lam j ^ 2 : ℂ) • u_B j := by
  rw [reducedDensityRight_eq_sum_rankOne huA ψ hψ]
  simp [orthonormal_iff_ite.mp huB]

/-- Action of `reducedDensityLeft ψ` on a Schmidt vector `u_A j`. -/
lemma reducedDensityLeft_apply_schmidt {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {r : ℕ} {lam : Fin r → ℝ} {u_A : Fin r → H_A} {u_B : Fin r → H_B}
    (huA : Orthonormal ℂ u_A) (huB : Orthonormal ℂ u_B) (ψ : H_A ⊗[ℂ] H_B)
    (hψ : ψ = ∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)) (j : Fin r) :
    reducedDensityLeft ψ (u_A j) = (lam j ^ 2 : ℂ) • u_A j := by
  rw [reducedDensityLeft_eq_sum_rankOne huB ψ hψ]
  simp [orthonormal_iff_ite.mp huA]

private lemma isPositive_rankOne_linearMap {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u : H) :
    (InnerProductSpace.rankOne ℂ u u : H →ₗ[ℂ] H).IsPositive := by
  rw [LinearMap.isPositive_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · intro x y
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left,
      inner_smul_right]
    rw [inner_conj_symm x u, mul_comm]
  · simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_smul_left]
    rw [RCLike.conj_mul]
    positivity

private lemma sum_schmidt_sq_eq_norm_sq {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    {r : ℕ} {lam : Fin r → ℝ} {u_A : Fin r → H_A} {u_B : Fin r → H_B}
    (huA : Orthonormal ℂ u_A) (huB : Orthonormal ℂ u_B) (ψ : H_A ⊗[ℂ] H_B)
    (hψ : ψ = ∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)) :
    ∑ i : Fin r, lam i ^ 2 = ‖ψ‖ ^ 2 := by
  have hinner : ⟪ψ, ψ⟫_ℂ = ∑ i : Fin r, (lam i ^ 2 : ℂ) := by
    conv_lhs => rw [hψ]
    simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, TensorProduct.inner_tmul,
      orthonormal_iff_ite.mp huA, orthonormal_iff_ite.mp huB, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hre := congrArg Complex.re hinner
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre
  exact_mod_cast hre.symm

/-- For any normalized bipartite state `ψ`, `reducedDensityRight ψ` is a density operator. -/
theorem isDensityOperator_reducedDensityRight {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {ψ : H_A ⊗[ℂ] H_B} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsDensityOperator (reducedDensityRight ψ) := by
  obtain ⟨r, lam, u_A, u_B, _, huA, huB, hdecomp⟩ := exists_bipartite_schmidt_decomposition ψ
  rw [QuantumInformation.isDensityOperator_iff, reducedDensityRight_eq_sum_rankOne huA ψ hdecomp]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_induction _ (fun T : H_B →ₗ[ℂ] H_B ↦ T.IsPositive)
      (fun _ _ ha hb ↦ ha.add hb) (by simp [LinearMap.isPositive_iff]) fun i _ ↦ ?_
    exact (isPositive_rankOne_linearMap (u_B i)).smul_of_nonneg
      (by exact_mod_cast sq_nonneg (lam i))
  · simp only [map_sum, map_smul, QuantumInformation.trace_rankOne_self_eq_norm_sq,
      huB.norm_eq_one, smul_eq_mul]
    have hnorm : ‖ψ‖ = 1 := Iff.mp (QuantumInformation.isNormalizedState_iff ψ) hψ
    have hsum := sum_schmidt_sq_eq_norm_sq huA huB ψ hdecomp
    rw [hnorm, one_pow] at hsum
    simpa using congrArg (fun x : ℝ ↦ (x : ℂ)) hsum

/-- For any normalized bipartite state `ψ`, `reducedDensityLeft ψ` is a density operator. -/
theorem isDensityOperator_reducedDensityLeft {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {ψ : H_A ⊗[ℂ] H_B} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsDensityOperator (reducedDensityLeft ψ) := by
  obtain ⟨r, lam, u_A, u_B, _, huA, huB, hdecomp⟩ := exists_bipartite_schmidt_decomposition ψ
  rw [QuantumInformation.isDensityOperator_iff, reducedDensityLeft_eq_sum_rankOne huB ψ hdecomp]
  refine ⟨?_, ?_⟩
  · refine Finset.sum_induction _ (fun T : H_A →ₗ[ℂ] H_A ↦ T.IsPositive)
      (fun _ _ ha hb ↦ ha.add hb) (by simp [LinearMap.isPositive_iff]) fun i _ ↦ ?_
    exact (isPositive_rankOne_linearMap (u_A i)).smul_of_nonneg
      (by exact_mod_cast sq_nonneg (lam i))
  · simp only [map_sum, map_smul, QuantumInformation.trace_rankOne_self_eq_norm_sq,
      huA.norm_eq_one, smul_eq_mul]
    have hnorm : ‖ψ‖ = 1 := Iff.mp (QuantumInformation.isNormalizedState_iff ψ) hψ
    have hsum := sum_schmidt_sq_eq_norm_sq huA huB ψ hdecomp
    rw [hnorm, one_pow] at hsum
    simpa using congrArg (fun x : ℝ ↦ (x : ℂ)) hsum

end ReducedDensityOperators

end Papers.arxiv_2411_10710
