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
public import Papers.arxiv_2411_10710.SchmidtAndDensity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tripartite Schmidt Decomposition and Reduced Density Matrices

This module formalizes the tripartite Schmidt product-basis expansion and reduced density
operator / matrix-product identities for `arXiv:2411.10710v1`.

## Main declarations

- `Papers.arxiv_2411_10710.assocA_BC`: unitary associator
  $(H_A \otimes_{\mathbb{C}} H_B) \otimes_{\mathbb{C}} H_C \simeq_{\ell^2}
  H_A \otimes_{\mathbb{C}} (H_B \otimes_{\mathbb{C}} H_C)$.
- `Papers.arxiv_2411_10710.assocB_AC`: unitary bipartition swap
  $H_A \otimes_{\mathbb{C}} (H_B \otimes_{\mathbb{C}} H_C) \simeq_{\ell^2}
  H_B \otimes_{\mathbb{C}} (H_A \otimes_{\mathbb{C}} H_C)$.
- `Papers.arxiv_2411_10710.tripartiteReducedA`,
  `Papers.arxiv_2411_10710.tripartiteReducedB`,
  `Papers.arxiv_2411_10710.tripartiteReducedC`: single-party reduced density operators
  $\rho_A$, $\rho_B$, and $\rho_C$ of a tripartite vector
  $\psi \in H_A \otimes_{\mathbb{C}} (H_B \otimes_{\mathbb{C}} H_C)$.
- `Papers.arxiv_2411_10710.exists_tripartite_schmidt_decomposition`,
  `Papers.arxiv_2411_10710.tripartite_schmidt_decomposition`,
  `Papers.arxiv_2411_10710.tripartite_schmidt_basis_decomposition`: expansion of an arbitrary
  tripartite state in the product of the three bipartition Schmidt families.
- `Papers.arxiv_2411_10710.tripartite_reducedDensity_and_matrix_mul`: spectral decompositions of
  $\rho_A, \rho_B, \rho_C$ and matricization identities $A A^\dagger = D_A$,
  $B B^\dagger = D_B$, and $C C^\dagger = D_C$.

## Source correspondence

- `main.tex` (`arXiv:2411.10710v1`, lines 211–257):
  Theorem 3 (`exists_tripartite_schmidt_decomposition`, `tripartite_schmidt_decomposition`,
  `tripartite_schmidt_basis_decomposition`) and Lemma 1
  (`tripartite_reducedDensity_and_matrix_mul`).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2411_10710

open scoped InnerProductSpace TensorProduct ComplexOrder Matrix

section TripartiteBipartitions

/-- Unitary associator between `(H_A ⊗[ℂ] H_B) ⊗[ℂ] H_C` and `H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)`. -/
@[expose] noncomputable def assocA_BC (H_A H_B H_C : Type*)
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] :
    (H_A ⊗[ℂ] H_B) ⊗[ℂ] H_C ≃ₗᵢ[ℂ] H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C) :=
  TensorProduct.assocIsometry ℂ H_A H_B H_C

/-- Definitional characterization of `assocA_BC`. -/
lemma assocA_BC_def (H_A H_B H_C : Type*)
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] :
    assocA_BC H_A H_B H_C = TensorProduct.assocIsometry ℂ H_A H_B H_C := rfl

/-- Evaluation of `assocA_BC` on general tensors. -/
@[simp]
lemma assocA_BC_apply {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (x : (H_A ⊗[ℂ] H_B) ⊗[ℂ] H_C) :
    assocA_BC H_A H_B H_C x = TensorProduct.assoc ℂ H_A H_B H_C x := rfl

/-- Evaluation of `(assocA_BC H_A H_B H_C).symm` on general tensors. -/
@[simp]
lemma assocA_BC_symm_apply {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (x : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :
    (assocA_BC H_A H_B H_C).symm x = (TensorProduct.assoc ℂ H_A H_B H_C).symm x := rfl

/-- Unitary bipartition rearrangement from `H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)` to
`H_B ⊗[ℂ] (H_A ⊗[ℂ] H_C)` isolating subsystem `B` on the left. -/
@[expose] noncomputable def assocB_AC (H_A H_B H_C : Type*)
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] :
    H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C) ≃ₗᵢ[ℂ] H_B ⊗[ℂ] (H_A ⊗[ℂ] H_C) :=
  ((assocA_BC H_A H_B H_C).symm.trans
    ((TensorProduct.commIsometry ℂ H_A H_B).rTensor H_C)).trans
    (TensorProduct.assocIsometry ℂ H_B H_A H_C)

/-- Definitional characterization of `assocB_AC`. -/
lemma assocB_AC_def (H_A H_B H_C : Type*)
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] :
    assocB_AC H_A H_B H_C =
      ((assocA_BC H_A H_B H_C).symm.trans
        ((TensorProduct.commIsometry ℂ H_A H_B).rTensor H_C)).trans
        (TensorProduct.assocIsometry ℂ H_B H_A H_C) := rfl

/-- Evaluation of `assocB_AC` on pure tensors `a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)`. -/
@[simp]
lemma assocB_AC_tmul {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (a : H_A) (b : H_B) (c : H_C) :
    assocB_AC H_A H_B H_C (a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c)) = b ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] c) := by
  simp [assocB_AC_def]

/-- Evaluation of `(assocB_AC H_A H_B H_C).symm` on pure tensors `b ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] c)`. -/
@[simp]
lemma assocB_AC_symm_tmul {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (a : H_A) (b : H_B) (c : H_C) :
    (assocB_AC H_A H_B H_C).symm (b ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] c)) = a ⊗ₜ[ℂ] (b ⊗ₜ[ℂ] c) := by
  simp [assocB_AC_def, LinearIsometryEquiv.symm_rTensor]

/-- Reduced density operator $\rho_A$ on subsystem $A$ of a tripartite vector
$\psi \in H_A \otimes_{\mathbb{C}} (H_B \otimes_{\mathbb{C}} H_C)$. -/
@[expose] noncomputable def tripartiteReducedA {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) : H_A →ₗ[ℂ] H_A :=
  reducedDensityLeft ψ

/-- Definitional characterization of `tripartiteReducedA`. -/
lemma tripartiteReducedA_def {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :
    tripartiteReducedA ψ = reducedDensityLeft ψ := rfl

/-- Pointwise evaluation of `tripartiteReducedA`. -/
@[simp]
lemma tripartiteReducedA_apply {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) (x : H_A) :
    tripartiteReducedA ψ x = reducedDensityLeft ψ x := rfl

/-- Reduced density operator $\rho_B$ on subsystem $B$ of a tripartite vector
$\psi \in H_A \otimes_{\mathbb{C}} (H_B \otimes_{\mathbb{C}} H_C)$. -/
@[expose] noncomputable def tripartiteReducedB {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) : H_B →ₗ[ℂ] H_B :=
  reducedDensityLeft (assocB_AC H_A H_B H_C ψ)

/-- Definitional characterization of `tripartiteReducedB`. -/
lemma tripartiteReducedB_def {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :
    tripartiteReducedB ψ = reducedDensityLeft (assocB_AC H_A H_B H_C ψ) := rfl

/-- Pointwise evaluation of `tripartiteReducedB`. -/
@[simp]
lemma tripartiteReducedB_apply {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) (y : H_B) :
    tripartiteReducedB ψ y = reducedDensityLeft (assocB_AC H_A H_B H_C ψ) y := rfl

/-- Reduced density operator $\rho_C$ on subsystem $C$ of a tripartite vector
$\psi \in H_A \otimes_{\mathbb{C}} (H_B \otimes_{\mathbb{C}} H_C)$. -/
@[expose] noncomputable def tripartiteReducedC {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) : H_C →ₗ[ℂ] H_C :=
  reducedDensityRight ((assocA_BC H_A H_B H_C).symm ψ)

/-- Definitional characterization of `tripartiteReducedC`. -/
lemma tripartiteReducedC_def {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :
    tripartiteReducedC ψ = reducedDensityRight ((assocA_BC H_A H_B H_C).symm ψ) := rfl

/-- Pointwise evaluation of `tripartiteReducedC`. -/
@[simp]
lemma tripartiteReducedC_apply {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) (z : H_C) :
    tripartiteReducedC ψ z = reducedDensityRight ((assocA_BC H_A H_B H_C).symm ψ) z := rfl

end TripartiteBipartitions

section TripartiteSchmidtExpansion

/-- Expansion of any tripartite vector `ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)` in the product basis
induced by orthonormal bases `e_A`, `e_B`, and `e_C`. -/
theorem tripartite_basis_repr_eq {H_A H_B H_C ι_A ι_B ι_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    [Fintype ι_A] [Fintype ι_B] [Fintype ι_C]
    (e_A : OrthonormalBasis ι_A ℂ H_A)
    (e_B : OrthonormalBasis ι_B ℂ H_B)
    (e_C : OrthonormalBasis ι_C ℂ H_C)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :
    ψ = ∑ l : ι_A, ∑ m : ι_B, ∑ n : ι_C,
      ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ •
        (e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n)) := by
  let eABC := e_A.tensorProduct (e_B.tensorProduct e_C)
  conv_lhs => rw [(eABC.sum_repr' ψ).symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp [eABC]
  rw [OrthonormalBasis.tensorProduct_apply, OrthonormalBasis.tensorProduct_apply]

/-- Full-rank tripartite product-basis decomposition: given orthonormal bases `e_A`, `e_B`, and
`e_C` of `H_A`, `H_B`, and `H_C`, every vector `ψ` expands with coefficients
`a l m n = ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ`. -/
theorem tripartite_schmidt_basis_decomposition {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {r_A r_B r_C : ℕ}
    (e_A : OrthonormalBasis (Fin r_A) ℂ H_A)
    (e_B : OrthonormalBasis (Fin r_B) ℂ H_B)
    (e_C : OrthonormalBasis (Fin r_C) ℂ H_C)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :
    ∃ a : Fin r_A → Fin r_B → Fin r_C → ℂ,
      (ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
        a l m n • (e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n))) ∧
      (∀ l m n, a l m n = ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ) :=
  ⟨fun l m n ↦ ⟪e_A l ⊗ₜ[ℂ] (e_B m ⊗ₜ[ℂ] e_C n), ψ⟫_ℂ,
    tripartite_basis_repr_eq e_A e_B e_C ψ, fun _ _ _ ↦ rfl⟩

/-- Explicit inner-product formula for the coefficients of any tripartite product expansion over
orthonormal families `u_A`, `u_B`, and `u_C`. -/
theorem tripartite_schmidt_coeff_eq_inner {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C]
    {r_A r_B r_C : ℕ}
    {u_A : Fin r_A → H_A} {u_B : Fin r_B → H_B} {u_C : Fin r_C → H_C}
    (huA : Orthonormal ℂ u_A) (huB : Orthonormal ℂ u_B) (huC : Orthonormal ℂ u_C)
    (a : Fin r_A → Fin r_B → Fin r_C → ℂ)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hψ : ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
      a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)))
    (l : Fin r_A) (m : Fin r_B) (n : Fin r_C) :
    a l m n = ⟪u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n), ψ⟫_ℂ := by
  classical
  rw [hψ]
  simp only [inner_sum, inner_smul_right, TensorProduct.inner_tmul,
    orthonormal_iff_ite.mp huA, orthonormal_iff_ite.mp huB, orthonormal_iff_ite.mp huC,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Explicit inner-product expansion of a tripartite vector `ψ` in the product of the three
bipartition Schmidt vector families across `A - BC`, `B - AC`, and `AB - C`. -/
theorem tripartite_schmidt_eq_sum_inner {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {r_A r_B r_C : ℕ}
    {alpha : Fin r_A → ℝ} {u_A : Fin r_A → H_A} {u_BC : Fin r_A → H_B ⊗[ℂ] H_C}
    {beta : Fin r_B → ℝ} {u_B : Fin r_B → H_B} {u_AC : Fin r_B → H_A ⊗[ℂ] H_C}
    {gamma : Fin r_C → ℝ} {u_AB : Fin r_C → H_A ⊗[ℂ] H_B} {u_C : Fin r_C → H_C}
    (huA : Orthonormal ℂ u_A) (huB : Orthonormal ℂ u_B) (huC : Orthonormal ℂ u_C)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hψA : ψ = ∑ l : Fin r_A, (alpha l : ℂ) • (u_A l ⊗ₜ[ℂ] u_BC l))
    (hψB : assocB_AC H_A H_B H_C ψ = ∑ m : Fin r_B, (beta m : ℂ) • (u_B m ⊗ₜ[ℂ] u_AC m))
    (hψC : (assocA_BC H_A H_B H_C).symm ψ =
      ∑ n : Fin r_C, (gamma n : ℂ) • (u_AB n ⊗ₜ[ℂ] u_C n)) :
    ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
      ⟪u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n), ψ⟫_ℂ •
        (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) := by
  classical
  obtain ⟨kA, e_A, he_A⟩ := exists_orthonormalBasis_of_orthonormal huA
  obtain ⟨kB, e_B, he_B⟩ := exists_orthonormalBasis_of_orthonormal huB
  obtain ⟨kC, e_C, he_C⟩ := exists_orthonormalBasis_of_orthonormal huC
  have hvanA (ia : Fin kA) (j : Fin r_B ⊕ Fin kB) (p : Fin r_C ⊕ Fin kC) :
      ⟪e_A (Sum.inr ia) ⊗ₜ[ℂ] (e_B j ⊗ₜ[ℂ] e_C p), ψ⟫_ℂ = 0 := by
    rw [hψA]
    simp only [inner_sum, inner_smul_right, TensorProduct.inner_tmul]
    exact Finset.sum_eq_zero fun l _ ↦ by
      simp [← he_A l, orthonormal_iff_ite.mp e_A.orthonormal]
  have hvanB (i : Fin r_A ⊕ Fin kA) (jb : Fin kB) (p : Fin r_C ⊕ Fin kC) :
      ⟪e_A i ⊗ₜ[ℂ] (e_B (Sum.inr jb) ⊗ₜ[ℂ] e_C p), ψ⟫_ℂ = 0 := by
    rw [← (assocB_AC H_A H_B H_C).inner_map_map, assocB_AC_tmul, hψB]
    simp only [inner_sum, inner_smul_right, TensorProduct.inner_tmul]
    exact Finset.sum_eq_zero fun m _ ↦ by
      simp [← he_B m, orthonormal_iff_ite.mp e_B.orthonormal]
  have hvanC (i : Fin r_A ⊕ Fin kA) (j : Fin r_B ⊕ Fin kB) (pc : Fin kC) :
      ⟪e_A i ⊗ₜ[ℂ] (e_B j ⊗ₜ[ℂ] e_C (Sum.inr pc)), ψ⟫_ℂ = 0 := by
    rw [← (assocA_BC H_A H_B H_C).symm.inner_map_map, hψC]
    simp only [assocA_BC_symm_apply, TensorProduct.assoc_symm_tmul, inner_sum, inner_smul_right,
      TensorProduct.inner_tmul]
    exact Finset.sum_eq_zero fun n _ ↦ by
      simp [← he_C n, orthonormal_iff_ite.mp e_C.orthonormal]
  conv_lhs => rw [tripartite_basis_repr_eq e_A e_B e_C ψ]
  have htailA :
      ∑ ia : Fin kA, ∑ j : Fin r_B ⊕ Fin kB, ∑ p : Fin r_C ⊕ Fin kC,
        ⟪e_A (Sum.inr ia) ⊗ₜ[ℂ] (e_B j ⊗ₜ[ℂ] e_C p), ψ⟫_ℂ •
          (e_A (Sum.inr ia) ⊗ₜ[ℂ] (e_B j ⊗ₜ[ℂ] e_C p)) = 0 :=
    Finset.sum_eq_zero fun ia _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun p _ ↦ by rw [hvanA ia j p, zero_smul]
  rw [Fintype.sum_sum_type, htailA, add_zero]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have htailB :
      ∑ jb : Fin kB, ∑ p : Fin r_C ⊕ Fin kC,
        ⟪e_A (Sum.inl l) ⊗ₜ[ℂ] (e_B (Sum.inr jb) ⊗ₜ[ℂ] e_C p), ψ⟫_ℂ •
          (e_A (Sum.inl l) ⊗ₜ[ℂ] (e_B (Sum.inr jb) ⊗ₜ[ℂ] e_C p)) = 0 :=
    Finset.sum_eq_zero fun jb _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      rw [hvanB (Sum.inl l) jb p, zero_smul]
  rw [Fintype.sum_sum_type, htailB, add_zero]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have htailC :
      ∑ pc : Fin kC,
        ⟪e_A (Sum.inl l) ⊗ₜ[ℂ] (e_B (Sum.inl m) ⊗ₜ[ℂ] e_C (Sum.inr pc)), ψ⟫_ℂ •
          (e_A (Sum.inl l) ⊗ₜ[ℂ] (e_B (Sum.inl m) ⊗ₜ[ℂ] e_C (Sum.inr pc))) = 0 :=
    Finset.sum_eq_zero fun pc _ ↦ by rw [hvanC (Sum.inl l) (Sum.inl m) pc, zero_smul]
  rw [Fintype.sum_sum_type, htailC, add_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [he_A l, he_B m, he_C n]

/-- **Tripartite Schmidt Decomposition**: any tripartite state `ψ` with Schmidt decompositions
across the three bipartitions `A - BC`, `B - AC`, and `AB - C` decomposes as
`∑ l, ∑ m, ∑ n, a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n))`. -/
theorem tripartite_schmidt_decomposition {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {r_A r_B r_C : ℕ}
    {alpha : Fin r_A → ℝ} {u_A : Fin r_A → H_A} {u_BC : Fin r_A → H_B ⊗[ℂ] H_C}
    {beta : Fin r_B → ℝ} {u_B : Fin r_B → H_B} {u_AC : Fin r_B → H_A ⊗[ℂ] H_C}
    {gamma : Fin r_C → ℝ} {u_AB : Fin r_C → H_A ⊗[ℂ] H_B} {u_C : Fin r_C → H_C}
    (huA : Orthonormal ℂ u_A) (huB : Orthonormal ℂ u_B) (huC : Orthonormal ℂ u_C)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hψA : ψ = ∑ l : Fin r_A, (alpha l : ℂ) • (u_A l ⊗ₜ[ℂ] u_BC l))
    (hψB : assocB_AC H_A H_B H_C ψ = ∑ m : Fin r_B, (beta m : ℂ) • (u_B m ⊗ₜ[ℂ] u_AC m))
    (hψC : (assocA_BC H_A H_B H_C).symm ψ =
      ∑ n : Fin r_C, (gamma n : ℂ) • (u_AB n ⊗ₜ[ℂ] u_C n)) :
    ∃ a : Fin r_A → Fin r_B → Fin r_C → ℂ,
      ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
        a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) :=
  ⟨fun l m n ↦ ⟪u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n), ψ⟫_ℂ,
    tripartite_schmidt_eq_sum_inner huA huB huC ψ hψA hψB hψC⟩

/-- **Unconditional Tripartite Schmidt Decomposition**: any tripartite state
`ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)` over finite-dimensional complex Hilbert spaces admits Schmidt
decompositions across all three bipartitions `A - BC`, `B - AC`, and `AB - C` together with
coefficients `a : Fin r_A → Fin r_B → Fin r_C → ℂ` expanding `ψ` in the product of the three
single-party Schmidt vector families `u_A`, `u_B`, and `u_C`. -/
theorem exists_tripartite_schmidt_decomposition {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C)) :
    ∃ (r_A r_B r_C : ℕ)
      (alpha : Fin r_A → ℝ) (u_A : Fin r_A → H_A) (u_BC : Fin r_A → H_B ⊗[ℂ] H_C)
      (beta : Fin r_B → ℝ) (u_B : Fin r_B → H_B) (u_AC : Fin r_B → H_A ⊗[ℂ] H_C)
      (gamma : Fin r_C → ℝ) (u_AB : Fin r_C → H_A ⊗[ℂ] H_B) (u_C : Fin r_C → H_C)
      (a : Fin r_A → Fin r_B → Fin r_C → ℂ),
      (∀ l, 0 < alpha l) ∧ Orthonormal ℂ u_A ∧ Orthonormal ℂ u_BC ∧
      (ψ = ∑ l : Fin r_A, (alpha l : ℂ) • (u_A l ⊗ₜ[ℂ] u_BC l)) ∧
      (∀ m, 0 < beta m) ∧ Orthonormal ℂ u_B ∧ Orthonormal ℂ u_AC ∧
      (assocB_AC H_A H_B H_C ψ = ∑ m : Fin r_B, (beta m : ℂ) • (u_B m ⊗ₜ[ℂ] u_AC m)) ∧
      (∀ n, 0 < gamma n) ∧ Orthonormal ℂ u_AB ∧ Orthonormal ℂ u_C ∧
      ((assocA_BC H_A H_B H_C).symm ψ =
        ∑ n : Fin r_C, (gamma n : ℂ) • (u_AB n ⊗ₜ[ℂ] u_C n)) ∧
      (ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
        a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n))) := by
  obtain ⟨r_A, alpha, u_A, u_BC, halpha, huA, huBC, hψA⟩ :=
    exists_bipartite_schmidt_decomposition ψ
  obtain ⟨r_B, beta, u_B, u_AC, hbeta, huB, huAC, hψB⟩ :=
    exists_bipartite_schmidt_decomposition (assocB_AC H_A H_B H_C ψ)
  obtain ⟨r_C, gamma, u_AB, u_C, hgamma, huAB, huC, hψC⟩ :=
    exists_bipartite_schmidt_decomposition ((assocA_BC H_A H_B H_C).symm ψ)
  obtain ⟨a, htri⟩ := tripartite_schmidt_decomposition huA huB huC ψ hψA hψB hψC
  exact ⟨r_A, r_B, r_C, alpha, u_A, u_BC, beta, u_B, u_AC, gamma, u_AB, u_C, a,
    halpha, huA, huBC, hψA, hbeta, huB, huAC, hψB, hgamma, huAB, huC, hψC, htri⟩

end TripartiteSchmidtExpansion

section TripartiteReducedDensityAndMatrices

private lemma sliceLeft_sum_orthonormal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {r : ℕ} {u : Fin r → E} (hu : Orthonormal ℂ u) (c : Fin r → ℂ) (v : Fin r → F) (i : Fin r) :
    sliceLeft (u i) (∑ j : Fin r, c j • (u j ⊗ₜ[ℂ] v j)) = c i • v i := by
  classical
  simp only [map_sum, map_smul, sliceLeft_tmul, orthonormal_iff_ite.mp hu, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma sliceRight_sum_orthonormal {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {r : ℕ} {v : Fin r → F} (hv : Orthonormal ℂ v) (c : Fin r → ℂ) (u : Fin r → E) (j : Fin r) :
    sliceRight (v j) (∑ i : Fin r, c i • (u i ⊗ₜ[ℂ] v i)) = c j • u j := by
  classical
  simp only [map_sum, map_smul, sliceRight_tmul, orthonormal_iff_ite.mp hv, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma inner_sum_tmul_sum_tmul {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {r₁ r₂ : ℕ} {u : Fin r₁ → E} {v : Fin r₂ → F}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (c d : Fin r₁ → Fin r₂ → ℂ) :
    ⟪∑ i : Fin r₁, ∑ j : Fin r₂, c i j • (u i ⊗ₜ[ℂ] v j),
      ∑ i : Fin r₁, ∑ j : Fin r₂, d i j • (u i ⊗ₜ[ℂ] v j)⟫_ℂ =
      ∑ p : Fin r₁ × Fin r₂, d p.1 p.2 * starRingEnd ℂ (c p.1 p.2) := by
  classical
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, TensorProduct.inner_tmul,
    orthonormal_iff_ite.mp hu, orthonormal_iff_ite.mp hv, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fintype.sum_prod_type]

private lemma inner_smul_orthonormal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} {lam : Fin r → ℝ} {w : Fin r → E} (hw : Orthonormal ℂ w) (i j : Fin r) :
    ⟪(lam j : ℂ) • w j, (lam i : ℂ) • w i⟫_ℂ =
      (Matrix.diagonal fun k : Fin r ↦ (lam k ^ 2 : ℂ)) i j := by
  classical
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    orthonormal_iff_ite.mp hw, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm, sq]

/-- **Tripartite Reduced Density Operators and Matricization Identities**: for any tripartite
vector `ψ` with bipartition Schmidt decompositions across `A - BC`, `B - AC`, and `AB - C`,
each single-party reduced density operator has the expected spectral rank-one expansion and each
bipartition matricization satisfies `M * Mᴴ = D`. -/
theorem tripartite_reducedDensity_and_matrix_mul {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    {r_A r_B r_C : ℕ}
    {alpha : Fin r_A → ℝ} {u_A : Fin r_A → H_A} {u_BC : Fin r_A → H_B ⊗[ℂ] H_C}
    {beta : Fin r_B → ℝ} {u_B : Fin r_B → H_B} {u_AC : Fin r_B → H_A ⊗[ℂ] H_C}
    {gamma : Fin r_C → ℝ} {u_AB : Fin r_C → H_A ⊗[ℂ] H_B} {u_C : Fin r_C → H_C}
    (huA : Orthonormal ℂ u_A) (huBC : Orthonormal ℂ u_BC)
    (huB : Orthonormal ℂ u_B) (huAC : Orthonormal ℂ u_AC)
    (huAB : Orthonormal ℂ u_AB) (huC : Orthonormal ℂ u_C)
    (ψ : H_A ⊗[ℂ] (H_B ⊗[ℂ] H_C))
    (hψA : ψ = ∑ l : Fin r_A, (alpha l : ℂ) • (u_A l ⊗ₜ[ℂ] u_BC l))
    (hψB : assocB_AC H_A H_B H_C ψ = ∑ m : Fin r_B, (beta m : ℂ) • (u_B m ⊗ₜ[ℂ] u_AC m))
    (hψC : (assocA_BC H_A H_B H_C).symm ψ =
      ∑ n : Fin r_C, (gamma n : ℂ) • (u_AB n ⊗ₜ[ℂ] u_C n)) :
    let a : Fin r_A → Fin r_B → Fin r_C → ℂ :=
      fun l m n ↦ ⟪u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n), ψ⟫_ℂ
    let A_mat : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
    let B_mat : Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ := Matrix.of fun m p ↦ a p.1 m p.2
    let C_mat : Matrix (Fin r_C) (Fin r_A × Fin r_B) ℂ := Matrix.of fun n p ↦ a p.1 p.2 n
    (tripartiteReducedA ψ =
      ∑ l : Fin r_A, (alpha l ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (u_A l) (u_A l)).toLinearMap) ∧
    (A_mat * A_matᴴ = Matrix.diagonal fun l ↦ (alpha l ^ 2 : ℂ)) ∧
    (tripartiteReducedB ψ =
      ∑ m : Fin r_B, (beta m ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (u_B m) (u_B m)).toLinearMap) ∧
    (B_mat * B_matᴴ = Matrix.diagonal fun m ↦ (beta m ^ 2 : ℂ)) ∧
    (tripartiteReducedC ψ =
      ∑ n : Fin r_C, (gamma n ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (u_C n) (u_C n)).toLinearMap) ∧
    (C_mat * C_matᴴ = Matrix.diagonal fun n ↦ (gamma n ^ 2 : ℂ)) := by
  classical
  dsimp only
  set a : Fin r_A → Fin r_B → Fin r_C → ℂ :=
    fun l m n ↦ ⟪u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n), ψ⟫_ℂ
  set A_mat : Matrix (Fin r_A) (Fin r_B × Fin r_C) ℂ := Matrix.of fun l p ↦ a l p.1 p.2
  set B_mat : Matrix (Fin r_B) (Fin r_A × Fin r_C) ℂ := Matrix.of fun m p ↦ a p.1 m p.2
  set C_mat : Matrix (Fin r_C) (Fin r_A × Fin r_B) ℂ := Matrix.of fun n p ↦ a p.1 p.2 n
  have htri :
      ψ = ∑ l : Fin r_A, ∑ m : Fin r_B, ∑ n : Fin r_C,
        a l m n • (u_A l ⊗ₜ[ℂ] (u_B m ⊗ₜ[ℂ] u_C n)) :=
    tripartite_schmidt_eq_sum_inner huA huB huC ψ hψA hψB hψC
  have hsliceA (l : Fin r_A) :
      (alpha l : ℂ) • u_BC l = ∑ m : Fin r_B, ∑ n : Fin r_C, a l m n • (u_B m ⊗ₜ[ℂ] u_C n) := by
    have hL : sliceLeft (u_A l) ψ = (alpha l : ℂ) • u_BC l :=
      hψA ▸ sliceLeft_sum_orthonormal huA (fun l' ↦ (alpha l' : ℂ)) u_BC l
    have htri' :
        ψ = ∑ l' : Fin r_A, (1 : ℂ) • (u_A l' ⊗ₜ[ℂ]
          (∑ m : Fin r_B, ∑ n : Fin r_C, a l' m n • (u_B m ⊗ₜ[ℂ] u_C n))) :=
      htri.trans (Finset.sum_congr rfl fun l' _ ↦ by
        simp only [one_smul, TensorProduct.tmul_sum, TensorProduct.tmul_smul])
    exact hL.symm.trans (by
      rw [htri', sliceLeft_sum_orthonormal huA (fun _ ↦ (1 : ℂ)) _ l, one_smul])
  have hsliceB (m : Fin r_B) :
      (beta m : ℂ) • u_AC m = ∑ l : Fin r_A, ∑ n : Fin r_C, a l m n • (u_A l ⊗ₜ[ℂ] u_C n) := by
    have hL : sliceLeft (u_B m) (assocB_AC H_A H_B H_C ψ) = (beta m : ℂ) • u_AC m :=
      hψB ▸ sliceLeft_sum_orthonormal huB (fun m' ↦ (beta m' : ℂ)) u_AC m
    have htriB :
        assocB_AC H_A H_B H_C ψ =
          ∑ m' : Fin r_B, (1 : ℂ) • (u_B m' ⊗ₜ[ℂ]
            (∑ l : Fin r_A, ∑ n : Fin r_C, a l m' n • (u_A l ⊗ₜ[ℂ] u_C n))) := by
      conv_lhs => rw [htri]
      simp only [map_sum, map_smul, assocB_AC_tmul, one_smul, TensorProduct.tmul_sum,
        TensorProduct.tmul_smul]
      exact Finset.sum_comm
    exact hL.symm.trans (by
      rw [htriB, sliceLeft_sum_orthonormal huB (fun _ ↦ (1 : ℂ)) _ m, one_smul])
  have hsliceC (n : Fin r_C) :
      (gamma n : ℂ) • u_AB n = ∑ l : Fin r_A, ∑ m : Fin r_B, a l m n • (u_A l ⊗ₜ[ℂ] u_B m) := by
    have hL :
        sliceRight (u_C n) ((assocA_BC H_A H_B H_C).symm ψ) = (gamma n : ℂ) • u_AB n :=
      hψC ▸ sliceRight_sum_orthonormal huC (fun n' ↦ (gamma n' : ℂ)) u_AB n
    have htriC :
        (assocA_BC H_A H_B H_C).symm ψ =
          ∑ n' : Fin r_C, (1 : ℂ) •
            ((∑ l : Fin r_A, ∑ m : Fin r_B, a l m n' • (u_A l ⊗ₜ[ℂ] u_B m)) ⊗ₜ[ℂ]
              u_C n') := by
      conv_lhs =>
        rw [htri]
        simp only [map_sum, map_smul, assocA_BC_symm_apply, TensorProduct.assoc_symm_tmul]
        arg 2; ext l; rw [Finset.sum_comm]
      simp only [one_smul, TensorProduct.sum_tmul, TensorProduct.smul_tmul']
      exact Finset.sum_comm
    exact hL.symm.trans (by
      rw [htriC, sliceRight_sum_orthonormal huC (fun _ ↦ (1 : ℂ)) _ n, one_smul])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact reducedDensityLeft_eq_sum_rankOne huBC ψ hψA
  · ext l₁ l₂
    rw [Matrix.mul_apply]
    have hinner := congrArg₂ (inner ℂ) (hsliceA l₂) (hsliceA l₁)
    rw [inner_smul_orthonormal huBC l₁ l₂, inner_sum_tmul_sum_tmul huB huC (a l₂) (a l₁)] at hinner
    simpa [A_mat] using hinner.symm
  · exact reducedDensityLeft_eq_sum_rankOne huAC (assocB_AC H_A H_B H_C ψ) hψB
  · ext m₁ m₂
    rw [Matrix.mul_apply]
    have hinner := congrArg₂ (inner ℂ) (hsliceB m₂) (hsliceB m₁)
    rw [inner_smul_orthonormal huAC m₁ m₂,
      inner_sum_tmul_sum_tmul huA huC (fun l n ↦ a l m₂ n) (fun l n ↦ a l m₁ n)] at hinner
    simpa [B_mat] using hinner.symm
  · exact reducedDensityRight_eq_sum_rankOne huAB ((assocA_BC H_A H_B H_C).symm ψ) hψC
  · ext n₁ n₂
    rw [Matrix.mul_apply]
    have hinner := congrArg₂ (inner ℂ) (hsliceC n₂) (hsliceC n₁)
    rw [inner_smul_orthonormal huAB n₁ n₂,
      inner_sum_tmul_sum_tmul huA huB (fun l m ↦ a l m n₂) (fun l m ↦ a l m n₁)] at hinner
    simpa [C_mat] using hinner.symm

end TripartiteReducedDensityAndMatrices

end Papers.arxiv_2411_10710
