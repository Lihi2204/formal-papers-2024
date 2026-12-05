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
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2411_10710.SchmidtAndDensity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local Unitary Simulation in Bipartite Quantum Systems

This module formalizes the necessary and sufficient conditions for simulating a local unitary
operation of Bob by a local unitary operation of Alice on a bipartite pure state
(`main.tex`).

## Main declarations

- `Papers.arxiv_2411_10710.bipartiteUnitary_eq_iff_support`: characterization
  $(U_A \otimes I_B)\psi = (I_A \otimes U_B)\psi$ for an arbitrary bipartite state $\psi$ in terms
  of transpose equality on the Schmidt support, vanishing off-diagonal blocks between distinct
  Schmidt coefficients, and invariance of the right Schmidt support.
- `Papers.arxiv_2411_10710.bipartiteUnitary_eq_iff_of_pos`: characterization
  $(U_A \otimes I_B)\psi = (I_A \otimes U_B)\psi \iff M_A = M_B^{\mathsf{T}} \wedge [M_B, D_B] = 0$
  for states of full Schmidt rank.
- `Papers.arxiv_2411_10710.blockDiagonal_submatrix_mem_unitaryGroup`,
  `Papers.arxiv_2411_10710.commute_diagonal_iff_blockDiagonal`,
  `Papers.arxiv_2411_10710.bipartiteUnitary_eq_iff_blockDiagonal`: block-diagonal unitary
  structure $U_B = \bigoplus_\mu U_\mu$ across the eigenspaces of $\rho_B$.

## Source correspondence

- `main.tex` (`arXiv:2411.10710v1`, lines 124–178):
  Theorem 1 (Schmidt-support characterization, repaired full-Schmidt-rank biconditional, and
  eigenspace block-diagonal unitary decomposition).

## Formalization Notes

- In `arXiv:2411.10710v1` (lines 124–178), the literal biconditional requires full Schmidt rank
  (invertibility of $D$ at line 161); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_10710

open scoped InnerProductSpace TensorProduct ComplexOrder Matrix

section BipartiteUnitarySimulation

private lemma tensorMap_schmidt_expand {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    {r : ℕ} {ι_A ι_B : Type*} [Fintype ι_A] [Fintype ι_B]
    (eA : OrthonormalBasis ι_A ℂ H_A) (eB : OrthonormalBasis ι_B ℂ H_B)
    (lam : Fin r → ℝ) (u_A : Fin r → H_A) (u_B : Fin r → H_B)
    (T_A : H_A →ₗ[ℂ] H_A) (T_B : H_B →ₗ[ℂ] H_B) :
    TensorProduct.map T_A T_B (∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)) =
      ∑ a : ι_A, ∑ b : ι_B,
        (∑ i : Fin r, (lam i : ℂ) * ⟪eA a, T_A (u_A i)⟫_ℂ * ⟪eB b, T_B (u_B i)⟫_ℂ) •
          (eA a ⊗ₜ[ℂ] eB b) := by
  simp only [map_sum, map_smul, TensorProduct.map_tmul]
  have hterm (i : Fin r) :
      (lam i : ℂ) • (T_A (u_A i) ⊗ₜ[ℂ] T_B (u_B i)) =
        ∑ a : ι_A, ∑ b : ι_B,
          ((lam i : ℂ) * ⟪eA a, T_A (u_A i)⟫_ℂ * ⟪eB b, T_B (u_B i)⟫_ℂ) •
            (eA a ⊗ₜ[ℂ] eB b) := by
    have hA : T_A (u_A i) = ∑ a : ι_A, ⟪eA a, T_A (u_A i)⟫_ℂ • eA a :=
      (eA.sum_repr' (T_A (u_A i))).symm
    have hB : T_B (u_B i) = ∑ b : ι_B, ⟪eB b, T_B (u_B i)⟫_ℂ • eB b :=
      (eB.sum_repr' (T_B (u_B i))).symm
    conv_lhs => rw [hA, hB]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, Finset.smul_sum, smul_smul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_comm ⟪eB b, T_B (u_B i)⟫_ℂ]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc
    ∑ i : Fin r, ∑ b : ι_B, ((lam i : ℂ) * ⟪eA a, T_A (u_A i)⟫_ℂ *
        ⟪eB b, T_B (u_B i)⟫_ℂ) • (eA a ⊗ₜ[ℂ] eB b)
        = ∑ b : ι_B, ∑ i : Fin r, ((lam i : ℂ) * ⟪eA a, T_A (u_A i)⟫_ℂ *
            ⟪eB b, T_B (u_B i)⟫_ℂ) • (eA a ⊗ₜ[ℂ] eB b) := Finset.sum_comm
    _ = ∑ b : ι_B, (∑ i : Fin r, (lam i : ℂ) * ⟪eA a, T_A (u_A i)⟫_ℂ *
          ⟪eB b, T_B (u_B i)⟫_ℂ) • (eA a ⊗ₜ[ℂ] eB b) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_smul]

private lemma inner_inr_eq_zero_of_mem_span {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r k : ℕ} {u : Fin r → H} (e : OrthonormalBasis (Fin r ⊕ Fin k) ℂ H)
    (he : ∀ i : Fin r, e (Sum.inl i) = u i)
    {x : H} (hx : x ∈ Submodule.span ℂ (Set.range u)) (j : Fin k) :
    ⟪e (Sum.inr j), x⟫_ℂ = 0 := by
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hx
  rcases hy with ⟨m, rfl⟩
  rw [← he m]
  exact orthonormal_iff_ite.mp e.orthonormal (Sum.inr j) (Sum.inl m)

private lemma expand_of_mem_span_inl {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r k : ℕ} {u : Fin r → H} (e : OrthonormalBasis (Fin r ⊕ Fin k) ℂ H)
    (he : ∀ i : Fin r, e (Sum.inl i) = u i)
    {x : H} (hx : x ∈ Submodule.span ℂ (Set.range u)) :
    x = ∑ i : Fin r, ⟪u i, x⟫_ℂ • u i := by
  have hexp : x = ∑ a : Fin r ⊕ Fin k, ⟪e a, x⟫_ℂ • e a := (e.sum_repr' x).symm
  conv_lhs => rw [hexp, Fintype.sum_sum_type]
  have htail : ∑ j : Fin k, ⟪e (Sum.inr j), x⟫_ℂ • e (Sum.inr j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [inner_inr_eq_zero_of_mem_span e he hx j, zero_smul]
  rw [htail, add_zero]
  simp_rw [he]

private lemma isometry_preserving_span_unitary_coeffs {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {r : ℕ} {u : Fin r → H} (hu : Orthonormal ℂ u)
    (U : H ≃ₗᵢ[ℂ] H) (hspan : ∀ j : Fin r, U (u j) ∈ Submodule.span ℂ (Set.range u)) :
    (∀ j k : Fin r,
      ∑ i : Fin r, ⟪U (u j), u i⟫_ℂ * ⟪u i, U (u k)⟫_ℂ = if j = k then (1 : ℂ) else 0) ∧
    (∀ j k : Fin r,
      ∑ i : Fin r, ⟪u j, U (u i)⟫_ℂ * ⟪U (u i), u k⟫_ℂ = if j = k then (1 : ℂ) else 0) := by
  classical
  obtain ⟨k, e, he⟩ := exists_orthonormalBasis_of_orthonormal hu
  let M : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i l ↦ ⟪u i, U (u l)⟫_ℂ
  have hU_expand (l : Fin r) : U (u l) = ∑ i : Fin r, M i l • u i :=
    expand_of_mem_span_inl e he (hspan l)
  have hMH_M : Mᴴ * M = 1 := by
    ext l₁ l₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ⟪U (u l₁), U (u l₂)⟫_ℂ = if l₁ = l₂ then (1 : ℂ) else 0 := by
      rw [U.inner_map_map, orthonormal_iff_ite.mp hu l₁ l₂]
    have hcalc : ⟪U (u l₁), U (u l₂)⟫_ℂ = ∑ i : Fin r, Mᴴ l₁ i * M i l₂ := by
      conv_lhs => rw [hU_expand l₁, hU_expand l₂]
      simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp hu, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, M,
        Matrix.of_apply, RCLike.star_def, inner_conj_symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact hcalc.symm.trans hinner
  have hM_MH : M * Mᴴ = 1 := (mul_eq_one_comm).mp hMH_M
  refine ⟨fun j k ↦ ?_, fun j k ↦ ?_⟩
  · have h := congr_fun₂ hMH_M j k
    simpa [Matrix.mul_apply, Matrix.one_apply, M, RCLike.star_def] using h
  · have h := congr_fun₂ hM_MH j k
    simpa [Matrix.mul_apply, Matrix.one_apply, M, RCLike.star_def] using h

private lemma offDiag_eq_zero_of_commute_diag {n : ℕ} (lam : Fin n → ℝ)
    (hlam : ∀ i, 0 < lam i) (M : Matrix (Fin n) (Fin n) ℂ)
    (hcomm : Commute M (Matrix.diagonal fun i : Fin n ↦ (lam i ^ 2 : ℂ)))
    {i j : Fin n} (hij : lam i ≠ lam j) : M i j = 0 := by
  have hc := congr_fun₂ hcomm.eq i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
  have hsub : M i j * ((lam j : ℂ) ^ 2 - (lam i : ℂ) ^ 2) = 0 := by
    linear_combination hc
  have hne_real : lam j ^ 2 - lam i ^ 2 ≠ 0 := by
    rcases lt_trichotomy (lam i) (lam j) with h | h | h
    · nlinarith [hlam i, hlam j]
    · exact absurd h hij
    · nlinarith [hlam i, hlam j]
  have hne : (lam j : ℂ) ^ 2 - (lam i : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hne_real
  exact (mul_eq_zero.mp hsub).resolve_right hne

/-- **General Bipartite Unitary Simulation Characterization**: for an arbitrary bipartite state
`ψ = ∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i)` with strictly positive Schmidt coefficients
`0 < lam i` and orthonormal Schmidt families `u_A` and `u_B`, local unitaries `U_A` and `U_B`
satisfy `(U_A ⊗ I_B) ψ = (I_A ⊗ U_B) ψ` if and only if:
1. on the Schmidt supports, the matrix of `U_A` is the transpose of the matrix of `U_B`
   (`⟪u_A i, U_A (u_A j)⟫_ℂ = ⟪u_B j, U_B (u_B i)⟫_ℂ`);
2. `U_B` vanishes between distinct Schmidt-coefficient blocks
   (`lam i ≠ lam j → ⟪u_B i, U_B (u_B j)⟫_ℂ = 0`);
3. `U_B` preserves the right Schmidt support `span(range u_B)`. -/
theorem bipartiteUnitary_eq_iff_support {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {r : ℕ} {lam : Fin r → ℝ} {u_A : Fin r → H_A} {u_B : Fin r → H_B}
    (hlam : ∀ i, 0 < lam i) (huA : Orthonormal ℂ u_A) (huB : Orthonormal ℂ u_B)
    (ψ : H_A ⊗[ℂ] H_B) (hψ : ψ = ∑ i : Fin r, (lam i : ℂ) • (u_A i ⊗ₜ[ℂ] u_B i))
    (U_A : H_A ≃ₗᵢ[ℂ] H_A) (U_B : H_B ≃ₗᵢ[ℂ] H_B) :
    (TensorProduct.map (U_A : H_A →ₗ[ℂ] H_A) LinearMap.id ψ =
      TensorProduct.map LinearMap.id (U_B : H_B →ₗ[ℂ] H_B) ψ) ↔
      (∀ i j : Fin r, ⟪u_A i, U_A (u_A j)⟫_ℂ = ⟪u_B j, U_B (u_B i)⟫_ℂ) ∧
      (∀ i j : Fin r, lam i ≠ lam j → ⟪u_B i, U_B (u_B j)⟫_ℂ = 0) ∧
      (∀ j : Fin r, U_B (u_B j) ∈ Submodule.span ℂ (Set.range u_B)) := by
  classical
  obtain ⟨kA, eA, heA⟩ := exists_orthonormalBasis_of_orthonormal huA
  obtain ⟨kB, eB, heB⟩ := exists_orthonormalBasis_of_orthonormal huB
  have hLHS :
      TensorProduct.map (U_A : H_A →ₗ[ℂ] H_A) LinearMap.id ψ =
        ∑ a : Fin r ⊕ Fin kA, ∑ b : Fin r ⊕ Fin kB,
          (∑ i : Fin r, (lam i : ℂ) * ⟪eA a, U_A (u_A i)⟫_ℂ * ⟪eB b, u_B i⟫_ℂ) •
            (eA a ⊗ₜ[ℂ] eB b) := by
    rw [hψ]
    exact tensorMap_schmidt_expand eA eB lam u_A u_B (U_A : H_A →ₗ[ℂ] H_A) LinearMap.id
  have hRHS :
      TensorProduct.map LinearMap.id (U_B : H_B →ₗ[ℂ] H_B) ψ =
        ∑ a : Fin r ⊕ Fin kA, ∑ b : Fin r ⊕ Fin kB,
          (∑ i : Fin r, (lam i : ℂ) * ⟪eA a, u_A i⟫_ℂ * ⟪eB b, U_B (u_B i)⟫_ℂ) •
            (eA a ⊗ₜ[ℂ] eB b) := by
    rw [hψ]
    exact tensorMap_schmidt_expand eA eB lam u_A u_B LinearMap.id (U_B : H_B →ₗ[ℂ] H_B)
  have hcoeff_iff :
      (TensorProduct.map (U_A : H_A →ₗ[ℂ] H_A) LinearMap.id ψ =
        TensorProduct.map LinearMap.id (U_B : H_B →ₗ[ℂ] H_B) ψ) ↔
        ∀ (a : Fin r ⊕ Fin kA) (b : Fin r ⊕ Fin kB),
          (∑ i : Fin r, (lam i : ℂ) * ⟪eA a, U_A (u_A i)⟫_ℂ * ⟪eB b, u_B i⟫_ℂ) =
            ∑ i : Fin r, (lam i : ℂ) * ⟪eA a, u_A i⟫_ℂ * ⟪eB b, U_B (u_B i)⟫_ℂ := by
    rw [hLHS, hRHS]
    constructor
    · intro h a b
      have ha := congrArg (fun z ↦ ⟪eA a ⊗ₜ[ℂ] eB b, z⟫_ℂ) h
      simpa only [inner_sum, inner_smul_right, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp eA.orthonormal, orthonormal_iff_ite.mp eB.orthonormal,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using ha
    · intro h
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [h a b]
  rw [hcoeff_iff]
  constructor
  · intro h
    have h_inl_inl (i j : Fin r) :
        (lam j : ℂ) * ⟪u_A i, U_A (u_A j)⟫_ℂ = (lam i : ℂ) * ⟪u_B j, U_B (u_B i)⟫_ℂ := by
      have hij := h (Sum.inl i) (Sum.inl j)
      simp_rw [heA i, heB j, orthonormal_iff_ite.mp huA i, orthonormal_iff_ite.mp huB j] at hij
      simpa using hij
    have hspanB : ∀ j : Fin r, U_B (u_B j) ∈ Submodule.span ℂ (Set.range u_B) := by
      intro j
      have hexp : U_B (u_B j) = ∑ b : Fin r ⊕ Fin kB, ⟪eB b, U_B (u_B j)⟫_ℂ • eB b :=
        (eB.sum_repr' (U_B (u_B j))).symm
      rw [hexp, Fintype.sum_sum_type]
      have hzero :
          ∑ jb : Fin kB, ⟪eB (Sum.inr jb), U_B (u_B j)⟫_ℂ • eB (Sum.inr jb) = 0 := by
        refine Finset.sum_eq_zero fun jb _ ↦ ?_
        have hij := h (Sum.inl j) (Sum.inr jb)
        have hB : ∀ l : Fin r, ⟪eB (Sum.inr jb), u_B l⟫_ℂ = 0 := fun l ↦ by
          rw [← heB l]
          exact orthonormal_iff_ite.mp eB.orthonormal (Sum.inr jb) (Sum.inl l)
        simp only [hB, mul_zero, Finset.sum_const_zero] at hij
        simp_rw [heA j, orthonormal_iff_ite.mp huA j] at hij
        have hij' : (0 : ℂ) = (lam j : ℂ) * ⟪eB (Sum.inr jb), U_B (u_B j)⟫_ℂ := by
          simpa using hij
        have h0 := (mul_eq_zero.mp hij'.symm).resolve_left (Complex.ofReal_ne_zero.mpr (hlam j).ne')
        rw [h0, zero_smul]
      rw [hzero, add_zero]
      refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
      rw [heB l]
      exact Submodule.subset_span (Set.mem_range_self l)
    have hspanA : ∀ j : Fin r, U_A (u_A j) ∈ Submodule.span ℂ (Set.range u_A) := by
      intro j
      have hexp : U_A (u_A j) = ∑ a : Fin r ⊕ Fin kA, ⟪eA a, U_A (u_A j)⟫_ℂ • eA a :=
        (eA.sum_repr' (U_A (u_A j))).symm
      rw [hexp, Fintype.sum_sum_type]
      have hzero :
          ∑ ja : Fin kA, ⟪eA (Sum.inr ja), U_A (u_A j)⟫_ℂ • eA (Sum.inr ja) = 0 := by
        refine Finset.sum_eq_zero fun ja _ ↦ ?_
        have hij := h (Sum.inr ja) (Sum.inl j)
        have hA : ∀ l : Fin r, ⟪eA (Sum.inr ja), u_A l⟫_ℂ = 0 := fun l ↦ by
          rw [← heA l]
          exact orthonormal_iff_ite.mp eA.orthonormal (Sum.inr ja) (Sum.inl l)
        have hB : ∀ l : Fin r, ⟪eB (Sum.inl j), u_B l⟫_ℂ = if j = l then 1 else 0 := fun l ↦ by
          rw [heB j, orthonormal_iff_ite.mp huB j l]
        simp only [hA, mul_zero, zero_mul, Finset.sum_const_zero, hB, mul_ite, mul_one,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hij
        have h0 := (mul_eq_zero.mp hij).resolve_left (Complex.ofReal_ne_zero.mpr (hlam j).ne')
        rw [h0, zero_smul]
      rw [hzero, add_zero]
      refine Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ ?_
      rw [heA l]
      exact Submodule.subset_span (Set.mem_range_self l)
    let M_A : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ ⟪u_A i, U_A (u_A j)⟫_ℂ
    let M_B : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j ↦ ⟪u_B i, U_B (u_B j)⟫_ℂ
    let D2 : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (lam i ^ 2 : ℂ)
    have hM_A_unit : M_Aᴴ * M_A = 1 := by
      ext i j
      simpa [Matrix.mul_apply, Matrix.one_apply, M_A, RCLike.star_def] using
        (isometry_preserving_span_unitary_coeffs huA U_A hspanA).1 i j
    have hM_B_unit : M_Bᴴ * M_B = 1 := by
      ext i j
      simpa [Matrix.mul_apply, Matrix.one_apply, M_B, RCLike.star_def] using
        (isometry_preserving_span_unitary_coeffs huB U_B hspanB).1 i j
    have hconj_eq : M_B * D2 * M_Bᴴ = D2 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        M_B, D2, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, RCLike.star_def, inner_conj_symm]
      have hterm (k : Fin r) :
          ⟪u_B i, U_B (u_B k)⟫_ℂ * (lam k ^ 2 : ℂ) * ⟪U_B (u_B k), u_B j⟫_ℂ =
            (lam i : ℂ) * (lam j : ℂ) *
              (⟪U_A (u_A j), u_A k⟫_ℂ * ⟪u_A k, U_A (u_A i)⟫_ℂ) := by
        have h1 : (lam k : ℂ) * ⟪u_B i, U_B (u_B k)⟫_ℂ = (lam i : ℂ) * ⟪u_A k, U_A (u_A i)⟫_ℂ :=
          (h_inl_inl k i).symm
        have h2 : (lam k : ℂ) * ⟪U_B (u_B k), u_B j⟫_ℂ = (lam j : ℂ) * ⟪U_A (u_A j), u_A k⟫_ℂ := by
          have hs := congrArg (starRingEnd ℂ) (h_inl_inl k j).symm
          simpa using hs
        calc
          ⟪u_B i, U_B (u_B k)⟫_ℂ * (lam k ^ 2 : ℂ) * ⟪U_B (u_B k), u_B j⟫_ℂ
              = ((lam k : ℂ) * ⟪u_B i, U_B (u_B k)⟫_ℂ) *
                  ((lam k : ℂ) * ⟪U_B (u_B k), u_B j⟫_ℂ) := by ring
          _ = ((lam i : ℂ) * ⟪u_A k, U_A (u_A i)⟫_ℂ) *
                  ((lam j : ℂ) * ⟪U_A (u_A j), u_A k⟫_ℂ) := by rw [h1, h2]
          _ = (lam i : ℂ) * (lam j : ℂ) *
                  (⟪U_A (u_A j), u_A k⟫_ℂ * ⟪u_A k, U_A (u_A i)⟫_ℂ) := by ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hA_ji := (isometry_preserving_span_unitary_coeffs huA U_A hspanA).1 j i
      rw [hA_ji]
      by_cases hij : j = i
      · subst hij; simp [sq]
      · simp [hij, Ne.symm hij]
    have hcomm : Commute M_B D2 := by
      rw [Commute, SemiconjBy]
      calc
        M_B * D2 = (M_B * D2) * 1 := (Matrix.mul_one _).symm
        _ = (M_B * D2) * (M_Bᴴ * M_B) := by rw [hM_B_unit]
        _ = (M_B * D2 * M_Bᴴ) * M_B := by simp only [Matrix.mul_assoc]
        _ = D2 * M_B := by rw [hconj_eq]
    have hblock_zero (i j : Fin r) (hne : lam i ≠ lam j) : ⟪u_B i, U_B (u_B j)⟫_ℂ = 0 :=
      offDiag_eq_zero_of_commute_diag lam hlam M_B hcomm hne
    refine ⟨fun i j ↦ ?_, hblock_zero, hspanB⟩
    rcases eq_or_ne (lam i) (lam j) with heq | hne
    · have hij := h_inl_inl i j
      rw [heq] at hij
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hlam j).ne') hij
    · have hB0 := hblock_zero j i hne.symm
      have hij := h_inl_inl i j
      rw [hB0, mul_zero] at hij
      rw [hB0]
      exact (mul_eq_zero.mp hij).resolve_left (Complex.ofReal_ne_zero.mpr (hlam j).ne')
  · rintro ⟨hmat, hblock, hspanB⟩ a b
    have hA_span : ∀ j : Fin r, U_A (u_A j) ∈ Submodule.span ℂ (Set.range u_A) := by
      intro j
      have hunitB := (isometry_preserving_span_unitary_coeffs huB U_B hspanB).2
      have hsum_sq : ∑ i : Fin r, ‖⟪u_A i, U_A (u_A j)⟫_ℂ‖ ^ 2 = 1 := by
        have hB : (∑ i : Fin r, ((‖⟪u_B j, U_B (u_B i)⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) = 1 := by
          have h := hunitB j j
          simp only [↓reduceIte] at h
          refine Eq.trans ?_ h
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← inner_conj_symm]
          simp only [starRingEnd_self_apply]
        have hB_real : ∑ i : Fin r, ‖⟪u_B j, U_B (u_B i)⟫_ℂ‖ ^ 2 = 1 := by
          exact_mod_cast hB
        simpa [hmat] using hB_real
      have hexp : U_A (u_A j) = ∑ i : Fin r, ⟪u_A i, U_A (u_A j)⟫_ℂ • u_A i +
          ∑ ja : Fin kA, ⟪eA (Sum.inr ja), U_A (u_A j)⟫_ℂ • eA (Sum.inr ja) := by
        have h := (eA.sum_repr' (U_A (u_A j))).symm
        rw [Fintype.sum_sum_type] at h
        simpa [heA] using h
      have hnorm_sq :
          ‖U_A (u_A j)‖ ^ 2 =
            (∑ i : Fin r, ‖⟪u_A i, U_A (u_A j)⟫_ℂ‖ ^ 2) +
              ∑ ja : Fin kA, ‖⟪eA (Sum.inr ja), U_A (u_A j)⟫_ℂ‖ ^ 2 := by
        have hnorm2 :
            ‖U_A (u_A j)‖ ^ 2 = ∑ a' : Fin r ⊕ Fin kA, ‖⟪eA a', U_A (u_A j)⟫_ℂ‖ ^ 2 := by
          have hiso := eA.repr.norm_map (U_A (u_A j))
          have hsq := congrArg (· ^ 2) hiso
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simp only [OrthonormalBasis.repr_apply_apply] at hsq
          exact hsq.symm
        rw [hnorm2, Fintype.sum_sum_type]
        simp [heA]
      have hU_norm : ‖U_A (u_A j)‖ ^ 2 = 1 := by
        rw [U_A.norm_map, huA.norm_eq_one j, one_pow]
      have htail0 : ∑ ja : Fin kA, ‖⟪eA (Sum.inr ja), U_A (u_A j)⟫_ℂ‖ ^ 2 = 0 := by linarith
      have htail_each (ja : Fin kA) : ⟪eA (Sum.inr ja), U_A (u_A j)⟫_ℂ = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp htail0 ja
            (Finset.mem_univ ja)))
      have htail_sum :
          ∑ ja : Fin kA, ⟪eA (Sum.inr ja), U_A (u_A j)⟫_ℂ • eA (Sum.inr ja) = 0 :=
        Finset.sum_eq_zero fun ja _ ↦ by rw [htail_each ja, zero_smul]
      rw [hexp, htail_sum, add_zero]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rcases a with ia | ja <;> rcases b with ib | jb
    · simp_rw [heA ia, heB ib, orthonormal_iff_ite.mp huA ia, orthonormal_iff_ite.mp huB ib]
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [hmat ia ib]
      by_cases hij : lam ia = lam ib
      · rw [hij]
      · rw [hblock ib ia (Ne.symm hij), mul_zero, mul_zero]
    · have hB_eq : ∀ l : Fin r, ⟪eB (Sum.inr jb), u_B l⟫_ℂ = 0 := fun l ↦ by
        rw [← heB l]
        exact orthonormal_iff_ite.mp eB.orthonormal (Sum.inr jb) (Sum.inl l)
      have hUB_eq : ∀ l : Fin r, ⟪eB (Sum.inr jb), U_B (u_B l)⟫_ℂ = 0 := fun l ↦
        inner_inr_eq_zero_of_mem_span eB heB (hspanB l) jb
      simp [hB_eq, hUB_eq]
    · have hA_eq : ∀ l : Fin r, ⟪eA (Sum.inr ja), u_A l⟫_ℂ = 0 := fun l ↦ by
        rw [← heA l]
        exact orthonormal_iff_ite.mp eA.orthonormal (Sum.inr ja) (Sum.inl l)
      have hUA_eq : ∀ l : Fin r, ⟪eA (Sum.inr ja), U_A (u_A l)⟫_ℂ = 0 := fun l ↦
        inner_inr_eq_zero_of_mem_span eA heA (hA_span l) ja
      simp [hA_eq, hUA_eq]
    · have hB_eq : ∀ l : Fin r, ⟪eB (Sum.inr jb), u_B l⟫_ℂ = 0 := fun l ↦ by
        rw [← heB l]
        exact orthonormal_iff_ite.mp eB.orthonormal (Sum.inr jb) (Sum.inl l)
      have hA_eq : ∀ l : Fin r, ⟪eA (Sum.inr ja), u_A l⟫_ℂ = 0 := fun l ↦ by
        rw [← heA l]
        exact orthonormal_iff_ite.mp eA.orthonormal (Sum.inr ja) (Sum.inl l)
      simp [hA_eq, hB_eq]

/-- **Repaired Full-Schmidt-Rank Bipartite Unitary Theorem**: when `ψ` has full Schmidt rank
in orthonormal bases `e_A` of `H_A` and `e_B` of `H_B` (`ψ = ∑ i, (lam i : ℂ) • (e_A i ⊗ₜ e_B i)`
with `∀ i, 0 < lam i`), local unitaries `U_A` and `U_B` satisfy
`(U_A ⊗ I_B) ψ = (I_A ⊗ U_B) ψ` if and only if `M_A = M_Bᵀ` and `Commute M_B D_B`, where
`M_A`, `M_B` are the matrices of `U_A`, `U_B` in `e_A`, `e_B` and `D_B = diag(lam i ^ 2)`. -/
theorem bipartiteUnitary_eq_iff_of_pos {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {n : ℕ} (e_A : OrthonormalBasis (Fin n) ℂ H_A) (e_B : OrthonormalBasis (Fin n) ℂ H_B)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (ψ : H_A ⊗[ℂ] H_B) (hψ : ψ = ∑ i : Fin n, (lam i : ℂ) • (e_A i ⊗ₜ[ℂ] e_B i))
    (U_A : H_A ≃ₗᵢ[ℂ] H_A) (U_B : H_B ≃ₗᵢ[ℂ] H_B) :
    (TensorProduct.map (U_A : H_A →ₗ[ℂ] H_A) LinearMap.id ψ =
      TensorProduct.map LinearMap.id (U_B : H_B →ₗ[ℂ] H_B) ψ) ↔
      LinearMap.toMatrix e_A.toBasis e_A.toBasis (U_A : H_A →ₗ[ℂ] H_A) =
        (LinearMap.toMatrix e_B.toBasis e_B.toBasis (U_B : H_B →ₗ[ℂ] H_B))ᵀ ∧
      Commute (LinearMap.toMatrix e_B.toBasis e_B.toBasis (U_B : H_B →ₗ[ℂ] H_B))
        (Matrix.diagonal fun i : Fin n ↦ (lam i ^ 2 : ℂ)) := by
  rw [bipartiteUnitary_eq_iff_support hlam e_A.orthonormal e_B.orthonormal ψ hψ U_A U_B]
  have hspanB : ∀ j : Fin n, U_B (e_B j) ∈ Submodule.span ℂ (Set.range e_B) := fun j ↦ by
    rw [← OrthonormalBasis.coe_toBasis, e_B.toBasis.span_eq]
    trivial
  have hmat_iff :
      (∀ i j : Fin n, ⟪e_A i, U_A (e_A j)⟫_ℂ = ⟪e_B j, U_B (e_B i)⟫_ℂ) ↔
        LinearMap.toMatrix e_A.toBasis e_A.toBasis (U_A : H_A →ₗ[ℂ] H_A) =
          (LinearMap.toMatrix e_B.toBasis e_B.toBasis (U_B : H_B →ₗ[ℂ] H_B))ᵀ := by
    rw [← Matrix.ext_iff]
    refine forall₂_congr fun i j ↦ ?_
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have hcomm_iff :
      (∀ i j : Fin n, lam i ≠ lam j → ⟪e_B i, U_B (e_B j)⟫_ℂ = 0) ↔
        Commute (LinearMap.toMatrix e_B.toBasis e_B.toBasis (U_B : H_B →ₗ[ℂ] H_B))
          (Matrix.diagonal fun i : Fin n ↦ (lam i ^ 2 : ℂ)) := by
    rw [Commute, SemiconjBy, ← Matrix.ext_iff]
    refine forall₂_congr fun i j ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    push_cast
    change (lam i ≠ lam j → ⟪e_B i, U_B (e_B j)⟫_ℂ = 0) ↔
      ⟪e_B i, U_B (e_B j)⟫_ℂ * (lam j : ℂ) ^ 2 = (lam i : ℂ) ^ 2 * ⟪e_B i, U_B (e_B j)⟫_ℂ
    constructor
    · intro h
      by_cases hij : lam i = lam j
      · rw [hij, mul_comm]
      · simp [h hij]
    · intro h hij
      have hsub : ⟪e_B i, U_B (e_B j)⟫_ℂ * ((lam j : ℂ) ^ 2 - (lam i : ℂ) ^ 2) = 0 := by
        linear_combination h
      have hne_real : lam j ^ 2 - lam i ^ 2 ≠ 0 := by
        rcases lt_trichotomy (lam i) (lam j) with hlt | heq | hgt
        · nlinarith [hlam i, hlam j]
        · exact absurd heq hij
        · nlinarith [hlam i, hlam j]
      have hne_sq : (lam j : ℂ) ^ 2 - (lam i : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hne_real
      exact (mul_eq_zero.mp hsub).resolve_right hne_sq
  simp [hspanB, hmat_iff, hcomm_iff]

/-- **Block-Diagonal Eigenspace Characterization**: if a unitary matrix `M` commutes with a
diagonal matrix `diag(lam i ^ 2)` (`0 < lam i`), then each diagonal block
`M.submatrix Subtype.val Subtype.val` on `{i // lam i = μ}` is unitary. -/
theorem blockDiagonal_submatrix_mem_unitaryGroup {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (M : Matrix.unitaryGroup (Fin n) ℂ)
    (hcomm : Commute (M : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.diagonal fun i : Fin n ↦ (lam i ^ 2 : ℂ))) (μ : ℝ) :
    (M : Matrix (Fin n) (Fin n) ℂ).submatrix
        (Subtype.val : {i : Fin n // lam i = μ} → Fin n) Subtype.val ∈
      Matrix.unitaryGroup {i : Fin n // lam i = μ} ℂ := by
  have hzero : ∀ i j : Fin n, lam i ≠ lam j → (M : Matrix (Fin n) (Fin n) ℂ) i j = 0 :=
    fun i j hij ↦ offDiag_eq_zero_of_commute_diag lam hlam M hcomm hij
  let B : Matrix {i : Fin n // lam i = μ} {i : Fin n // lam i = μ} ℂ :=
    (M : Matrix (Fin n) (Fin n) ℂ).submatrix Subtype.val Subtype.val
  have hB1 : Bᴴ * B = 1 := by
    ext i j
    have hM1 : ((M : Matrix (Fin n) (Fin n) ℂ)ᴴ * (M : Matrix (Fin n) (Fin n) ℂ)) i.1 j.1 =
        (1 : Matrix (Fin n) (Fin n) ℂ) i.1 j.1 :=
      congr_fun₂ (Matrix.mem_unitaryGroup_iff'.mp M.2) i.1 j.1
    rw [Matrix.mul_apply] at hM1
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k : Fin n ↦ lam k = μ)
      (fun k ↦ (M : Matrix (Fin n) (Fin n) ℂ)ᴴ i.1 k * (M : Matrix (Fin n) (Fin n) ℂ) k j.1)
    have htail :
        ∑ k : {k : Fin n // ¬ lam k = μ},
          (M : Matrix (Fin n) (Fin n) ℂ)ᴴ i.1 k.1 * (M : Matrix (Fin n) (Fin n) ℂ) k.1 j.1 = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hzero k.1 j.1 (fun h ↦ k.2 (h.trans j.2)), mul_zero]
    rw [← hsplit, htail, add_zero] at hM1
    simpa [B, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using hM1
  exact Matrix.mem_unitaryGroup_iff'.mpr hB1

/-- Equivalence between commutation with `diag(lam i ^ 2)` (`0 < lam i`) and block-diagonal
unitary structure across the eigenspaces `{i // lam i = μ}`. -/
theorem commute_diagonal_iff_blockDiagonal {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (M : Matrix.unitaryGroup (Fin n) ℂ) :
    Commute (M : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.diagonal fun i : Fin n ↦ (lam i ^ 2 : ℂ)) ↔
      (∀ i j : Fin n, lam i ≠ lam j → (M : Matrix (Fin n) (Fin n) ℂ) i j = 0) ∧
      (∀ μ : ℝ, (M : Matrix (Fin n) (Fin n) ℂ).submatrix
        (Subtype.val : {i : Fin n // lam i = μ} → Fin n) Subtype.val ∈
          Matrix.unitaryGroup {i : Fin n // lam i = μ} ℂ) := by
  constructor
  · intro hcomm
    exact ⟨fun i j hij ↦ offDiag_eq_zero_of_commute_diag lam hlam M hcomm hij,
      fun μ ↦ blockDiagonal_submatrix_mem_unitaryGroup lam hlam M hcomm μ⟩
  · rintro ⟨hzero, _⟩
    rw [Commute, SemiconjBy]
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : lam i = lam j
    · rw [hij, mul_comm]
    · rw [hzero i j hij, zero_mul, mul_zero]

/-- **Block-Diagonal Bipartite Unitary Decomposition**: when `ψ` has full Schmidt rank
in orthonormal bases `e_A` and `e_B` with positive Schmidt coefficients `lam`, `(U_A ⊗ I_B) ψ =
(I_A ⊗ U_B) ψ` if and only if `M_A = M_Bᵀ`, `M_B` vanishes between distinct Schmidt-coefficient
blocks, and each diagonal eigenspace block `M_B.submatrix` on `{i // lam i = μ}` is unitary. -/
theorem bipartiteUnitary_eq_iff_blockDiagonal {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {n : ℕ} (e_A : OrthonormalBasis (Fin n) ℂ H_A) (e_B : OrthonormalBasis (Fin n) ℂ H_B)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i)
    (ψ : H_A ⊗[ℂ] H_B) (hψ : ψ = ∑ i : Fin n, (lam i : ℂ) • (e_A i ⊗ₜ[ℂ] e_B i))
    (U_A : H_A ≃ₗᵢ[ℂ] H_A) (U_B : H_B ≃ₗᵢ[ℂ] H_B) :
    (TensorProduct.map (U_A : H_A →ₗ[ℂ] H_A) LinearMap.id ψ =
      TensorProduct.map LinearMap.id (U_B : H_B →ₗ[ℂ] H_B) ψ) ↔
      LinearMap.toMatrix e_A.toBasis e_A.toBasis (U_A : H_A →ₗ[ℂ] H_A) =
        (LinearMap.toMatrix e_B.toBasis e_B.toBasis (U_B : H_B →ₗ[ℂ] H_B))ᵀ ∧
      (∀ i j : Fin n, lam i ≠ lam j →
        LinearMap.toMatrix e_B.toBasis e_B.toBasis (U_B : H_B →ₗ[ℂ] H_B) i j = 0) ∧
      (∀ μ : ℝ, (LinearMap.toMatrix e_B.toBasis e_B.toBasis (U_B : H_B →ₗ[ℂ] H_B)).submatrix
        (Subtype.val : {i : Fin n // lam i = μ} → Fin n) Subtype.val ∈
          Matrix.unitaryGroup {i : Fin n // lam i = μ} ℂ) := by
  rw [bipartiteUnitary_eq_iff_of_pos e_A e_B lam hlam ψ hψ U_A U_B]
  let M_B := LinearMap.toMatrix e_B.toBasis e_B.toBasis (U_B : H_B →ₗ[ℂ] H_B)
  have hM_B_unit : M_B ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have h1 : ⟪U_B (e_B i), U_B (e_B j)⟫_ℂ = ∑ k : Fin n, ⟪U_B (e_B i), e_B k⟫_ℂ *
        ⟪e_B k, U_B (e_B j)⟫_ℂ := by
      conv_lhs => rw [(e_B.sum_repr' (U_B (e_B i))).symm, (e_B.sum_repr' (U_B (e_B j))).symm]
      simp [inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp e_B.orthonormal, inner_conj_symm, mul_comm]
    rw [U_B.inner_map_map, orthonormal_iff_ite.mp e_B.orthonormal i j] at h1
    simpa [M_B, Matrix.mul_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      Matrix.one_apply, inner_conj_symm] using h1.symm
  exact and_congr_right fun _ ↦ commute_diagonal_iff_blockDiagonal lam hlam ⟨M_B, hM_B_unit⟩

end BipartiteUnitarySimulation

end Papers.arxiv_2411_10710
