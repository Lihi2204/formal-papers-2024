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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2411_10710.SchmidtAndDensity
public import Papers.arxiv_2411_10710.BipartiteUnitary

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Reduced-Density Commutation and Witnesses for Bipartite Unitary Simulation

This module establishes the unrestricted commutation characterization for bipartite local unitary
simulation (`[U_B, ρ_B] = 0`), together with a singular-$\rho_B$ counterexample and a
full-Schmidt-rank entangled witness (`main.tex`).

## Main declarations

- `Papers.arxiv_2411_10710.exists_bipartiteUnitary_eq_iff_commute_reducedDensityRight`:
  unrestricted existential characterization $(\exists U_A,\, (U_A \otimes I_B)\psi =
  (I_A \otimes U_B)\psi) \iff [U_B, \rho_B] = 0$.
- `Papers.arxiv_2411_10710.bipartiteUnitary_singular_counterexample`: counterexample on
  $\mathbb{C}^2 \otimes \mathbb{C}^2$ when $\rho_B$ is singular.
- `Papers.arxiv_2411_10710.exists_bipartiteUnitary_simulation_witness`: non-vacuity witness on
  $\mathbb{C}^2 \otimes \mathbb{C}^2$ with an entangled state of full Schmidt rank and a
  nontrivial local unitary.

## Source correspondence

- `main.tex` (`arXiv:2411.10710v1`, lines 124–178):
  Theorem 1 (unrestricted reduced-density commutation equivalence, singular-$\rho_B$
  counterexample, and full-Schmidt-rank entangled witness).

## Formalization Notes

- In `arXiv:2411.10710v1` (lines 124–178), the literal biconditional $U_A = U_B^{\mathsf{T}}$
  requires full Schmidt rank; `bipartiteUnitary_singular_counterexample` refutes it when $\rho_B$
  is singular. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_10710

open scoped InnerProductSpace TensorProduct ComplexOrder Matrix

section BipartiteCommutation

private lemma expand_support_inl {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r k : ℕ} {u : Fin r → H} (e : OrthonormalBasis (Fin r ⊕ Fin k) ℂ H)
    (he : ∀ i : Fin r, e (Sum.inl i) = u i)
    {x : H} (hx : x ∈ Submodule.span ℂ (Set.range u)) :
    x = ∑ i : Fin r, ⟪u i, x⟫_ℂ • u i := by
  have hexp : x = ∑ a : Fin r ⊕ Fin k, ⟪e a, x⟫_ℂ • e a := (e.sum_repr' x).symm
  conv_lhs => rw [hexp, Fintype.sum_sum_type]
  have htail : ∑ j : Fin k, ⟪e (Sum.inr j), x⟫_ℂ • e (Sum.inr j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : ⟪e (Sum.inr j), x⟫_ℂ = 0 := by
      refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hx
      rcases hy with ⟨m, rfl⟩
      rw [← he m]
      exact orthonormal_iff_ite.mp e.orthonormal (Sum.inr j) (Sum.inl m)
    rw [h0, zero_smul]
  rw [htail, add_zero]
  simp_rw [he]

private lemma unitary_support_Gram {H : Type*}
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
    expand_support_inl e he (hspan l)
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

/-- **Existential Bipartite Simulation Characterization**: for any bipartite state
`ψ : H_A ⊗[ℂ] H_B` and any local unitary `U_B` on `H_B`, there exists a local unitary `U_A` on
`H_A` such that `(U_A ⊗ I_B) ψ = (I_A ⊗ U_B) ψ` if and only if `U_B` commutes with Bob's reduced
density operator `reducedDensityRight ψ`. -/
theorem exists_bipartiteUnitary_eq_iff_commute_reducedDensityRight {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    (ψ : H_A ⊗[ℂ] H_B) (U_B : H_B ≃ₗᵢ[ℂ] H_B) :
    (∃ U_A : H_A ≃ₗᵢ[ℂ] H_A,
      TensorProduct.map (U_A : H_A →ₗ[ℂ] H_A) LinearMap.id ψ =
        TensorProduct.map LinearMap.id (U_B : H_B →ₗ[ℂ] H_B) ψ) ↔
      Commute (U_B : H_B →ₗ[ℂ] H_B) (reducedDensityRight ψ) := by
  classical
  obtain ⟨r, lam, u_A, u_B, hlam, huA, huB, hψ⟩ := exists_bipartite_schmidt_decomposition ψ
  have hrhoB : reducedDensityRight ψ =
      ∑ i : Fin r, (lam i ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (u_B i) (u_B i)).toLinearMap :=
    reducedDensityRight_eq_sum_rankOne huA ψ hψ
  have hrho_apply (z : H_B) :
      reducedDensityRight ψ z = ∑ i : Fin r, ((lam i ^ 2 : ℂ) * ⟪u_B i, z⟫_ℂ) • u_B i := by
    rw [hrhoB]
    simp [smul_smul]
  have hrho_basis (j : Fin r) : reducedDensityRight ψ (u_B j) = (lam j ^ 2 : ℂ) • u_B j :=
    reducedDensityRight_apply_schmidt huA huB ψ hψ j
  have hinner_rho (i : Fin r) (z : H_B) :
      ⟪u_B i, reducedDensityRight ψ z⟫_ℂ = (lam i ^ 2 : ℂ) * ⟪u_B i, z⟫_ℂ := by
    rw [hrho_apply]
    simp [inner_sum, inner_smul_right, orthonormal_iff_ite.mp huB]
  constructor
  · rintro ⟨U_A, hEq⟩
    obtain ⟨_, hblock, hspanB⟩ :=
      (bipartiteUnitary_eq_iff_support hlam huA huB ψ hψ U_A U_B).mp hEq
    have hGram := unitary_support_Gram huB U_B hspanB
    obtain ⟨kB, eB, heB⟩ := exists_orthonormalBasis_of_orthonormal huB
    rw [Commute, SemiconjBy]
    ext z
    have hz_exp : z = ∑ b : Fin r ⊕ Fin kB, ⟪eB b, z⟫_ℂ • eB b := (eB.sum_repr' z).symm
    suffices hbasis :
        ∀ b : Fin r ⊕ Fin kB,
          U_B (reducedDensityRight ψ (eB b)) = reducedDensityRight ψ (U_B (eB b)) by
      calc
        ((U_B : H_B →ₗ[ℂ] H_B) * reducedDensityRight ψ) z
            = U_B (reducedDensityRight ψ (∑ b, ⟪eB b, z⟫_ℂ • eB b)) := by rw [← hz_exp]; rfl
        _ = ∑ b, ⟪eB b, z⟫_ℂ • U_B (reducedDensityRight ψ (eB b)) := by simp [map_sum, map_smul]
        _ = ∑ b, ⟪eB b, z⟫_ℂ • reducedDensityRight ψ (U_B (eB b)) := by
            refine Finset.sum_congr rfl fun b _ ↦ by rw [hbasis b]
        _ = reducedDensityRight ψ (U_B (∑ b, ⟪eB b, z⟫_ℂ • eB b)) := by simp [map_sum, map_smul]
        _ = (reducedDensityRight ψ * (U_B : H_B →ₗ[ℂ] H_B)) z := by rw [← hz_exp]; rfl
    rintro (j | jb)
    · rw [heB j, hrho_basis j, map_smul, hrho_apply]
      have hU_exp : U_B (u_B j) = ∑ i : Fin r, ⟪u_B i, U_B (u_B j)⟫_ℂ • u_B i :=
        expand_support_inl eB heB (hspanB j)
      conv_lhs => rw [hU_exp]
      simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : lam i = lam j
      · rw [hij]
      · rw [hblock i j hij, mul_zero, mul_zero]
    · have hrho0 : reducedDensityRight ψ (eB (Sum.inr jb)) = 0 := by
        rw [hrho_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : ⟪u_B i, eB (Sum.inr jb)⟫_ℂ = 0 := by
          rw [← heB i]
          exact orthonormal_iff_ite.mp eB.orthonormal (Sum.inl i) (Sum.inr jb)
        rw [h0, mul_zero, zero_smul]
      rw [hrho0, map_zero, hrho_apply]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      let w : H_B := ∑ j : Fin r, ⟪U_B (u_B j), u_B i⟫_ℂ • u_B j
      have hUw : U_B w = u_B i := by
        have hU_exp (j : Fin r) :
            U_B (u_B j) = ∑ i' : Fin r, ⟪u_B i', U_B (u_B j)⟫_ℂ • u_B i' :=
          expand_support_inl eB heB (hspanB j)
        have hsum_eq :
            U_B w = ∑ j : Fin r, ∑ x : Fin r,
              (⟪U_B (u_B j), u_B i⟫_ℂ * ⟪u_B x, U_B (u_B j)⟫_ℂ) • u_B x := by
          simp only [w, map_sum, map_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs => rhs; rw [hU_exp j]
          simp only [Finset.smul_sum, smul_smul]
        rw [hsum_eq, Finset.sum_comm]
        have hterm :
            ∑ x : Fin r, ∑ j : Fin r, (⟪U_B (u_B j), u_B i⟫_ℂ * ⟪u_B x, U_B (u_B j)⟫_ℂ) • u_B x =
              ∑ x : Fin r, (if x = i then (1 : ℂ) else 0) • u_B x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_smul]
          have h := hGram.2 x i
          refine Eq.trans ?_ (congrArg (· • u_B x) h)
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm]
        rw [hterm]
        simp
      have hinner0 : ⟪u_B i, U_B (eB (Sum.inr jb))⟫_ℂ = 0 := by
        rw [← hUw, U_B.inner_map_map]
        simp only [w, sum_inner, inner_smul_left]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : ⟪u_B j, eB (Sum.inr jb)⟫_ℂ = 0 := by
          rw [← heB j]
          exact orthonormal_iff_ite.mp eB.orthonormal (Sum.inl j) (Sum.inr jb)
        rw [h0, mul_zero]
      rw [hinner0, mul_zero, zero_smul]
  · intro hcomm
    have hcomm_apply (x : H_B) :
        reducedDensityRight ψ (U_B x) = U_B (reducedDensityRight ψ x) :=
      (DFunLike.congr_fun hcomm.eq x).symm
    have hspanB : ∀ j : Fin r, U_B (u_B j) ∈ Submodule.span ℂ (Set.range u_B) := by
      intro j
      have heig : reducedDensityRight ψ (U_B (u_B j)) = (lam j ^ 2 : ℂ) • U_B (u_B j) := by
        rw [hcomm_apply, hrho_basis j, map_smul]
      have hne : (lam j ^ 2 : ℂ) ≠ 0 := by
        exact_mod_cast (pow_pos (hlam j) 2).ne'
      have hmem_rho :
          reducedDensityRight ψ (U_B (u_B j)) ∈ Submodule.span ℂ (Set.range u_B) := by
        rw [hrho_apply]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have heq : U_B (u_B j) = (lam j ^ 2 : ℂ)⁻¹ • reducedDensityRight ψ (U_B (u_B j)) := by
        rw [heig, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [heq]
      exact Submodule.smul_mem _ _ hmem_rho
    have hblock : ∀ i j : Fin r, lam i ≠ lam j → ⟪u_B i, U_B (u_B j)⟫_ℂ = 0 := by
      intro i j hij
      have h1 : ⟪u_B i, reducedDensityRight ψ (U_B (u_B j))⟫_ℂ =
          (lam i ^ 2 : ℂ) * ⟪u_B i, U_B (u_B j)⟫_ℂ := hinner_rho i (U_B (u_B j))
      have h2 : ⟪u_B i, reducedDensityRight ψ (U_B (u_B j))⟫_ℂ =
          (lam j ^ 2 : ℂ) * ⟪u_B i, U_B (u_B j)⟫_ℂ := by
        rw [hcomm_apply, hrho_basis j, map_smul, inner_smul_right]
      have hsub : ((lam i : ℂ) ^ 2 - (lam j : ℂ) ^ 2) * ⟪u_B i, U_B (u_B j)⟫_ℂ = 0 := by
        have h12 : (lam i ^ 2 : ℂ) * ⟪u_B i, U_B (u_B j)⟫_ℂ =
            (lam j ^ 2 : ℂ) * ⟪u_B i, U_B (u_B j)⟫_ℂ := h1.symm.trans h2
        linear_combination h12
      have hne_real : lam i ^ 2 - lam j ^ 2 ≠ 0 := by
        rcases lt_trichotomy (lam i) (lam j) with hlt | heq | hgt
        · nlinarith [hlam i, hlam j]
        · exact absurd heq hij
        · nlinarith [hlam i, hlam j]
      have hne : (lam i : ℂ) ^ 2 - (lam j : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hne_real
      exact (mul_eq_zero.mp hsub).resolve_left hne
    have hGram := unitary_support_Gram huB U_B hspanB
    obtain ⟨kA, eA, heA⟩ := exists_orthonormalBasis_of_orthonormal huA
    let vA : Fin r → H_A := fun j ↦ ∑ i : Fin r, ⟪u_B j, U_B (u_B i)⟫_ℂ • u_A i
    have hvA_orth : Orthonormal ℂ vA := by
      rw [orthonormal_iff_ite]
      intro j₁ j₂
      simp only [vA, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp huA, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_conj_symm]
      have h := hGram.2 j₂ j₁
      simpa only [mul_comm, eq_comm] using h
    let fA : Fin r ⊕ Fin kA → H_A := Sum.elim vA (fun ja ↦ eA (Sum.inr ja))
    have hfA_orth : Orthonormal ℂ fA := by
      rw [orthonormal_iff_ite]
      rintro (j₁ | ja₁) (j₂ | ja₂)
      · simpa [fA] using orthonormal_iff_ite.mp hvA_orth j₁ j₂
      · simp only [fA, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte, vA, sum_inner,
          inner_smul_left]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : ⟪u_A i, eA (Sum.inr ja₂)⟫_ℂ = 0 := by
          rw [← heA i]
          exact orthonormal_iff_ite.mp eA.orthonormal (Sum.inl i) (Sum.inr ja₂)
        rw [h0, mul_zero]
      · simp only [fA, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte, vA, inner_sum,
          inner_smul_right]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have h0 : ⟪eA (Sum.inr ja₁), u_A i⟫_ℂ = 0 := by
          rw [← heA i]
          exact orthonormal_iff_ite.mp eA.orthonormal (Sum.inr ja₁) (Sum.inl i)
        rw [h0, mul_zero]
      · simpa [fA] using orthonormal_iff_ite.mp eA.orthonormal (Sum.inr ja₁) (Sum.inr ja₂)
    have hfA_span : ⊤ ≤ Submodule.span ℂ (Set.range fA) := by
      have huA_mem (i : Fin r) : u_A i ∈ Submodule.span ℂ (Set.range fA) := by
        have huA_eq : u_A i = ∑ j : Fin r, ⟪U_B (u_B i), u_B j⟫_ℂ • vA j := by
          simp only [vA, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          have hterm :
              ∑ x : Fin r, ∑ y : Fin r,
                (⟪U_B (u_B i), u_B y⟫_ℂ * ⟪u_B y, U_B (u_B x)⟫_ℂ) • u_A x =
                ∑ x : Fin r, (if i = x then (1 : ℂ) else 0) • u_A x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_smul, hGram.1 i x]
          rw [hterm]
          simp
        rw [huA_eq]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
      intro x _
      have hx_exp : x = ∑ a : Fin r ⊕ Fin kA, ⟪eA a, x⟫_ℂ • eA a := (eA.sum_repr' x).symm
      rw [hx_exp]
      refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
      rcases a with i | ja
      · rw [heA i]
        exact huA_mem i
      · exact Submodule.subset_span ⟨Sum.inr ja, rfl⟩
    let obA : OrthonormalBasis (Fin r ⊕ Fin kA) ℂ H_A := OrthonormalBasis.mk hfA_orth hfA_span
    let U_A : H_A ≃ₗᵢ[ℂ] H_A := eA.equiv obA (Equiv.refl _)
    refine ⟨U_A, ?_⟩
    rw [bipartiteUnitary_eq_iff_support hlam huA huB ψ hψ U_A U_B]
    refine ⟨fun i j ↦ ?_, hblock, hspanB⟩
    have hUA_apply : U_A (u_A j) = vA j := by
      rw [← heA j]
      simp [U_A, obA, fA]
    rw [hUA_apply]
    simp [vA, inner_sum, inner_smul_right, orthonormal_iff_ite.mp huA]

/-- **Counterexample to Literal Unitary Biconditional for Singular Reduced Density Operators**:
on `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`, take the normalized product state
`ψ = e 0 ⊗ₜ[ℂ] e 0` (whose reduced density operator `ρ_B = |e 0⟩⟨e 0|` is singular with
eigenvalues `1` and `0`), together with `U_A = id` and the diagonal unitary
`U_B = diag(1, -1)`. Then `(U_A ⊗ I_B) ψ = (I_A ⊗ U_B) ψ` and `U_B` is block-diagonal on the
eigenspaces of `ρ_B` (`Commute U_B (reducedDensityRight ψ)`), yet `M_A ≠ M_Bᵀ`. -/
theorem bipartiteUnitary_singular_counterexample :
    ∃ (ψ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))
      (U_A U_B : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)),
      QuantumInformation.IsNormalizedState ψ ∧
      TensorProduct.map (U_A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
        LinearMap.id ψ =
        TensorProduct.map LinearMap.id
          (U_B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ψ ∧
      Commute (U_B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
        (reducedDensityRight ψ) ∧
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (U_A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ≠
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (U_B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))ᵀ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let ψ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) := e 0 ⊗ₜ[ℂ] e 0
  let s : Fin 2 → ℂ := ![1, -1]
  have hs_orth : Orthonormal ℂ (fun i : Fin 2 ↦ s i • e i) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s, e, EuclideanSpace.inner_single_left]
  have hs_span : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin 2 ↦ s i • e i) := by
    intro x _
    rw [← e.sum_repr' x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi : ⟪e i, x⟫_ℂ • e i = (⟪e i, x⟫_ℂ * s i) • (s i • e i) := by
      fin_cases i <;> simp [s]
    rw [hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let f : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    OrthonormalBasis.mk hs_orth hs_span
  let U_B : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    e.equiv f (Equiv.refl _)
  refine ⟨ψ, LinearIsometryEquiv.refl ℂ _, U_B, ?_, ?_, ?_, ?_⟩
  · have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by simp [ψ, e]
    have hnorm2 : (‖ψ‖ ^ 2 : ℂ) = 1 :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm.trans hinner
    have hnorm2_r : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast hnorm2
    rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg ψ), hnorm2_r,
      Real.sqrt_one]
  · have hUB0 : U_B (e 0) = e 0 := by simp [U_B, f, s]
    simp [ψ, hUB0]
  · have hψ_schmidt : ψ = ∑ i : Fin 1, ((![(1 : ℝ)] i) : ℂ) • (e 0 ⊗ₜ[ℂ] e 0) := by
      simp [ψ]
    have hu0 : Orthonormal ℂ (fun _ : Fin 1 ↦ e 0) := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i; fin_cases j
      simp [e]
    rw [reducedDensityRight_eq_sum_rankOne hu0 ψ hψ_schmidt, Commute, SemiconjBy]
    ext z
    have hUB0 : U_B (e 0) = e 0 := by simp [U_B, f, s]
    have hUB_adj : ⟪e 0, U_B z⟫_ℂ = ⟪e 0, z⟫_ℂ := by
      calc
        ⟪e 0, U_B z⟫_ℂ = ⟪U_B (e 0), U_B z⟫_ℂ := by rw [hUB0]
        _ = ⟪e 0, z⟫_ℂ := U_B.inner_map_map (e 0) z
    simp [hUB0, hUB_adj]
  · intro hEq
    have h11 := congr_fun₂ hEq 1 1
    have hUB1 : U_B (e 1) = -e 1 := by simp [U_B, f, s]
    simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply] at h11
    change ⟪e 1, (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2))) (e 1)⟫_ℂ =
      ⟪e 1, U_B (e 1)⟫_ℂ at h11
    have hid1 : (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2))) (e 1) = e 1 := rfl
    rw [hid1, hUB1, inner_neg_right, orthonormal_iff_ite.mp e.orthonormal 1 1] at h11
    norm_num at h11

/-- **Non-Vacuity Witness for Full-Schmidt-Rank Bipartite Unitary Simulation**: on
`EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)`, the entangled normalized state
`ψ = (3/5) (e 0 ⊗ₜ e 0) + (4/5) (e 1 ⊗ₜ e 1)` has distinct positive Schmidt coefficients `3/5`
and `4/5`, and the nontrivial diagonal unitary `U_B = diag(1, -1)` is simulated by
`U_A = diag(1, -1) = U_Bᵀ`, commuting with `ρ_B = diag(9/25, 16/25)`. -/
theorem exists_bipartiteUnitary_simulation_witness :
    ∃ (ψ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))
      (lam : Fin 2 → ℝ)
      (U_A U_B : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)),
      QuantumInformation.IsNormalizedState ψ ∧
      (∀ i, 0 < lam i) ∧ lam 0 ≠ lam 1 ∧
      ψ = ∑ i : Fin 2, (lam i : ℂ) •
        (EuclideanSpace.basisFun (Fin 2) ℂ i ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ i) ∧
      U_B ≠ LinearIsometryEquiv.refl ℂ _ ∧
      TensorProduct.map (U_A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
        LinearMap.id ψ =
        TensorProduct.map LinearMap.id
          (U_B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ψ ∧
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (U_A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) =
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (U_B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))ᵀ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let lam : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  let ψ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ∑ i : Fin 2, (lam i : ℂ) • (e i ⊗ₜ[ℂ] e i)
  let s : Fin 2 → ℂ := ![1, -1]
  have hs_orth : Orthonormal ℂ (fun i : Fin 2 ↦ s i • e i) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s, e, EuclideanSpace.inner_single_left]
  have hs_span : ⊤ ≤ Submodule.span ℂ (Set.range fun i : Fin 2 ↦ s i • e i) := by
    intro x _
    rw [← e.sum_repr' x]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi : ⟪e i, x⟫_ℂ • e i = (⟪e i, x⟫_ℂ * s i) • (s i • e i) := by
      fin_cases i <;> simp [s]
    rw [hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let f : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    OrthonormalBasis.mk hs_orth hs_span
  let U : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    e.equiv f (Equiv.refl _)
  have hlam : ∀ i, 0 < lam i := fun i ↦ by fin_cases i <;> norm_num [lam]
  have hne : lam 0 ≠ lam 1 := by norm_num [lam]
  have hUne : U ≠ LinearIsometryEquiv.refl ℂ _ := by
    intro hEq
    have h1 := congrArg (fun V ↦ V (e 1)) hEq
    have hU1 : U (e 1) = -e 1 := by simp [U, f, s]
    have hzero : ⟪e 1, -e 1⟫_ℂ = ⟪e 1, e 1⟫_ℂ := by
      have hid1 : (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin 2))) (e 1) = e 1 := rfl
      rw [hU1, hid1] at h1
      exact congrArg (inner ℂ (e 1)) h1
    rw [inner_neg_right, orthonormal_iff_ite.mp e.orthonormal 1 1] at hzero
    norm_num at hzero
  have hsim :
      TensorProduct.map (U : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
        LinearMap.id ψ =
      TensorProduct.map LinearMap.id
        (U : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ψ := by
    have hU0 : U (e 0) = e 0 := by simp [U, f, s]
    have hU1 : U (e 1) = -e 1 := by simp [U, f, s]
    simp [ψ, Fin.sum_univ_two, hU0, hU1, TensorProduct.smul_tmul',
      TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  refine ⟨ψ, lam, U, U, ?_, hlam, hne, rfl, hUne, hsim, ?_⟩
  · have hinner : ⟪ψ, ψ⟫_ℂ = 1 := by
      dsimp only [ψ]
      rw [sum_inner]
      simp only [Fin.sum_univ_two, lam, inner_smul_left, Complex.conj_ofReal,
        inner_add_right, inner_smul_right, TensorProduct.inner_tmul,
        orthonormal_iff_ite.mp e.orthonormal]
      norm_num
    have hnorm2 : (‖ψ‖ ^ 2 : ℂ) = 1 :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm.trans hinner
    have hnorm2_r : ‖ψ‖ ^ 2 = 1 := by exact_mod_cast hnorm2
    rw [QuantumInformation.isNormalizedState_iff, ← Real.sqrt_sq (norm_nonneg ψ), hnorm2_r,
      Real.sqrt_one]
  · exact ((bipartiteUnitary_eq_iff_of_pos e e lam hlam ψ rfl U U).mp hsim).1

end BipartiteCommutation

end Papers.arxiv_2411_10710
