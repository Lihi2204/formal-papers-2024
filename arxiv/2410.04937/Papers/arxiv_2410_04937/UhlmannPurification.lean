module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Afham, Chris Ferrie,
   "Riemannian-geometric generalizations of quantum fidelities and Bures-Wasserstein distance",
   arXiv:2410.04937, https://arxiv.org/abs/2410.04937, DOI: https://doi.org/10.1063/5.0252803.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2410_04937.Defs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Papers.arxiv_2410_04937.BasicProperties
import Papers.arxiv_2410_04937.PolarIdentities
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Bipartite Purifications and Generalized Uhlmann Theorem

This module formalizes Section 8 of A. Afham and Chris Ferrie, *"Riemannian-geometric
generalizations of quantum fidelities and Bures-Wasserstein distance"*, `arXiv:2410.04937`
(*Journal of Mathematical Physics*, 2025, DOI: `10.1063/5.0252803`), defining bipartite
purifications via right partial trace, proving their spectral characterization in terms of
ancillary orthonormal systems, and establishing the generalized Uhlmann overlap identity
$\mathrm{F}_R(P, Q) = \langle P_{U_P^\top}, Q_{U_Q^\top} \rangle$, under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- **Purification carriers**: `kronVec`, `purifications`, `bellVector`, `purificationWithUnitary`.
- **Spectral characterization and generalized Uhlmann theorem**:
  `mem_purifications_iff_exists_orthonormal`, `purificationWithUnitary_mem_purifications`,
  `mem_purifications_iff_exists_unitary`, `canonicalPurification_mem_purifications`,
  `inner_purificationWithUnitary`, `inner_purificationWithUnitary_of_posSemidef`,
  `norm_inner_le_uhlmannFidelity_of_mem_purifications`,
  `exists_mem_purifications_inner_eq_uhlmannFidelity`,
  `generalizedFidelity_eq_inner_purification`.

## Source correspondence

- `main.tex`, Section 8 (`\label{Sec:UhlmannTheorem}`,
  Equations 122–129, Definition 8.1, Theorem 8.2, lines 1362–1427).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_04937

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Kronecker MatrixOrder ComplexOrder

local instance instMatrixNonUnitalCFCUhlmann {m : Type*} [Fintype m] :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix m m ℂ) IsSelfAdjoint := by
  classical infer_instance

section PurificationsGeneral

/-- Tensor product $x \otimes y \in \mathbb{C}^{m \times k}$ of two Euclidean vectors
$x \in \mathbb{C}^m$ and $y \in \mathbb{C}^k$. -/
def kronVec {m k : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ k) :
    EuclideanSpace ℂ (m × k) :=
  WithLp.toLp 2 fun ab ↦ x ab.1 * y ab.2

theorem kronVec_def {m k : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ k) :
    kronVec x y = WithLp.toLp 2 (fun ab ↦ x ab.1 * y ab.2) := by rfl

@[simp, grind =]
theorem kronVec_apply {m k : Type*} (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ k)
    (ab : m × k) : kronVec x y ab = x ab.1 * y ab.2 := by rfl

/-- Set of bipartite purifications
$\mathrm{Pur}(P) := \{ v \in \mathbb{C}^{n \times n} : \mathrm{Tr}_B[|v\rangle\langle v|] = P \}$
recovering $P$ under the right partial trace. -/
def purifications {n : Type*} [Fintype n] (P : Matrix n n ℂ) :
    Set (EuclideanSpace ℂ (n × n)) :=
  {v | Matrix.partialTraceRight (pureState v) = P}

theorem purifications_def {n : Type*} [Fintype n] (P : Matrix n n ℂ) :
    purifications P = {v | Matrix.partialTraceRight (pureState v) = P} := by rfl

@[simp, grind =]
theorem mem_purifications_iff {n : Type*} [Fintype n] {P : Matrix n n ℂ}
    {v : EuclideanSpace ℂ (n × n)} :
    v ∈ purifications P ↔ Matrix.partialTraceRight (pureState v) = P := by rfl

private lemma partialTraceRight_pureState_eq {n : Type*} [Fintype n]
    (v : EuclideanSpace ℂ (n × n)) :
    Matrix.partialTraceRight (pureState v) =
      (Matrix.of fun a b ↦ v (a, b)) * (Matrix.of fun a b ↦ v (a, b))ᴴ := by
  ext a c
  simp [Matrix.partialTraceRight_apply, pureState_apply, Matrix.mul_apply, conjTranspose_apply]

/-- Unnormalized canonical maximally entangled Bell vector
$|\Omega\rangle := \sum_{i} |i, i\rangle \in \mathbb{C}^{n \times n}$. -/
def bellVector (n : Type*) [DecidableEq n] : EuclideanSpace ℂ (n × n) :=
  WithLp.toLp 2 fun ij ↦ if ij.1 = ij.2 then 1 else 0

theorem bellVector_def (n : Type*) [DecidableEq n] :
    bellVector n = WithLp.toLp 2 (fun ij ↦ if ij.1 = ij.2 then 1 else 0) := by rfl

@[simp, grind =]
theorem bellVector_apply {n : Type*} [DecidableEq n] (ij : n × n) :
    bellVector n ij = if ij.1 = ij.2 then 1 else 0 := by rfl

end PurificationsGeneral

section PurificationsUhlmann

private lemma isHermitian_sqrt {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (CFC.sqrt A).IsHermitian :=
  (CFC.sqrt_nonneg A).posSemidef.isHermitian

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_sqrt_of_posDef {S : Matrix n n ℂ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  hS.isStrictlyPositive.isUnit_cfcSqrt S

/-- Purification vector $|P_U\rangle := (P^{1/2} \otimes U) |\Omega\rangle \in
\mathbb{C}^{n \times n}$ parameterized by an ancillary matrix $U$. -/
def purificationWithUnitary (P U : Matrix n n ℂ) : EuclideanSpace ℂ (n × n) :=
  Matrix.toEuclideanLin (CFC.sqrt P ⊗ₖ U) (bellVector n)

theorem purificationWithUnitary_def (P U : Matrix n n ℂ) :
    purificationWithUnitary P U = Matrix.toEuclideanLin (CFC.sqrt P ⊗ₖ U) (bellVector n) := by rfl

/-- Spectral characterization of $\mathrm{Pur}(P)$ for positive definite $P$: a vector $v$ purifies
$P$ if and only if $v = \sum_i \sqrt{\lambda_i}\, |p_i\rangle \otimes |u_i\rangle$ for an
orthonormal family $\{u_i\}$ paired with the orthonormal eigenbasis $\{p_i\}$ of $P$. -/
theorem mem_purifications_iff_exists_orthonormal {P : Matrix n n ℂ} (hP : P.PosDef)
    (v : EuclideanSpace ℂ (n × n)) :
    v ∈ purifications P ↔
      ∃ u : n → EuclideanSpace ℂ n, Orthonormal ℂ u ∧
        v = ∑ i : n, (Real.sqrt (hP.isHermitian.eigenvalues i) : ℂ) •
          kronVec (hP.isHermitian.eigenvectorBasis i) (u i) := by
  set lam := hP.isHermitian.eigenvalues
  set p := hP.isHermitian.eigenvectorBasis
  let Uu := hP.isHermitian.eigenvectorUnitary
  set U : Matrix n n ℂ := (Uu : Matrix n n ℂ)
  set D : Matrix n n ℂ := diagonal fun i ↦ (Real.sqrt (lam i) : ℂ)
  set V : Matrix n n ℂ := Matrix.of fun a b ↦ v (a, b)
  have hU_entry : ∀ a i : n, U a i = p i a := hP.isHermitian.eigenvectorUnitary_apply
  have hUstarU : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.star_mul_self_of_mem Uu.2
  have hUUstar : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.mul_star_self_of_mem Uu.2
  have hD_herm : Dᴴ = D := by simp [D, diagonal_conjTranspose]
  have hDD : D * D = diagonal fun i ↦ (lam i : ℂ) := by
    rw [diagonal_mul_diagonal]; congr 1; ext i
    exact_mod_cast Real.mul_self_sqrt (hP.eigenvalues_pos i).le
  have hP_spec : P = U * diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hP.isHermitian.spectral_theorem
  have horth_iff : ∀ u : n → EuclideanSpace ℂ n,
      Orthonormal ℂ u ↔ (Matrix.of fun i b ↦ u i b) * (Matrix.of fun i b ↦ u i b)ᴴ = 1 :=
    fun u ↦ by
      rw [orthonormal_iff_ite, ← Matrix.ext_iff]
      refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
      · have hij := h j i
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hij
        simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, mul_comm, eq_comm,
          Matrix.one_apply] using hij
      · have hij := h j i
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, mul_comm, eq_comm,
          Matrix.one_apply] using hij
  have hsum_iff : ∀ u : n → EuclideanSpace ℂ n,
      (v = ∑ i : n, (Real.sqrt (lam i) : ℂ) • kronVec (p i) (u i)) ↔
        V = U * D * Matrix.of fun i b ↦ u i b := fun u ↦ by
    constructor
    · intro hv; ext a b
      have hab := congrFun (congrArg (WithLp.ofLp) hv) (a, b)
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        at hab
      change v (a, b) = (U * D * Matrix.of fun i b ↦ u i b) a b
      rw [hab, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_diagonal, hU_entry]; simp [kronVec_apply]; ring
    · intro hV; apply WithLp.ofLp_injective 2; ext ⟨a, b⟩
      have hab := congrFun (congrFun hV a) b
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      change V a b = _
      rw [hab, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_diagonal, hU_entry]; simp [kronVec_apply]; ring
  rw [mem_purifications_iff, partialTraceRight_pureState_eq]
  change V * Vᴴ = P ↔ _
  constructor
  · intro hVV
    set Dinv : Matrix n n ℂ := diagonal fun i ↦ ((Real.sqrt (lam i))⁻¹ : ℂ)
    have hDinv_herm : Dinvᴴ = Dinv := by simp [Dinv, diagonal_conjTranspose]
    have hDDinv : D * Dinv = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := n) (α := ℂ) with i
      exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (hP.eigenvalues_pos i)).ne'
    have hDinvD : Dinv * D = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := n) (α := ℂ) with i
      exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (hP.eigenvalues_pos i)).ne'
    set W : Matrix n n ℂ := Dinv * Uᴴ * V
    let u : n → EuclideanSpace ℂ n := fun i ↦ WithLp.toLp 2 fun b ↦ W i b
    have hWu : (Matrix.of fun i b ↦ u i b) = W := by ext i b; rfl
    refine ⟨u, (horth_iff u).mpr ?_, (hsum_iff u).mpr ?_⟩
    · rw [hWu]
      have hUPU : Uᴴ * P * U = diagonal fun i ↦ (lam i : ℂ) := by
        calc Uᴴ * P * U = (Uᴴ * U) * diagonal (fun i ↦ (lam i : ℂ)) * (Uᴴ * U) := by
              rw [hP_spec]; simp only [Matrix.mul_assoc]
          _ = diagonal fun i ↦ (lam i : ℂ) := by rw [hUstarU, Matrix.one_mul, Matrix.mul_one]
      calc W * Wᴴ
          = Dinv * (Uᴴ * (V * Vᴴ) * U) * Dinv := by
            simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, hDinv_herm,
              Matrix.mul_assoc]
        _ = (Dinv * D) * (D * Dinv) := by
            rw [hVV, hUPU, ← hDD]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDinvD, hDDinv, Matrix.one_mul]
    · rw [hWu]
      calc V = (U * Uᴴ) * V := by rw [hUUstar, Matrix.one_mul]
        _ = U * (D * Dinv) * Uᴴ * V := by rw [hDDinv, Matrix.mul_one]
        _ = U * D * W := by simp only [W, Matrix.mul_assoc]
  · rintro ⟨u, hu, hv⟩
    rw [(hsum_iff u).mp hv]
    set W := Matrix.of fun i b ↦ u i b
    have hWW : W * Wᴴ = 1 := (horth_iff u).mp hu
    calc (U * D * W) * (U * D * W)ᴴ
        = U * D * (W * Wᴴ) * Dᴴ * Uᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hWW, Matrix.mul_one, hD_herm, Matrix.mul_assoc U D D]
      _ = P := by rw [hDD, ← hP_spec]

private lemma purificationWithUnitary_entry (P U : Matrix n n ℂ) (a b : n) :
    purificationWithUnitary P U (a, b) = (CFC.sqrt P * Uᵀ) a b := by
  simp only [purificationWithUnitary_def, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp,
    mulVec, dotProduct, kroneckerMap_apply, bellVector_apply, Fintype.sum_prod_type, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply,
    transpose_apply]

/-- For positive semidefinite $P$ and unitary $U$, `purificationWithUnitary P U` purifies $P$. -/
theorem purificationWithUnitary_mem_purifications {P U : Matrix n n ℂ}
    (hP : P.PosSemidef) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    purificationWithUnitary P U ∈ purifications P := by
  rw [mem_purifications_iff, partialTraceRight_pureState_eq]
  have hmat : (Matrix.of fun a b ↦ purificationWithUnitary P U (a, b)) = CFC.sqrt P * Uᵀ := by
    ext a b; exact purificationWithUnitary_entry P U a b
  have hUT : Uᵀ * (Uᵀ)ᴴ = 1 := by
    have h1 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU
    calc Uᵀ * (Uᵀ)ᴴ = (Uᴴ * U)ᵀ := by ext i j; simp [Matrix.mul_apply, mul_comm]
      _ = 1 := by rw [h1, transpose_one]
  rw [hmat, conjTranspose_mul, (isHermitian_sqrt P).eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ, hUT, Matrix.one_mul, CFC.sqrt_mul_sqrt_self P hP.nonneg]

/-- The canonical purification $|P\rangle := (P^{1/2} \otimes I) |\Omega\rangle$ purifies every
positive semidefinite matrix $P$. -/
theorem canonicalPurification_mem_purifications {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    purificationWithUnitary P 1 ∈ purifications P :=
  purificationWithUnitary_mem_purifications hP (Submonoid.one_mem _)

private lemma transpose_mem_unitaryGroup {W : Matrix n n ℂ}
    (hW : W ∈ Matrix.unitaryGroup n ℂ) : Wᵀ ∈ Matrix.unitaryGroup n ℂ := by
  have h1 : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW
  have h2 : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · change (Wᵀ)ᴴ * Wᵀ = 1
    calc (Wᵀ)ᴴ * Wᵀ = (W * Wᴴ)ᵀ := by ext i j; simp [Matrix.mul_apply, mul_comm]
      _ = 1 := by rw [h1, transpose_one]
  · change Wᵀ * (Wᵀ)ᴴ = 1
    calc Wᵀ * (Wᵀ)ᴴ = (Wᴴ * W)ᵀ := by ext i j; simp [Matrix.mul_apply, mul_comm]
      _ = 1 := by rw [h2, transpose_one]

private lemma exists_unitary_mul_sqrt_conjTranspose_mul_local (M : Matrix n n ℂ) :
    ∃ W ∈ Matrix.unitaryGroup n ℂ, M = W * CFC.sqrt (Mᴴ * M) := by
  set S := CFC.sqrt (Mᴴ * M)
  have hS : S.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hSS : S * S = Mᴴ * M :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self M).nonneg
  have hmul : ∀ A B : Matrix n n ℂ, ∀ x : EuclideanSpace ℂ n,
      toEuclideanLin A (toEuclideanLin B x) = toEuclideanLin (A * B) x := fun A B x ↦ by
    simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]
  have hnorm : ∀ x : EuclideanSpace ℂ n, ‖toEuclideanLin S x‖ = ‖toEuclideanLin M x‖ := fun x ↦ by
    have h1 : ⟪toEuclideanLin S x, toEuclideanLin S x⟫_ℂ =
        ⟪toEuclideanLin M x, toEuclideanLin M x⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_right (toEuclideanLin S),
        ← LinearMap.adjoint_inner_right (toEuclideanLin M),
        ← toEuclideanLin_conjTranspose_eq_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint,
        hmul, hmul, hS.isHermitian.eq, hSS]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), h1])
  obtain ⟨U, V, hM⟩ := (exists_unitary_mul_mul_unitary_iff_singularValues_eq S M).mpr
    (LinearMap.singularValues_eq_of_norm_apply_eq hnorm)
  let W : unitaryGroup n ℂ := U * V
  let S' : Matrix n n ℂ := (star V : Matrix n n ℂ) * S * (V : Matrix n n ℂ)
  have hWS' : (W : Matrix n n ℂ) * S' = M := by
    calc (W : Matrix n n ℂ) * S'
        = (U : Matrix n n ℂ) * ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) * S *
            (V : Matrix n n ℂ) := by simp only [W, S', Submonoid.coe_mul, Matrix.mul_assoc]
      _ = M := by rw [Unitary.mul_star_self_of_mem V.2, Matrix.mul_one, hM]
  have hS'_psd : S'.PosSemidef := by
    simpa [S', star_eq_conjTranspose] using hS.conjTranspose_mul_mul_same (V : Matrix n n ℂ)
  have hS'_sq : S' * S' = Mᴴ * M := by
    have hW : (W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ) = 1 := by
      simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem W.2
    calc S' * S' = S'ᴴ * ((W : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)) * S' := by
          rw [hW, Matrix.mul_one, hS'_psd.isHermitian.eq]
      _ = Mᴴ * M := by
          rw [← hWS', conjTranspose_mul (W : Matrix n n ℂ) S']; simp only [Matrix.mul_assoc]
  exact ⟨W, W.2, by rw [← hWS', (CFC.sqrt_unique hS'_sq hS'_psd.nonneg).symm]⟩

/-- Full unitary parameterization of $\mathrm{Pur}(P)$: for positive semidefinite $P$, a bipartite
vector $v$ purifies $P$ if and only if $v = (P^{1/2} \otimes U) |\Omega\rangle$ for some unitary
matrix $U \in \mathrm{U}_n$. -/
theorem mem_purifications_iff_exists_unitary {P : Matrix n n ℂ} (hP : P.PosSemidef)
    (v : EuclideanSpace ℂ (n × n)) :
    v ∈ purifications P ↔
      ∃ U ∈ Matrix.unitaryGroup n ℂ, v = purificationWithUnitary P U := by
  refine ⟨fun hv ↦ ?_, fun ⟨U, hU, hv⟩ ↦ hv ▸ purificationWithUnitary_mem_purifications hP hU⟩
  rw [mem_purifications_iff, partialTraceRight_pureState_eq] at hv
  set V : Matrix n n ℂ := Matrix.of fun a b ↦ v (a, b)
  obtain ⟨W, hW, hVH⟩ := exists_unitary_mul_sqrt_conjTranspose_mul_local Vᴴ
  rw [conjTranspose_conjTranspose, hv] at hVH
  have hV_eq : V = CFC.sqrt P * Wᴴ := by
    have hadj := congrArg conjTranspose hVH
    simpa [conjTranspose_mul, conjTranspose_conjTranspose, (isHermitian_sqrt P).eq] using hadj
  have hW_star : Wᴴ ∈ Matrix.unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hW
  refine ⟨(Wᴴ)ᵀ, transpose_mem_unitaryGroup hW_star, ?_⟩
  apply WithLp.ofLp_injective 2
  ext ⟨a, b⟩
  change v (a, b) = purificationWithUnitary P (Wᴴ)ᵀ (a, b)
  rw [purificationWithUnitary_entry, transpose_transpose, ← hV_eq]
  rfl

/-- Inner-product overlap formula
$\langle Q_V, P_U \rangle = \mathrm{Tr}[(Q^{1/2})^* P^{1/2} U^\top \overline{V}]$ between
arbitrary purification vectors $|Q_V\rangle$ and $|P_U\rangle$. -/
theorem inner_purificationWithUnitary (P Q U V : Matrix n n ℂ) :
    ⟪purificationWithUnitary Q V, purificationWithUnitary P U⟫_ℂ =
      ((CFC.sqrt Q)ᴴ * CFC.sqrt P * Uᵀ * V.map star).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Fintype.sum_prod_type]
  have h1 : (∑ a : n, ∑ b : n,
      purificationWithUnitary P U (a, b) *
        (starRingEnd ℂ) (purificationWithUnitary Q V (a, b))) =
      ((CFC.sqrt Q * Vᵀ)ᴴ * (CFC.sqrt P * Uᵀ)).trace := by
    rw [Finset.sum_comm]
    simp only [purificationWithUnitary_entry, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      conjTranspose_apply, RCLike.star_def]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hVT : (Vᵀ)ᴴ = V.map star := by ext i j; rfl
  rw [h1, conjTranspose_mul, hVT, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, RCLike.star_def]

/-- Hermitian-square-root overlap formula
$\langle Q_V, P_U \rangle = \mathrm{Tr}[Q^{1/2} P^{1/2} U^\top \overline{V}]$. -/
theorem inner_purificationWithUnitary_of_posSemidef (P Q U V : Matrix n n ℂ) :
    ⟪purificationWithUnitary Q V, purificationWithUnitary P U⟫_ℂ =
      (CFC.sqrt Q * CFC.sqrt P * Uᵀ * V.map star).trace := by
  rw [inner_purificationWithUnitary, (isHermitian_sqrt Q).eq]

/-- Uhlmann's variational upper bound on purifications: for positive semidefinite $P, Q$ and any
purifications $u \in \mathrm{Pur}(P)$ and $v \in \mathrm{Pur}(Q)$,
$|\langle u, v \rangle| \le \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
theorem norm_inner_le_uhlmannFidelity_of_mem_purifications {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) {u v : EuclideanSpace ℂ (n × n)}
    (hu : u ∈ purifications P) (hv : v ∈ purifications Q) :
    ‖⟪u, v⟫_ℂ‖ ≤ uhlmannFidelity P Q := by
  obtain ⟨U, hU, rfl⟩ := (mem_purifications_iff_exists_unitary hP u).mp hu
  obtain ⟨V, hV, rfl⟩ := (mem_purifications_iff_exists_unitary hQ v).mp hv
  have hVT_star : V.map star ∈ Matrix.unitaryGroup n ℂ := by
    have hmap : V.map star = (Vᵀ)ᴴ := by ext i j; rfl
    rw [hmap]
    simpa [star_eq_conjTranspose] using Unitary.star_mem (transpose_mem_unitaryGroup hV)
  have hW : Uᵀ * V.map star ∈ Matrix.unitaryGroup n ℂ :=
    Submonoid.mul_mem _ (transpose_mem_unitaryGroup hU) hVT_star
  rw [norm_inner_symm, inner_purificationWithUnitary_of_posSemidef,
    Matrix.mul_assoc (CFC.sqrt Q), Matrix.mul_assoc (CFC.sqrt Q),
    Matrix.trace_mul_comm (CFC.sqrt Q), Matrix.mul_assoc (CFC.sqrt P)]
  exact norm_trace_sqrt_mul_unitary_mul_sqrt_le_uhlmannFidelity P hQ hW

/-- Attainment in Uhlmann's theorem on purifications: for positive semidefinite $P, Q$, there exist
purifications $u \in \mathrm{Pur}(P)$ and $v \in \mathrm{Pur}(Q)$ achieving
$\langle u, v \rangle = \mathrm{F}^{\mathrm{U}}(P, Q)$. -/
theorem exists_mem_purifications_inner_eq_uhlmannFidelity {P Q : Matrix n n ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    ∃ u ∈ purifications P, ∃ v ∈ purifications Q,
      ⟪u, v⟫_ℂ = (uhlmannFidelity P Q : ℂ) := by
  obtain ⟨W, hW, htr⟩ := exists_unitary_trace_sqrt_mul_mul_sqrt_eq_uhlmannFidelity P hQ
  refine ⟨purificationWithUnitary P Wᵀ,
    purificationWithUnitary_mem_purifications hP (transpose_mem_unitaryGroup hW),
    purificationWithUnitary Q 1, canonicalPurification_mem_purifications hQ, ?_⟩
  have hmap1 : (1 : Matrix n n ℂ).map star = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hvu : ⟪purificationWithUnitary Q 1, purificationWithUnitary P Wᵀ⟫_ℂ =
      (uhlmannFidelity P Q : ℂ) := by
    rw [inner_purificationWithUnitary_of_posSemidef, transpose_transpose, hmap1, Matrix.mul_one,
      Matrix.mul_assoc (CFC.sqrt Q), Matrix.trace_mul_comm (CFC.sqrt Q), ← htr]
  calc ⟪purificationWithUnitary P Wᵀ, purificationWithUnitary Q 1⟫_ℂ
      = star ⟪purificationWithUnitary Q 1, purificationWithUnitary P Wᵀ⟫_ℂ :=
        (inner_conj_symm _ _).symm
    _ = (uhlmannFidelity P Q : ℂ) := by rw [hvu, RCLike.star_def, Complex.conj_ofReal]

/-- Generalized Uhlmann theorem: for positive definite $P, Q, R$ with polar factors
$U_P = \mathrm{Pol}(P^{1/2} R^{1/2})$ and $U_Q = \mathrm{Pol}(Q^{1/2} R^{1/2})$, the vectors
$|P_{U_P^\top}\rangle$ and $|Q_{U_Q^\top}\rangle$ purify $P$ and $Q$ respectively, and their inner
product equals $\mathrm{F}_R(P, Q)$. -/
theorem generalizedFidelity_eq_inner_purification {R P Q : Matrix n n ℂ}
    (hP : P.PosDef) (hQ : Q.PosDef) (hR : R.PosDef) :
    let U_P := polarFactor (CFC.sqrt P * CFC.sqrt R)
    let U_Q := polarFactor (CFC.sqrt Q * CFC.sqrt R)
    purificationWithUnitary P U_Pᵀ ∈ purifications P ∧
      purificationWithUnitary Q U_Qᵀ ∈ purifications Q ∧
      generalizedFidelity R P Q =
        ⟪purificationWithUnitary P U_Pᵀ, purificationWithUnitary Q U_Qᵀ⟫_ℂ := by
  intro U_P U_Q
  have hUP : U_P ∈ Matrix.unitaryGroup n ℂ :=
    polarFactor_mem_unitaryGroup ((isUnit_sqrt_of_posDef hP).mul (isUnit_sqrt_of_posDef hR))
  have hUQ : U_Q ∈ Matrix.unitaryGroup n ℂ :=
    polarFactor_mem_unitaryGroup ((isUnit_sqrt_of_posDef hQ).mul (isUnit_sqrt_of_posDef hR))
  have htr_unit : ∀ {W : Matrix n n ℂ}, W ∈ Matrix.unitaryGroup n ℂ →
      Wᵀ ∈ Matrix.unitaryGroup n ℂ := fun {W} hW ↦ by
    have h1 : W * Wᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hW
    have h2 : Wᴴ * W = 1 := by simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hW
    refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
    · change (Wᵀ)ᴴ * Wᵀ = 1
      calc (Wᵀ)ᴴ * Wᵀ = (W * Wᴴ)ᵀ := by ext i j; simp [Matrix.mul_apply, mul_comm]
        _ = 1 := by rw [h1, transpose_one]
    · change Wᵀ * (Wᵀ)ᴴ = 1
      calc Wᵀ * (Wᵀ)ᴴ = (Wᴴ * W)ᵀ := by ext i j; simp [Matrix.mul_apply, mul_comm]
        _ = 1 := by rw [h2, transpose_one]
  refine ⟨purificationWithUnitary_mem_purifications hP.posSemidef (htr_unit hUP),
    purificationWithUnitary_mem_purifications hQ.posSemidef (htr_unit hUQ), ?_⟩
  have hmap : U_Pᵀ.map star = U_Pᴴ := by ext i j; rfl
  rw [inner_purificationWithUnitary_of_posSemidef, transpose_transpose, hmap,
    generalizedFidelity_eq_trace_unitary hR hP hQ, generalizedFidelityUnitary_def,
    Matrix.mul_assoc (CFC.sqrt P), Matrix.mul_assoc (CFC.sqrt P),
    Matrix.trace_mul_comm (CFC.sqrt P)]
  simp only [U_P, U_Q, Matrix.mul_assoc]

end PurificationsUhlmann

end Papers.arxiv_2410_04937
