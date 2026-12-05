module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Meerbergen, Zhijun Wang, "The
   shift-and-invert Arnoldi method for singular matrix pencils", arXiv:2411.02895,
   https://arxiv.org/abs/2411.02895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02895.ArnoldiEquivalence
public import Papers.arxiv_2411_02895.BorderedLUAlgorithm
public import Papers.arxiv_2411_02895.KroneckerLinearizations
public import Papers.arxiv_2411_02895.PencilDefs
public import Papers.arxiv_2411_02895.RectangularPencils
public import Papers.arxiv_2411_02895.RegularizationSpectral
public import Papers.arxiv_2411_02895.TwoSidedArnoldi

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Worked Examples (Examples 2.1 & 2.2) and Compiling Source-Errata Refutations

Formalizes Examples 2.1 and 2.2 of Meerbergen & Wang (`arXiv:2411.02895`, Section 2), together
with compiling Lean counterexamples on genuine carriers satisfying all standing paper hypotheses for
Errata 1--5 documented in `README.md#formalization-notes`:

1. **Example 2.1 (`\label{ex:kronecker}`, lines 247--266)**: $4 \times 4$ singular Kronecker
   pencil of normal rank $3$, unique regular eigenvalue $\lambda = 1$, right and left null spaces
   at generic $\lambda$ vs. $\lambda = 1$, and uniqueness under rank-1 border constraints.
2. **Example 2.2 (lines 529--563)**: regularization of Example 2.1 with $F = e_2$, $G = e_3$,
   regularity of `AGEP` and `PGEP`, eigenvalues $1$ (simple regular) and $0$ (double spurious),
   and `infAlgMult AGEP = 2`.
3. **Erratum 1 (Theorem 2.1(2), lines 384--385)**: refutes $F_\perp^* z$ as an eigenvector of
   `PGEP` when $F_\perp^* F_\perp \ne I_q$.
4. **Erratum 2 (Theorem 2.1(3), line 387)**: uses Example 2.2 at $\lambda = 0$ to refute the
   unrestricted zero-tail converse.
5. **Erratum 3 (Theorem 3.1, line 726 & Theorem 3.2, line 862)**: refutes
   $F_\perp^* V_{m+1}^{(A,1)} = V_{m+1}^{(P)}$ when $F_\perp^* F_\perp \ne I_q$, and refutes
   $W_A^* A_{\mathrm{aug}} V_A = W_P^* A_{\mathrm{proj}} V_P$ and
   $W_A^* B_{\mathrm{aug}} V_A = W_P^* B_{\mathrm{proj}} V_P$ when $G_\perp^* G_\perp \ne I_q$
   (even with $F_\perp^* F_\perp = I_q$).
6. **Erratum 4 (Algorithm 1 line 1578 & Section 5 line 1925)**: refutes the truncated
   $1 : n_m - n$ slice in Algorithm 1 and the $k \times k$ block $\alpha I_k$ in Section 5.
7. **Erratum 5 (Section 6.2 line 2203 & Section 6.3 lines 2417/2432/2438)**: refutes normal
   rank $n^2 - n$ for the double-eigenvalue pencil ($m = 2$, $\mathrm{nrank} = 2 \ne 12$) and the
   unrepaired signs/RHS blocks in the rational NEPv Kronecker linearization.
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix Polynomial
open scoped Kronecker

private def embOfInjective {α β : Type*} (f : α → β) (hf : Function.Injective f) :
    α ↪ β :=
  ⟨f, hf⟩

section Example21

/-- $A$ matrix of **Example 2.1** (`\label{ex:kronecker}`, lines 247--257). -/
def ex21A (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 4) (Fin 4) 𝕜 :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1
    else if (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 1
    else 0

/-- $B$ matrix of **Example 2.1** (`\label{ex:kronecker}`, lines 247--257). -/
def ex21B (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 4) (Fin 4) 𝕜 :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1
    else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then 1
    else 0

/-- Entrywise evaluation of `evalPencil (ex21A 𝕜) (ex21B 𝕜) lam`. -/
theorem evalPencil_ex21_apply {𝕜 : Type*} [Ring 𝕜] (lam : 𝕜) (i j : Fin 4) :
    evalPencil (ex21A 𝕜) (ex21B 𝕜) lam i j =
      if i = 0 ∧ j = 0 then lam - 1
      else if i = 1 ∧ j = 1 then -lam
      else if i = 1 ∧ j = 2 then 1
      else if i = 2 ∧ j = 3 then -lam
      else if i = 3 ∧ j = 3 then 1
      else 0 := by
  fin_cases i <;> fin_cases j
  · have hA00 : ex21A 𝕜 0 0 = -1 := by simp [ex21A]
    have hB00 : ex21B 𝕜 0 0 = -1 := by simp [ex21B]
    have h00 : evalPencil (ex21A 𝕜) (ex21B 𝕜) lam 0 0 = lam - 1 := by
      rw [evalPencil_apply, hA00, hB00]
      noncomm_ring
    simpa using h00
  all_goals simp [ex21A, ex21B, evalPencil_apply]

/-- Characteristic determinant polynomial of Example 2.1 vanishes identically. -/
@[simp]
theorem ex21_pencilDetPoly {𝕜 : Type*} [CommRing 𝕜] :
    pencilDetPoly (ex21A 𝕜) (ex21B 𝕜) = 0 := by
  have hrow2 : ∀ j : Fin 4, j ≠ 3 → pencilPolyMat (ex21A 𝕜) (ex21B 𝕜) 2 j = 0 := by
    intro j hj; fin_cases j <;> simp_all [pencilPolyMat_apply, ex21A, ex21B]
  have hrow3 : ∀ j : Fin 4, j ≠ 3 → pencilPolyMat (ex21A 𝕜) (ex21B 𝕜) 3 j = 0 := by
    intro j hj; fin_cases j <;> simp_all [pencilPolyMat_apply, ex21A, ex21B]
  rw [pencilDetPoly_def, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hprod : ∏ i : Fin 4, pencilPolyMat (ex21A 𝕜) (ex21B 𝕜) (σ i) i = 0 := by
    by_cases h2 : σ.symm 2 = 3
    · have h3 : σ.symm 3 ≠ 3 := fun h ↦ by
        have h23 : (2 : Fin 4) = 3 := σ.symm.injective (h2.trans h.symm)
        exact absurd h23 (by decide)
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm 3)) ?_
      rw [σ.apply_symm_apply 3]
      exact hrow3 _ h3
    · refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm 2)) ?_
      rw [σ.apply_symm_apply 2]
      exact hrow2 _ h2
  rw [hprod, smul_zero]

private lemma ex21_pencil_rank_le {𝕜 : Type*} [Field 𝕜] (α β : 𝕜) :
    (α • ex21A 𝕜 - β • ex21B 𝕜).rank ≤ 3 := by
  let M : Matrix (Fin 4) (Fin 4) 𝕜 := α • ex21A 𝕜 - β • ex21B 𝕜
  by_cases hαβ : α = 0 ∧ β = 0
  · rcases hαβ with ⟨rfl, rfl⟩
    simp
  · let φ : (Fin 4 → 𝕜) →ₗ[𝕜] 𝕜 :=
      { toFun := fun v ↦ α * v 2 + β * v 3
        map_add' := fun u v ↦ by simp; ring
        map_smul' := fun c v ↦ by simp; ring }
    have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker φ := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, φ, M, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_four, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        ex21A, ex21B, Matrix.of_apply]
      simp
      ring
    have hsurj : Function.Surjective φ := by
      intro c
      by_cases hα : α ≠ 0
      · refine ⟨![0, 0, c / α, 0], ?_⟩
        simp [φ, mul_div_cancel₀ _ hα]
      · have hβ : β ≠ 0 := by tauto
        refine ⟨![0, 0, 0, c / β], ?_⟩
        simp [φ, mul_div_cancel₀ _ hβ]
    have hker : Module.finrank 𝕜 (LinearMap.ker φ) = 3 := by
      have hrng : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hdim := φ.finrank_range_add_finrank_ker
      rw [hrng, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hdim
      omega
    calc M.rank = Module.finrank 𝕜 (LinearMap.range M.mulVecLin) := rfl
      _ ≤ Module.finrank 𝕜 (LinearMap.ker φ) := Submodule.finrank_mono hle
      _ = 3 := hker

/-- Exact pointwise rank of Example 2.1: `2` at `λ = 1` and `3` for all `λ ≠ 1`. -/
theorem ex21_rank_evalPencil {𝕜 : Type*} [Field 𝕜] :
    (evalPencil (ex21A 𝕜) (ex21B 𝕜) 1).rank = 2 ∧
      ∀ lam : 𝕜, lam ≠ 1 → (evalPencil (ex21A 𝕜) (ex21B 𝕜) lam).rank = 3 := by
  refine ⟨?_, ?_⟩
  · have hle : (evalPencil (ex21A 𝕜) (ex21B 𝕜) 1).rank ≤ 2 := by
      let ψ : (Fin 4 → 𝕜) →ₗ[𝕜] (Fin 2 → 𝕜) :=
        { toFun := fun v ↦ ![v 0, v 2 + v 3]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp; ring }
      have hsub : LinearMap.range (evalPencil (ex21A 𝕜) (ex21B 𝕜) 1).mulVecLin ≤
          LinearMap.ker ψ := by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        ext i
        fin_cases i <;> simp [ψ, ex21A, ex21B, Matrix.mulVec, dotProduct]
      have hsurj : Function.Surjective ψ := fun y ↦
        ⟨![y 0, 0, 0, y 1], by ext i; fin_cases i <;> simp [ψ]⟩
      have hker : Module.finrank 𝕜 (LinearMap.ker ψ) = 2 := by
        have hdim := ψ.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hdim
        omega
      calc (evalPencil (ex21A 𝕜) (ex21B 𝕜) 1).rank
          ≤ Module.finrank 𝕜 (LinearMap.ker ψ) := Submodule.finrank_mono hsub
        _ = 2 := hker
    have hge : 2 ≤ (evalPencil (ex21A 𝕜) (ex21B 𝕜) 1).rank := by
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      let r : Fin 2 ↪ Fin 4 := embOfInjective ![1, 3] (by decide)
      let c : Fin 2 ↪ Fin 4 := embOfInjective ![2, 3] (by decide)
      refine ⟨r, c, ?_⟩
      have hsub : ((evalPencil (ex21A 𝕜) (ex21B 𝕜) 1).submatrix r c).det = 1 := by
        rw [Matrix.det_fin_two]
        simp [r, c, embOfInjective, ex21A, ex21B]
      rw [hsub]
      exact one_ne_zero
    exact le_antisymm hle hge
  · intro lam hlam
    have hle : (evalPencil (ex21A 𝕜) (ex21B 𝕜) lam).rank ≤ 3 := by
      simpa [evalPencil_def, one_smul] using ex21_pencil_rank_le (1 : 𝕜) lam
    have hge : 3 ≤ (evalPencil (ex21A 𝕜) (ex21B 𝕜) lam).rank := by
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      let r : Fin 3 ↪ Fin 4 := embOfInjective ![0, 1, 3] (by decide)
      let c : Fin 3 ↪ Fin 4 := embOfInjective ![0, 2, 3] (by decide)
      refine ⟨r, c, ?_⟩
      have hsub : ((evalPencil (ex21A 𝕜) (ex21B 𝕜) lam).submatrix r c).det = lam - 1 := by
        rw [Matrix.det_fin_three]
        simp [r, c, embOfInjective, ex21A, ex21B]
        ring
      rw [hsub]
      exact sub_ne_zero.mpr hlam
    exact le_antisymm hle hge

/-- **Example 2.1 normal rank & spectrum**: `normalRank = 3`, `ex21A - λ ex21B` is singular, and
its sole finite regular eigenvalue is `λ = 1`. -/
theorem ex21_normalRank_and_spectrum {𝕜 : Type*} [Field 𝕜] :
    normalRank (ex21A 𝕜) (ex21B 𝕜) = 3 ∧
      ¬ IsRegularPencil (ex21A 𝕜) (ex21B 𝕜) ∧
      (∀ lam : 𝕜, IsFiniteRegularEigenvalue (ex21A 𝕜) (ex21B 𝕜) lam ↔ lam = 1) := by
  obtain ⟨hr1, hrne⟩ := ex21_rank_evalPencil (𝕜 := 𝕜)
  have hnr : normalRank (ex21A 𝕜) (ex21B 𝕜) = 3 := by
    refine le_antisymm ?_ ?_
    · rw [normalRank_def]
      refine csSup_le ⟨0, ⟨0, 0, by simp⟩⟩ ?_
      rintro r ⟨α, β, rfl⟩
      exact ex21_pencil_rank_le α β
    · calc 3 = (evalPencil (ex21A 𝕜) (ex21B 𝕜) 0).rank := (hrne 0 zero_ne_one).symm
        _ ≤ normalRank (ex21A 𝕜) (ex21B 𝕜) := rank_evalPencil_le_normalRank _ _ _
  have hsing : ¬ IsRegularPencil (ex21A 𝕜) (ex21B 𝕜) := by
    rw [isRegularPencil_iff, not_not, ex21_pencilDetPoly]
  refine ⟨hnr, hsing, fun lam ↦ ?_⟩
  rw [isFiniteRegularEigenvalue_iff, hnr]
  by_cases hlam : lam = 1
  · subst hlam; simp [hr1]
  · simp [hrne lam hlam, hlam]

/-- **Example 2.1 null vectors & eigenspaces (lines 259--265)**:
for every `λ`, `![0, 1, λ, 0]` is a right nullvector and `![0, 0, 1, star λ]` is a left
nullvector; at `λ = 1`, the right nullspace is spanned by `![0, 1, 1, 0]` and `![1, 0, 0, 0]`,
and adding `![0, 0, 1, 0] ⬝ᵥ x = 0` eliminates `![0, 1, λ, 0]` for `λ ≠ 0` while making
`![1, 0, 0, 0]` unique up to scale at `λ = 1`. -/
theorem ex21_nullspaces_and_constraints {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜] (lam : 𝕜) :
    IsRightEigenvector (ex21A 𝕜) (ex21B 𝕜) lam ![0, 1, lam, 0] ∧
      IsLeftEigenvector (ex21A 𝕜) (ex21B 𝕜) lam ![0, 0, 1, star lam] ∧
      (∀ x : Fin 4 → 𝕜, evalPencil (ex21A 𝕜) (ex21B 𝕜) 1 *ᵥ x = 0 ↔
        ∃ a b : 𝕜, x = a • ![0, 1, 1, 0] + b • ![1, 0, 0, 0]) ∧
      (∀ x : Fin 4 → 𝕜, evalPencil (ex21A 𝕜) (ex21B 𝕜) 1 *ᵥ x = 0 ∧
          (![(0 : 𝕜), 0, 1, 0] ⬝ᵥ x = 0) ↔ ∃ b : 𝕜, x = b • ![1, 0, 0, 0]) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h0; simpa using congr_fun h0 1
  · ext i; fin_cases i <;> simp [ex21A, ex21B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro h0; simpa using congr_fun h0 2
  · ext j; fin_cases j <;> simp [ex21A, ex21B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro x
    constructor
    · intro hx
      have h1 : -x 1 + x 2 = 0 := by
        simpa [ex21A, ex21B, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hx 1
      have h3 : x 3 = 0 := by
        simpa [ex21A, ex21B, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hx 3
      refine ⟨x 1, x 0, ?_⟩
      ext i; fin_cases i <;> simp [h3, eq_of_neg_add_eq_zero h1]
    · rintro ⟨a, b, rfl⟩
      ext i; fin_cases i <;> simp [ex21A, ex21B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro x
    constructor
    · rintro ⟨hx, hdot⟩
      have h1 : -x 1 + x 2 = 0 := by
        simpa [ex21A, ex21B, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hx 1
      have h2 : x 2 = 0 := by simpa [dotProduct, Fin.sum_univ_four] using hdot
      have h3 : x 3 = 0 := by
        simpa [ex21A, ex21B, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congr_fun hx 3
      have h1' : x 1 = 0 := (eq_of_neg_add_eq_zero h1).trans h2
      refine ⟨x 0, ?_⟩
      ext i; fin_cases i <;> simp [h1', h2, h3]
    · rintro ⟨b, rfl⟩
      refine ⟨?_, by simp [dotProduct, Fin.sum_univ_four]⟩
      ext i; fin_cases i <;> simp [ex21A, ex21B, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end Example21

section Example22

/-- Border $F = [0, 0, 1, 0]^T$ of **Example 2.2** (lines 529--563). -/
def ex22F (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 4) (Fin 1) 𝕜 :=
  Matrix.of fun i _ ↦ if i = 2 then 1 else 0

/-- Border $G = [0, 0, 0, 1]^T$ of **Example 2.2** (lines 529--563). -/
def ex22G (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 4) (Fin 1) 𝕜 :=
  Matrix.of fun i _ ↦ if i = 3 then 1 else 0

/-- Orthogonal complement $F_\perp$ of **Example 2.2** (lines 556--558). -/
def ex22FPerp (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 4) (Fin 3) 𝕜 :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1 else 0

/-- Orthogonal complement $G_\perp$ of **Example 2.2** (lines 558--560). -/
def ex22GPerp (𝕜 : Type*) [Ring 𝕜] : Matrix (Fin 4) (Fin 3) 𝕜 :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0

private lemma ex22_fromCols_conjTranspose {r c₁ c₂ 𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix r c₁ 𝕜) (B : Matrix r c₂ 𝕜) :
    (fromCols A B)ᴴ = fromRows Aᴴ Bᴴ := by
  ext i j
  rcases i with i | i <;> simp

private lemma isUnit_col_basis {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {F : Matrix (Fin 4) (Fin 1) 𝕜} {Fp : Matrix (Fin 4) (Fin 3) 𝕜}
    (h1 : Fᴴ * F = 1) (h2 : Fpᴴ * F = 0) (h3 : Fpᴴ * Fp = 1) :
    IsUnit ((fromCols F Fp).reindex (.refl (Fin 4)) (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4)) := by
  let M := (fromCols F Fp).reindex (.refl (Fin 4)) (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4)
  have h12 : Fᴴ * Fp = 0 := by
    calc Fᴴ * Fp = (Fpᴴ * F)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [h2]; simp
  have hblk : (fromCols F Fp)ᴴ * (fromCols F Fp) = 1 := by
    rw [ex22_fromCols_conjTranspose, fromRows_mul_fromCols, h1, h12, h2, h3]
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hMM : Mᴴ * M = 1 := by
    ext i j
    have heq : (Mᴴ * M) i j = ((fromCols F Fp)ᴴ * (fromCols F Fp))
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := by
      simp only [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
    rw [heq, hblk, Matrix.one_apply, Matrix.one_apply]
    simp [finSumFinEquiv.symm.injective.eq_iff]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_of_dvd_one ⟨Mᴴ.det, by rw [mul_comm, ← Matrix.det_mul, hMM, Matrix.det_one]⟩)

private lemma isUnit_conjTranspose_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {M : Matrix n n 𝕜} (hM : IsUnit M) :
    IsUnit Mᴴ := by
  obtain ⟨u, hu⟩ := hM
  refine ⟨⟨(u : Matrix n n 𝕜)ᴴ, (↑u⁻¹ : Matrix n n 𝕜)ᴴ, ?_, ?_⟩, by simp [hu]⟩
  · rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  · rw [← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one]

/-- All basis, orthogonality, and invertibility assumptions of Theorem 2.1 hold for Example 2.2. -/
theorem ex22_hypotheses {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] :
    (ex22F 𝕜)ᴴ * ex22F 𝕜 = 1 ∧ (ex22G 𝕜)ᴴ * ex22G 𝕜 = 1 ∧
      (ex22FPerp 𝕜)ᴴ * ex22F 𝕜 = 0 ∧ (ex22GPerp 𝕜)ᴴ * ex22G 𝕜 = 0 ∧
      (ex22FPerp 𝕜)ᴴ * ex22FPerp 𝕜 = 1 ∧ (ex22GPerp 𝕜)ᴴ * ex22GPerp 𝕜 = 1 ∧
      IsUnit ((fromCols (ex22F 𝕜) (ex22FPerp 𝕜)).reindex (.refl (Fin 4)) finSumFinEquiv) ∧
      IsUnit ((fromCols (ex22G 𝕜) (ex22GPerp 𝕜)).reindex (.refl (Fin 4)) finSumFinEquiv) ∧
      IsUnit ((fromRows (ex22F 𝕜)ᴴ (ex22FPerp 𝕜)ᴴ).reindex finSumFinEquiv (.refl (Fin 4))) ∧
      IsUnit ((fromRows (ex22G 𝕜)ᴴ (ex22GPerp 𝕜)ᴴ).reindex finSumFinEquiv (.refl (Fin 4))) := by
  have hF1 : (ex22F 𝕜)ᴴ * ex22F 𝕜 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [ex22F, Matrix.mul_apply]
  have hG1 : (ex22G 𝕜)ᴴ * ex22G 𝕜 = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [ex22G, Matrix.mul_apply]
  have hFpF : (ex22FPerp 𝕜)ᴴ * ex22F 𝕜 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex22FPerp, ex22F, Matrix.mul_apply]
  have hGpG : (ex22GPerp 𝕜)ᴴ * ex22G 𝕜 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex22GPerp, ex22G, Matrix.mul_apply]
  have hFpFp : (ex22FPerp 𝕜)ᴴ * ex22FPerp 𝕜 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex22FPerp, Matrix.mul_apply]
  have hGpGp : (ex22GPerp 𝕜)ᴴ * ex22GPerp 𝕜 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex22GPerp, Matrix.mul_apply]
  have hRF := isUnit_col_basis hF1 hFpF hFpFp
  have hRG := isUnit_col_basis hG1 hGpG hGpGp
  have hLF : IsUnit ((fromRows (ex22F 𝕜)ᴴ (ex22FPerp 𝕜)ᴴ).reindex
      finSumFinEquiv (.refl (Fin 4))) := by
    rw [← ex22_fromCols_conjTranspose, ← Matrix.conjTranspose_reindex]
    exact isUnit_conjTranspose_of_isUnit hRF
  have hLG : IsUnit ((fromRows (ex22G 𝕜)ᴴ (ex22GPerp 𝕜)ᴴ).reindex
      finSumFinEquiv (.refl (Fin 4))) := by
    rw [← ex22_fromCols_conjTranspose, ← Matrix.conjTranspose_reindex]
    exact isUnit_conjTranspose_of_isUnit hRG
  exact ⟨hF1, hG1, hFpF, hGpG, hFpFp, hGpGp, hRF, hRG, hLF, hLG⟩

private lemma ex22_projectedA_eq {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] :
    projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜) = Matrix.diagonal ![-1, 0, 0] := by
  rw [projectedA_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex22GPerp, ex22FPerp, ex21A, Matrix.mul_apply, Fin.sum_univ_four]

private lemma ex22_projectedB_eq {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] :
    projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜) = Matrix.diagonal ![-1, 1, 1] := by
  rw [projectedB_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex22GPerp, ex22FPerp, ex21B, Matrix.mul_apply, Fin.sum_univ_four]

/-- Projected pencil of **Example 2.2** equals `diagonal ![λ - 1, -λ, -λ]` (lines 550--561). -/
theorem ex22_projected_eval {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] (lam : 𝕜) :
    evalPencil (projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜))
        (projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)) lam =
      Matrix.diagonal ![lam - 1, -lam, -lam] := by
  rw [projectedA_def, projectedB_def, ← projectedA_def, ← projectedB_def,
    ex22_projectedA_eq, ex22_projectedB_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [evalPencil_apply]; ring

/-- Characteristic determinant polynomials of `PGEP` and `AGEP` in **Example 2.2** (lines
543--563): `det PGEP(λ) = λ^2 (λ - 1)` and `det AGEP(λ) = λ^2 (λ - 1)`. -/
theorem ex22_det_polys {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] :
    pencilDetPoly (projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜))
        (projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)) =
      Polynomial.X ^ 2 * (Polynomial.X - 1) ∧
    (∀ lam : 𝕜,
      (evalPencil (projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜))
        (projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)) lam).det =
        lam ^ 2 * (lam - 1)) ∧
    pencilDetPoly (augmentedA (ex21A 𝕜) (ex22F 𝕜) (ex22G 𝕜)) (augmentedB (ex21B 𝕜)) =
      Polynomial.X ^ 2 * (Polynomial.X - 1) := by
  let Ap := projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)
  let Bp := projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)
  let Aa := augmentedA (ex21A 𝕜) (ex22F 𝕜) (ex22G 𝕜)
  let Ba := augmentedB (ex21B 𝕜) (p := Fin 1) (q := Fin 1)
  have hP_eval : ∀ lam : 𝕜, (evalPencil Ap Bp lam).det = lam ^ 2 * (lam - 1) := by
    intro lam
    change (evalPencil (projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜))
      (projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)) lam).det = _
    rw [ex22_projected_eval, Matrix.det_diagonal, Fin.prod_univ_three]
    simp; ring
  have hP_poly : pencilDetPoly Ap Bp = Polynomial.X ^ 2 * (Polynomial.X - 1) := by
    have hdiag : pencilPolyMat Ap Bp =
        Matrix.diagonal ![Polynomial.X - 1, -Polynomial.X, -Polynomial.X] := by
      change pencilPolyMat (projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜))
        (projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)) = _
      rw [ex22_projectedA_eq, ex22_projectedB_eq]
      ext i j
      fin_cases i <;> fin_cases j
      · simp [pencilPolyMat_apply]; ring
      all_goals simp [pencilPolyMat_apply]
    rw [pencilDetPoly_def, hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
    simp; ring
  have hA_poly : pencilDetPoly Aa Ba = Polynomial.X ^ 2 * (Polynomial.X - 1) := by
    let P := pencilPolyMat Aa Ba
    have hP_11 : ∀ i j : Fin 4, P (Sum.inl i) (Sum.inl j) =
        pencilPolyMat (ex21A 𝕜) (ex21B 𝕜) i j := fun _ _ ↦ rfl
    have hP_12 : ∀ i : Fin 4, P (Sum.inl i) (Sum.inr 0) =
        Polynomial.C (ex22G 𝕜 i 0) := fun i ↦ by
      simp [P, Aa, Ba, augmentedA_def, augmentedB_def, pencilPolyMat_apply]
    have hP_21 : ∀ j : Fin 4, P (Sum.inr 0) (Sum.inl j) =
        Polynomial.C (star (ex22F 𝕜 j 0)) := fun j ↦ by
      simp [P, Aa, Ba, augmentedA_def, augmentedB_def, pencilPolyMat_apply]
    have hP_22 : P (Sum.inr 0) (Sum.inr 0) = 0 := by
      simp [P, Aa, Ba, augmentedA_def, augmentedB_def, pencilPolyMat_apply]
    let σ₀ : Equiv.Perm (Fin 4 ⊕ Fin 1) :=
      Equiv.swap (Sum.inl 2) (Sum.inl 3) * Equiv.swap (Sum.inl 2) (Sum.inr 0)
    have hσ₀_sign : Equiv.Perm.sign σ₀ = 1 := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
      decide
    have hσ₀_vals :
        σ₀ (Sum.inl 0) = Sum.inl 0 ∧ σ₀ (Sum.inl 1) = Sum.inl 1 ∧
        σ₀ (Sum.inl 2) = Sum.inr 0 ∧ σ₀ (Sum.inl 3) = Sum.inl 2 ∧
        σ₀ (Sum.inr 0) = Sum.inl 3 :=
      ⟨by decide, by decide, by decide, by decide, by decide⟩
    have hcol0 : ∀ x : Fin 4 ⊕ Fin 1, x ≠ Sum.inl 0 → P x (Sum.inl 0) = 0 := by
      intro x hx
      rcases x with i | i
      · fin_cases i
        · exact absurd rfl hx
        · simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]
        · simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]
        · simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]
      · fin_cases i; simp [hP_21, ex22F]
    have hcol1 : ∀ x : Fin 4 ⊕ Fin 1, x ≠ Sum.inl 1 → P x (Sum.inl 1) = 0 := by
      intro x hx
      rcases x with i | i
      · fin_cases i
        · simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]
        · exact absurd rfl hx
        · simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]
        · simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]
      · fin_cases i; simp [hP_21, ex22F]
    have hcol4 : ∀ x : Fin 4 ⊕ Fin 1, x ≠ Sum.inl 3 → P x (Sum.inr 0) = 0 := by
      intro x hx
      rcases x with i | i
      · fin_cases i
        · simp [hP_12, ex22G]
        · simp [hP_12, ex22G]
        · simp [hP_12, ex22G]
        · exact absurd rfl hx
      · fin_cases i; exact hP_22
    have hrow4 : ∀ y : Fin 4 ⊕ Fin 1, y ≠ Sum.inl 2 → P (Sum.inr 0) y = 0 := by
      intro y hy
      rcases y with j | j
      · fin_cases j
        · simp [hP_21, ex22F]
        · simp [hP_21, ex22F]
        · exact absurd rfl hy
        · simp [hP_21, ex22F]
      · fin_cases j; exact hP_22
    rw [pencilDetPoly_def, Matrix.det_apply, Finset.sum_eq_single σ₀]
    · have hprod : ∏ i : Fin 4 ⊕ Fin 1, P (σ₀ i) i = Polynomial.X ^ 2 * (Polynomial.X - 1) := by
        rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_one]
        rw [hσ₀_vals.1, hσ₀_vals.2.1, hσ₀_vals.2.2.1, hσ₀_vals.2.2.2.1, hσ₀_vals.2.2.2.2]
        have he0 : P (Sum.inl 0) (Sum.inl 0) = Polynomial.X - 1 := by
          simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]; ring
        have he1 : P (Sum.inl 1) (Sum.inl 1) = -Polynomial.X := by
          simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]
        have he2 : P (Sum.inr 0) (Sum.inl 2) = 1 := by simp [hP_21, ex22F]
        have he3 : P (Sum.inl 2) (Sum.inl 3) = -Polynomial.X := by
          simp [hP_11, pencilPolyMat_apply, ex21A, ex21B]
        have he4 : P (Sum.inl 3) (Sum.inr 0) = 1 := by simp [hP_12, ex22G]
        rw [he0, he1, he2, he3, he4]
        ring
      change Equiv.Perm.sign σ₀ • ∏ i : Fin 4 ⊕ Fin 1, P (σ₀ i) i = _
      rw [hσ₀_sign, one_smul, hprod]
    · intro σ _ hσ
      change Equiv.Perm.sign σ • ∏ i : Fin 4 ⊕ Fin 1, P (σ i) i = 0
      by_cases h0 : σ (Sum.inl 0) ≠ Sum.inl 0
      · exact smul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_univ (Sum.inl 0)) (hcol0 _ h0))
      · by_cases h1 : σ (Sum.inl 1) ≠ Sum.inl 1
        · exact smul_eq_zero_of_right _
            (Finset.prod_eq_zero (Finset.mem_univ (Sum.inl 1)) (hcol1 _ h1))
        · by_cases h4 : σ (Sum.inr 0) ≠ Sum.inl 3
          · exact smul_eq_zero_of_right _
              (Finset.prod_eq_zero (Finset.mem_univ (Sum.inr 0)) (hcol4 _ h4))
          · by_cases h2 : σ (Sum.inl 2) ≠ Sum.inr 0
            · have hin : σ.symm (Sum.inr 0) ≠ Sum.inl 2 := fun hh ↦
                h2 (by rw [← hh, Equiv.apply_symm_apply])
              have hzero : P (σ (σ.symm (Sum.inr 0))) (σ.symm (Sum.inr 0)) = 0 := by
                rw [σ.apply_symm_apply]; exact hrow4 _ hin
              exact smul_eq_zero_of_right _
                (Finset.prod_eq_zero (Finset.mem_univ (σ.symm (Sum.inr 0))) hzero)
            · push Not at h0 h1 h4 h2
              have h3 : σ (Sum.inl 3) = Sum.inl 2 := by
                have hfin0 : σ (Sum.inl 3) ≠ Sum.inl 0 := fun h ↦ by
                  have := σ.injective (h.trans h0.symm); contradiction
                have hfin1 : σ (Sum.inl 3) ≠ Sum.inl 1 := fun h ↦ by
                  have := σ.injective (h.trans h1.symm); contradiction
                have hfin3 : σ (Sum.inl 3) ≠ Sum.inl 3 := fun h ↦ by
                  have := σ.injective (h.trans h4.symm); contradiction
                have hfin4 : σ (Sum.inl 3) ≠ Sum.inr 0 := fun h ↦ by
                  have := σ.injective (h.trans h2.symm); contradiction
                rcases h3' : σ (Sum.inl 3) with i | i
                · fin_cases i
                  · exact absurd h3' hfin0
                  · exact absurd h3' hfin1
                  · rfl
                  · exact absurd h3' hfin3
                · fin_cases i; exact absurd h3' hfin4
              exfalso; apply hσ; ext x
              rcases x with i | i
              · fin_cases i
                · exact h0.trans hσ₀_vals.1.symm
                · exact h1.trans hσ₀_vals.2.1.symm
                · exact h2.trans hσ₀_vals.2.2.1.symm
                · exact h3.trans hσ₀_vals.2.2.2.1.symm
              · fin_cases i; exact h4.trans hσ₀_vals.2.2.2.2.symm
    · intro h; exact (h (Finset.mem_univ σ₀)).elim
  exact ⟨hP_poly, hP_eval, hA_poly⟩

/-- **Example 2.2 spectral summary (lines 543--563)**: both `AGEP` and `PGEP` are regular,
share the exact finite regular eigenvalues `λ = 1` (regular eigenvalue of the singular pencil)
and `λ = 0` (double spurious eigenvalue), and `AGEP` has `infAlgMult = 2`
vs. `infAlgMult PGEP = 0`. -/
theorem ex22_spectral_summary {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜] [StarRing 𝕜] :
    let Ap := projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)
    let Bp := projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)
    let Aa := augmentedA (ex21A 𝕜) (ex22F 𝕜) (ex22G 𝕜)
    let Ba := augmentedB (ex21B 𝕜) (p := Fin 1) (q := Fin 1)
    IsRegularPencil Ap Bp ∧ IsRegularPencil Aa Ba ∧
      (∀ lam : 𝕜, IsFiniteRegularEigenvalue Ap Bp lam ↔ lam = 1 ∨ lam = 0) ∧
      (∀ lam : 𝕜, IsFiniteRegularEigenvalue Aa Ba lam ↔ lam = 1 ∨ lam = 0) ∧
      infAlgMult Ap Bp = 0 ∧ infAlgMult Aa Ba = 2 := by
  dsimp only
  set Ap := projectedA (ex21A 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)
  set Bp := projectedB (ex21B 𝕜) (ex22FPerp 𝕜) (ex22GPerp 𝕜)
  set Aa := augmentedA (ex21A 𝕜) (ex22F 𝕜) (ex22G 𝕜)
  set Ba := augmentedB (ex21B 𝕜) (p := Fin 1) (q := Fin 1)
  obtain ⟨hP_poly, hP_eval, hA_poly⟩ := ex22_det_polys (𝕜 := 𝕜)
  have hp_nz : (Polynomial.X : 𝕜[X]) ^ 2 * (Polynomial.X - 1) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) ?_
    intro h
    have hv := congr_arg (Polynomial.eval (0 : 𝕜)) h
    simp at hv
  have hregP : IsRegularPencil Ap Bp := by rw [isRegularPencil_iff, hP_poly]; exact hp_nz
  have hregA : IsRegularPencil Aa Ba := by rw [isRegularPencil_iff, hA_poly]; exact hp_nz
  have heigP : ∀ lam : 𝕜, IsFiniteRegularEigenvalue Ap Bp lam ↔ lam = 1 ∨ lam = 0 := by
    intro lam
    rw [isFiniteRegularEigenvalue_iff_det_eq_zero hregP, hP_eval, mul_eq_zero, sq_eq_zero_iff,
      sub_eq_zero, or_comm]
  have heigA : ∀ lam : 𝕜, IsFiniteRegularEigenvalue Aa Ba lam ↔ lam = 1 ∨ lam = 0 := by
    intro lam
    rw [isFiniteRegularEigenvalue_iff_det_eq_zero hregA, ← pencilDetPoly_eval, hA_poly]
    simp [mul_eq_zero, sub_eq_zero, or_comm]
  have hdeg : ((Polynomial.X : 𝕜[X]) ^ 2 * (Polynomial.X - 1)).natDegree = 3 := by
    have hX1 : (Polynomial.X - 1 : 𝕜[X]) ≠ 0 := fun h ↦ by
      have hv := congr_arg (Polynomial.eval (0 : 𝕜)) h; simp at hv
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hX1,
      Polynomial.natDegree_X_pow, show (Polynomial.X - 1 : 𝕜[X]) = Polynomial.X - C 1 by simp,
      Polynomial.natDegree_X_sub_C]
  have hinfP : infAlgMult Ap Bp = 0 := by
    rw [infAlgMult_eq_card_sub_natDegree hregP, hP_poly, hdeg, Fintype.card_fin]
  have hinfA : infAlgMult Aa Ba = 2 := by
    rw [infAlgMult_eq_card_sub_natDegree hregA, hA_poly, hdeg]
    simp
  exact ⟨hregP, hregA, heigP, heigA, hinfP, hinfA⟩

end Example22

section ErrataCounterexamples

private lemma star_two_complex : (starRingEnd ℂ) 2 = 2 := by
  rw [← Nat.cast_ofNat, map_natCast, Nat.cast_ofNat]

/-- **Erratum 1 counterexample (`Theorem 2.1(2)`, lines 384--385)**:
a $3 \times 3$ complex pencil of normal rank $2$ with invertible `[F, F_perp]` and `[G, G_perp]`,
`F_dag * F = G_dag * G = 1`, `F_perpᴴ * F = 0`, `G_perpᴴ * G = 0`, regular `AGEP` and `PGEP`,
and a right `AGEP` eigenvector `(z, 0)` at `λ = 0` (`Fᴴ *ᵥ z = 0`), for which `F_perpᴴ *ᵥ z` is
NOT a right eigenvector of `PGEP` (whereas `(F_perpᴴ * F_perp)⁻¹ *ᵥ (F_perpᴴ *ᵥ z)` is). -/
theorem erratum1_thm21_part2_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦
        if i = 1 ∧ j = 1 then 1
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -2
        else if i = 2 ∧ j = 2 then 4
        else 0
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
    let F : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let G : Matrix (Fin 3) (Fin 1) ℂ := F
    let F_dag : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let G_dag : Matrix (Fin 1) (Fin 3) ℂ := F_dag
    let F_perp : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 2 else if i = 2 ∧ j = 1 then 1 else 0
    let G_perp : Matrix (Fin 3) (Fin 2) ℂ := F_perp
    let eN : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
    let z : Fin 3 → ℂ := ![0, 2, 1]
    normalRank A B = Fintype.card (Fin 2) ∧
      F_dag * F = 1 ∧ G_dag * G = 1 ∧
      F_perpᴴ * F = 0 ∧ G_perpᴴ * G = 0 ∧
      IsUnit ((fromCols F F_perp).reindex (.refl (Fin 3)) eN) ∧
      IsUnit ((fromCols G G_perp).reindex (.refl (Fin 3)) eN) ∧
      IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) ∧
      IsRegularPencil (augmentedA A F G) (augmentedB B) ∧
      IsRightEigenvector (augmentedA A F G) (augmentedB B) 0
        (Sum.elim z (-(G_dag *ᵥ (evalPencil A B 0 *ᵥ z)))) ∧
      Fᴴ *ᵥ z = 0 ∧
      F_perpᴴ * F_perp ≠ 1 ∧
      ¬ IsRightEigenvector (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) 0
          (F_perpᴴ *ᵥ z) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦
      if i = 1 ∧ j = 1 then 1
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -2
      else if i = 2 ∧ j = 2 then 4
      else 0
  let B : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
  let F : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let G : Matrix (Fin 3) (Fin 1) ℂ := F
  let F_dag : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let G_dag : Matrix (Fin 1) (Fin 3) ℂ := F_dag
  let F_perp : Matrix (Fin 3) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 2 else if i = 2 ∧ j = 1 then 1 else 0
  let G_perp : Matrix (Fin 3) (Fin 2) ℂ := F_perp
  let eN : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
  let z : Fin 3 → ℂ := ![0, 2, 1]
  have hs0 : eN.symm 0 = Sum.inl 0 := by decide
  have hs1 : eN.symm 1 = Sum.inr 0 := by decide
  have hs2 : eN.symm 2 = Sum.inr 1 := by decide
  have hnr : normalRank A B = Fintype.card (Fin 2) := by
    refine le_antisymm ?_ ?_
    · rw [normalRank_def]
      refine csSup_le ⟨0, ⟨0, 0, by simp⟩⟩ ?_
      rintro r ⟨α, β, rfl⟩
      let φ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hle : LinearMap.range (α • A - β • B).mulVecLin ≤ LinearMap.ker φ := by
        rintro _ ⟨x, rfl⟩
        simp [φ, A, B, Matrix.mulVec, dotProduct]
      have hker : Module.finrank ℂ (LinearMap.ker φ) = 2 := by
        have hdim := φ.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr (fun c ↦ ⟨![c, 0, 0], rfl⟩), finrank_top,
          Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
        omega
      calc (α • A - β • B).rank ≤ Module.finrank ℂ (LinearMap.ker φ) := Submodule.finrank_mono hle
        _ = Fintype.card (Fin 2) := by simp [hker]
    · calc Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
        _ ≤ (evalPencil A B 1).rank := by
            rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
            let r : Fin 2 ↪ Fin 3 := embOfInjective ![1, 2] (by decide)
            refine ⟨r, r, ?_⟩
            rw [Matrix.det_fin_two]
            simp [r, embOfInjective, evalPencil_apply, A, B]
        _ ≤ normalRank A B := rank_evalPencil_le_normalRank A B 1
  have hFd : F_dag * F = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [F_dag, F, Matrix.mul_apply]
  have hFpF : F_perpᴴ * F = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F_perp, F, Matrix.mul_apply]
  have hRF : IsUnit ((fromCols F F_perp).reindex (.refl (Fin 3)) eN) := by
    have hdet : ((fromCols F F_perp).reindex (.refl (Fin 3)) eN).det = 2 := by
      rw [Matrix.det_fin_three]
      simp [F, F_perp, hs0, hs1, hs2, Matrix.reindex_apply]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hregP : IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) := by
    rw [isRegularPencil_iff_exists_det_ne_zero]
    refine ⟨1, ?_⟩
    rw [evalPencil_projected, Matrix.det_fin_two]
    simp [G_perp, F_perp, evalPencil_apply, A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hFF : IsUnit (Fᴴ * F) := by
    have heq : Fᴴ * F = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [F, Matrix.mul_apply]
    rw [heq]; exact isUnit_one
  have hL : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl (Fin 3))) := by
    have hdet : ((fromRows G_dag G_perpᴴ).reindex eN (.refl (Fin 3))).det = 2 := by
      rw [Matrix.det_fin_three]
      simp [G_dag, G_perp, F_dag, F_perp, hs0, hs1, hs2, Matrix.reindex_apply]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hregA : IsRegularPencil (augmentedA A F G) (augmentedB B) :=
    (isRegularPencil_augmented_iff_projected A B F G G_dag F_perp G_perp eN
      hFd hFpF hFpF hL hRF hFF).mpr hregP
  have hFz : Fᴴ *ᵥ z = 0 := by
    ext i; fin_cases i; simp [F, z, Matrix.mulVec, dotProduct]
  have hAz : evalPencil A B 0 *ᵥ z = 0 := by
    ext i; fin_cases i <;>
      simp [evalPencil_apply, A, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have heig : IsRightEigenvector (augmentedA A F G) (augmentedB B) 0
      (Sum.elim z (-(G_dag *ᵥ (evalPencil A B 0 *ᵥ z)))) := by
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h2 := congr_fun h0 (Sum.inl 2)
      simp [z] at h2
    · rw [evalPencil_augmented, hAz, Matrix.mulVec_zero, neg_zero]
      ext x
      rcases x with i | i
      · fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, z, Fin.sum_univ_three];
          norm_num
      · fin_cases i
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, F, z]
  have hnot_ortho : F_perpᴴ * F_perp ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [F_perp, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Matrix.of_apply] at h00
    norm_num [star_two_complex] at h00
  have hnot_eig : ¬ IsRightEigenvector (projectedA A F_perp G_perp)
      (projectedB B F_perp G_perp) 0 (F_perpᴴ *ᵥ z) := by
    rintro ⟨_, hmul⟩
    have h0 := congr_fun hmul 0
    rw [evalPencil_projected] at h0
    simp only [G_perp, F_perp, evalPencil_apply, zero_mul, sub_zero, A, z, Matrix.mulVec,
      dotProduct, Matrix.mul_apply, Fin.sum_univ_three, Matrix.conjTranspose_apply,
      Matrix.of_apply, Pi.zero_apply] at h0
    norm_num [star_two_complex] at h0
  exact ⟨hnr, hFd, hFd, hFpF, hFpF, hRF, hRF, hregP, hregA, heig, hFz, hnot_ortho, hnot_eig⟩

/-- **Erratum 2 counterexample (`Theorem 2.1(3)`, line 387)**:
Example 2.2 over `ℂ` satisfies all hypotheses of Theorem 2.1, yet at `λ = 0`,
`z = ![0, 1, 0, 0]` and `w = ![0, 0, 1, 0]` form zero-tail right and left eigenvectors of
`AGEP`, while `0` is NOT a finite regular eigenvalue of `ex21A - λ ex21B`
(`(evalPencil ex21A ex21B 0).rank = 3 = normalRank`). -/
theorem erratum2_thm21_part3_counterexample :
    let A := ex21A ℂ
    let B := ex21B ℂ
    let F := ex22F ℂ
    let G := ex22G ℂ
    let F_dag : Matrix (Fin 1) (Fin 4) ℂ := Fᴴ
    let G_dag : Matrix (Fin 1) (Fin 4) ℂ := Gᴴ
    let F_perp := ex22FPerp ℂ
    let G_perp := ex22GPerp ℂ
    let z : Fin 4 → ℂ := ![0, 1, 0, 0]
    let w : Fin 4 → ℂ := ![0, 0, 1, 0]
    normalRank A B = Fintype.card (Fin 3) ∧
      F_dag * F = 1 ∧ G_dag * G = 1 ∧
      F_perpᴴ * F = 0 ∧ G_perpᴴ * G = 0 ∧
      IsRegularPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) ∧
      IsRegularPencil (augmentedA A F G) (augmentedB B) ∧
      IsRightEigenvector (augmentedA A F G) (augmentedB B) 0 (Sum.elim z 0) ∧
      -(G_dag *ᵥ (evalPencil A B 0 *ᵥ z)) = 0 ∧
      IsLeftEigenvector (augmentedA A F G) (augmentedB B) 0 (Sum.elim w 0) ∧
      -(F_dag *ᵥ ((evalPencil A B 0)ᴴ *ᵥ w)) = 0 ∧
      ¬ IsFiniteRegularEigenvalue A B 0 := by
  dsimp only
  obtain ⟨hnr, _, heig_iff⟩ := ex21_normalRank_and_spectrum (𝕜 := ℂ)
  obtain ⟨hF1, hG1, hFpF, hGpG, _, _, _, _, _, _⟩ := ex22_hypotheses (𝕜 := ℂ)
  obtain ⟨hregP, hregA, _, _, _, _⟩ := ex22_spectral_summary (𝕜 := ℂ)
  have hAz : evalPencil (ex21A ℂ) (ex21B ℂ) 0 *ᵥ ![0, 1, 0, 0] = 0 := by
    ext i; fin_cases i <;> simp [ex21A, Matrix.mulVec, dotProduct]
  have hAw : (evalPencil (ex21A ℂ) (ex21B ℂ) 0)ᴴ *ᵥ ![0, 0, 1, 0] = 0 := by
    ext j; fin_cases j <;> simp [ex21A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hr_eig : IsRightEigenvector (augmentedA (ex21A ℂ) (ex22F ℂ) (ex22G ℂ))
      (augmentedB (ex21B ℂ)) 0 (Sum.elim ![0, 1, 0, 0] 0) := by
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 (Sum.inl 1), ?_⟩
    rw [evalPencil_augmented]
    ext x
    rcases x with i | i
    · have hi := congr_fun hAz i
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ex22G] using hi
    · fin_cases i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ex22F]
  have hl_eig : IsLeftEigenvector (augmentedA (ex21A ℂ) (ex22F ℂ) (ex22G ℂ))
      (augmentedB (ex21B ℂ)) 0 (Sum.elim ![0, 0, 1, 0] 0) := by
    refine ⟨fun h0 ↦ by simpa using congr_fun h0 (Sum.inl 2), ?_⟩
    rw [evalPencil_augmented]
    ext x
    rcases x with j | j
    · have hj := congr_fun hAw j
      fin_cases j <;>
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ex22F] using hj
    · fin_cases j
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ex22G]
  have hnot : ¬ IsFiniteRegularEigenvalue (ex21A ℂ) (ex21B ℂ) 0 := by
    rw [heig_iff 0]; exact zero_ne_one
  refine ⟨by simpa using hnr, hF1, hG1, hFpF, hGpG, hregP, hregA, hr_eig, ?_, hl_eig, ?_, hnot⟩
  · rw [hAz, Matrix.mulVec_zero, neg_zero]
  · rw [hAw, Matrix.mulVec_zero, neg_zero]

/-- **Erratum 3 counterexample (`Theorem 3.1`, line 726)**:
for `2 × 2` matrices `A = B = Matrix.of (1,1 ↦ 1)`, `F = G = Matrix.of (0 ↦ 1)`,
`F_perp = G_perp = Matrix.of (1 ↦ 2)`, `σ = 0`, `v₁ = ![1]`, `v₂ = 0`, every standing
assumption of Theorem 3.1 holds except column orthonormality `F_perpᴴ * F_perp = 1`; yet at
`m = 1` (and `k = 1`), `F_perpᴴ * topBlock (mArnoldiQ ...) ≠ arnoldiQ S_P v₁` in column `0`. -/
theorem erratum3_thm31_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℂ := A
    let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let G : Matrix (Fin 2) (Fin 1) ℂ := F
    let F_dag : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let G_dag : Matrix (Fin 1) (Fin 2) ℂ := F_dag
    let F_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 2 else 0
    let G_perp : Matrix (Fin 2) (Fin 1) ℂ := F_perp
    let eN : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) 0
    let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) 0
    let v₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    let v₂ : Fin 1 → ℂ := 0
    let v₁_aug : EuclideanSpace ℂ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
    normalRank A B = Fintype.card (Fin 1) ∧
      F_dag * F = 1 ∧ G_dag * G = 1 ∧
      F_perpᴴ * F = 0 ∧ G_perpᴴ * G = 0 ∧
      IsUnit ((fromCols F F_perp).reindex (.refl (Fin 2)) eN) ∧
      IsUnit ((fromCols G G_perp).reindex (.refl (Fin 2)) eN) ∧
      IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) 0) ∧
      F_perpᴴ * F_perp ≠ 1 ∧
      (F_perpᴴ * Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦
          mArnoldiQ (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A v₁_aug 2 (Sum.inl i) j)) 0 0 ≠
        arnoldiQ S_P v₁ 2 0 0 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℂ := A
  let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let G : Matrix (Fin 2) (Fin 1) ℂ := F
  let F_dag : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let G_dag : Matrix (Fin 1) (Fin 2) ℂ := F_dag
  let F_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 2 else 0
  let G_perp : Matrix (Fin 2) (Fin 1) ℂ := F_perp
  let eN : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) 0
  let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) 0
  let v₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let v₂ : Fin 1 → ℂ := 0
  let v₁_aug : EuclideanSpace ℂ (Fin 2 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
  have hs0 : eN.symm 0 = Sum.inl 0 := by decide
  have hs1 : eN.symm 1 = Sum.inr 0 := by decide
  have hnr : normalRank A B = Fintype.card (Fin 1) := by
    refine le_antisymm ?_ ?_
    · rw [normalRank_def]
      refine csSup_le ⟨0, ⟨0, 0, by simp⟩⟩ ?_
      rintro r ⟨α, β, rfl⟩
      let φ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ :=
        { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hle : LinearMap.range (α • A - β • B).mulVecLin ≤ LinearMap.ker φ := by
        rintro _ ⟨x, rfl⟩
        simp [φ, A, B, Matrix.mulVec, dotProduct]
      have hker : Module.finrank ℂ (LinearMap.ker φ) = 1 := by
        have hdim := φ.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr (fun c ↦ ⟨![c, 0], rfl⟩), finrank_top,
          Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
        omega
      calc (α • A - β • B).rank ≤ Module.finrank ℂ (LinearMap.ker φ) := Submodule.finrank_mono hle
        _ = Fintype.card (Fin 1) := by simp [hker]
    · calc Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
        _ ≤ (evalPencil A B 0).rank := by
            rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
            let r : Fin 1 ↪ Fin 2 := embOfInjective ![1] (by decide)
            refine ⟨r, r, ?_⟩
            rw [Matrix.det_unique]
            simp [r, embOfInjective, A]
        _ ≤ normalRank A B := rank_evalPencil_le_normalRank A B 0
  have hFd : F_dag * F = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [F_dag, F, Matrix.mul_apply]
  have hFpF : F_perpᴴ * F = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [F_perp, F, Matrix.mul_apply]
  have hRF : IsUnit ((fromCols F F_perp).reindex (.refl (Fin 2)) eN) := by
    have hdet : ((fromCols F F_perp).reindex (.refl (Fin 2)) eN).det = 2 := by
      rw [Matrix.det_fin_two]
      simp [F, F_perp, hs0, hs1, Matrix.reindex_apply]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hP_unit : IsUnit (evalPencil (projectedA A F_perp G_perp)
      (projectedB B F_perp G_perp) 0) := by
    have hdet : (evalPencil (projectedA A F_perp G_perp)
        (projectedB B F_perp G_perp) 0).det = 4 := by
      rw [evalPencil_projected, evalPencil_zero, Matrix.det_unique]
      simp only [Fin.default_eq_zero, Fin.isValue, G_perp, F_perp, A, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply]
      norm_num [star_two_complex]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hnot_orth : F_perpᴴ * F_perp ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [F_perp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Matrix.of_apply] at h00
    norm_num [star_two_complex] at h00
  have hdiff : (F_perpᴴ * Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦
        mArnoldiQ (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A v₁_aug 2 (Sum.inl i) j)) 0 0 ≠
      arnoldiQ S_P v₁ 2 0 0 := by
    have hnormP : ‖v₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [v₁]
    have hnormA : (augArnoldiWeight (Fin 2) (Fin 1) ℂ).energyNorm v₁_aug = 2 := by
      rw [augArnoldiWeight_energyNorm_eq, EuclideanSpace.norm_eq]
      have htop : (v₁_aug.ofLp ∘ Sum.inl) = ![0, (2 : ℂ)] := by
        ext i; fin_cases i <;> simp [v₁_aug, F_perp, v₁]
      simp only [htop, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hP0 : arnoldiQ S_P v₁ 2 0 0 = 1 := by
      rw [arnoldiQ_apply, Fin.val_zero, arnoldiVec_zero, hnormP]
      simp [v₁]
    have hA0 : (F_perpᴴ * Matrix.of (fun (i : Fin 2) (j : Fin 2) ↦
        mArnoldiQ (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A v₁_aug 2 (Sum.inl i) j)) 0 0 = 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, mArnoldiQ_apply, Fin.val_zero]
      change star (F_perp 0 0) * ((mArnoldiVec (augArnoldiWeight (Fin 2) (Fin 1) ℂ)
          S_A v₁_aug 0).ofLp (Sum.inl 0)) +
        star (F_perp 1 0) * ((mArnoldiVec (augArnoldiWeight (Fin 2) (Fin 1) ℂ)
          S_A v₁_aug 0).ofLp (Sum.inl 1)) = 2
      rw [mArnoldiVec_zero, hnormA]
      simp only [F_perp, v₁_aug, v₁, PiLp.smul_apply, smul_eq_mul,
        Sum.elim_inl, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply]
      norm_num [star_two_complex]
    rw [hP0, hA0]
    norm_num
  exact ⟨hnr, hFd, hFd, hFpF, hFpF, hRF, hRF, hP_unit, hnot_orth, hdiff⟩

/-- **Erratum 3 counterexample (`Theorem 3.2`, line 862)**:
for `2 × 2` matrices `A = B = Matrix.of (1,1 ↦ 1)`, `F = G = Matrix.of (0 ↦ 1)`,
`F_perp = Matrix.of (1 ↦ 1)` (`F_perpᴴ * F_perp = 1`, so Theorem 3.1 holds), and
`G_perp = Matrix.of (1 ↦ 2)` (`G_perpᴴ * G_perp ≠ 1`), with `σ = 0`, `v₁ = w₁ = ![1]`,
`v₂ = w₂ = 0`, and `m = k = 1`, every Section 2 standing assumption plus shift invertibility holds,
yet two-sided Arnoldi produces
`W_Aᴴ * augmentedA A F G * V_A ≠ W_Pᴴ * projectedA A F_perp G_perp * V_P` and
`W_Aᴴ * augmentedB B * V_A ≠ W_Pᴴ * projectedB B F_perp G_perp * V_P`. -/
theorem erratum3_thm32_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let B : Matrix (Fin 2) (Fin 2) ℂ := A
    let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let G : Matrix (Fin 2) (Fin 1) ℂ := F
    let F_dag : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let G_dag : Matrix (Fin 1) (Fin 2) ℂ := F_dag
    let F_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let G_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 2 else 0
    let eN : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) 0
    let S_A_conj := shiftAndInvert (augmentedA A F G)ᴴ (augmentedB B)ᴴ (star (0 : ℂ))
    let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) 0
    let S_P_conj := shiftAndInvert
      (projectedA A F_perp G_perp)ᴴ (projectedB B F_perp G_perp)ᴴ (star (0 : ℂ))
    let v₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    let w₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    let v₂ : Fin 1 → ℂ := 0
    let w₂ : Fin 1 → ℂ := 0
    let v₁_aug : EuclideanSpace ℂ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
    let w₁_aug : EuclideanSpace ℂ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (G_perp *ᵥ w₁.ofLp) w₂)
    let V_A := mArnoldiQ (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A v₁_aug 1
    let W_A := mArnoldiQ (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A_conj w₁_aug 1
    let V_P := arnoldiQ S_P v₁ 1
    let W_P := arnoldiQ S_P_conj w₁ 1
    normalRank A B = Fintype.card (Fin 1) ∧
      F_dag * F = 1 ∧ G_dag * G = 1 ∧
      F_perpᴴ * F = 0 ∧ G_perpᴴ * G = 0 ∧
      IsUnit ((fromCols F F_perp).reindex (.refl (Fin 2)) eN) ∧
      IsUnit ((fromCols G G_perp).reindex (.refl (Fin 2)) eN) ∧
      IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) 0) ∧
      F_perpᴴ * F_perp = 1 ∧ G_perpᴴ * G_perp ≠ 1 ∧
      W_Aᴴ * augmentedA A F G * V_A ≠ W_Pᴴ * projectedA A F_perp G_perp * V_P ∧
      W_Aᴴ * augmentedB B * V_A ≠ W_Pᴴ * projectedB B F_perp G_perp * V_P := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℂ := A
  let F : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let G : Matrix (Fin 2) (Fin 1) ℂ := F
  let F_dag : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let G_dag : Matrix (Fin 1) (Fin 2) ℂ := F_dag
  let F_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let G_perp : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then 2 else 0
  let eN : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) 0
  let S_A_conj := shiftAndInvert (augmentedA A F G)ᴴ (augmentedB B)ᴴ (star (0 : ℂ))
  let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) 0
  let S_P_conj := shiftAndInvert
    (projectedA A F_perp G_perp)ᴴ (projectedB B F_perp G_perp)ᴴ (star (0 : ℂ))
  let v₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let v₂ : Fin 1 → ℂ := 0
  let v₁_aug : EuclideanSpace ℂ (Fin 2 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
  let w₁_aug : EuclideanSpace ℂ (Fin 2 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (G_perp *ᵥ v₁.ofLp) v₂)
  let V_A := mArnoldiQ (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A v₁_aug 1
  let W_A := mArnoldiQ (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A_conj w₁_aug 1
  let V_P := arnoldiQ S_P v₁ 1
  let W_P := arnoldiQ S_P_conj v₁ 1
  have hs0 : eN.symm 0 = Sum.inl 0 := by decide
  have hs1 : eN.symm 1 = Sum.inr 0 := by decide
  obtain ⟨hnr, hFd, _, _, hGpG, _, hRG, _, hGp_ne, _⟩ := erratum3_thm31_counterexample
  have hFpF : F_perpᴴ * F = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [F_perp, F, Matrix.mul_apply]
  have hFp_orth : F_perpᴴ * F_perp = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [F_perp, Matrix.mul_apply]
  have hRF : IsUnit ((fromCols F F_perp).reindex (.refl (Fin 2)) eN) := by
    have hdet : ((fromCols F F_perp).reindex (.refl (Fin 2)) eN).det = 1 := by
      rw [Matrix.det_fin_two]; simp [F, F_perp, hs0, hs1, Matrix.reindex_apply]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  have hP_unit : IsUnit (evalPencil (projectedA A F_perp G_perp)
      (projectedB B F_perp G_perp) 0) := by
    have hdet : (evalPencil (projectedA A F_perp G_perp)
        (projectedB B F_perp G_perp) 0).det = 2 := by
      rw [evalPencil_projected, evalPencil_zero, Matrix.det_unique]
      simp only [Fin.default_eq_zero, Fin.isValue, G_perp, F_perp, A, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply]
      norm_num [star_two_complex]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hnormP : ‖v₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₁]
  have hnormV : (augArnoldiWeight (Fin 2) (Fin 1) ℂ).energyNorm v₁_aug = 1 := by
    rw [augArnoldiWeight_energyNorm_eq, EuclideanSpace.norm_eq]
    have h0 : v₁_aug.ofLp (Sum.inl 0) = 0 := by simp [v₁_aug, F_perp, v₁]
    have h1 : v₁_aug.ofLp (Sum.inl 1) = 1 := by simp [v₁_aug, F_perp, v₁]
    simp [Fin.sum_univ_two, h0, h1]
  have hnormW : (augArnoldiWeight (Fin 2) (Fin 1) ℂ).energyNorm w₁_aug = 2 := by
    rw [augArnoldiWeight_energyNorm_eq, EuclideanSpace.norm_eq]
    have h0 : w₁_aug.ofLp (Sum.inl 0) = 0 := by simp [w₁_aug, G_perp, v₁]
    have h1 : w₁_aug.ofLp (Sum.inl 1) = 2 := by simp [w₁_aug, G_perp, v₁]
    simp only [Fin.sum_univ_two, Function.comp_apply, h0, h1]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hVP : V_P 0 0 = 1 := by
    simp [V_P, arnoldiQ_apply, arnoldiVec_zero, hnormP, v₁]
  have hWP : W_P 0 0 = 1 := by
    simp [W_P, arnoldiQ_apply, arnoldiVec_zero, hnormP, v₁]
  have hVA_val : ∀ x : Fin 2 ⊕ Fin 1, V_A x 0 = if x = Sum.inl 1 then 1 else 0 := fun x ↦ by
    change (mArnoldiVec (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A v₁_aug 0).ofLp x = _
    rw [mArnoldiVec_zero, hnormV]
    rcases x with i | i <;> fin_cases i <;> simp [v₁_aug, F_perp, v₁, v₂]
  have hWA_val : ∀ x : Fin 2 ⊕ Fin 1, W_A x 0 = if x = Sum.inl 1 then 1 else 0 := fun x ↦ by
    change (mArnoldiVec (augArnoldiWeight (Fin 2) (Fin 1) ℂ) S_A_conj w₁_aug 0).ofLp x = _
    rw [mArnoldiVec_zero, hnormW]
    rcases x with i | i <;> fin_cases i
    · simp [w₁_aug, G_perp, v₁, v₂]
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, w₁_aug, Sum.elim_inl,
        G_perp, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, v₁,
        ↓reduceIte]
      norm_num
    · simp [w₁_aug, v₂]
  have haugB_eq : (W_Aᴴ * augmentedB (p := Fin 1) (q := Fin 1) B * V_A) 0 0 = 1 := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, hVA_val, hWA_val, augmentedB_def, B, A]
    norm_num
  have haugA_eq : (W_Aᴴ * augmentedA A F G * V_A) 0 0 = 1 := by
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.conjTranspose_apply, hVA_val, hWA_val, augmentedA_def, A, F, G]
    norm_num
  have hprojA_eq : (W_Pᴴ * projectedA A F_perp G_perp * V_P) 0 0 = 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hVP, hWP, projectedA_def, A, F_perp, G_perp, Matrix.of_apply]
    norm_num [star_two_complex]
  have hprojB_eq : (W_Pᴴ * projectedB B F_perp G_perp * V_P) 0 0 = 2 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hVP, hWP, projectedB_def, B, A, F_perp, G_perp, Matrix.of_apply]
    norm_num [star_two_complex]
  have hdiffA : W_Aᴴ * augmentedA A F G * V_A ≠ W_Pᴴ * projectedA A F_perp G_perp * V_P := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [haugA_eq, hprojA_eq] at h00
    norm_num at h00
  have hdiffB : W_Aᴴ * augmentedB (p := Fin 1) (q := Fin 1) B * V_A ≠
      W_Pᴴ * projectedB B F_perp G_perp * V_P := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [haugB_eq, hprojB_eq] at h00
    norm_num at h00
  exact ⟨hnr, hFd, hFd, hFpF, hGpG, hRF, hRG, hP_unit, hFp_orth, hGp_ne, hdiffA, hdiffB⟩

private lemma borderedLUIter_σP_inr_eq {n m : ℕ} {𝕜 : Type*}
    {s t : BorderedLUIter n m 𝕜} (h : s = t) (hs : 0 < s.r) (ht : 0 < t.r)
    (a : Fin n) (ha : t.σP (Sum.inr ⟨0, ht⟩) = Sum.inl a) :
    s.σP (Sum.inr ⟨0, hs⟩) = Sum.inl a := by
  subst h
  exact ha

/-- **Erratum 4 counterexample (`Algorithm 1` line 1578 & `Section 5` line 1925)**:
1. For `n = m = 2`, `A = diag(1, 0)`, `α = 1`: Algorithm 1 produces `s.r = 1` (`n_m = 3`), so the
   literal index range `P_{n+1:n_m, 1:n_m-n}^*` has `1 ≠ 2 = n` rows; moreover its zero-padded
   `2 × s.r` slice yields a singular matrix `fromBlocks A W_lit s.Vᴴ 0` (`det = 0`), whereas
   `W = α • P₂₁ᴴ = !![0; 1]` gives an invertible augmented matrix (`det = -1`).
2. For `n = 3, m = 1`, `A = Matrix.of (0 ↦ 1)`, `B = 0`, `σ = 0`, `α = 1`, `P = 1`: `[0; α I_k]`
   has size `m + k = 2 ≠ 3 = n` and taking `k = 1` column leaves `[A | G_lit]` non-square
   (`3 × 2`, rank `< 3`), whereas `rectFullRankBorderG` (`3 × 2`) gives invertible `3 × 3`
   `[A, G]`. -/
theorem erratum4_alg1_and_sec5_counterexamples :
    (let A : Matrix (Fin 2) (Fin 2) ℚ :=
       Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
     let s := borderedLUFactor (le_refl 2) A 1
     let P := s.σP.permMatrix ℚ
     let W_corr := (1 : ℚ) • P.toBlocks₂₁ᴴ
     let W_lit : Matrix (Fin 2) (Fin s.r) ℚ := Matrix.of fun i j ↦
       if i.val < s.r then star (P (Sum.inr j) (Sum.inl i)) else 0
     s.r = 1 ∧ s.r ≠ 2 ∧
       (fromBlocks A W_lit s.Vᴴ 0).det = 0 ∧
       ¬ IsUnit (fromBlocks A W_lit s.Vᴴ 0) ∧
       IsUnit (fromBlocks A W_corr s.Vᴴ 0)) ∧
    (let A : Matrix (Fin 3) (Fin 1) ℚ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
     let B : Matrix (Fin 3) (Fin 1) ℚ := 0
     let P : Matrix (Fin 3) (Fin 3) ℚ := 1
     let hm : (1 : ℕ) ≤ 3 := by omega
     let G_corr := rectFullRankBorderG hm P 1
     let G_lit_pad : Matrix (Fin 3) (Fin 2) ℚ :=
       Matrix.of fun i j ↦ if j.val = 0 then G_corr i 0 else 0
     Fintype.card (Fin 1 ⊕ Fin 1) ≠ 3 ∧
       G_corr.rank = 2 ∧
       IsUnit (evalPencil (rectFullRankAugA hm A G_corr) (rectFullRankAugB hm B) 0) ∧
       ((fromCols A G_lit_pad).reindex (.refl (Fin 3)) (rectRowSplitEquiv hm)).det = 0) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let A : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let s := borderedLUFactor (le_refl 2) A 1
    let P := s.σP.permMatrix ℚ
    have hsq := borderedLUFactor_square A (one_ne_zero : (1 : ℚ) ≠ 0)
    dsimp only at hsq
    have hArank : A.rank = 1 := by
      refine le_antisymm ?_ ?_
      · let φ : (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
          { toFun := fun v ↦ v 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker φ := by
          rintro _ ⟨x, rfl⟩; simp [φ, A, Matrix.mulVec, dotProduct]
        have hker : Module.finrank ℚ (LinearMap.ker φ) = 1 := by
          have hdim := φ.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.mpr (fun c ↦ ⟨![0, c], rfl⟩), finrank_top,
            Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
          omega
        exact (Submodule.finrank_mono hle).trans_eq hker
      · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
        let r : Fin 1 ↪ Fin 2 := embOfInjective ![0] (by decide)
        refine ⟨r, r, ?_⟩
        rw [Matrix.det_unique]
        simp [r, embOfInjective, A]
    have hsr : s.r = 1 := by
      have h := hsq.2.2.2.2.2.2.2.2.2.2.2
      change s.r = 2 - A.rank at h
      rw [hArank] at h; exact h
    let s0 : BorderedLUIter 2 2 ℚ :=
      { r := 0, σP := 1, σQ := 1, V := 0, L := 1, U := fromRows A 0 }
    have hf0 : (finSumFinEquiv : Fin 2 ⊕ Fin 0 ≃ Fin (2 + 0)).symm 0 = Sum.inl 0 := by decide
    have hs1_eq : borderedLULoop (le_refl 2) A (1 : ℚ) 1 (by omega) = s0 := by
      change borderedLUStep (le_refl 2) (1 : ℚ) 0 (by omega) s0 = s0
      have hpiv : s0.U (finSumFinEquiv.symm 0) 0 ≠ 0 := by simp [s0, A, hf0]
      have hex : ∃ idx : Fin (2 + 0), 0 ≤ idx.val ∧
          ∃ c : Fin 2, 0 ≤ c.val ∧ s0.U (finSumFinEquiv.symm idx) c ≠ 0 :=
        ⟨0, Nat.zero_le _, 0, Nat.zero_le _, hpiv⟩
      rw [borderedLUStep_def, dite_eq_left hex]
      dsimp only
      have hr0 : Fin.find (fun idx : Fin (2 + 0) ↦ 0 ≤ idx.val ∧
          ∃ c : Fin 2, 0 ≤ c.val ∧ s0.U (finSumFinEquiv.symm idx) c ≠ 0) hex = 0 := by
        rw [Fin.find_eq_iff]
        exact ⟨⟨Nat.zero_le _, 0, Nat.zero_le _, hpiv⟩, fun k hk ↦ absurd hk (Fin.not_lt_zero k)⟩
      have hc0 : Fin.find (fun c : Fin 2 ↦ 0 ≤ c.val ∧
          s0.U (finSumFinEquiv.symm (Fin.find (fun idx : Fin (2 + 0) ↦ 0 ≤ idx.val ∧
            ∃ c : Fin 2, 0 ≤ c.val ∧ s0.U (finSumFinEquiv.symm idx) c ≠ 0) hex)) c ≠ 0)
          (Fin.find_spec hex).2 = 0 := by
        rw [Fin.find_eq_iff]
        refine ⟨⟨Nat.zero_le _, ?_⟩, fun k hk ↦ absurd hk (Fin.not_lt_zero k)⟩
        rw [hr0]
        exact hpiv
      rw [hc0, hr0, borderedLUStepPivot_def]
      dsimp only
      have hSwP : (Equiv.swap (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 0) (Sum.inl 0)) = 1 :=
        Equiv.swap_self _
      have hSwQ : (Equiv.swap (0 : Fin 2) 0) = 1 := Equiv.swap_self 0
      simp only [hf0, Fin.zero_eta, hSwP, hSwQ, Matrix.permMatrix_one, Matrix.one_mul,
        Matrix.mul_one, mul_one, one_mul, s0]
      have hfl0 : (finSumFinEquiv : Fin 2 ⊕ Fin 0 ≃ Fin (2 + 0)) (Sum.inl 0) = 0 := by decide
      have hm : ∀ x : Fin 2 ⊕ Fin 0,
          (if 0 < (finSumFinEquiv x).val then
            (fromRows A (0 : Matrix (Fin 0) (Fin 2) ℚ)) x 0 /
              (fromRows A (0 : Matrix (Fin 0) (Fin 2) ℚ)) (Sum.inl 0) 0
          else 0) = 0 := by
        intro x; rcases x with i | b
        · fin_cases i <;> simp [A, hfl0]
        · exact b.elim0
      simp only [hm]
      congr 1
      · ext x y; rcases x with i | b <;> rcases y with j | c
        · fin_cases i <;> fin_cases j <;> simp
        · exact c.elim0
        · exact b.elim0
        · exact b.elim0
      · ext x j; rcases x with i | b
        · fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
        · exact b.elim0
    have hno : ¬ ∃ idx : Fin (2 + s0.r), 1 ≤ idx.val ∧
        ∃ c : Fin 2, 1 ≤ c.val ∧ s0.U (finSumFinEquiv.symm idx) c ≠ 0 := by
      rintro ⟨⟨idx, hidx⟩, h1, ⟨c, hc⟩, hc1, hne⟩
      have hidx_val : idx = 1 := by
        have h1' : 1 ≤ idx := h1
        have h2' : idx < 2 := by simpa [s0] using hidx
        omega
      have hc_val : c = 1 := by have hc1' : 1 ≤ c := hc1; omega
      have hf1 : (finSumFinEquiv : Fin 2 ⊕ Fin 0 ≃ Fin (2 + 0)).symm 1 = Sum.inl 1 := by decide
      have hidx1 : (⟨idx, hidx⟩ : Fin (2 + 0)) = 1 := Fin.ext hidx_val
      have hc1' : (⟨c, hc⟩ : Fin 2) = 1 := Fin.ext hc_val
      rw [hidx1, hc1', hf1] at hne
      simp [s0, A] at hne
    have hs_eq_bd : s = borderedLUStepBreakdown (le_refl 2) (1 : ℚ) 1 (by omega) s0 := by
      change borderedLUStep (le_refl 2) (1 : ℚ) 1 (by omega)
        (borderedLULoop (le_refl 2) A (1 : ℚ) 1 (by omega)) = _
      rw [hs1_eq, borderedLUStep_def, dite_eq_right hno]
    have hbd_P : (borderedLUStepBreakdown (le_refl 2) (1 : ℚ) 1 (by omega) s0).σP
        (Sum.inr ⟨0, Nat.zero_lt_one⟩) = Sum.inl 1 := by
      change (borderedLUStepBreakdown (le_refl 2) (1 : ℚ) 1 (by omega) s0).σP
          (Sum.inr (Fin.last s0.r)) = Sum.inl 1
      rw [borderedLUStepBreakdown_σP_inr_last]
      simp [s0]
      rfl
    have hs2_P : s.σP (Sum.inr ⟨0, by rw [hsr]; exact Nat.zero_lt_one⟩) = Sum.inl 1 :=
      borderedLUIter_σP_inr_eq hs_eq_bd _ Nat.zero_lt_one 1 hbd_P
    have hP_00 : P (Sum.inr ⟨0, by rw [hsr]; exact Nat.zero_lt_one⟩) (Sum.inl 0) = 0 := by
      simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hs2_P]
    let W_lit : Matrix (Fin 2) (Fin s.r) ℚ := Matrix.of fun i j ↦
      if i.val < s.r then star (P (Sum.inr j) (Sum.inl i)) else 0
    have hW_lit0 : W_lit = 0 := by
      ext i j
      fin_cases i
      · have hj : j = ⟨0, by rw [hsr]; exact Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hj
        simp [W_lit, hsr, hP_00]
      · simp [W_lit, hsr]
    have hdet0 : (fromBlocks A W_lit s.Vᴴ 0).det = 0 := by
      rw [hW_lit0]
      have hcol : ∀ x : Fin 2 ⊕ Fin s.r,
          (fromBlocks A (0 : Matrix (Fin 2) (Fin s.r) ℚ) s.Vᴴ 0) x
            (Sum.inr ⟨0, by rw [hsr]; exact Nat.zero_lt_one⟩) = 0 := by
        rintro (i | b) <;> simp
      exact Matrix.det_eq_zero_of_column_eq_zero (Sum.inr ⟨0, by rw [hsr]; exact Nat.zero_lt_one⟩)
        hcol
    have hnot : ¬ IsUnit (fromBlocks A W_lit s.Vᴴ 0) := fun hu ↦ by
      have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
      exact hd hdet0
    exact ⟨hsr, by rw [hsr]; decide, hdet0, hnot, hsq.2.2.2.2.2.2.2.2.2.1⟩
  · dsimp only
    let A : Matrix (Fin 3) (Fin 1) ℚ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let B : Matrix (Fin 3) (Fin 1) ℚ := 0
    let P : Matrix (Fin 3) (Fin 3) ℚ := 1
    let hm : (1 : ℕ) ≤ 3 := by omega
    let G_corr := rectFullRankBorderG hm P 1
    let G_lit_pad : Matrix (Fin 3) (Fin 2) ℚ :=
      Matrix.of fun i j ↦ if j.val = 0 then G_corr i 0 else 0
    have hLU : P * evalPencil A B 0 * (1 : Matrix (Fin 1) (Fin 1) ℚ) =
        (1 : Matrix (Fin 3) (Fin 3) ℚ) *
          (fromRows (1 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 2) (Fin 1) ℚ)).reindex
            (rectRowSplitEquiv hm) (.refl (Fin 1)) := by
      have hr0 : (rectRowSplitEquiv hm).symm 0 = Sum.inl 0 := by decide
      have hr1 : (rectRowSplitEquiv hm).symm 1 = Sum.inr 0 := by decide
      have hr2 : (rectRowSplitEquiv hm).symm 2 = Sum.inr 1 := by decide
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, A, evalPencil_zero, hr0, hr1, hr2, Matrix.reindex_apply]
    have hfac := rectFullRank_augmented_fac hm A B 0 (1 : ℚ) one_ne_zero P 1 1 1
      (by simp [P]) isUnit_one (Matrix.isUnitLowerTriangular_one) isUnit_one hLU
    have hpad_det : ((fromCols A G_lit_pad).reindex (.refl (Fin 3))
        (rectRowSplitEquiv hm)).det = 0 := by
      have hzero_col : ∀ x : Fin 3, ((fromCols A G_lit_pad).reindex (.refl (Fin 3))
          (rectRowSplitEquiv hm)) x (rectRowSplitEquiv hm (Sum.inr ⟨1, by omega⟩)) = 0 := by
        intro x
        simp [Matrix.reindex_apply, G_lit_pad, fromCols_apply_inr]
      exact Matrix.det_eq_zero_of_column_eq_zero
        (rectRowSplitEquiv hm (Sum.inr ⟨1, by omega⟩)) hzero_col
    exact ⟨by decide, hfac.2.2.1, hfac.2.2.2.2.2.1, hpad_det⟩

/-- **Erratum 5 counterexample (`Section 6.2` line 2203 & `Section 6.3` lines 2417/2432/2438)**:
1. For `m = 2`, `A = diag(1, 2)`, `B = Matrix.of ((0,1)↦1, (1,0)↦1)`, the double-eigenvalue
   Kronecker pencil has `normalRank = 2 = m^2 - m ≠ 12 = (m^2)^2 - m^2`.
2. For `ℓ = 1`, `A = !![(2 : ℚ)]`, `B = C = 1`, `r = s = ![1]`, `x = ![1]`, `lam = 3`:
   `(lam, x)` solves the rational NEPv and satisfies `nep_kron_iff`, whereas the unrepaired
   two-parameter equation with `+ sᵀ` has no `μ` solution, and the unrepaired Kronecker RHS
   `[B; rᵀ]` (with either `[C; -sᵀ]` or `[C; +sᵀ]`) gives nonzero product on `x ⊗ x`. -/
theorem erratum5_sec6_counterexamples :
    (let A : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
     let B : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
     normalRank (A ⊗ₖ B - B ⊗ₖ A) ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B - B ⊗ₖ 1) = 2 ∧
       normalRank (A ⊗ₖ B - B ⊗ₖ A) ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B - B ⊗ₖ 1) ≠
         (2 * 2) ^ 2 - 2 * 2) ∧
    (let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ ↦ 2
     let B : Matrix (Fin 1) (Fin 1) ℚ := 1
     let C : Matrix (Fin 1) (Fin 1) ℚ := 1
     let r : Fin 1 → ℚ := ![1]
     let s : Fin 1 → ℚ := ![1]
     let x : Fin 1 → ℚ := ![1]
     let lam : ℚ := 3
     let nepMat2_lit := fromRows C (Matrix.of fun (_ : Fin 1) j ↦ s j)
     let nepMat1_lit := fromRows B (Matrix.of fun (_ : Fin 1) j ↦ r j)
     A *ᵥ x - lam • (B *ᵥ x) + ((r ⬝ᵥ x) / (s ⬝ᵥ x)) • (C *ᵥ x) = 0 ∧
       evalPencil (nepKronA A C r s) (nepKronB B C s) lam *ᵥ (fun ij ↦ x ij.1 * x ij.2) = 0 ∧
       (¬ ∃ μ : ℚ, (nepMat0 A r - lam • nepMat1 B + μ • nepMat2_lit) *ᵥ x = 0) ∧
       evalPencil (nepKronA A C r s) (nepMat1_lit ⊗ₖ nepMat2 C s - nepMat2 C s ⊗ₖ nepMat1_lit)
           lam *ᵥ (fun ij ↦ x ij.1 * x ij.2) ≠ 0 ∧
       evalPencil (nepMat0 A r ⊗ₖ nepMat2_lit - nepMat2_lit ⊗ₖ nepMat0 A r)
           (nepMat1_lit ⊗ₖ nepMat2_lit - nepMat2_lit ⊗ₖ nepMat1_lit)
           lam *ᵥ (fun ij ↦ x ij.1 * x ij.2) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    let K_A := A ⊗ₖ B - B ⊗ₖ A
    let K_B := (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ B - B ⊗ₖ 1
    have hle : normalRank K_A K_B ≤ 2 := by
      simpa using doubleEig_normalRank_le A B
    have hge : 2 ≤ (evalPencil K_A K_B 0).rank := by
      rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
      let r : Fin 2 ↪ Fin 2 × Fin 2 :=
        embOfInjective (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] : Fin 2 → Fin 2 × Fin 2)
          (by decide)
      let c : Fin 2 ↪ Fin 2 × Fin 2 :=
        embOfInjective (![((0 : Fin 2), (1 : Fin 2)), (1, 1)] : Fin 2 → Fin 2 × Fin 2)
          (by decide)
      refine ⟨r, c, ?_⟩
      rw [Matrix.det_fin_two]
      simp [r, c, embOfInjective, K_A, evalPencil_zero, A, B]
    have hnr : normalRank K_A K_B = 2 :=
      le_antisymm hle (hge.trans (rank_evalPencil_le_normalRank K_A K_B 0))
    exact ⟨hnr, by rw [hnr]; norm_num⟩
  · dsimp only
    let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ ↦ 2
    let B : Matrix (Fin 1) (Fin 1) ℚ := 1
    let C : Matrix (Fin 1) (Fin 1) ℚ := 1
    let r : Fin 1 → ℚ := ![1]
    let s : Fin 1 → ℚ := ![1]
    let x : Fin 1 → ℚ := ![1]
    let lam : ℚ := 3
    let nepMat2_lit := fromRows C (Matrix.of fun (_ : Fin 1) j ↦ s j)
    let nepMat1_lit := fromRows B (Matrix.of fun (_ : Fin 1) j ↦ r j)
    have hnepv : A *ᵥ x - lam • (B *ᵥ x) + ((r ⬝ᵥ x) / (s ⬝ᵥ x)) • (C *ᵥ x) = 0 := by
      ext i; fin_cases i
      simp [A, B, C, r, s, x, lam, dotProduct, Matrix.vecHead]
      norm_num
    have hkron : evalPencil (nepKronA A C r s) (nepKronB B C s) lam *ᵥ
        (fun ij ↦ x ij.1 * x ij.2) = 0 :=
      (nep_kron_iff A B C r s x lam (by simp [s, x, dotProduct])).mpr hnepv
    have hno_mu : ¬ ∃ μ : ℚ, (nepMat0 A r - lam • nepMat1 B + μ • nepMat2_lit) *ᵥ x = 0 := by
      rintro ⟨μ, hμ⟩
      have htop := congr_fun hμ (Sum.inl 0)
      have hbot := congr_fun hμ (Sum.inr 0)
      simp only [nepMat0_def, nepMat1_def, nepMat2_lit, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Pi.zero_apply, A, B, C, r, s, x, lam, Matrix.cons_val_fin_one]
        at htop hbot
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        fromRows_apply_inl, fromRows_apply_inr, Matrix.of_apply, Matrix.one_apply_eq,
        Matrix.zero_apply] at htop hbot
      linarith
    have hrhs1 : evalPencil (nepKronA A C r s)
          (nepMat1_lit ⊗ₖ nepMat2 C s - nepMat2 C s ⊗ₖ nepMat1_lit) lam *ᵥ
        (fun ij ↦ x ij.1 * x ij.2) ≠ 0 := by
      intro h0
      have hp := congr_fun h0 (Sum.inl 0, Sum.inr 0)
      simp only [evalPencil_apply, nepKronA_def, nepMat0_def, nepMat2_def, nepMat1_lit,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.sub_apply,
        Matrix.kronecker_apply, fromRows_apply_inl, fromRows_apply_inr, A, B, C, r, s, x, lam,
        Matrix.of_apply, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Pi.zero_apply] at hp
      norm_num at hp
    have hrhs2 : evalPencil (nepMat0 A r ⊗ₖ nepMat2_lit - nepMat2_lit ⊗ₖ nepMat0 A r)
          (nepMat1_lit ⊗ₖ nepMat2_lit - nepMat2_lit ⊗ₖ nepMat1_lit) lam *ᵥ
        (fun ij ↦ x ij.1 * x ij.2) ≠ 0 := by
      intro h0
      have hp := congr_fun h0 (Sum.inl 0, Sum.inr 0)
      simp only [evalPencil_apply, nepMat0_def, nepMat2_lit, nepMat1_lit, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Matrix.sub_apply,
        Matrix.kronecker_apply, fromRows_apply_inl, fromRows_apply_inr, A, B, C, r, s, x, lam,
        Matrix.of_apply, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Pi.zero_apply] at hp
      norm_num at hp
    exact ⟨hnepv, hkron, hno_mu, hrhs1, hrhs2⟩

end ErrataCounterexamples

end Papers.arxiv_2411_02895
