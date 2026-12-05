module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Gorbunov, Nikolay Yudin, Vera
   Soboleva, Aibek Alanov, Alexey Naumov, Maxim Rakhuba, "Group and Shuffle: Efficient
   Structured Orthogonal Parametrization", arXiv:2406.10019 (v1),
   https://arxiv.org/abs/2406.10019. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10019.LowRankAndProjection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Orthogonal Block Characterization of $\mathcal{GS}$ Matrices

This module formalizes Section 4 (`\label{sec:ortho}`, Theorem 1 `\label{th:2}`,
`arxiv.tex:298-345`) of `arXiv:2406.10019v1`: an orthogonal matrix in the Group-and-Shuffle class
$\mathcal{GS}(P_L, P, P_R)$ always admits a factorization $P_L (L P R) P_R$ whose diagonal blocks
$L_i$ and $R_j$ are themselves orthogonal matrices, together with the converse and an explicit
$4 \times 4$ witness.

## Main declarations

- `Papers.«arxiv-2406.10019».gsMatrix_mem_orthogonalGroup_of_blocks`,
  `Papers.«arxiv-2406.10019».inGSClass_mem_orthogonalGroup_of_orthogonal_blocks`:
  orthogonality of $P_L (L P R) P_R$ when every block $L_i$ and $R_j$ is orthogonal.
- `Papers.«arxiv-2406.10019».exists_orthogonal_blocks_of_inGSClass_mem_orthogonalGroup`,
  `Papers.«arxiv-2406.10019».exists_orthogonal_blocks_of_inGSClassDim_mem_orthogonalGroup`:
  every orthogonal matrix in $\mathcal{GS}(P_L, P, P_R)$ admits a factorization with orthogonal
  blocks $L_i \in O(b_L)$ and $R_j \in O(b_R)$.
- `Papers.«arxiv-2406.10019».orthogonal_inGSClass_iff_orthogonal_blocks`:
  exact equivalence between membership in $O(m) \cap \mathcal{GS}(P_L, P, P_R)$ and orthogonal
  block representability.
- `Papers.«arxiv-2406.10019».orthogonal_blocks_witness`: explicit $4 \times 4$ orthogonal matrix
  in $\mathcal{GS}(I, P_{(2, 4)}, I)$ with non-trivial off-diagonal blocks.

## Source correspondence

- Section 4 (`\label{sec:ortho}`, `arxiv.tex:302-306`): `gsMatrix_mem_orthogonalGroup_of_blocks`,
  `inGSClass_mem_orthogonalGroup_of_orthogonal_blocks`.
- Section 4, Theorem 1 (`\label{th:2}`, `arxiv.tex:308-344`):
  `exists_orthogonal_blocks_of_inGSClass_mem_orthogonalGroup`,
  `exists_orthogonal_blocks_of_inGSClassDim_mem_orthogonalGroup`,
  `orthogonal_inGSClass_iff_orthogonal_blocks`.
-/

public section

namespace Papers.arxiv_2406_10019

open scoped Matrix

/-! ### Orthogonality Helpers for Rectangular Casts and Block Matrices -/

section OrthoHelpers

private lemma mul_transpose_eq_one_of_mul {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hA : A * Aᵀ = 1) (hB : B * Bᵀ = 1) :
    (A * B) * (A * B)ᵀ = 1 := by
  calc (A * B) * (A * B)ᵀ = A * (B * Bᵀ) * Aᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A * Aᵀ := by rw [hB, Matrix.mul_one]
    _ = 1 := hA

private lemma transpose_mul_eq_one_of_mul {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    (A * B)ᵀ * (A * B) = 1 := by
  calc (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bᵀ * B := by rw [hA, Matrix.mul_one]
    _ = 1 := hB

private lemma submatrix_finCast_mul_transpose {m n : ℕ} (hs : m = n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    M.submatrix (Fin.cast hs) id * (M.submatrix (Fin.cast hs) id)ᵀ = 1 := by
  have h1 : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hM
  ext i j
  have hij := congrFun (congrFun h1 (Fin.cast hs i)) (Fin.cast hs j)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, (Fin.cast_injective hs).eq_iff] using hij

private lemma submatrix_finCast_transpose_mul {m n : ℕ} (hs : m = n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (M.submatrix (Fin.cast hs) id)ᵀ * M.submatrix (Fin.cast hs) id = 1 := by
  have h1 : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hM
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  calc ∑ x : Fin m, M (Fin.cast hs x) i * M (Fin.cast hs x) j
      = ∑ x : Fin n, M x i * M x j := Fintype.sum_equiv (finCongr hs) _ _ fun _ ↦ rfl
    _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun h1 i) j

private lemma submatrix_right_mul_transpose {m n : ℕ} (hs : n = m)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    A.submatrix id (Fin.cast hs) * (A.submatrix id (Fin.cast hs))ᵀ = A * Aᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv (finCongr hs) _ _ fun _ ↦ rfl

private lemma submatrix_right_transpose_mul {m n : ℕ} (hs : n = m)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (A.submatrix id (Fin.cast hs))ᵀ * A.submatrix id (Fin.cast hs) =
      (Aᵀ * A).submatrix (Fin.cast hs) (Fin.cast hs) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma submatrix_right_inv_mem_orthogonalGroup {m n : ℕ} (hs : m = n)
    {G : Matrix (Fin m) (Fin n) ℝ} (hG : G * Gᵀ = 1) :
    G.submatrix id (Fin.cast hs) ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  calc ∑ x : Fin m, G i (Fin.cast hs x) * G j (Fin.cast hs x)
      = ∑ x : Fin n, G i x * G j x := Fintype.sum_equiv (finCongr hs) _ _ fun _ ↦ rfl
    _ = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hG i) j

private lemma submatrix_cols_mul_transpose_eq {α β γ : Type*} [Fintype β] [Fintype γ]
    (Q : Matrix α β ℝ) (e : γ ≃ β) :
    Q.submatrix id e * (Q.submatrix id e)ᵀ = Q * Qᵀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma submatrix_cols_transpose_mul_eq {α β γ : Type*} [Fintype α]
    (Q : Matrix α β ℝ) (e : γ ≃ β) :
    (Q.submatrix id e)ᵀ * Q.submatrix id e = (Qᵀ * Q).submatrix e e := by
  ext i j
  simp [Matrix.mul_apply]

private lemma reindex_mul_eq {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ')
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    A.reindex e₁ e₂ * B.reindex e₂ e₃ = (A * B).reindex e₁ e₃ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply]
  exact Fintype.sum_equiv e₂.symm _ _ fun _ ↦ rfl

end OrthoHelpers

/-! ### Converse: Orthogonal Blocks Imply Orthogonality of $\mathcal{GS}$ Matrices -/

section Converse

/-- A Group-and-Shuffle matrix with orthogonal blocks `L i ∈ O(bL)` and `R j ∈ O(bR)` has
orthonormal rows and columns. -/
theorem gsMatrix_mul_transpose_of_blocks {kL kR bL bR : ℕ} (hs : kL * bL = kR * bR)
    (σL : Equiv.Perm (Fin (kL * bL))) (σ : Equiv.Perm (Fin (kL * bL)))
    (σR : Equiv.Perm (Fin (kR * bR)))
    (L : Fin kL → Matrix (Fin bL) (Fin bL) ℝ)
    (R : Fin kR → Matrix (Fin bR) (Fin bR) ℝ)
    (hL : ∀ i : Fin kL, L i ∈ Matrix.orthogonalGroup (Fin bL) ℝ)
    (hR : ∀ j : Fin kR, R j ∈ Matrix.orthogonalGroup (Fin bR) ℝ) :
    gsMatrix hs σL σ σR L R * (gsMatrix hs σL σ σR L R)ᵀ = 1 ∧
      (gsMatrix hs σL σ σR L R)ᵀ * gsMatrix hs σL σ σR L R = 1 := by
  have hPL : permMat σL ∈ Matrix.orthogonalGroup (Fin (kL * bL)) ℝ :=
    permMat_mem_orthogonalGroup σL
  have hP : permMat σ ∈ Matrix.orthogonalGroup (Fin (kL * bL)) ℝ :=
    permMat_mem_orthogonalGroup σ
  have hPR : permMat σR ∈ Matrix.orthogonalGroup (Fin (kR * bR)) ℝ :=
    permMat_mem_orthogonalGroup σR
  have hDL : blockDiagMatrix L ∈ Matrix.orthogonalGroup (Fin (kL * bL)) ℝ :=
    blockDiagMatrix_mem_orthogonalGroup hL
  have hDR : blockDiagMatrix R ∈ Matrix.orthogonalGroup (Fin (kR * bR)) ℝ :=
    blockDiagMatrix_mem_orthogonalGroup hR
  have hPL1 := (Matrix.mem_orthogonalGroup_iff (Fin (kL * bL)) ℝ).mp hPL
  have hPL2 := (Matrix.mem_orthogonalGroup_iff' (Fin (kL * bL)) ℝ).mp hPL
  have hP1 := (Matrix.mem_orthogonalGroup_iff (Fin (kL * bL)) ℝ).mp hP
  have hP2 := (Matrix.mem_orthogonalGroup_iff' (Fin (kL * bL)) ℝ).mp hP
  have hPR1 := (Matrix.mem_orthogonalGroup_iff (Fin (kR * bR)) ℝ).mp hPR
  have hPR2 := (Matrix.mem_orthogonalGroup_iff' (Fin (kR * bR)) ℝ).mp hPR
  have hDL1 := (Matrix.mem_orthogonalGroup_iff (Fin (kL * bL)) ℝ).mp hDL
  have hDL2 := (Matrix.mem_orthogonalGroup_iff' (Fin (kL * bL)) ℝ).mp hDL
  have hDR1 := submatrix_finCast_mul_transpose hs hDR
  have hDR2 := submatrix_finCast_transpose_mul hs hDR
  rw [gsMatrix_def]
  constructor
  · exact mul_transpose_eq_one_of_mul
      (mul_transpose_eq_one_of_mul hPL1
        (mul_transpose_eq_one_of_mul (mul_transpose_eq_one_of_mul hDL1 hP1) hDR1))
      hPR1
  · exact transpose_mul_eq_one_of_mul
      (transpose_mul_eq_one_of_mul hPL2
        (transpose_mul_eq_one_of_mul (transpose_mul_eq_one_of_mul hDL2 hP2) hDR2))
      hPR2

/-- A square matrix realized via `gsMatrix hs σL σ σR L R` with orthogonal blocks lies in
`Matrix.orthogonalGroup (Fin (kL * bL)) ℝ`. -/
theorem gsMatrix_mem_orthogonalGroup_of_blocks {kL kR bL bR : ℕ} (hs : kL * bL = kR * bR)
    (σL : Equiv.Perm (Fin (kL * bL))) (σ : Equiv.Perm (Fin (kL * bL)))
    (σR : Equiv.Perm (Fin (kR * bR)))
    (L : Fin kL → Matrix (Fin bL) (Fin bL) ℝ)
    (R : Fin kR → Matrix (Fin bR) (Fin bR) ℝ)
    (hL : ∀ i : Fin kL, L i ∈ Matrix.orthogonalGroup (Fin bL) ℝ)
    (hR : ∀ j : Fin kR, R j ∈ Matrix.orthogonalGroup (Fin bR) ℝ) :
    (gsMatrix hs σL σ σR L R).submatrix id (Fin.cast hs) ∈
      Matrix.orthogonalGroup (Fin (kL * bL)) ℝ :=
  submatrix_right_inv_mem_orthogonalGroup hs
    (gsMatrix_mul_transpose_of_blocks hs σL σ σR L R hL hR).1

/-- Any matrix factoring as `P_L * (L * P * R) * P_R` with permutation matrices `P_L, P, P_R`
and orthogonal diagonal blocks `L i ∈ O(bL)`, `R j ∈ O(bR)` is orthogonal. -/
theorem inGSClass_mem_orthogonalGroup_of_orthogonal_blocks {kL kR bL bR : ℕ}
    (hs : kL * bL = kR * bR)
    {P_L P : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ}
    {P_R : Matrix (Fin (kR * bR)) (Fin (kR * bR)) ℝ}
    (hPL : P_L.IsPermutationMatrix) (hP : P.IsPermutationMatrix) (hPR : P_R.IsPermutationMatrix)
    {L : Fin kL → Matrix (Fin bL) (Fin bL) ℝ}
    {R : Fin kR → Matrix (Fin bR) (Fin bR) ℝ}
    (hL : ∀ i : Fin kL, L i ∈ Matrix.orthogonalGroup (Fin bL) ℝ)
    (hR : ∀ j : Fin kR, R j ∈ Matrix.orthogonalGroup (Fin bR) ℝ)
    {A : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ}
    (hA : A.submatrix id (Fin.cast hs.symm) =
      P_L * (blockDiagMatrix L * P * (blockDiagMatrix R).submatrix (Fin.cast hs) id) * P_R) :
    A ∈ Matrix.orthogonalGroup (Fin (kL * bL)) ℝ := by
  obtain ⟨σL, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P_L).mp hPL
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P).mp hP
  obtain ⟨σR, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P_R).mp hPR
  have hA' : A = (gsMatrix hs σL σ σR L R).submatrix id (Fin.cast hs) := by
    ext i j
    have hij := congrFun (congrFun hA i) (Fin.cast hs j)
    simpa only [Matrix.submatrix_apply, id_eq, Fin.cast_cast, Fin.cast_eq_self, gsMatrix_def]
      using hij
  rw [hA']
  exact gsMatrix_mem_orthogonalGroup_of_blocks hs σL σ σR L R hL hR

end Converse

/-! ### Forward Direction: Orthogonal $\mathcal{GS}$ Matrices Have Orthogonal Blocks -/

section OrthogonalBlocksTheorem

private lemma exists_orthonormalCols_factor_of_rank_le {bL bR m : ℕ}
    (M : Matrix (Fin bL) (Fin bR) ℝ) (hm : M.rank ≤ m) :
    ∃ (r : ℕ) (_ : r ≤ m) (U : Matrix (Fin bL) (Fin r) ℝ) (V : Matrix (Fin bR) (Fin r) ℝ),
      Uᵀ * U = 1 ∧ M = U * Vᵀ := by
  let r := min m (min bL bR)
  have hr : r ≤ m := min_le_left _ _
  let D := Matrix.canonicalFullSVD M
  have hD := Matrix.isFullSVD_canonicalFullSVD M
  let U : Matrix (Fin bL) (Fin r) ℝ :=
    D.U.submatrix id (Fin.castLE ((min_le_right _ _).trans (min_le_left _ _)))
  let V : Matrix (Fin bR) (Fin r) ℝ :=
    Matrix.of fun col t ↦
      D.s ⟨t.1, lt_of_lt_of_le t.2 (min_le_right _ _)⟩ *
        D.V col ⟨t.1, lt_of_lt_of_le t.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hU : Uᵀ * U = 1 := by
    have hDU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin bL) ℝ).mp hD.1
    ext a b
    have hab := congrFun (congrFun hDU (Fin.castLE ((min_le_right _ _).trans
      (min_le_left _ _)) a)) (Fin.castLE ((min_le_right _ _).trans (min_le_left _ _)) b)
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective _).eq_iff] at hab ⊢
    exact hab
  have hM : M = U * Vᵀ := by
    have hMeval : M = D.toThin.eval := by
      rw [Matrix.FullSVD.toThin_eval]
      exact hD.2.2.2.2
    ext row col
    rw [hMeval, Matrix.CompactSVD.eval_apply, Matrix.mul_apply]
    have hzero : ∀ k : Fin (min bL bR), r ≤ k.1 → D.s k = 0 := by
      intro k hk
      have hmk : m ≤ k.1 := by
        have hklt : k.1 < min bL bR := k.2
        dsimp only [r] at hk
        omega
      rw [hD.singularValues_eq k, ← Matrix.singularValue_def]
      exact Matrix.singularValue_eq_zero_of_rank_le (hm.trans hmk)
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (min bL bR) ↦ k.1 < r)
      (Finset.subset_univ _)]
    · symm
      refine Finset.sum_bij
        (fun t _ ↦ ⟨t.1, lt_of_lt_of_le t.2 (min_le_right _ _)⟩)
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min bL bR) → ℕ) h))
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun t _ ↦ ?_)
      have hU1 :
          D.U row (Fin.castLE ((min_le_right m (min bL bR)).trans (min_le_left bL bR)) t) =
            D.U row ⟨t.1, lt_of_lt_of_le (lt_of_lt_of_le t.2 (min_le_right _ _))
              (min_le_left _ _)⟩ := rfl
      simp only [U, V, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.FullSVD.toThin_U, Matrix.FullSVD.toThin_s, Matrix.FullSVD.toThin_V,
        Fin.castLE_mk, hU1]
      ring
    · intro k _ hk
      have hrk : r ≤ k.1 := by simpa using hk
      rw [Matrix.FullSVD.toThin_s, hzero k hrk, mul_zero, zero_mul]
  exact ⟨r, hr, U, V, hU, hM⟩

private lemma forall_eq_of_sum_eq_of_le {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i) (heq : ∑ i ∈ s, f i = ∑ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := fun i hi ↦
  le_antisymm (hle i hi)
    (not_lt.mp fun hlt ↦ ne_of_lt (Finset.sum_lt_sum hle ⟨i, hi, hlt⟩) heq)

private lemma exists_orthogonal_blocks_reduced {kL kR bL bR : ℕ} (hs : kL * bL = kR * bR)
    (σ : Equiv.Perm (Fin (kL * bL))) {Atilde : Matrix (Fin (kL * bL)) (Fin (kR * bR)) ℝ}
    (hGS : InGSClass kL kR bL bL bR bR hs 1 (permMat σ) 1 Atilde)
    (hRow : Atilde * Atildeᵀ = 1) (hCol : Atildeᵀ * Atilde = 1) :
    ∃ (L : Fin kL → Matrix (Fin bL) (Fin bL) ℝ)
      (R : Fin kR → Matrix (Fin bR) (Fin bR) ℝ),
      (∀ i : Fin kL, L i ∈ Matrix.orthogonalGroup (Fin bL) ℝ) ∧
      (∀ j : Fin kR, R j ∈ Matrix.orthogonalGroup (Fin bR) ℝ) ∧
      Atilde = gsMatrix hs 1 σ 1 L R := by
  let m : Fin kL → Fin kR → ℕ := fun k₁ k₂ ↦ gsWireCount hs σ k₁ k₂
  let M : Fin kL → Fin kR → Matrix (Fin bL) (Fin bR) ℝ :=
    fun k₁ k₂ ↦ extractBlock Atilde k₁ k₂
  have hrank : ∀ k₁ k₂, (M k₁ k₂).rank ≤ m k₁ k₂ := by
    intro k₁ k₂
    have hGS' : InGSClass kL kR bL bL bR bR hs (permMat 1) (permMat σ) (permMat 1) Atilde := by
      simpa only [permMat_one] using hGS
    have hr := rank_extractBlock_of_inGSClass hGS' k₁ k₂
    simpa only [permMat_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] using hr
  have hfact := fun k₁ k₂ ↦ exists_orthonormalCols_factor_of_rank_le (M k₁ k₂) (hrank k₁ k₂)
  let r : Fin kL → Fin kR → ℕ := fun k₁ k₂ ↦ (hfact k₁ k₂).choose
  let hr_le : ∀ k₁ k₂, r k₁ k₂ ≤ m k₁ k₂ :=
    fun k₁ k₂ ↦ (hfact k₁ k₂).choose_spec.choose
  let U : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bL) (Fin (r k₁ k₂)) ℝ :=
    fun k₁ k₂ ↦ (hfact k₁ k₂).choose_spec.choose_spec.choose
  let V : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bR) (Fin (r k₁ k₂)) ℝ :=
    fun k₁ k₂ ↦ (hfact k₁ k₂).choose_spec.choose_spec.choose_spec.choose
  have hU_ortho : ∀ k₁ k₂, (U k₁ k₂)ᵀ * U k₁ k₂ = 1 :=
    fun k₁ k₂ ↦ (hfact k₁ k₂).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hM_eq : ∀ k₁ k₂, M k₁ k₂ = U k₁ k₂ * (V k₁ k₂)ᵀ :=
    fun k₁ k₂ ↦ (hfact k₁ k₂).choose_spec.choose_spec.choose_spec.choose_spec.2
  have hsumV : ∀ k₂ : Fin kR, ∑ k₁ : Fin kL, V k₁ k₂ * (V k₁ k₂)ᵀ = 1 := by
    intro k₂
    have hblk := congrArg (fun X ↦ extractBlock X k₂ k₂) hCol
    rw [extractBlock_mul, extractBlock_one_eq] at hblk
    calc ∑ k₁ : Fin kL, V k₁ k₂ * (V k₁ k₂)ᵀ
        = ∑ k₁ : Fin kL, V k₁ k₂ * ((U k₁ k₂)ᵀ * U k₁ k₂) * (V k₁ k₂)ᵀ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [hU_ortho k₁ k₂, Matrix.mul_one]
      _ = ∑ k₁ : Fin kL, (M k₁ k₂)ᵀ * M k₁ k₂ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [hM_eq k₁ k₂, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = ∑ k₁ : Fin kL, extractBlock Atildeᵀ k₂ k₁ * extractBlock Atilde k₁ k₂ := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [extractBlock_transpose]
      _ = 1 := hblk
  have hVtilde_mul : ∀ k₂ : Fin kR,
      let Vtilde : Matrix (Fin bR) (Σ k₁ : Fin kL, Fin (r k₁ k₂)) ℝ :=
        Matrix.of fun c p ↦ V p.1 k₂ c p.2
      Vtilde * Vtildeᵀ = 1 := by
    intro k₂ Vtilde
    calc Vtilde * Vtildeᵀ
        = ∑ k₁ : Fin kL, V k₁ k₂ * (V k₁ k₂)ᵀ := by
          ext c₁ c₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Vtilde,
            Matrix.of_apply]
          rw [Fintype.sum_sigma]
      _ = 1 := hsumV k₂
  have hrm : ∀ k₁ k₂, r k₁ k₂ = m k₁ k₂ := by
    intro k₁ k₂
    let Vtilde : Matrix (Fin bR) (Σ k₁' : Fin kL, Fin (r k₁' k₂)) ℝ :=
      Matrix.of fun c p ↦ V p.1 k₂ c p.2
    have hVmul : Vtilde * Vtildeᵀ = 1 := hVtilde_mul k₂
    have hle_sum : bR ≤ ∑ k₁' : Fin kL, r k₁' k₂ := by
      calc bR = (1 : Matrix (Fin bR) (Fin bR) ℝ).rank := by
            rw [Matrix.rank_one, Fintype.card_fin]
        _ = (Vtilde * Vtildeᵀ).rank := by rw [hVmul]
        _ ≤ Vtilde.rank := Matrix.rank_mul_le_left Vtilde Vtildeᵀ
        _ ≤ Fintype.card (Σ k₁' : Fin kL, Fin (r k₁' k₂)) := Matrix.rank_le_card_width Vtilde
        _ = ∑ k₁' : Fin kL, r k₁' k₂ := by simp [Fintype.card_sigma, Fintype.card_fin]
    have hsum_eq : ∑ k₁' : Fin kL, r k₁' k₂ = ∑ k₁' : Fin kL, m k₁' k₂ := by
      apply le_antisymm
      · exact Finset.sum_le_sum fun k₁' _ ↦ hr_le k₁' k₂
      · rw [sum_gsWireCount_right hs σ k₂]
        exact hle_sum
    exact forall_eq_of_sum_eq_of_le Finset.univ (fun k₁' ↦ r k₁' k₂) (fun k₁' ↦ m k₁' k₂)
      (fun k₁' _ ↦ hr_le k₁' k₂) hsum_eq k₁ (Finset.mem_univ k₁)
  let U' : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bL) (Fin (m k₁ k₂)) ℝ :=
    fun k₁ k₂ ↦ (U k₁ k₂).submatrix id (finCongr (hrm k₁ k₂).symm)
  let V' : (k₁ : Fin kL) → (k₂ : Fin kR) → Matrix (Fin bR) (Fin (m k₁ k₂)) ℝ :=
    fun k₁ k₂ ↦ (V k₁ k₂).submatrix id (finCongr (hrm k₁ k₂).symm)
  have hUV'_eq : ∀ k₁ k₂, U' k₁ k₂ * (V' k₁ k₂)ᵀ = M k₁ k₂ := by
    intro k₁ k₂
    rw [hM_eq k₁ k₂]
    ext row col
    simp only [U', V', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv (finCongr (hrm k₁ k₂).symm) _ _ fun _ ↦ rfl
  have hsumV' : ∀ k₂ : Fin kR, ∑ k₁ : Fin kL, V' k₁ k₂ * (V' k₁ k₂)ᵀ = 1 := by
    intro k₂
    rw [← hsumV k₂]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    ext c₁ c₂
    simp only [V', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv (finCongr (hrm k₁ k₂).symm) _ _ fun _ ↦ rfl
  let R : Fin kR → Matrix (Fin bR) (Fin bR) ℝ := packBlocksR hs σ V'
  have hR_mem : ∀ k₂ : Fin kR, R k₂ ∈ Matrix.orthogonalGroup (Fin bR) ℝ := by
    intro k₂
    rw [Matrix.mem_orthogonalGroup_iff']
    let Vtilde' : Matrix (Fin bR) (Σ k₁ : Fin kL, Fin (m k₁ k₂)) ℝ :=
      Matrix.of fun c p ↦ V' p.1 k₂ c p.2
    have hRt : (R k₂)ᵀ = Vtilde'.submatrix id (packRightEquiv hs σ k₂).symm :=
      packBlocksR_transpose_eq_submatrix hs σ V' k₂
    calc (R k₂)ᵀ * R k₂ = (R k₂)ᵀ * ((R k₂)ᵀ)ᵀ := by rw [Matrix.transpose_transpose]
      _ = Vtilde' * Vtilde'ᵀ := by
          rw [hRt, submatrix_cols_mul_transpose_eq]
      _ = ∑ k₁ : Fin kL, V' k₁ k₂ * (V' k₁ k₂)ᵀ := by
          ext c₁ c₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Vtilde',
            Matrix.of_apply]
          rw [Fintype.sum_sigma]
      _ = 1 := hsumV' k₂
  have hV'_ortho : ∀ k₁ k₂, (V' k₁ k₂)ᵀ * V' k₁ k₂ = 1 := by
    intro k₁ k₂
    let Vtilde' : Matrix (Fin bR) (Σ k₁' : Fin kL, Fin (m k₁' k₂)) ℝ :=
      Matrix.of fun c p ↦ V' p.1 k₂ c p.2
    have hRt : (R k₂)ᵀ = Vtilde'.submatrix id (packRightEquiv hs σ k₂).symm :=
      packBlocksR_transpose_eq_submatrix hs σ V' k₂
    have hR1 : R k₂ * (R k₂)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin bR) ℝ).mp (hR_mem k₂)
    have hVtV : Vtilde'ᵀ * Vtilde' = 1 := by
      have hsub : (Vtilde'ᵀ * Vtilde').submatrix (packRightEquiv hs σ k₂).symm
          (packRightEquiv hs σ k₂).symm = 1 := by
        rw [← submatrix_cols_transpose_mul_eq, ← hRt, Matrix.transpose_transpose]
        exact hR1
      ext p₁ p₂
      have hp := congrFun (congrFun hsub (packRightEquiv hs σ k₂ p₁)) (packRightEquiv hs σ k₂ p₂)
      simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
        (packRightEquiv hs σ k₂).injective.eq_iff] using hp
    ext t₁ t₂
    have ht := congrFun (congrFun hVtV ⟨k₁, t₁⟩) ⟨k₁, t₂⟩
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Vtilde', Matrix.of_apply,
      Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] using ht
  have hsumU' : ∀ k₁ : Fin kL, ∑ k₂ : Fin kR, U' k₁ k₂ * (U' k₁ k₂)ᵀ = 1 := by
    intro k₁
    have hblk := congrArg (fun X ↦ extractBlock X k₁ k₁) hRow
    rw [extractBlock_mul, extractBlock_one_eq] at hblk
    calc ∑ k₂ : Fin kR, U' k₁ k₂ * (U' k₁ k₂)ᵀ
        = ∑ k₂ : Fin kR, U' k₁ k₂ * ((V' k₁ k₂)ᵀ * V' k₁ k₂) * (U' k₁ k₂)ᵀ := by
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [hV'_ortho k₁ k₂, Matrix.mul_one]
      _ = ∑ k₂ : Fin kR, M k₁ k₂ * (M k₁ k₂)ᵀ := by
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [← hUV'_eq k₁ k₂, Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = ∑ k₂ : Fin kR, extractBlock Atilde k₁ k₂ * extractBlock Atildeᵀ k₂ k₁ := by
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [extractBlock_transpose]
      _ = 1 := hblk
  let L : Fin kL → Matrix (Fin bL) (Fin bL) ℝ := packBlocksL hs σ U'
  have hL_mem : ∀ k₁ : Fin kL, L k₁ ∈ Matrix.orthogonalGroup (Fin bL) ℝ := by
    intro k₁
    rw [Matrix.mem_orthogonalGroup_iff]
    let Utilde' : Matrix (Fin bL) (Σ k₂ : Fin kR, Fin (m k₁ k₂)) ℝ :=
      Matrix.of fun r p ↦ U' k₁ p.1 r p.2
    have hLsub : L k₁ = Utilde'.submatrix id (packLeftEquiv hs σ k₁).symm :=
      packBlocksL_eq_submatrix hs σ U' k₁
    calc L k₁ * (L k₁)ᵀ = Utilde' * Utilde'ᵀ := by
          rw [hLsub, submatrix_cols_mul_transpose_eq]
      _ = ∑ k₂ : Fin kR, U' k₁ k₂ * (U' k₁ k₂)ᵀ := by
          ext r₁ r₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, Utilde',
            Matrix.of_apply]
          rw [Fintype.sum_sigma]
      _ = 1 := hsumU' k₁
  refine ⟨L, R, hL_mem, hR_mem, ?_⟩
  rw [extractBlock_ext_iff]
  intro k₁ k₂
  symm
  rw [packBlocks_gsMatrix hs σ U' V' k₁ k₂, hUV'_eq k₁ k₂]

/-- Every orthogonal matrix in $\mathcal{GS}(P_L, P, P_R)$ admits a representation
`P_L * (blockDiagMatrix L * P * (blockDiagMatrix R).submatrix (Fin.cast hs) id) * P_R` with
orthogonal diagonal blocks `L i ∈ O(bL)` and `R j ∈ O(bR)`. -/
theorem exists_orthogonal_blocks_of_inGSClass_mem_orthogonalGroup {kL kR bL bR : ℕ}
    (hs : kL * bL = kR * bR)
    {P_L P : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ}
    {P_R : Matrix (Fin (kR * bR)) (Fin (kR * bR)) ℝ}
    {A : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ}
    (hGS : InGSClass kL kR bL bL bR bR hs P_L P P_R (A.submatrix id (Fin.cast hs.symm)))
    (hA : A ∈ Matrix.orthogonalGroup (Fin (kL * bL)) ℝ) :
    ∃ (L : Fin kL → Matrix (Fin bL) (Fin bL) ℝ)
      (R : Fin kR → Matrix (Fin bR) (Fin bR) ℝ),
      (∀ i : Fin kL, L i ∈ Matrix.orthogonalGroup (Fin bL) ℝ) ∧
      (∀ j : Fin kR, R j ∈ Matrix.orthogonalGroup (Fin bR) ℝ) ∧
      A.submatrix id (Fin.cast hs.symm) =
        P_L * (blockDiagMatrix L * P * (blockDiagMatrix R).submatrix (Fin.cast hs) id) * P_R := by
  obtain ⟨hPL, hP, hPR, _⟩ := (inGSClass_def _ _ _ _ _ _ hs P_L P P_R _).mp hGS
  obtain ⟨σL, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P_L).mp hPL
  obtain ⟨σ, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P).mp hP
  obtain ⟨σR, rfl⟩ := (isPermutationMatrix_iff_exists_permMat P_R).mp hPR
  let A' := A.submatrix id (Fin.cast hs.symm)
  let Atilde := (permMat σL)ᵀ * A' * (permMat σR)ᵀ
  have hGS1 : InGSClass kL kR bL bL bR bR hs 1 (permMat σ) 1 Atilde :=
    (inGSClass_perm_reduction hs σL σ σR A').mp hGS
  have hA1 : A' * A'ᵀ = 1 := by
    rw [submatrix_right_mul_transpose hs.symm A]
    exact (Matrix.mem_orthogonalGroup_iff (Fin (kL * bL)) ℝ).mp hA
  have hA2 : A'ᵀ * A' = 1 := by
    rw [submatrix_right_transpose_mul hs.symm A,
      (Matrix.mem_orthogonalGroup_iff' (Fin (kL * bL)) ℝ).mp hA]
    ext i j
    simp [Matrix.one_apply, (Fin.cast_injective hs.symm).eq_iff]
  have hLt : (permMat σL)ᵀ ∈ Matrix.orthogonalGroup (Fin (kL * bL)) ℝ := by
    rw [permMat_transpose]
    exact permMat_mem_orthogonalGroup _
  have hRt : (permMat σR)ᵀ ∈ Matrix.orthogonalGroup (Fin (kR * bR)) ℝ := by
    rw [permMat_transpose]
    exact permMat_mem_orthogonalGroup _
  have hRow : Atilde * Atildeᵀ = 1 := by
    have hLt1 := (Matrix.mem_orthogonalGroup_iff (Fin (kL * bL)) ℝ).mp hLt
    have hRt1 := (Matrix.mem_orthogonalGroup_iff (Fin (kR * bR)) ℝ).mp hRt
    exact mul_transpose_eq_one_of_mul (mul_transpose_eq_one_of_mul hLt1 hA1) hRt1
  have hCol : Atildeᵀ * Atilde = 1 := by
    have hLt2 := (Matrix.mem_orthogonalGroup_iff' (Fin (kL * bL)) ℝ).mp hLt
    have hRt2 := (Matrix.mem_orthogonalGroup_iff' (Fin (kR * bR)) ℝ).mp hRt
    exact transpose_mul_eq_one_of_mul (transpose_mul_eq_one_of_mul hLt2 hA2) hRt2
  obtain ⟨L, R, hL, hR, hAtilde⟩ := exists_orthogonal_blocks_reduced hs σ hGS1 hRow hCol
  refine ⟨L, R, hL, hR, ?_⟩
  have hrecover : A' = permMat σL * Atilde * permMat σR := by
    simp only [Atilde, permMat_transpose, ← Matrix.mul_assoc, ← permMat_mul, mul_inv_cancel,
      permMat_one, Matrix.one_mul]
    rw [Matrix.mul_assoc A', ← permMat_mul, inv_mul_cancel, permMat_one, Matrix.mul_one]
  change A' = _
  rw [hrecover, hAtilde]
  simp [gsMatrix_def, permMat_one]

/-- Complete equivalence: a matrix `A` lies in both `O(kL * bL)` and
`InGSClass kL kR bL bL bR bR hs P_L P P_R` if and only if `P_L, P, P_R` are permutation matrices
and `A` factors as `P_L * (L * P * R) * P_R` with orthogonal diagonal blocks `L i, R j`. -/
theorem orthogonal_inGSClass_iff_orthogonal_blocks {kL kR bL bR : ℕ}
    (hs : kL * bL = kR * bR)
    (P_L P : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ)
    (P_R : Matrix (Fin (kR * bR)) (Fin (kR * bR)) ℝ)
    (A : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ) :
    (A ∈ Matrix.orthogonalGroup (Fin (kL * bL)) ℝ ∧
        InGSClass kL kR bL bL bR bR hs P_L P P_R (A.submatrix id (Fin.cast hs.symm))) ↔
      (P_L.IsPermutationMatrix ∧ P.IsPermutationMatrix ∧ P_R.IsPermutationMatrix ∧
        ∃ (L : Fin kL → Matrix (Fin bL) (Fin bL) ℝ)
          (R : Fin kR → Matrix (Fin bR) (Fin bR) ℝ),
          (∀ i : Fin kL, L i ∈ Matrix.orthogonalGroup (Fin bL) ℝ) ∧
          (∀ j : Fin kR, R j ∈ Matrix.orthogonalGroup (Fin bR) ℝ) ∧
          A.submatrix id (Fin.cast hs.symm) =
            P_L * (blockDiagMatrix L * P * (blockDiagMatrix R).submatrix (Fin.cast hs) id) *
              P_R) := by
  constructor
  · rintro ⟨hA, hGS⟩
    obtain ⟨L, R, hL, hR, hfac⟩ :=
      exists_orthogonal_blocks_of_inGSClass_mem_orthogonalGroup hs hGS hA
    obtain ⟨hPL, hP, hPR, _⟩ := (inGSClass_def _ _ _ _ _ _ hs P_L P P_R _).mp hGS
    exact ⟨hPL, hP, hPR, L, R, hL, hR, hfac⟩
  · rintro ⟨hPL, hP, hPR, L, R, hL, hR, hfac⟩
    refine ⟨inGSClass_mem_orthogonalGroup_of_orthogonal_blocks hs hPL hP hPR hL hR hfac, ?_⟩
    exact (inGSClass_def _ _ _ _ _ _ hs P_L P P_R _).mpr ⟨hPL, hP, hPR, L, R, hfac⟩

/-- Dimension-indexed formulation of the orthogonal block factorization theorem for square
`s × s` matrices using `InGSClassDim`. -/
theorem exists_orthogonal_blocks_of_inGSClassDim_mem_orthogonalGroup
    {s kL kR bL bR : ℕ} (hm : bL * kL = s) (hn : bR * kR = s)
    {P_L P P_R A : Matrix (Fin s) (Fin s) ℝ}
    (hGS : InGSClassDim s s s kL kR bL bL bR bR hm hm hn hn P_L P P_R A)
    (hA : A ∈ Matrix.orthogonalGroup (Fin s) ℝ) :
    let hm' : s = kL * bL := by rw [← hm, mul_comm]
    let hn' : s = kR * bR := by rw [← hn, mul_comm]
    ∃ (L : Fin kL → Matrix (Fin bL) (Fin bL) ℝ)
      (R : Fin kR → Matrix (Fin bR) (Fin bR) ℝ),
      (∀ i : Fin kL, L i ∈ Matrix.orthogonalGroup (Fin bL) ℝ) ∧
      (∀ j : Fin kR, R j ∈ Matrix.orthogonalGroup (Fin bR) ℝ) ∧
      A = P_L * ((blockDiagMatrix L).reindex (finCongr hm'.symm) (finCongr hm'.symm) * P *
        (blockDiagMatrix R).reindex (finCongr hn'.symm) (finCongr hn'.symm)) * P_R := by
  intro hm' hn'
  let hs : kL * bL = kR * bR := by rw [mul_comm kL bL, hm, ← hn, mul_comm]
  let A_L : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ :=
    A.reindex (finCongr hm') (finCongr hm')
  let PL_L : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ :=
    P_L.reindex (finCongr hm') (finCongr hm')
  let P_L' : Matrix (Fin (kL * bL)) (Fin (kL * bL)) ℝ :=
    P.reindex (finCongr hm') (finCongr hm')
  let PR_R : Matrix (Fin (kR * bR)) (Fin (kR * bR)) ℝ :=
    P_R.reindex (finCongr hn') (finCongr hn')
  have hAre :
      A_L.submatrix id (Fin.cast hs.symm) = A.reindex (finCongr hm') (finCongr hn') := by
    ext i j
    rfl
  have hGS' :
      InGSClass kL kR bL bL bR bR hs PL_L P_L' PR_R (A_L.submatrix id (Fin.cast hs.symm)) := by
    rw [hAre]
    exact (inGSClassDim_def _ _ _ _ _ _ _ _ _ hm hm hn hn P_L P P_R A).mp hGS
  have hA' : A_L ∈ Matrix.orthogonalGroup (Fin (kL * bL)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hA1 := (Matrix.mem_orthogonalGroup_iff (Fin s) ℝ).mp hA
    ext i j
    have hij := congrFun (congrFun hA1 ((finCongr hm').symm i)) ((finCongr hm').symm j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, A_L, Matrix.reindex_apply,
      Matrix.one_apply]
    calc ∑ k : Fin (kL * bL), A ((finCongr hm').symm i) ((finCongr hm').symm k) *
            A ((finCongr hm').symm j) ((finCongr hm').symm k)
        = ∑ k : Fin s, A ((finCongr hm').symm i) k * A ((finCongr hm').symm j) k :=
          Fintype.sum_equiv (finCongr hm').symm _ _ fun _ ↦ rfl
      _ = if i = j then 1 else 0 := by
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
            (finCongr hm').symm.injective.eq_iff] using hij
  obtain ⟨L, R, hL, hR, hfac⟩ :=
    exists_orthogonal_blocks_of_inGSClass_mem_orthogonalGroup hs hGS' hA'
  refine ⟨L, R, hL, hR, ?_⟩
  rw [hAre] at hfac
  have hfac' := congrArg (Matrix.reindex (finCongr hm').symm (finCongr hn').symm) hfac
  have hLside :
      (A.reindex (finCongr hm') (finCongr hn')).reindex
        (finCongr hm').symm (finCongr hn').symm = A := by
    ext i j; rfl
  have hPLre : PL_L.reindex (finCongr hm').symm (finCongr hm').symm = P_L := by
    ext i j; rfl
  have hPre : P_L'.reindex (finCongr hm').symm (finCongr hm').symm = P := by
    ext i j; rfl
  have hPRre : PR_R.reindex (finCongr hn').symm (finCongr hn').symm = P_R := by
    ext i j; rfl
  have hRsub :
      ((blockDiagMatrix R).submatrix (Fin.cast hs) id).reindex
          (finCongr hm').symm (finCongr hn').symm =
        (blockDiagMatrix R).reindex (finCongr hn').symm (finCongr hn').symm := by
    ext i j; rfl
  rw [hLside, ← reindex_mul_eq (finCongr hm').symm (finCongr hn').symm (finCongr hn').symm,
    ← reindex_mul_eq (finCongr hm').symm (finCongr hm').symm (finCongr hn').symm,
    ← reindex_mul_eq (finCongr hm').symm (finCongr hm').symm (finCongr hn').symm,
    ← reindex_mul_eq (finCongr hm').symm (finCongr hm').symm (finCongr hm').symm,
    hPLre, hPre, hPRre, hRsub] at hfac'
  exact hfac'

end OrthogonalBlocksTheorem

/-! ### Non-Trivial $4 \times 4$ Orthogonal Witness -/

section Witness

/-- Non-trivial $4 \times 4$ orthogonal matrix in $\mathcal{GS}(I, P_{(2, 4)}, I)$ built from
Givens rotations `Matrix.givensFinTwo` and `transposePerm 2 4`, having nonzero off-diagonal
block entry `A 0 2 = -12 / 25`. -/
theorem orthogonal_blocks_witness :
    ∃ (σ : Equiv.Perm (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℝ),
      A ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      InGSClass 2 2 2 2 2 2 rfl 1 (permMat σ) 1 A ∧
      A 0 2 ≠ 0 ∧ A 0 0 ≠ 1 := by
  let σ : Equiv.Perm (Fin 4) := transposePerm 2 4 (by decide) ⟨2, by decide⟩
  let L : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ if i = 0 then Matrix.givensFinTwo else 1
  let R : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ if j = 0 then 1 else Matrix.givensFinTwo
  let A : Matrix (Fin 4) (Fin 4) ℝ := gsMatrix (kL := 2) (kR := 2) (bL₁ := 2) (bL₂ := 2)
    (bR₁ := 2) (bR₂ := 2) rfl 1 σ 1 L R
  have hG : Matrix.givensFinTwo ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr
      (Matrix.isOrthonormalCols_iff.mp Matrix.isOrthonormalCols_givensFinTwo)
  have hL : ∀ i : Fin 2, L i ∈ Matrix.orthogonalGroup (Fin 2) ℝ := fun i ↦ by
    fin_cases i
    · simpa [L] using hG
    · simp [L, OneMemClass.one_mem]
  have hR : ∀ j : Fin 2, R j ∈ Matrix.orthogonalGroup (Fin 2) ℝ := fun j ↦ by
    fin_cases j
    · simp [R, OneMemClass.one_mem]
    · simpa [R] using hG
  have hAorth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    have hs : (A.submatrix id (Fin.cast (rfl : 2 * 2 = 2 * 2))) = A := by
      ext i j; rfl
    simpa [A, hs] using gsMatrix_mem_orthogonalGroup_of_blocks rfl 1 σ 1 L R hL hR
  have hAGS : InGSClass 2 2 2 2 2 2 rfl 1 (permMat σ) 1 A := by
    rw [← permMat_one]
    exact gsMatrix_mem_inGSClass rfl 1 σ 1 L R
  have hA02 : A 0 2 ≠ 0 := by
    have h02 : A 0 2 = -(12 / 25 : ℝ) := by
      have h02' : A 0 2 =
          (extractBlock (k₁ := 2) (k₂ := 2) (b₁ := 2) (b₂ := 2) A 0 1) 0 0 := by
        rw [extractBlock_apply]
        have h0 : blockProdEquiv 2 2 (0, 0) = (0 : Fin 4) := by
          rw [Fin.ext_iff, blockProdEquiv_apply_val]; decide
        have h2 : blockProdEquiv 2 2 (0, 1) = (2 : Fin 4) := by
          rw [Fin.ext_iff, blockProdEquiv_apply_val]; decide
        rw [h0, h2]
      rw [h02']
      dsimp only [A]
      rw [extractBlock_gsMatrix_one_eq_sum]
      have hfilt : gsWireFilter (kL := 2) (kR := 2) (bL₂ := 2) (bR₁ := 2) rfl σ 0 1 = {2} := by
        rw [gsWireFilter_eq_div_filter]
        ext i
        fin_cases i <;> simp [σ, transposePerm_apply_val]
      rw [hfilt, Finset.sum_singleton, Matrix.vecMulVec_apply, leftBlockCol_apply,
        rightBlockRow_apply]
      have hs2 : σ (Fin.cast rfl 2) = (1 : Fin 4) := by
        ext; simp [σ]
      have hb1L : ((blockProdEquiv 2 2).symm 1).2 = 0 := by
        rw [Fin.ext_iff, blockProdEquiv_symm_snd_val]; decide
      have hb2L : ((blockProdEquiv 2 2).symm 1).1 = 1 := by
        rw [Fin.ext_iff, blockProdEquiv_symm_fst_val]; decide
      have hb1R : ((blockProdEquiv 2 2).symm 2).2 = 1 := by
        rw [Fin.ext_iff, blockProdEquiv_symm_snd_val]; decide
      have hb2R : ((blockProdEquiv 2 2).symm 2).1 = 0 := by
        rw [Fin.ext_iff, blockProdEquiv_symm_fst_val]; decide
      rw [hs2, hb1L, hb2L, hb1R, hb2R]
      simp [L, R, Matrix.givensFinTwo_def]
      norm_num
    rw [h02]
    norm_num
  have hA00 : A 0 0 ≠ 1 := by
    have h00 : A 0 0 = (3 / 5 : ℝ) := by
      have h00' : A 0 0 =
          (extractBlock (k₁ := 2) (k₂ := 2) (b₁ := 2) (b₂ := 2) A 0 0) 0 0 := by
        rw [extractBlock_apply]
        have h0 : blockProdEquiv 2 2 (0, 0) = (0 : Fin 4) := by
          rw [Fin.ext_iff, blockProdEquiv_apply_val]; decide
        rw [h0]
      rw [h00']
      dsimp only [A]
      rw [extractBlock_gsMatrix_one_eq_sum]
      have hfilt : gsWireFilter (kL := 2) (kR := 2) (bL₂ := 2) (bR₁ := 2) rfl σ 0 0 = {0} := by
        rw [gsWireFilter_eq_div_filter]
        ext i
        fin_cases i <;> simp [σ, transposePerm_apply_val]
      rw [hfilt, Finset.sum_singleton, Matrix.vecMulVec_apply, leftBlockCol_apply,
        rightBlockRow_apply]
      have hs0 : σ (Fin.cast rfl 0) = (0 : Fin 4) := by
        ext; simp [σ]
      have hb1L : ((blockProdEquiv 2 2).symm 0).2 = 0 := by
        rw [Fin.ext_iff, blockProdEquiv_symm_snd_val]; decide
      have hb2L : ((blockProdEquiv 2 2).symm 0).1 = 0 := by
        rw [Fin.ext_iff, blockProdEquiv_symm_fst_val]; decide
      rw [hs0, hb1L, hb2L]
      simp [L, R, Matrix.givensFinTwo_def]
    rw [h00]
    norm_num
  exact ⟨σ, A, hAorth, hAGS, hA02, hA00⟩

end Witness

end Papers.arxiv_2406_10019
