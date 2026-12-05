module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Keegan, Elizabeth Newman,
   "Projected tensor-tensor products for efficient computation of optimal multiway data
   representations", arXiv:2409.19402, https://arxiv.org/abs/2409.19402, DOI:
   https://doi.org/10.1016/j.laa.2025.09.018. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19402.ProjectedSVD

/-!
# Projected `⋆_{Q^H}'`-Rank, Eckart–Young Optimality, and Mode-3 Projection Error

Formalization of `⋆_{Q^H}'`-rank, `⋆_{Q^H}'`-Eckart–Young optimality, mode-`3` SVD projection
error minimization, and the `2 × 2` Haar wavelet counterexample of Section 4.0 of Keegan–Newman
(`arXiv:2409.19402`), proved under standard Lean axioms:
1. **Projected and transform-domain tensor ranks**: `projRank`, `mRank`, `svdTubeRank`,
   `pos_tensorFrobNorm_tubeFiber_iff_lt_projRank`, `svdTubeRank_eq_projRank`,
   `projRank_firstRowsMat_le_mRank`, and `svdTubeRank_le_of_isOrderedProjSVD`.
2. **Complex Errata 3a–3b disproofs**: `exists_isProjSVD_not_eckartYoung_and_rank_ne` and
   `svdTubeRank_literal_n3_ne_projRank`.
3. **Projected `⋆_{Q^H}'`-Eckart–Young optimality and mode-`3` projection error**:
   `projRank_projProd_conjTranspose_le`, `projRank_projTruncatedSVD_le`,
   `exists_projProd_conjTranspose_of_projRank_le`, `exists_projProd_conjTranspose_iff`,
   `projTruncatedSVD_is_min`, `projTruncatedSVD_le_of_projRank_le`,
   `tensorFrobNorm_sub_projTruncatedSVD_sq_min`, `tensorFrobNorm_sub_projTruncatedSVD_sq`,
   `tensorFrobNorm_sub_projTruncatedSVD_sq_mode3SVD`, `mode3SVD_maximizes_proj_norm`, and
   `mode3SVD_minimizes_projection_error`.
4. **Haar wavelet counterexample**: `haar2Mat` and
   `exists_haar2_projSVD_error_lt_mode3SVD_error`.

## Main declarations

- `Papers.arxiv_2409_19402.projRank`, `Papers.arxiv_2409_19402.mRank`,
  `Papers.arxiv_2409_19402.svdTubeRank`,
  `Papers.arxiv_2409_19402.pos_tensorFrobNorm_tubeFiber_iff_lt_projRank`,
  `Papers.arxiv_2409_19402.svdTubeRank_eq_projRank`,
  `Papers.arxiv_2409_19402.projRank_firstRowsMat_le_mRank`,
  `Papers.arxiv_2409_19402.svdTubeRank_le_of_isOrderedProjSVD`.
- `Papers.arxiv_2409_19402.exists_isProjSVD_not_eckartYoung_and_rank_ne`,
  `Papers.arxiv_2409_19402.svdTubeRank_literal_n3_ne_projRank`.
- `Papers.arxiv_2409_19402.projRank_projProd_conjTranspose_le`,
  `Papers.arxiv_2409_19402.projRank_projTruncatedSVD_le`,
  `Papers.arxiv_2409_19402.exists_projProd_conjTranspose_of_projRank_le`,
  `Papers.arxiv_2409_19402.exists_projProd_conjTranspose_iff`,
  `Papers.arxiv_2409_19402.projTruncatedSVD_is_min`,
  `Papers.arxiv_2409_19402.projTruncatedSVD_le_of_projRank_le`,
  `Papers.arxiv_2409_19402.tensorFrobNorm_sub_projTruncatedSVD_sq_min`,
  `Papers.arxiv_2409_19402.tensorFrobNorm_sub_projTruncatedSVD_sq`,
  `Papers.arxiv_2409_19402.tensorFrobNorm_sub_projTruncatedSVD_sq_mode3SVD`,
  `Papers.arxiv_2409_19402.mode3SVD_maximizes_proj_norm`,
  `Papers.arxiv_2409_19402.mode3SVD_minimizes_projection_error`,
  `Papers.arxiv_2409_19402.haar2Mat`,
  `Papers.arxiv_2409_19402.exists_haar2_projSVD_error_lt_mode3SVD_error`.

## Source correspondence

- `04_eckart_young.tex`, `\label{def:starMRank}`:
  `projRank`, `mRank`, `svdTubeRank`, `svdTubeRank_eq_projRank`.
- `04_eckart_young.tex`, `\label{thm:trank}`:
  `projRank_firstRowsMat_le_mRank`, `svdTubeRank_le_of_isOrderedProjSVD`.
- `04_eckart_young.tex`, `\label{thm:projEckartYoung}`:
  `exists_projProd_conjTranspose_of_projRank_le`, `projTruncatedSVD_is_min`,
  `projTruncatedSVD_le_of_projRank_le`, `tensorFrobNorm_sub_projTruncatedSVD_sq_min`,
  `tensorFrobNorm_sub_projTruncatedSVD_sq`.
- `04_eckart_young.tex`, `\label{cor:projEckartYoungZ}`:
  `tensorFrobNorm_sub_projTruncatedSVD_sq_mode3SVD`.
- `04_eckart_young.tex`, `\label{thm:projection_error}`:
  `mode3SVD_maximizes_proj_norm`, `mode3SVD_minimizes_projection_error`.
- `04_eckart_young.tex`, `\label{exam:tsvdmq_error_counter}`:
  `haar2Mat`, `exists_haar2_projSVD_error_lt_mode3SVD_error`.

## Formalization Notes

- **Erratum 3a (`04_eckart_young.tex:7–17`)**: Literal `IsProjSVD`
  only orders global tube norms `‖S_{j,j,:}‖_F` and allows unordered or complex entries on
  individual transform slices `(S ×₃ Qᴴ)_{:,:,i}`, invalidating both the slice-rank identity and
  `\label{thm:projEckartYoung}` truncation optimality over `ℂ` (`n = 2` disproof in
  `exists_isProjSVD_not_eckartYoung_and_rank_ne`; repaired via `IsOrderedProjSVD`).
- **Erratum 3b (`04_eckart_young.tex:49–55`)**: Equation (52) indexes
  diagonal tubes over `i = 1, …, n₃` instead of `i = 1, …, \min(n₁, n₂)`, undercounting
  `projRank Q A` when `n₃ < \min(n₁, n₂)` (`3 × 3 × 2` complex disproof in
  `svdTubeRank_literal_n3_ne_projRank`; repaired in `svdTubeRank`).
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix

/-! ### 1. `⋆_{Q^H}'`-Rank, `⋆_M`-Rank, and Rank Monotonicity -/

section ProjRank

variable {n₁ n₂ n₃ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Transform-domain `⋆_{Q^H}'`-rank `\max_{i < p} \mathrm{rank}((A ×₃ Qᴴ)_{:,:,i})`. -/
noncomputable def projRank (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) : ℕ :=
  Finset.univ.sup fun i : Fin p ↦ (frontalSlice (mode3Prod A Qᴴ) i).rank
theorem projRank_def (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    projRank Q A = Finset.univ.sup fun i : Fin p ↦ (frontalSlice (mode3Prod A Qᴴ) i).rank := by
  rfl

/-- Transform-domain `⋆_M`-rank `\max_{i < n₃} \mathrm{rank}((A ×₃ M)_{:,:,i})`. -/
noncomputable def mRank (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) : ℕ :=
  projRank Mᴴ A
theorem mRank_def (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    mRank M A = projRank Mᴴ A := by rfl

/-- Number of nonzero diagonal singular tubes `‖S(j, j, :)‖_F > 0` for `j : Fin (min n₁ n₂)`. -/
noncomputable def svdTubeRank (S : Tensor3 n₁ n₂ n₃ 𝕜) : ℕ :=
  (Finset.univ.filter fun j : Fin (min n₁ n₂) ↦
    0 < tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
      (Fin.castLE (min_le_right n₁ n₂) j))).card
theorem svdTubeRank_def (S : Tensor3 n₁ n₂ n₃ 𝕜) :
    svdTubeRank S =
      (Finset.univ.filter fun j : Fin (min n₁ n₂) ↦
        0 < tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
          (Fin.castLE (min_le_right n₁ n₂) j))).card := by rfl

/-- `projRank Q A` is bounded above by `min n₁ n₂`. -/
theorem projRank_le_min (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    projRank Q A ≤ min n₁ n₂ :=
  Finset.sup_le fun i _ ↦
    le_min (Matrix.rank_le_height (frontalSlice (mode3Prod A Qᴴ) i))
      (Matrix.rank_le_width (frontalSlice (mode3Prod A Qᴴ) i))

/-- Under `Q ∈ stiefelSet n₃ p 𝕜` and `IsOrderedProjSVD Q A U S V`, the `j`-th diagonal singular
tube of `S` has positive Frobenius norm if and only if `j.1 < projRank Q A`. -/
theorem pos_tensorFrobNorm_tubeFiber_iff_lt_projRank
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜)
    {A : Tensor3 n₁ n₂ n₃ 𝕜} {U : Tensor3 n₁ n₁ n₃ 𝕜}
    {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (j : Fin (min n₁ n₂)) :
    0 < tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
        (Fin.castLE (min_le_right n₁ n₂) j)) ↔ j.1 < projRank Q A := by
  have hsq := tensorFrobNorm_tubeFiber_sq_of_slicewise_isMatrixSVD hQ
    hSVD.mode3Prod_proj_eq (hSVD.isMatrixSVD_frontalSlice hQ) j
  have hpos_iff : 0 < tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
      (Fin.castLE (min_le_right n₁ n₂) j)) ↔
      tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
        (Fin.castLE (min_le_right n₁ n₂) j)) ^ 2 ≠ 0 :=
    ⟨fun h ↦ pow_ne_zero 2 h.ne', fun h ↦
      lt_of_le_of_ne (tensorFrobNorm_nonneg _)
        (Ne.symm fun h0 ↦ h (by rw [h0, zero_pow two_ne_zero]))⟩
  rw [hpos_iff, hsq, ne_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  push Not
  rw [projRank_def, Finset.lt_sup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi_mem, hne⟩
    refine ⟨i, hi_mem, ?_⟩
    let L := toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)
    have hσ_ne : L.singularValues j.1 ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_pow two_ne_zero])
    by_contra hnot
    have hge : Module.finrank 𝕜 (LinearMap.range L) ≤ j.1 := by
      rw [← rank_eq_finrank_range_toEuclideanLin]; exact not_lt.mp hnot
    exact hσ_ne (L.singularValues_eq_zero_iff_le_finrank_range.mpr hge)
  · rintro ⟨i, hi_mem, hlt⟩
    let L := toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)
    refine ⟨i, hi_mem, pow_ne_zero 2 fun h0 ↦ ?_⟩
    have hle := L.singularValues_eq_zero_iff_le_finrank_range.mp h0
    rw [← rank_eq_finrank_range_toEuclideanLin] at hle
    exact (not_le_of_gt hlt) hle

/-- For `Q ∈ stiefelSet n₃ p 𝕜` and any ordered `⋆_{Q^H}'`-SVD `IsOrderedProjSVD Q A U S V`, the
number of nonzero diagonal singular tubes `svdTubeRank S` equals `projRank Q A`. -/
theorem svdTubeRank_eq_projRank {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) :
    svdTubeRank S = projRank Q A := by
  rw [svdTubeRank_def]
  have hfilt : (Finset.univ.filter fun j : Fin (min n₁ n₂) ↦
      0 < tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
        (Fin.castLE (min_le_right n₁ n₂) j))) =
      Finset.univ.filter (fun j : Fin (min n₁ n₂) ↦ (j : ℕ) < projRank Q A) := by
    ext j; simp [pos_tensorFrobNorm_tubeFiber_iff_lt_projRank hQ hSVD j]
  rw [hfilt, Fin.card_filter_val_lt]
  exact min_eq_right (projRank_le_min Q A)

/-- Transform-rank inequality `projRank (firstRowsMat M hp)ᴴ A ≤ mRank M A`. -/
theorem projRank_firstRowsMat_le_mRank (M : Matrix (Fin n₃) (Fin n₃) 𝕜) (hp : p ≤ n₃)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    projRank (firstRowsMat M hp)ᴴ A ≤ mRank M A := by
  rw [projRank_def, mRank_def, projRank_def, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [frontalSlice_mode3Prod_firstRowsMat]
  exact Finset.le_sup (f := fun l : Fin n₃ ↦ (frontalSlice (mode3Prod A M) l).rank)
    (Finset.mem_univ (Fin.castLE hp i))

/-- Singular-tube-rank inequality `svdTubeRank S_Q ≤ svdTubeRank S_M` for `M ∈ stiefelSet n₃ n₃ 𝕜`
and `Q = (firstRowsMat M hp)ᴴ`. -/
theorem svdTubeRank_le_of_isOrderedProjSVD {M : Matrix (Fin n₃) (Fin n₃) 𝕜}
    (hM : M ∈ stiefelSet n₃ n₃ 𝕜) (hp : p ≤ n₃) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U_Q : Tensor3 n₁ n₁ n₃ 𝕜} {S_Q : Tensor3 n₁ n₂ n₃ 𝕜} {V_Q : Tensor3 n₂ n₂ n₃ 𝕜}
    {U_M : Tensor3 n₁ n₁ n₃ 𝕜} {S_M : Tensor3 n₁ n₂ n₃ 𝕜} {V_M : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD_Q : IsOrderedProjSVD (firstRowsMat M hp)ᴴ A U_Q S_Q V_Q)
    (hSVD_M : IsOrderedProjSVD Mᴴ A U_M S_M V_M) :
    svdTubeRank S_Q ≤ svdTubeRank S_M := by
  have hQ : (firstRowsMat M hp)ᴴ ∈ stiefelSet n₃ p 𝕜 :=
    conjTranspose_firstRowsMat_mem_stiefelSet hM hp
  have hMH : Mᴴ ∈ stiefelSet n₃ n₃ 𝕜 := by
    rw [mem_stiefelSet_iff, conjTranspose_conjTranspose]
    exact mul_conjTranspose_self_of_mem_stiefelSet_self hM
  rw [svdTubeRank_eq_projRank hQ hSVD_Q, svdTubeRank_eq_projRank hMH hSVD_M, ← mRank_def]
  exact projRank_firstRowsMat_le_mRank M hp A

end ProjRank

/-! ### 2. Complex Counterexamples to Unordered `IsProjSVD` and Mode-3 Tube-Rank Indexing -/

section ErrataDisproofs

private lemma isMatrixSVD_one {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    IsMatrixSVD (1 : Matrix (Fin m) (Fin m) 𝕜) 1 1 1 := by
  have hIm : (1 : Matrix (Fin m) (Fin m) 𝕜) ∈ stiefelSet m m 𝕜 := by simp [mem_stiefelSet_iff]
  refine isMatrixSVD_of_stiefel_diag hIm hIm (by simp)
    (fun i j hij ↦ Matrix.one_apply_ne (fun h ↦ hij (congrArg Fin.val h)))
    (d := fun _ ↦ 1) (fun _ ↦ by norm_num) (fun _ _ _ ↦ le_refl 1) (fun j ↦ ?_)
  have hcast : Fin.castLE (min_le_left m m) j = Fin.castLE (min_le_right m m) j := rfl
  rw [hcast, Matrix.one_apply_eq]; simp

private lemma rank_single_entry_two {𝕜 : Type*} [RCLike 𝕜] {M : Matrix (Fin 2) (Fin 2) 𝕜}
    (i₀ : Fin 2) {c : 𝕜} (hc : c ≠ 0)
    (hM : ∀ i j : Fin 2, M i j = if i = i₀ ∧ j = i₀ then c else 0) :
    M.rank = 1 := by
  refine le_antisymm ?_ ?_
  · have hfac : M =
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = i₀ then c else 0) *
          (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = i₀ then (1 : 𝕜) else 0) := by
      ext i j; rw [hM i j, Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> fin_cases i₀ <;> simp
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · rw [rank_eq_finrank_range_toEuclideanLin]
    refine Nat.pos_of_ne_zero fun h0 ↦ hc ?_
    have h0lin : toEuclideanLin M = toEuclideanLin 0 := by
      rw [map_zero]; exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
    simpa [hM i₀ i₀] using congrArg (fun X ↦ X i₀ i₀) (toEuclideanLin.injective h0lin)

/-- Disproof of sufficiency of unordered `IsProjSVD` for rank equality and truncation optimality:
there exist `Q = 1 ∈ stiefelSet 2 2 ℂ`, `2 × 2 × 2` complex tensors `A, U, S, V` satisfying
`IsProjSVD Q A U S V`, and `X, Y : Tensor3 2 1 2 ℂ` such that `projRank Q A = 1`,
`svdTubeRank S = 2 ≠ projRank Q A`, and for `k = 1 ≤ projRank Q A` the truncated approximant
`projTruncatedSVD Q U S V` has Frobenius error `1 > 0` while `projProd Q X (projConjTranspose Q Y)`
achieves Frobenius error `0`. -/
theorem exists_isProjSVD_not_eckartYoung_and_rank_ne :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℂ) (A U S V : Tensor3 2 2 2 ℂ)
      (X Y : Tensor3 2 1 2 ℂ),
      Q ∈ stiefelSet 2 2 ℂ ∧ IsProjSVD Q A U S V ∧
        projRank Q A = 1 ∧ svdTubeRank S = 2 ∧ svdTubeRank S ≠ projRank Q A ∧
        tensorFrobNorm (A - projProd Q X (projConjTranspose Q Y)) = 0 ∧
        tensorFrobNorm (A - projTruncatedSVD Q U S V (by decide : 1 ≤ min 2 2)) = 1 ∧
        tensorFrobNorm (A - projProd Q X (projConjTranspose Q Y)) <
          tensorFrobNorm (A - projTruncatedSVD Q U S V (by decide : 1 ≤ min 2 2)) := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hQ : Q ∈ stiefelSet 2 2 ℂ := by simp [Q, mem_stiefelSet_iff]
  let A : Tensor3 2 2 2 ℂ := fun i j l ↦
    if i = 0 ∧ j = 0 ∧ l = 0 then 2 else if i = 1 ∧ j = 1 ∧ l = 1 then 1 else 0
  let U : Tensor3 2 2 2 ℂ := projIdentity Q 2
  let X : Tensor3 2 1 2 ℂ := fun i _ l ↦
    if i = 0 ∧ l = 0 then 2 else if i = 1 ∧ l = 1 then 1 else 0
  let Y : Tensor3 2 1 2 ℂ := fun j _ l ↦
    if j = 0 ∧ l = 0 then 1 else if j = 1 ∧ l = 1 then 1 else 0
  have htube0 : tensorFrobNorm (tubeFiber A 0 0) = 2 := by
    refine (sq_eq_sq₀ (tensorFrobNorm_nonneg _) (by norm_num)).mp ?_
    rw [tensorFrobNorm_tubeFiber_sq, Fin.sum_univ_two]; norm_num [A]
  have htube1 : tensorFrobNorm (tubeFiber A 1 1) = 1 := by
    refine (sq_eq_sq₀ (tensorFrobNorm_nonneg _) (by norm_num)).mp ?_
    rw [tensorFrobNorm_tubeFiber_sq, Fin.sum_univ_two]; norm_num [A]
  have hSVD : IsProjSVD Q A U A U := by
    rw [isProjSVD_iff]
    refine ⟨?_, isProjUnitary_projIdentity hQ 2, isProjUnitary_projIdentity hQ 2, ?_, ?_⟩
    · rw [projConjTranspose_projIdentity hQ 2, projProd_projIdentity_left hQ A,
        projProd_projIdentity_right hQ, mode3Prod_mode3Prod]; simp [Q]
    · rw [isFacewiseDiag_iff]; intro i j hij; funext u w l
      fin_cases i <;> fin_cases j <;> simp_all [A]
    · intro j₁ j₂ hj₁₂; fin_cases j₁ <;> fin_cases j₂
      · exact le_refl _
      · change tensorFrobNorm (tubeFiber A 1 1) ≤ tensorFrobNorm (tubeFiber A 0 0)
        linarith [htube0, htube1]
      · exact absurd hj₁₂ (by decide)
      · exact le_refl _
  have hrank0 : (frontalSlice A 0).rank = 1 :=
    rank_single_entry_two 0 (by norm_num : (2 : ℂ) ≠ 0) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [A]
  have hrank1 : (frontalSlice A 1).rank = 1 :=
    rank_single_entry_two 1 (by norm_num : (1 : ℂ) ≠ 0) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [A]
  have hprojRank : projRank Q A = 1 := by
    rw [projRank_def]; simp only [Q, conjTranspose_one, mode3Prod_one]
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.sup_insert, Finset.sup_singleton, hrank0, hrank1, max_self]
  have hsvdRank : svdTubeRank A = 2 := by
    rw [svdTubeRank_def]
    have hfilt : (Finset.univ.filter fun j : Fin (min 2 2) ↦
        0 < tensorFrobNorm (tubeFiber A (Fin.castLE (min_le_left 2 2) j)
          (Fin.castLE (min_le_right 2 2) j))) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      fin_cases j
      · change 0 < tensorFrobNorm (tubeFiber A 0 0); linarith [htube0]
      · change 0 < tensorFrobNorm (tubeFiber A 1 1); linarith [htube1]
    rw [hfilt]; decide
  have hXY : projProd Q X (projConjTranspose Q Y) = A := by
    rw [projProd_def, projConjTranspose_def]; simp only [Q, conjTranspose_one, mode3Prod_one]
    refine eq_of_frontalSlice_eq fun l ↦ ?_
    rw [frontalSlice_facewiseProd, frontalSlice_facewiseConjTranspose]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [A, X, Y]
  have herr_XY : tensorFrobNorm (A - projProd Q X (projConjTranspose Q Y)) = 0 := by
    rw [hXY, sub_self, tensorFrobNorm_zero]
  have herr_trunc :
      tensorFrobNorm (A - projTruncatedSVD Q U A U (by decide : 1 ≤ min 2 2)) = 1 := by
    refine (sq_eq_sq₀ (tensorFrobNorm_nonneg _) (by norm_num)).mp ?_
    have htrunc_eq : projTruncatedSVD Q U A U (by decide : 1 ≤ min 2 2) =
        fun i j l ↦ if i = 0 ∧ j = 0 ∧ l = 0 then 2 else 0 := by
      rw [projTruncatedSVD_eq_mode3Prod_transform hQ]
      have hUl (l : Fin 2) : frontalSlice (mode3Prod U Qᴴ) l = 1 :=
        frontalSlice_mode3Prod_projIdentity hQ 2 l
      simp_rw [hUl]; simp only [Q, conjTranspose_one, mode3Prod_one]
      refine eq_of_frontalSlice_eq fun l ↦ ?_
      rw [frontalSlice_ofFrontalSlices]; ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases l <;> fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.one_apply, takeColsMat_apply, takeTopLeftMat_apply]
    rw [htrunc_eq, tensorFrobNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Pi.sub_apply]; norm_num [A]
  exact ⟨Q, A, U, A, U, X, Y, hQ, hSVD, hprojRank, hsvdRank, by omega,
    herr_XY, herr_trunc, by linarith⟩

/-- Disproof of indexing diagonal singular tubes only up to `n₃` when `n₃ < min n₁ n₂`: on
`3 × 3 × 2` complex tensors (`2 < min 3 3 = 3`), `Q = 1 ∈ stiefelSet 2 2 ℂ` and
`A = projIdentity Q 3` satisfy `IsOrderedProjSVD Q A A A A` and `projRank Q A = 3`, while only
`2` diagonal singular tubes lie in `Fin 2`. -/
theorem svdTubeRank_literal_n3_ne_projRank :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℂ) (A U S V : Tensor3 3 3 2 ℂ),
      Q ∈ stiefelSet 2 2 ℂ ∧ IsOrderedProjSVD Q A U S V ∧
        (Finset.univ.filter fun i : Fin 2 ↦
          0 < tensorFrobNorm (tubeFiber S (Fin.castLE (by decide : 2 ≤ 3) i)
            (Fin.castLE (by decide : 2 ≤ 3) i))).card = 2 ∧
        projRank Q A = 3 ∧
        (Finset.univ.filter fun i : Fin 2 ↦
          0 < tensorFrobNorm (tubeFiber S (Fin.castLE (by decide : 2 ≤ 3) i)
            (Fin.castLE (by decide : 2 ≤ 3) i))).card ≠ projRank Q A := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hQ : Q ∈ stiefelSet 2 2 ℂ := by simp [Q, mem_stiefelSet_iff]
  let A : Tensor3 3 3 2 ℂ := projIdentity Q 3
  have hSVD : IsOrderedProjSVD Q A A A A :=
    (isOrderedProjSVD_iff_slicewise_isMatrixSVD hQ).mpr ⟨by simp [Q], fun i ↦ by
      rw [frontalSlice_mode3Prod_projIdentity hQ 3 i]; exact isMatrixSVD_one 3⟩
  have htube_pos (j : Fin 3) : 0 < tensorFrobNorm (tubeFiber A j j) := by
    have hjj (l : Fin 2) : A j j l = 1 := by
      simpa [Q] using congrArg (fun M ↦ M j j) (frontalSlice_mode3Prod_projIdentity hQ 3 l)
    have hsq : tensorFrobNorm (tubeFiber A j j) ^ 2 = 2 := by
      rw [tensorFrobNorm_tubeFiber_sq, Fin.sum_univ_two, hjj 0, hjj 1]; norm_num
    nlinarith [tensorFrobNorm_nonneg (tubeFiber A j j)]
  have hcard2 : (Finset.univ.filter fun i : Fin 2 ↦
      0 < tensorFrobNorm (tubeFiber A (Fin.castLE (by decide : 2 ≤ 3) i)
        (Fin.castLE (by decide : 2 ≤ 3) i))).card = 2 := by
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
        0 < tensorFrobNorm (tubeFiber A (Fin.castLE (by decide : 2 ≤ 3) i)
          (Fin.castLE (by decide : 2 ≤ 3) i))) = Finset.univ := by
      ext i; simp [htube_pos (Fin.castLE (by decide : 2 ≤ 3) i)]
    rw [hfilt]; decide
  have hrank3 : projRank Q A = 3 := by
    rw [← svdTubeRank_eq_projRank hQ hSVD, svdTubeRank_def]
    have hfilt : (Finset.univ.filter fun j : Fin (min 3 3) ↦
        0 < tensorFrobNorm (tubeFiber A (Fin.castLE (min_le_left 3 3) j)
          (Fin.castLE (min_le_right 3 3) j))) = Finset.univ := by
      ext j; simp [htube_pos]
    rw [hfilt]; decide
  exact ⟨Q, A, A, A, A, hQ, hSVD, hcard2, hrank3, by omega⟩

end ErrataDisproofs

/-! ### 3. `⋆_{Q^H}'`-Eckart–Young Optimality and Mode-3 Projection Error -/

section ProjEckartYoung

variable {n₁ n₂ n₃ p k : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Any factored product `projProd Q X (projConjTranspose Q Y)` with `X : Tensor3 n₁ k n₃ 𝕜` and
`Y : Tensor3 n₂ k n₃ 𝕜` has `⋆_{Q^H}'`-rank at most `k`. -/
theorem projRank_projProd_conjTranspose_le {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (X : Tensor3 n₁ k n₃ 𝕜) (Y : Tensor3 n₂ k n₃ 𝕜) :
    projRank Q (projProd Q X (projConjTranspose Q Y)) ≤ k := by
  rw [projRank_def]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [mode3Prod_projProd_conjTranspose hQ, frontalSlice_facewiseProd,
    frontalSlice_mode3Prod_projConjTranspose hQ]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- The rank-`k` truncated `⋆_{Q^H}'`-SVD approximant `projTruncatedSVD Q U S V hk` has
`⋆_{Q^H}'`-rank at most `k`. -/
theorem projRank_projTruncatedSVD_le {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (U : Tensor3 n₁ n₁ n₃ 𝕜) (S : Tensor3 n₁ n₂ n₃ 𝕜)
    (V : Tensor3 n₂ n₂ n₃ 𝕜) (hk : k ≤ min n₁ n₂) :
    projRank Q (projTruncatedSVD Q U S V hk) ≤ k := by
  rw [projTruncatedSVD_def]
  exact projRank_projProd_conjTranspose_le hQ _ _

/-- Every tensor `B` with `mode3Prod B (1 - Q * Qᴴ) = 0` and `projRank Q B ≤ k` factors as
`projProd Q X (projConjTranspose Q Y)` for `X : Tensor3 n₁ k n₃ 𝕜` and `Y : Tensor3 n₂ k n₃ 𝕜`. -/
theorem exists_projProd_conjTranspose_of_projRank_le {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {B : Tensor3 n₁ n₂ n₃ 𝕜}
    (hB_orth : mode3Prod B (1 - Q * Qᴴ) = 0) (hB_rank : projRank Q B ≤ k) :
    ∃ (X : Tensor3 n₁ k n₃ 𝕜) (Y : Tensor3 n₂ k n₃ 𝕜),
      B = projProd Q X (projConjTranspose Q Y) := by
  have hslice_rank (i : Fin p) : (frontalSlice (mode3Prod B Qᴴ) i).rank ≤ k :=
    (Finset.le_sup (f := fun l : Fin p ↦ (frontalSlice (mode3Prod B Qᴴ) l).rank)
      (Finset.mem_univ i)).trans hB_rank
  have hEx := fun i : Fin p ↦ exists_factor_mul_conjTranspose_of_rank_le (hslice_rank i)
  let Xhat : Fin p → Matrix (Fin n₁) (Fin k) 𝕜 := fun i ↦ (hEx i).choose
  let Yhat : Fin p → Matrix (Fin n₂) (Fin k) 𝕜 := fun i ↦ (hEx i).choose_spec.choose
  let X : Tensor3 n₁ k n₃ 𝕜 := mode3Prod (ofFrontalSlices Xhat) Q
  let Y : Tensor3 n₂ k n₃ 𝕜 := mode3Prod (ofFrontalSlices Yhat) Q
  refine ⟨X, Y, ?_⟩
  have hB_proj : B = mode3Prod (mode3Prod B Qᴴ) Q := by
    have hsplit : B = mode3Prod B (Q * Qᴴ) + mode3Prod B (1 - Q * Qᴴ) := by
      rw [← mode3Prod_add_right, add_sub_cancel, mode3Prod_one]
    conv_lhs => rw [hsplit]
    rw [hB_orth, add_zero, ← mode3Prod_conjTranspose_mode3Prod]
  have hXQ : mode3Prod X Qᴴ = ofFrontalSlices Xhat := by
    dsimp only [X]
    rw [mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
  have hYQ : mode3Prod Y Qᴴ = ofFrontalSlices Yhat := by
    dsimp only [Y]
    rw [mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
  rw [hB_proj, projProd_def]
  congr 1
  refine eq_of_frontalSlice_eq fun i ↦ ?_
  rw [frontalSlice_facewiseProd, frontalSlice_mode3Prod_projConjTranspose hQ, hXQ, hYQ,
    frontalSlice_ofFrontalSlices, frontalSlice_ofFrontalSlices, (hEx i).choose_spec.choose_spec]

/-- Exact characterization of the rank-`k` projected factorization class `\mathcal{B}_k'`:
`B` is of the form `projProd Q X (projConjTranspose Q Y)` for `X : Tensor3 n₁ k n₃ 𝕜` and
`Y : Tensor3 n₂ k n₃ 𝕜` if and only if `mode3Prod B (1 - Q * Qᴴ) = 0` and `projRank Q B ≤ k`. -/
theorem exists_projProd_conjTranspose_iff {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {B : Tensor3 n₁ n₂ n₃ 𝕜} :
    (∃ (X : Tensor3 n₁ k n₃ 𝕜) (Y : Tensor3 n₂ k n₃ 𝕜),
      B = projProd Q X (projConjTranspose Q Y)) ↔
      mode3Prod B (1 - Q * Qᴴ) = 0 ∧ projRank Q B ≤ k := by
  refine ⟨?_, fun ⟨hB_orth, hB_rank⟩ ↦
    exists_projProd_conjTranspose_of_projRank_le hQ hB_orth hB_rank⟩
  rintro ⟨X, Y, rfl⟩
  exact ⟨mode3Prod_projProd_orth_eq_zero hQ X (projConjTranspose Q Y),
    projRank_projProd_conjTranspose_le hQ X Y⟩

/-- `⋆_{Q^H}'`-Eckart–Young optimality: `projTruncatedSVD Q U S V hk` minimizes
`tensorFrobNorm (A - B)` over all `B = projProd Q X (projConjTranspose Q Y)`. -/
theorem projTruncatedSVD_is_min {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (hk : k ≤ min n₁ n₂)
    (X : Tensor3 n₁ k n₃ 𝕜) (Y : Tensor3 n₂ k n₃ 𝕜) :
    tensorFrobNorm (A - projTruncatedSVD Q U S V hk) ≤
      tensorFrobNorm (A - projProd Q X (projConjTranspose Q Y)) := by
  refine (pow_le_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)
    two_ne_zero).mp ?_
  rw [tensorFrobNorm_sub_sq_of_mode3Prod_orth_eq_zero hQ A
      (mode3Prod_projTruncatedSVD_orth_eq_zero hQ U S V hk),
    tensorFrobNorm_sub_sq_of_mode3Prod_orth_eq_zero hQ A
      (mode3Prod_projProd_orth_eq_zero hQ X (projConjTranspose Q Y))]
  have hsum : tensorFrobNorm (mode3Prod A Qᴴ - mode3Prod (projTruncatedSVD Q U S V hk) Qᴴ) ^ 2 ≤
      tensorFrobNorm
        (mode3Prod A Qᴴ - mode3Prod (projProd Q X (projConjTranspose Q Y)) Qᴴ) ^ 2 := by
    rw [tensorFrobNorm_sq_eq_sum_frontalSlice, tensorFrobNorm_sq_eq_sum_frontalSlice]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [frontalSlice_sub, frontalSlice_sub, frontalSlice_mode3Prod_projTruncatedSVD hQ,
      matrixFrobNorm_sub_takeCols_svd_sq (hSVD.isMatrixSVD_frontalSlice hQ i) hk,
      mode3Prod_projProd_conjTranspose hQ, frontalSlice_facewiseProd,
      frontalSlice_mode3Prod_projConjTranspose hQ]
    exact sum_Ico_sq_singularValues_le_matrixFrobNorm_sub_sq_of_rank_le _
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _))
  linarith

/-- Optimality of `projTruncatedSVD` over `B` on `\mathrm{col}(Q)` with `projRank Q B ≤ k`. -/
theorem projTruncatedSVD_le_of_projRank_le {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A B : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (hk : k ≤ min n₁ n₂)
    (hB_orth : mode3Prod B (1 - Q * Qᴴ) = 0) (hB_rank : projRank Q B ≤ k) :
    tensorFrobNorm (A - projTruncatedSVD Q U S V hk) ≤ tensorFrobNorm (A - B) := by
  obtain ⟨X, Y, rfl⟩ := exists_projProd_conjTranspose_of_projRank_le hQ hB_orth hB_rank
  exact projTruncatedSVD_is_min hQ hSVD hk X Y

/-- Squared error of `projTruncatedSVD` summed over `Fin (min n₁ n₂)`. -/
theorem tensorFrobNorm_sub_projTruncatedSVD_sq_min {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (hk : k ≤ min n₁ n₂) :
    tensorFrobNorm (A - projTruncatedSVD Q U S V hk) ^ 2 =
      (∑ j : Fin (min n₁ n₂) with k ≤ j.1,
        tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
          (Fin.castLE (min_le_right n₁ n₂) j)) ^ 2) +
      tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) ^ 2 := by
  rw [tensorFrobNorm_sub_sq_of_mode3Prod_orth_eq_zero hQ A
    (mode3Prod_projTruncatedSVD_orth_eq_zero hQ U S V hk)]
  congr 1; rw [tensorFrobNorm_sq_eq_sum_frontalSlice]
  have hslice (i : Fin p) :
      matrixFrobNorm (frontalSlice (mode3Prod A Qᴴ - mode3Prod (projTruncatedSVD Q U S V hk) Qᴴ)
          i) ^ 2 =
        ∑ j : Fin (min n₁ n₂) with k ≤ j.1,
          ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2 := by
    rw [frontalSlice_sub, frontalSlice_mode3Prod_projTruncatedSVD hQ]
    exact matrixFrobNorm_sub_takeCols_svd_sq (hSVD.isMatrixSVD_frontalSlice hQ i) hk
  simp_rw [hslice]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ (tensorFrobNorm_tubeFiber_sq_of_slicewise_isMatrixSVD hQ
    hSVD.mode3Prod_proj_eq (hSVD.isMatrixSVD_frontalSlice hQ) j).symm

/-- Exact `⋆_{Q^H}'`-Eckart–Young squared approximation error summed up to `projRank Q A`. -/
theorem tensorFrobNorm_sub_projTruncatedSVD_sq {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (hk : k ≤ min n₁ n₂) :
    tensorFrobNorm (A - projTruncatedSVD Q U S V hk) ^ 2 =
      (∑ j : Fin (projRank Q A) with k ≤ j.1,
        tensorFrobNorm (tubeFiber S
          (Fin.castLE ((projRank_le_min Q A).trans (min_le_left n₁ n₂)) j)
          (Fin.castLE ((projRank_le_min Q A).trans (min_le_right n₁ n₂)) j)) ^ 2) +
      tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) ^ 2 := by
  rw [tensorFrobNorm_sub_projTruncatedSVD_sq_min hQ hSVD hk]; congr 1; symm
  refine Finset.sum_bij_ne_zero
    (fun (j : Fin (projRank Q A)) _ _ ↦ Fin.castLE (projRank_le_min Q A) j)
    (fun j hj _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢; exact hj)
    (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective (projRank_le_min Q A) h)
    (fun j hj hne ↦ ?_) (fun _ _ _ ↦ rfl)
  have hpos : 0 < tensorFrobNorm (tubeFiber S (Fin.castLE (min_le_left n₁ n₂) j)
      (Fin.castLE (min_le_right n₁ n₂) j)) :=
    lt_of_le_of_ne (tensorFrobNorm_nonneg _)
      (Ne.symm fun h0 ↦ hne (by rw [h0, zero_pow two_ne_zero]))
  exact ⟨⟨j.1, (pos_tensorFrobNorm_tubeFiber_iff_lt_projRank hQ hSVD j).mp hpos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, hne, by ext; rfl⟩

/-- When `Q = takeColsMat U₃ hp` for `IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃`, the mode-`3`
projection error in `projTruncatedSVD` equals `∑_{j ≥ p} σ_j(A_{(3)}) ^ 2`. -/
theorem tensorFrobNorm_sub_projTruncatedSVD_sq_mode3SVD
    {A : Tensor3 n₁ n₂ n₃ 𝕜} {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜}
    {S₃ : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜}
    {V₃ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) 𝕜}
    (hSVD₃ : IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃) (hp : p ≤ n₃)
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD (takeColsMat U₃ hp) A U S V) (hk : k ≤ min n₁ n₂) :
    tensorFrobNorm (A - projTruncatedSVD (takeColsMat U₃ hp) U S V hk) ^ 2 =
      (∑ j : Fin (projRank (takeColsMat U₃ hp) A) with k ≤ j.1,
        tensorFrobNorm (tubeFiber S
          (Fin.castLE ((projRank_le_min (takeColsMat U₃ hp) A).trans (min_le_left n₁ n₂)) j)
          (Fin.castLE ((projRank_le_min (takeColsMat U₃ hp) A).trans (min_le_right n₁ n₂)) j)) ^
            2) +
      ∑ j : Fin n₃ with p ≤ j.1, ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2 := by
  have hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜 := (isMatrixSVD_iff.mp hSVD₃).1
  rw [tensorFrobNorm_sub_projTruncatedSVD_sq (takeColsMat_mem_stiefelSet hU₃ hp) hSVD hk,
    ← matrixFrobNorm_mode3Unfold (mode3Prod A (1 - takeColsMat U₃ hp * (takeColsMat U₃ hp)ᴴ)),
    mode3Unfold_mode3Prod, matrixFrobNorm_sub_takeCols_proj_sq hSVD₃ hp]

private lemma toEuclideanLin_mul_eq_comp {a b c : ℕ}
    (X : Matrix (Fin a) (Fin b) 𝕜) (Y : Matrix (Fin b) (Fin c) 𝕜) :
    toEuclideanLin (X * Y) = toEuclideanLin X ∘ₗ toEuclideanLin Y := by
  rw [toEuclideanLin_eq_toLin_orthonormal, toEuclideanLin_eq_toLin_orthonormal,
    toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul (EuclideanSpace.basisFun (Fin c) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin b) 𝕜).toBasis
      (EuclideanSpace.basisFun (Fin a) 𝕜).toBasis]

private lemma toEuclideanLin_one_eq_id (q : ℕ) :
    toEuclideanLin (1 : Matrix (Fin q) (Fin q) 𝕜) = LinearMap.id := by
  rw [toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_one (EuclideanSpace.basisFun (Fin q) 𝕜).toBasis]

/-- Leading `p` left singular vectors `takeColsMat U₃ hp` maximize `tensorFrobNorm (mode3Prod A Qᴴ)`
over `Q ∈ stiefelSet n₃ p 𝕜`. -/
theorem mode3SVD_maximizes_proj_norm {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} {S₃ : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜}
    {V₃ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) 𝕜}
    (hSVD₃ : IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃) (hp : p ≤ n₃)
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) :
    tensorFrobNorm (mode3Prod A Qᴴ) ≤ tensorFrobNorm (mode3Prod A (takeColsMat U₃ hp)ᴴ) := by
  refine (pow_le_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)
    two_ne_zero).mp ?_
  have hQ_contr : ∀ y : EuclideanSpace 𝕜 (Fin n₃), ‖toEuclideanLin Qᴴ y‖ ≤ 1 * ‖y‖ := fun y ↦ by
    set x : EuclideanSpace 𝕜 (Fin p) := toEuclideanLin Qᴴ y
    have hQx : ‖toEuclideanLin Q x‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← @inner_self_eq_norm_sq 𝕜, ← @inner_self_eq_norm_sq 𝕜,
        ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq_comp, mem_stiefelSet_iff.mp hQ,
        toEuclideanLin_one_eq_id, LinearMap.id_apply]
    have hcs : ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
      calc ‖x‖ ^ 2 = RCLike.re (inner 𝕜 (toEuclideanLin Qᴴ y) x) := by rw [@inner_self_eq_norm_sq 𝕜]
        _ = RCLike.re (inner 𝕜 y (toEuclideanLin Q x)) := by
              rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
        _ ≤ ‖inner 𝕜 y (toEuclideanLin Q x)‖ := RCLike.re_le_norm _
        _ ≤ ‖y‖ * ‖toEuclideanLin Q x‖ := norm_inner_le_norm y (toEuclideanLin Q x)
        _ = ‖y‖ * ‖x‖ := by rw [hQx]
    rw [one_mul]
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxpos
    · rw [← hx0]; exact norm_nonneg y
    · exact le_of_mul_le_mul_right (by simpa [sq] using hcs) hxpos
  have hle_sv (j : Fin p) :
      (toEuclideanLin (Qᴴ * mode3Unfold A)).singularValues j.1 ≤
        (toEuclideanLin (mode3Unfold A)).singularValues j.1 := by
    rw [toEuclideanLin_mul_eq_comp]
    simpa using LinearMap.singularValues_comp_le (toEuclideanLin Qᴴ)
      (toEuclideanLin (mode3Unfold A)) hQ_contr j.1
  have hQ_lhs : tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
      ∑ j : Fin p, ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2 := by
    rw [← matrixFrobNorm_mode3Unfold (mode3Prod A Qᴴ), mode3Unfold_mode3Prod,
      matrixFrobNorm_sq_eq_sum_singularValues_sq]
    exact Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ ((toEuclideanLin (Qᴴ * mode3Unfold A)).singularValues_nonneg j.1)
        (hle_sv j) 2
  let Q₀ : Matrix (Fin n₃) (Fin p) 𝕜 := takeColsMat U₃ hp
  have hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜 := (isMatrixSVD_iff.mp hSVD₃).1
  have hsplit := tensorFrobNorm_sq_eq_proj_add_orth (takeColsMat_mem_stiefelSet hU₃ hp) A
  rw [← matrixFrobNorm_mode3Unfold A, matrixFrobNorm_sq_eq_sum_singularValues_sq,
    ← matrixFrobNorm_mode3Unfold (mode3Prod A (1 - Q₀ * Q₀ᴴ)), mode3Unfold_mode3Prod,
    matrixFrobNorm_sub_takeCols_proj_sq hSVD₃ hp] at hsplit
  have hpart : (∑ j : Fin n₃, ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2) =
      (∑ j : Fin p, ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2) +
        ∑ j : Fin n₃ with p ≤ j.1, ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2 := by
    have hlt_eq : (∑ j : Fin p, ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2) =
        ∑ j : Fin n₃ with ¬ p ≤ j.1,
          ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2 :=
      Finset.sum_bij (fun j _ ↦ Fin.castLE hp j) (fun _ _ ↦ by simp)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hp h)
        (fun j hj ↦ ⟨⟨j.1, not_le.mp (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hlt_eq, add_comm, Finset.sum_filter_add_sum_filter_not]
  linarith

/-- Leading `p` left singular vectors `takeColsMat U₃ hp` minimize
`tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ))` over `Q ∈ stiefelSet n₃ p 𝕜`. -/
theorem mode3SVD_minimizes_projection_error {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} {S₃ : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜}
    {V₃ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) 𝕜}
    (hSVD₃ : IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃) (hp : p ≤ n₃)
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) :
    tensorFrobNorm (mode3Prod A (1 - takeColsMat U₃ hp * (takeColsMat U₃ hp)ᴴ)) ≤
      tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) := by
  refine (pow_le_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)
    two_ne_zero).mp ?_
  have hmax_sq := pow_le_pow_left₀ (tensorFrobNorm_nonneg _)
    (mode3SVD_maximizes_proj_norm hSVD₃ hp hQ) 2
  have hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜 := (isMatrixSVD_iff.mp hSVD₃).1
  have hsplit₀ := tensorFrobNorm_sq_eq_proj_add_orth (takeColsMat_mem_stiefelSet hU₃ hp) A
  have hsplitQ := tensorFrobNorm_sq_eq_proj_add_orth hQ A
  linarith

end ProjEckartYoung

/-! ### 4. Haar Wavelet Counterexample to Global `⋆_{Q^H}'`-SVD Optimality of `U₃(:, 1:p)` -/

section HaarCounterexample

/-- The `2 × 2` real Haar wavelet orthogonal matrix `(1 / √2) • [[1, 1], [1, -1]]`. -/
noncomputable def haar2Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
theorem haar2Mat_def :
    haar2Mat =
      Matrix.of fun i j : Fin 2 ↦
        if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹ := by rfl
@[simp, grind =] theorem haar2Mat_apply (i j : Fin 2) :
    haar2Mat i j = if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹ := by rfl

@[simp] theorem haar2Mat_transpose : haar2Matᵀ = haar2Mat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `haar2Mat` is Hermitian (`haar2Matᴴ = haar2Mat`). -/
theorem haar2Mat_conjTranspose : haar2Matᴴ = haar2Mat := by simp

/-- `haar2Mat` belongs to `stiefelSet 2 2 ℝ`. -/
theorem haar2Mat_mem_stiefelSet : haar2Mat ∈ stiefelSet 2 2 ℝ := by
  rw [mem_stiefelSet_iff, haar2Mat_conjTranspose]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hsq]

/-- Counterexample to global `⋆_{Q^H}'`-SVD optimality of `U₃(:, 1:p)`: for the `2 × 2 × 2` real
tensor `A` with frontal slices `I₂` and `\mathrm{diag}(1, -1)`, `U₃ = I₂` is a left singular matrix
of `mode3Unfold A`, yet for `p = 1` and `k = 1` the Haar column `Q_H = takeColsMat haar2Mat _`
achieves strictly smaller squared `⋆_{Q^H}'`-SVD error (`2`) than `Q_I = takeColsMat 1 _` (`3`). -/
theorem exists_haar2_projSVD_error_lt_mode3SVD_error :
    ∃ (A : Tensor3 2 2 2 ℝ) (S₃ : Matrix (Fin 2) (Fin 4) ℝ)
      (V₃ : Matrix (Fin 4) (Fin 4) ℝ)
      (U_I S_I V_I U_H S_H V_H : Tensor3 2 2 2 ℝ),
      IsMatrixSVD (mode3Unfold A) 1 S₃ V₃ ∧
        IsOrderedProjSVD (takeColsMat (1 : Matrix (Fin 2) (Fin 2) ℝ) (by decide : 1 ≤ 2))
          A U_I S_I V_I ∧
        IsOrderedProjSVD (takeColsMat haar2Mat (by decide : 1 ≤ 2))
          A U_H S_H V_H ∧
        tensorFrobNorm (A - projTruncatedSVD (takeColsMat haar2Mat (by decide : 1 ≤ 2))
          U_H S_H V_H (by decide : 1 ≤ min 2 2)) ^ 2 = 2 ∧
        tensorFrobNorm (A - projTruncatedSVD
          (takeColsMat (1 : Matrix (Fin 2) (Fin 2) ℝ) (by decide : 1 ≤ 2))
          U_I S_I V_I (by decide : 1 ≤ min 2 2)) ^ 2 = 3 ∧
        tensorFrobNorm (A - projTruncatedSVD (takeColsMat haar2Mat (by decide : 1 ≤ 2))
          U_H S_H V_H (by decide : 1 ≤ min 2 2)) <
          tensorFrobNorm (A - projTruncatedSVD
            (takeColsMat (1 : Matrix (Fin 2) (Fin 2) ℝ) (by decide : 1 ≤ 2))
            U_I S_I V_I (by decide : 1 ≤ min 2 2)) := by
  have hp : 1 ≤ 2 := by decide
  have hk : 1 ≤ min 2 2 := by decide
  have hsq_inv : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hmul_sqrt : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsqrt_pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  let A : Tensor3 2 2 2 ℝ := fun i j l ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then (if l = 0 then 1 else -1) else 0
  have hUnfold : mode3Unfold A = Matrix.of fun (l : Fin 2) (q : Fin 4) ↦
      if q = 0 then 1 else if q = 3 then (if l = 0 then 1 else -1) else 0 := by
    ext l q
    obtain ⟨⟨i, j⟩, rfl⟩ := (mode3ColEquiv 2 2).surjective q
    rw [mode3Unfold_apply, Equiv.symm_apply_apply]
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp only [A, Matrix.of_apply, Fin.ext_iff, val_mode3ColEquiv] <;> norm_num
  let S₃ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of fun i q ↦ if i.1 = q.1 then Real.sqrt 2 else 0
  let V₃ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun q c ↦
    if c = 0 then (if q = 0 ∨ q = 3 then (Real.sqrt 2)⁻¹ else 0)
    else if c = 1 then
      (if q = 0 then (Real.sqrt 2)⁻¹ else if q = 3 then -(Real.sqrt 2)⁻¹ else 0)
    else if c = 2 then (if q = 1 then 1 else 0) else (if q = 2 then 1 else 0)
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ stiefelSet 2 2 ℝ := by simp [mem_stiefelSet_iff]
  have hV₃ : V₃ ∈ stiefelSet 4 4 ℝ := by
    rw [mem_stiefelSet_iff]; ext c₁ c₂; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [V₃] <;> nlinarith [hsq_inv]
  have hA₃_eq : mode3Unfold A = (1 : Matrix (Fin 2) (Fin 2) ℝ) * S₃ * V₃ᴴ := by
    rw [Matrix.one_mul, hUnfold]; ext l q; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases l <;> fin_cases q <;> simp [S₃, V₃]
  have hSVD₃ : IsMatrixSVD (mode3Unfold A) 1 S₃ V₃ :=
    isMatrixSVD_of_stiefel_diag hI2 hV₃ hA₃_eq (fun i q hiq ↦ by simp [S₃, hiq])
      (d := fun _ ↦ Real.sqrt 2) (fun _ ↦ hsqrt_pos) (fun _ _ _ ↦ le_refl _)
      (fun j ↦ by simp [S₃])
  let Q_I : Matrix (Fin 2) (Fin 1) ℝ := takeColsMat (1 : Matrix (Fin 2) (Fin 2) ℝ) hp
  have hQ_I : Q_I ∈ stiefelSet 2 1 ℝ := takeColsMat_mem_stiefelSet hI2 hp
  let U_I : Tensor3 2 2 2 ℝ := projIdentity Q_I 2
  have hAQ_I_slice : frontalSlice (mode3Prod A Q_Iᴴ) 0 = 1 := by
    ext i j; rw [frontalSlice_apply, mode3Prod_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, Q_I, Matrix.one_apply]
  have hU_I_proj : mode3Prod U_I (Q_I * Q_Iᴴ) = U_I := by
    dsimp only [U_I]; rw [projIdentity_def, mode3Prod_mode3Prod, Matrix.mul_assoc Q_I Q_Iᴴ Q_I,
      mem_stiefelSet_iff.mp hQ_I, Matrix.mul_one]
  have hSVD_I : IsOrderedProjSVD Q_I A U_I U_I U_I := by
    rw [isOrderedProjSVD_iff_slicewise_isMatrixSVD hQ_I]; refine ⟨hU_I_proj, fun r ↦ ?_⟩
    fin_cases r; dsimp only
    change IsMatrixSVD (frontalSlice (mode3Prod A Q_Iᴴ) 0)
      (frontalSlice (mode3Prod U_I Q_Iᴴ) 0) (frontalSlice (mode3Prod U_I Q_Iᴴ) 0)
      (frontalSlice (mode3Prod U_I Q_Iᴴ) 0)
    rw [hAQ_I_slice, frontalSlice_mode3Prod_projIdentity hQ_I 2 0]; exact isMatrixSVD_one 2
  have herr_I : tensorFrobNorm (A - projTruncatedSVD Q_I U_I U_I U_I hk) ^ 2 = 3 := by
    have htrunc_I : projTruncatedSVD Q_I U_I U_I U_I hk =
        fun i j l ↦ if i = 0 ∧ j = 0 ∧ l = 0 then 1 else 0 := by
      rw [projTruncatedSVD_eq_mode3Prod_transform hQ_I]
      have hU0 (r : Fin 1) : frontalSlice (mode3Prod U_I Q_Iᴴ) r = 1 :=
        frontalSlice_mode3Prod_projIdentity hQ_I 2 r
      simp_rw [hU0]; funext i j l
      rw [mode3Prod_apply, Fin.sum_univ_one, ofFrontalSlices_apply,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [Q_I, Matrix.one_apply, takeColsMat_apply, takeTopLeftMat_apply]
    rw [htrunc_I, tensorFrobNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Pi.sub_apply]; norm_num [A]
  let Q_H : Matrix (Fin 2) (Fin 1) ℝ := takeColsMat haar2Mat hp
  have hQ_H : Q_H ∈ stiefelSet 2 1 ℝ := takeColsMat_mem_stiefelSet haar2Mat_mem_stiefelSet hp
  let SH_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Real.sqrt 2 else 0
  have hAQ_H_slice : frontalSlice (mode3Prod A Q_Hᴴ) 0 = SH_mat := by
    have htwo_inv : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      have h2 : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ =
          (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by
        rw [Real.mul_self_sqrt (by norm_num)]; ring
      rw [h2, mul_assoc, hmul_sqrt, mul_one]
    ext i j; rw [frontalSlice_apply, mode3Prod_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A, Q_H, SH_mat, htwo_inv]
  have hSH_SVD : IsMatrixSVD SH_mat 1 SH_mat 1 :=
    isMatrixSVD_of_stiefel_diag hI2 hI2 (by simp)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [SH_mat])
      (d := fun j : Fin (min 2 2) ↦ if j.1 = 0 then Real.sqrt 2 else 0)
      (fun j ↦ by fin_cases j <;> dsimp only <;> simp [hsqrt_pos])
      (fun j₁ j₂ hj₁₂ ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all)
      (fun j ↦ by fin_cases j <;> simp [SH_mat])
  let U_H : Tensor3 2 2 2 ℝ := projIdentity Q_H 2
  let S_H : Tensor3 2 2 2 ℝ := mode3Prod (ofFrontalSlices fun _ : Fin 1 ↦ SH_mat) Q_H
  have hS_H_Q : mode3Prod S_H Q_Hᴴ = ofFrontalSlices fun _ : Fin 1 ↦ SH_mat := by
    dsimp only [S_H]; rw [mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ_H, mode3Prod_one]
  have hSVD_H : IsOrderedProjSVD Q_H A U_H S_H U_H := by
    rw [isOrderedProjSVD_iff_slicewise_isMatrixSVD hQ_H]
    refine ⟨by rw [← mode3Prod_conjTranspose_mode3Prod, hS_H_Q], fun r ↦ ?_⟩
    fin_cases r; dsimp only
    change IsMatrixSVD (frontalSlice (mode3Prod A Q_Hᴴ) 0)
      (frontalSlice (mode3Prod U_H Q_Hᴴ) 0) (frontalSlice (mode3Prod S_H Q_Hᴴ) 0)
      (frontalSlice (mode3Prod U_H Q_Hᴴ) 0)
    rw [hAQ_H_slice, hS_H_Q, frontalSlice_ofFrontalSlices,
      frontalSlice_mode3Prod_projIdentity hQ_H 2 0]
    exact hSH_SVD
  have herr_H : tensorFrobNorm (A - projTruncatedSVD Q_H U_H S_H U_H hk) ^ 2 = 2 := by
    have htrunc_H : projTruncatedSVD Q_H U_H S_H U_H hk =
        fun i j _ ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
      rw [projTruncatedSVD_eq_mode3Prod_transform hQ_H]
      have hU0 (r : Fin 1) : frontalSlice (mode3Prod U_H Q_Hᴴ) r = 1 :=
        frontalSlice_mode3Prod_projIdentity hQ_H 2 r
      simp_rw [hU0, hS_H_Q, frontalSlice_ofFrontalSlices]; funext i j l
      rw [mode3Prod_apply, Fin.sum_univ_one, ofFrontalSlices_apply,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [Q_H, SH_mat, Matrix.one_apply, takeColsMat_apply, takeTopLeftMat_apply]
    rw [htrunc_H, tensorFrobNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Pi.sub_apply]; norm_num [A]
  have hlt : tensorFrobNorm (A - projTruncatedSVD Q_H U_H S_H U_H hk) <
      tensorFrobNorm (A - projTruncatedSVD Q_I U_I U_I U_I hk) := by
    by_contra hnot
    linarith [herr_H, herr_I, pow_le_pow_left₀ (tensorFrobNorm_nonneg _) (not_lt.mp hnot) 2]
  exact ⟨A, S₃, V₃, U_I, U_I, U_I, U_H, S_H, U_H, hSVD₃, hSVD_I, hSVD_H, herr_H, herr_I, hlt⟩

end HaarCounterexample

end Papers.arxiv_2409_19402
