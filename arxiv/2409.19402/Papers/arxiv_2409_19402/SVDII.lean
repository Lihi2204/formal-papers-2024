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

public import Papers.arxiv_2409_19402.Multirank

/-!
# Optimality of `⋆_{Q^H}'`-SVDII and Comparison with `⋆_{Q^H}'`-SVD

Formalization of the `⋆_{Q^H}'`-SVDII optimality theorems, Errata 4a–4b complex counterexamples,
and energy-matched dominance over `⋆_{Q^H}'`-SVD of Section 4.1 of
Keegan–Newman (`arXiv:2409.19402`), proved under standard Lean axioms:
1. **`⋆_{Q^H}'`-SVDII squared error and optimality**:
   `tensorFrobNorm_sub_projMultiTruncatedSVD_sq_singularValues`,
   `tensorFrobNorm_sub_projMultiTruncatedSVD_sq`, `projMultiTruncatedSVD_le_of_projMultirank_le`,
   and `projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le`.
2. **Complex `2 × 2 × 2` counterexamples (Errata 4a–4b)**:
   `exists_implicitRank_le_lt_projMultiTruncatedSVD_error` and
   `exists_sum_multirank_eq_not_min_implicitRank`.
3. **`⋆_{Q^H}'`-SVDII vs. `⋆_{Q^H}'`-SVD**: `projMultiTruncatedSVD_energy_le_projTruncatedSVD` and
   `projMultiTruncatedSVD_pos_energy_le_projTruncatedSVD`.

## Main declarations

- `Papers.arxiv_2409_19402.tensorFrobNorm_sub_projMultiTruncatedSVD_sq_singularValues`,
  `Papers.arxiv_2409_19402.tensorFrobNorm_sub_projMultiTruncatedSVD_sq`,
  `Papers.arxiv_2409_19402.projMultiTruncatedSVD_le_of_projMultirank_le`,
  `Papers.arxiv_2409_19402.projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le`.
- `Papers.arxiv_2409_19402.exists_implicitRank_le_lt_projMultiTruncatedSVD_error`,
  `Papers.arxiv_2409_19402.exists_sum_multirank_eq_not_min_implicitRank`.
- `Papers.arxiv_2409_19402.projMultiTruncatedSVD_energy_le_projTruncatedSVD`,
  `Papers.arxiv_2409_19402.projMultiTruncatedSVD_pos_energy_le_projTruncatedSVD`.

## Source correspondence

- `\label{thm:tsvdqII}` (`04_01_tsvdqII.tex:89–104`):
  `tensorFrobNorm_sub_projMultiTruncatedSVD_sq`, `projMultiTruncatedSVD_le_of_projMultirank_le`,
  `projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le`,
  `exists_implicitRank_le_lt_projMultiTruncatedSVD_error`,
  `exists_sum_multirank_eq_not_min_implicitRank`.
- `\label{thm:tsvdqII_vs_tsvdq}` (`04_01_tsvdqII.tex:111–133`):
  `projMultiTruncatedSVD_energy_le_projTruncatedSVD`,
  `projMultiTruncatedSVD_pos_energy_le_projTruncatedSVD`.

## Formalization Notes

- **Erratum 4a (`04_01_tsvdqII.tex:95`, `arXiv:2409.19402`)**: Literal
  `\mathcal{B}_k''` omits `X ×₃ (I_{n₃} - Q Qᴴ) = 0` when `p < n₃` (and writes
  `ℂ^{n₁ × n₁ × n₃}` for `ℂ^{n₁ × n₂ × n₃}`), refuted on `2 × 2 × 2` complex tensors (`p = 1`) in
  `exists_implicitRank_le_lt_projMultiTruncatedSVD_error`.
- **Erratum 4b (`04_01_tsvdqII.tex:91–95`, `arXiv:2409.19402`)**: Even for
  `p = n₃ = 2` and `Q = I₂`, an arbitrary multirank tuple `κ` summing to `K ≤ ρ` need not minimize
  `‖A - B‖_F` over all `B` of `⋆_{Q^H}'`-implicit rank `≤ K` (refuted on `2 × 2 × 2` complex
  tensors in `exists_sum_multirank_eq_not_min_implicitRank`). Repaired via fixed-multirank
  optimality (`projMultiTruncatedSVD_le_of_projMultirank_le`) and globally sorted implicit-rank-`K`
  optimality (`projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le`).
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix

/-! ### 1. Optimality of `⋆_{Q^H}'`-SVDII -/

section SVDIIOptimality

variable {n₁ n₂ n₃ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

private lemma sum_singularValues_sq_projRank_eq_min (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (i : Fin p) (c : ℕ) :
    (∑ j : Fin (projRank Q A) with c ≤ j.1,
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2) =
      ∑ j : Fin (min n₁ n₂) with c ≤ j.1,
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2 := by
  refine Finset.sum_bij_ne_zero
    (fun (j : Fin (projRank Q A)) _ _ ↦ Fin.castLE (projRank_le_min Q A) j)
    (fun j hj _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢; exact hj)
    (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective (projRank_le_min Q A) h)
    (fun j hj hne ↦ ?_) (fun _ _ _ ↦ rfl)
  have hjlt : j.1 < projRank Q A := by
    by_contra hnot
    exact hne (by rw [singularValues_frontalSlice_eq_zero_of_projRank_le Q A i (not_lt.mp hnot),
      zero_pow two_ne_zero])
  exact ⟨⟨j.1, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
    hne, by ext; rfl⟩

/-- Exact squared Frobenius error of `projMultiTruncatedSVD` in terms of transform-slice singular
values and `‖A ×₃ (I_{n₃} - Q Qᴴ)‖_F ^ 2`. -/
theorem tensorFrobNorm_sub_projMultiTruncatedSVD_sq_singularValues
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (κ : Fin p → ℕ) (hκ : ∀ i, κ i ≤ min n₁ n₂) :
    tensorFrobNorm (A - projMultiTruncatedSVD Q U S V κ hκ) ^ 2 =
      (∑ i : Fin p, ∑ j : Fin (projRank Q A) with κ i ≤ j.1,
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2) +
      tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) ^ 2 := by
  rw [tensorFrobNorm_sub_sq_of_mode3Prod_orth_eq_zero hQ A
    (mode3Prod_projMultiTruncatedSVD_orth_eq_zero hQ U S V κ hκ)]
  congr 1; rw [tensorFrobNorm_sq_eq_sum_frontalSlice]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frontalSlice_sub, frontalSlice_mode3Prod_projMultiTruncatedSVD hQ,
    matrixFrobNorm_sub_takeCols_svd_sq (hSVD.isMatrixSVD_frontalSlice hQ i) (hκ i),
    ← sum_singularValues_sq_projRank_eq_min Q A i (κ i)]

/-- **Exact `⋆_{Q^H}'`-SVDII Squared Frobenius Error**: the squared error of
`projMultiTruncatedSVD Q U S V κ hκ` splits into discarded `(S ×₃ Qᴴ)_{j, j, i} ^ 2` terms for
`κ i ≤ j < projRank Q A` plus `‖A ×₃ (I_{n₃} - Q Qᴴ)‖_F ^ 2`. -/
theorem tensorFrobNorm_sub_projMultiTruncatedSVD_sq
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (κ : Fin p → ℕ) (hκ : ∀ i, κ i ≤ min n₁ n₂) :
    tensorFrobNorm (A - projMultiTruncatedSVD Q U S V κ hκ) ^ 2 =
      (∑ i : Fin p, ∑ j : Fin (projRank Q A) with κ i ≤ j.1, RCLike.re (mode3Prod S Qᴴ
        (Fin.castLE ((projRank_le_min Q A).trans (min_le_left n₁ n₂)) j)
        (Fin.castLE ((projRank_le_min Q A).trans (min_le_right n₁ n₂)) j) i) ^ 2) +
      tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) ^ 2 := by
  rw [tensorFrobNorm_sub_projMultiTruncatedSVD_sq_singularValues hQ hSVD κ hκ]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← projSortedSingularValues_equiv, projSortedSingularValues_equiv_eq_re hQ hSVD j i]

/-- **Fixed-Multirank Optimality of `⋆_{Q^H}'`-SVDII**: `projMultiTruncatedSVD Q U S V κ hκ`
minimizes `‖A - B‖_F` over all `B` with `mode3Prod B (1 - Q * Qᴴ) = 0` and
`∀ i, projMultirank Q B i ≤ κ i`. -/
theorem projMultiTruncatedSVD_le_of_projMultirank_le
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A B : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) {κ : Fin p → ℕ} (hκ : ∀ i, κ i ≤ min n₁ n₂)
    (hB_orth : mode3Prod B (1 - Q * Qᴴ) = 0)
    (hB_rank : ∀ i : Fin p, projMultirank Q B i ≤ κ i) :
    tensorFrobNorm (A - projMultiTruncatedSVD Q U S V κ hκ) ≤ tensorFrobNorm (A - B) := by
  refine (pow_le_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)
    two_ne_zero).mp ?_
  rw [tensorFrobNorm_sub_projMultiTruncatedSVD_sq_singularValues hQ hSVD κ hκ,
    tensorFrobNorm_sub_sq_of_mode3Prod_orth_eq_zero hQ A hB_orth,
    tensorFrobNorm_sq_eq_sum_frontalSlice (mode3Prod A Qᴴ - mode3Prod B Qᴴ)]
  have hsum : (∑ i : Fin p, ∑ j : Fin (projRank Q A) with κ i ≤ j.1,
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2) ≤
      ∑ i : Fin p, matrixFrobNorm (frontalSlice (mode3Prod A Qᴴ - mode3Prod B Qᴴ) i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sum_singularValues_sq_projRank_eq_min, frontalSlice_sub]
    exact sum_Ico_sq_singularValues_le_matrixFrobNorm_sub_sq_of_rank_le _
      ((projMultirank_apply Q B i).symm ▸ hB_rank i)
  linarith

private lemma sum_le_prefix_of_antitone {n K : ℕ} {f : Fin n → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_anti : Antitone f) {T : Finset (Fin n)} (hT : T.card ≤ K) :
    ∑ x ∈ T, f x ≤ ∑ x : Fin n with x.1 < K, f x := by
  let P : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < K
  change ∑ x ∈ T, f x ≤ ∑ x ∈ P, f x
  by_cases hKn : K < n
  · have hPcard : P.card = K := by
      dsimp only [P]; rw [Fin.card_filter_val_lt]; exact min_eq_right hKn.le
    rw [← Finset.sum_inter_add_sum_sdiff T P f, ← Finset.sum_inter_add_sum_sdiff P T f,
      Finset.inter_comm P T]
    have hcard_le : (T \ P).card ≤ (P \ T).card := by
      have h1 := Finset.card_inter_add_card_sdiff T P
      have h2 := Finset.card_inter_add_card_sdiff P T
      rw [Finset.inter_comm P T] at h2; omega
    let c : ℝ := f ⟨K, hKn⟩
    have hTP : ∑ x ∈ T \ P, f x ≤ (T \ P).card • c := Finset.sum_le_card_nsmul _ _ c fun x hx ↦
      hf_anti (Fin.mk_le_mk.mpr (not_lt.mp (by simpa [P] using (Finset.mem_sdiff.mp hx).2)))
    have hPT : (P \ T).card • c ≤ ∑ y ∈ P \ T, f y := Finset.card_nsmul_le_sum _ _ c fun y hy ↦ by
      have hyP : y.1 < K := by simpa [P] using (Finset.mem_sdiff.mp hy).1
      exact hf_anti (Fin.mk_le_mk.mpr hyP.le)
    have hcmul : (T \ P).card • c ≤ (P \ T).card • c := by
      rw [nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (hf_nonneg ⟨K, hKn⟩)
    linarith
  · have hPuniv : P = Finset.univ := by ext x; simp [P, x.2.trans_le (not_lt.mp hKn)]
    rw [hPuniv]; exact Finset.sum_le_univ_sum_of_nonneg hf_nonneg

private lemma sum_card_filter_prod_equiv {a b c : ℕ} (e : Fin a × Fin b ≃ Fin c)
    (P : Fin c → Prop) [DecidablePred P] :
    (∑ i : Fin b, (Finset.univ.filter fun j : Fin a ↦ P (e (j, i))).card) =
      (Finset.univ.filter P).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm,
    ← Fintype.sum_prod_type (f := fun x : Fin a × Fin b ↦ if P (e x) then 1 else 0),
    e.sum_comp (fun y : Fin c ↦ if P y then 1 else 0)]

private lemma sum_projSortedSingularValues_sq_slice_ge (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (c : Fin p → ℕ) :
    (∑ ℓ : Fin (projRank Q A * p) with c ((projSingularValueEquiv Q A).symm ℓ).2 ≤
        (((projSingularValueEquiv Q A).symm ℓ).1 : ℕ), projSortedSingularValues Q A ℓ ^ 2) =
      ∑ i : Fin p, ∑ j : Fin (projRank Q A) with c i ≤ j.1,
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2 := by
  rw [Finset.sum_filter, ← (projSingularValueEquiv Q A).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.symm_apply_apply, projSortedSingularValues_equiv]

private lemma card_lt_slice_and_split (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (c : Fin p → ℕ) :
    (Finset.univ.filter fun ℓ : Fin (projRank Q A * p) ↦
        (((projSingularValueEquiv Q A).symm ℓ).1 : ℕ) <
          c ((projSingularValueEquiv Q A).symm ℓ).2).card = ∑ i : Fin p, min (projRank Q A) (c i) ∧
    (∑ ℓ : Fin (projRank Q A * p) with (((projSingularValueEquiv Q A).symm ℓ).1 : ℕ) <
        c ((projSingularValueEquiv Q A).symm ℓ).2, projSortedSingularValues Q A ℓ ^ 2) +
      (∑ i : Fin p, ∑ j : Fin (projRank Q A) with c i ≤ j.1,
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2) =
      ∑ ℓ : Fin (projRank Q A * p), projSortedSingularValues Q A ℓ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [← sum_card_filter_prod_equiv (projSingularValueEquiv Q A)]
    simp only [Equiv.symm_apply_apply, Fin.card_filter_val_lt]
  · rw [← sum_projSortedSingularValues_sq_slice_ge Q A c]
    simpa [not_lt] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ℓ : Fin (projRank Q A * p) ↦ (((projSingularValueEquiv Q A).symm ℓ).1 : ℕ) <
        c ((projSingularValueEquiv Q A).symm ℓ).2) (fun ℓ ↦ projSortedSingularValues Q A ℓ ^ 2)

private lemma tensorFrobNorm_sub_globalSliceRanks_sq
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (K : ℕ) :
    tensorFrobNorm (A - projMultiTruncatedSVD Q U S V (projGlobalSliceRanks Q A K)
        (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ^ 2 =
      (∑ ℓ : Fin (projRank Q A * p) with K ≤ ℓ.1, projSortedSingularValues Q A ℓ ^ 2) +
        tensorFrobNorm (mode3Prod A (1 - Q * Qᴴ)) ^ 2 := by
  rw [tensorFrobNorm_sub_projMultiTruncatedSVD_sq_singularValues hQ hSVD,
    ← sum_projSortedSingularValues_sq_slice_ge Q A (projGlobalSliceRanks Q A K)]
  congr 2; ext ℓ; obtain ⟨⟨j, i⟩, rfl⟩ := (projSingularValueEquiv Q A).surjective ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  rw [← not_lt, ← not_lt, projSingularValueEquiv_lt_iff_lt_projGlobalSliceRanks]

/-- **Global Implicit-Rank Optimality of `⋆_{Q^H}'`-SVDII**: truncating via
`projGlobalSliceRanks Q A K` minimizes `‖A - B‖_F` over all `B` with
`mode3Prod B (1 - Q * Qᴴ) = 0` and `projImplicitRank Q B ≤ K`. -/
theorem projMultiTruncatedSVD_globalSliceRanks_le_of_projImplicitRank_le
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A B : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) (K : ℕ)
    (hB_orth : mode3Prod B (1 - Q * Qᴴ) = 0) (hB_imp : projImplicitRank Q B ≤ K) :
    tensorFrobNorm (A - projMultiTruncatedSVD Q U S V (projGlobalSliceRanks Q A K)
        (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤ tensorFrobNorm (A - B) := by
  refine (pow_le_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)
    two_ne_zero).mp ?_
  rw [tensorFrobNorm_sub_globalSliceRanks_sq hQ hSVD K,
    tensorFrobNorm_sub_sq_of_mode3Prod_orth_eq_zero hQ A hB_orth,
    tensorFrobNorm_sq_eq_sum_frontalSlice (mode3Prod A Qᴴ - mode3Prod B Qᴴ)]
  have hg_anti : Antitone (fun ℓ ↦ projSortedSingularValues Q A ℓ ^ 2) := fun ℓ₁ ℓ₂ hℓ ↦
    pow_le_pow_left₀ (projSortedSingularValues_nonneg Q A ℓ₂)
      (projSortedSingularValues_antitone Q A hℓ) 2
  obtain ⟨hcard, hsplitP⟩ := card_lt_slice_and_split Q A (projMultirank Q B)
  have hT_card : (Finset.univ.filter fun ℓ : Fin (projRank Q A * p) ↦
      (((projSingularValueEquiv Q A).symm ℓ).1 : ℕ) <
        projMultirank Q B ((projSingularValueEquiv Q A).symm ℓ).2).card ≤ K := by
    rw [hcard]
    exact (Finset.sum_le_sum fun i _ ↦ min_le_right _ _).trans (projImplicitRank_def Q B ▸ hB_imp)
  have hpref := sum_le_prefix_of_antitone (fun _ ↦ sq_nonneg _) hg_anti hT_card
  have hsplitK : (∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, projSortedSingularValues Q A ℓ ^ 2) +
      (∑ ℓ : Fin (projRank Q A * p) with K ≤ ℓ.1, projSortedSingularValues Q A ℓ ^ 2) =
      ∑ ℓ : Fin (projRank Q A * p), projSortedSingularValues Q A ℓ ^ 2 := by
    simpa [not_lt] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ℓ : Fin _ ↦ ℓ.1 < K) (fun ℓ ↦ projSortedSingularValues Q A ℓ ^ 2)
  have hB_lower : (∑ i : Fin p, ∑ j : Fin (projRank Q A) with projMultirank Q B i ≤ j.1,
        ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1) ^ 2) ≤
      ∑ i : Fin p, matrixFrobNorm (frontalSlice (mode3Prod A Qᴴ - mode3Prod B Qᴴ) i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sum_singularValues_sq_projRank_eq_min, frontalSlice_sub]
    exact sum_Ico_sq_singularValues_le_matrixFrobNorm_sub_sq_of_rank_le _
      ((projMultirank_apply Q B i).symm ▸ le_rfl)
  linarith

end SVDIIOptimality

/-! ### 2. Complex `2 × 2 × 2` Counterexamples for Errata 4a and 4b -/

section Erratum4Disproofs

private lemma isMatrixSVD_diag_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    IsMatrixSVD
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (a : ℂ)
        else if i = 1 ∧ j = 1 then (b : ℂ) else 0)
      1
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (a : ℂ)
        else if i = 1 ∧ j = 1 then (b : ℂ) else 0)
      1 := by
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  refine isMatrixSVD_of_stiefel_diag hI2 hI2 (by simp)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (d := fun j : Fin (min 2 2) ↦ if j.1 = 0 then a else b)
    (fun j ↦ by fin_cases j <;> dsimp only <;> simp [ha, hb])
    (fun j₁ j₂ hj₁₂ ↦ by
      have hle := Fin.val_le_of_le hj₁₂
      fin_cases j₁ <;> fin_cases j₂ <;> dsimp only at * <;>
        first | omega | exact le_rfl | (simp only [↓reduceIte, one_ne_zero]; exact hab))
    (fun j ↦ by fin_cases j <;> simp [Fin.castLE])

private lemma rank_diag_two_pos {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then a
      else if i = 1 ∧ j = 1 then b else 0).rank = 2 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0
  let Minv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a⁻¹ else if i = 1 ∧ j = 1 then b⁻¹ else 0
  have hmul : M * Minv = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [M, Minv, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]
  refine le_antisymm (Matrix.rank_le_width M) ?_
  have h2 := Matrix.rank_mul_le_left M Minv
  rw [hmul, Matrix.rank_one, Fintype.card_fin] at h2
  exact h2

private lemma rank_single_diag_two {c : ℂ} (hc : c ≠ 0) :
    (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then c else 0).rank = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then c else 0
  change M.rank = 1
  refine le_antisymm ?_ ?_
  · have hfac : M =
        (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then c else 0) *
          (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℂ) else 0) := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;> simp [M]
    rw [hfac]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · rw [rank_eq_finrank_range_toEuclideanLin]
    refine Nat.pos_of_ne_zero fun h0 ↦ hc ?_
    have h0lin : toEuclideanLin M = toEuclideanLin 0 := by
      rw [map_zero]; exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)
    simpa [M] using congrArg (fun X ↦ X 0 0) (toEuclideanLin.injective h0lin)

/-- **Counterexample to unprojected implicit-rank optimality (`B ×₃ (I_{n₃} - Q Qᴴ) = 0`
omitted)**: on `2 × 2 × 2` complex tensors with `p = 1 < n₃ = 2`, there exist
`Q ∈ stiefelSet 2 1 ℂ`, `A U S V : Tensor3 2 2 2 ℂ` satisfying `IsOrderedProjSVD Q A U S V`,
`κ : Fin 1 → ℕ` with `∑ i, κ i ≤ projImplicitRank Q A`, and `B` satisfying
`∀ i, projMultirank Q B i ≤ κ i` and `projImplicitRank Q B ≤ ∑ i, κ i` such that
`‖A - B‖_F < ‖A - projMultiTruncatedSVD Q U S V κ hκ‖_F`. -/
theorem exists_implicitRank_le_lt_projMultiTruncatedSVD_error :
    ∃ (Q : Matrix (Fin 2) (Fin 1) ℂ) (A U S V B : Tensor3 2 2 2 ℂ)
      (κ : Fin 1 → ℕ) (hκ : ∀ i, κ i ≤ min 2 2),
      Q ∈ stiefelSet 2 1 ℂ ∧ IsOrderedProjSVD Q A U S V ∧
        (∑ i : Fin 1, κ i) ≤ projImplicitRank Q A ∧ (∀ i : Fin 1, projMultirank Q B i ≤ κ i) ∧
        projImplicitRank Q B ≤ (∑ i : Fin 1, κ i) ∧
        tensorFrobNorm (A - B) < tensorFrobNorm (A - projMultiTruncatedSVD Q U S V κ hκ) := by
  have hp : 1 ≤ 2 := by decide
  have hI2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  let Q₀ : Matrix (Fin 2) (Fin 1) ℂ := takeColsMat 1 hp
  have hQ₀ : Q₀ ∈ stiefelSet 2 1 ℂ := takeColsMat_mem_stiefelSet hI2 hp
  let A₀ : Tensor3 2 2 2 ℂ := fun i j _ ↦ if i = j then 1 else 0
  let U₀ : Tensor3 2 2 2 ℂ := projIdentity Q₀ 2
  have hU₀_proj : mode3Prod U₀ (Q₀ * Q₀ᴴ) = U₀ := by
    dsimp only [U₀]; rw [projIdentity_def, mode3Prod_mode3Prod, Matrix.mul_assoc Q₀ Q₀ᴴ Q₀,
      mem_stiefelSet_iff.mp hQ₀, Matrix.mul_one]
  have hAQ₀ : frontalSlice (mode3Prod A₀ Q₀ᴴ) 0 = 1 := by
    ext i j; rw [frontalSlice_apply, mode3Prod_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A₀, Q₀, Matrix.one_apply]
  have hSVD : IsOrderedProjSVD Q₀ A₀ U₀ U₀ U₀ := by
    rw [isOrderedProjSVD_iff_slicewise_isMatrixSVD hQ₀]; refine ⟨hU₀_proj, fun i ↦ ?_⟩
    fin_cases i
    change IsMatrixSVD (frontalSlice (mode3Prod A₀ Q₀ᴴ) 0)
      (frontalSlice (mode3Prod U₀ Q₀ᴴ) 0) (frontalSlice (mode3Prod U₀ Q₀ᴴ) 0)
      (frontalSlice (mode3Prod U₀ Q₀ᴴ) 0)
    rw [hAQ₀, frontalSlice_mode3Prod_projIdentity hQ₀ 2 0]
    have h1eq : (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then ((1 : ℝ) : ℂ)
        else if i = 1 ∧ j = 1 then ((1 : ℝ) : ℂ) else 0) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    simpa only [h1eq] using isMatrixSVD_diag_two (zero_le_one' ℝ) (zero_le_one' ℝ) le_rfl
  have hrank : projImplicitRank Q₀ A₀ = 2 := by
    rw [projImplicitRank_def, Fin.sum_univ_one, projMultirank_apply, hAQ₀, Matrix.rank_one,
      Fintype.card_fin]
  let κ₀ : Fin 1 → ℕ := fun _ ↦ 2
  have hκ₀ : ∀ i : Fin 1, κ₀ i ≤ min 2 2 := fun _ ↦ by decide
  refine ⟨Q₀, A₀, U₀, U₀, U₀, A₀, κ₀, hκ₀, hQ₀, hSVD, by simp [κ₀, hrank], ?_,
    by simp [κ₀, hrank], ?_⟩
  · intro i; fin_cases i; change projMultirank Q₀ A₀ 0 ≤ 2
    rw [projMultirank_apply, hAQ₀, Matrix.rank_one, Fintype.card_fin]
  · rw [sub_self, tensorFrobNorm_zero]
    have hne : A₀ - projMultiTruncatedSVD Q₀ U₀ U₀ U₀ κ₀ hκ₀ ≠ 0 := fun h0 ↦ by
      have horth := mode3Prod_projMultiTruncatedSVD_orth_eq_zero hQ₀ U₀ U₀ U₀ κ₀ hκ₀
      rw [← sub_eq_zero.mp h0] at horth
      have hval := congrArg (fun X : Tensor3 2 2 2 ℂ ↦ X 0 0 1) horth
      rw [mode3Prod_apply, Fin.sum_univ_two] at hval
      norm_num [A₀, Q₀, Matrix.mul_apply, Matrix.one_apply] at hval
    exact lt_of_le_of_ne (tensorFrobNorm_nonneg _)
      (Ne.symm (mt tensorFrobNorm_eq_zero_iff.mp hne))

/-- **Counterexample to optimality of an arbitrary multirank tuple `κ` over the global
implicit-rank budget**: even on `2 × 2 × 2` complex tensors with `p = n₃ = 2` and
`Q = 1 ∈ stiefelSet 2 2 ℂ` (frontal slices `\mathrm{diag}(10, 5)` and `\mathrm{diag}(1, 0)` of
implicit rank `3`), the tuple `κ = (1, 1)` (`∑ i, κ i = 2 ≤ 3`) has strictly larger Frobenius
error (`5`) than `B = A_{(2, 0)}` (`1`), which satisfies `mode3Prod B (1 - Q * Qᴴ) = 0` and
`projImplicitRank Q B = 2 ≤ ∑ i, κ i`. -/
theorem exists_sum_multirank_eq_not_min_implicitRank :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℂ) (A U S V B : Tensor3 2 2 2 ℂ)
      (κ : Fin 2 → ℕ) (hκ : ∀ i, κ i ≤ min 2 2),
      Q ∈ stiefelSet 2 2 ℂ ∧ IsOrderedProjSVD Q A U S V ∧ projImplicitRank Q A = 3 ∧
        (∑ i : Fin 2, κ i) = 2 ∧ (∑ i : Fin 2, κ i) ≤ projImplicitRank Q A ∧
        mode3Prod B (1 - Q * Qᴴ) = 0 ∧ projImplicitRank Q B ≤ (∑ i : Fin 2, κ i) ∧
        tensorFrobNorm (A - B) < tensorFrobNorm (A - projMultiTruncatedSVD Q U S V κ hκ) := by
  let Q₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hQ₀ : Q₀ ∈ stiefelSet 2 2 ℂ := by simp [Q₀, mem_stiefelSet_iff]
  let A₀ : Tensor3 2 2 2 ℂ := fun i j l ↦
    if l = 0 then (if i = 0 ∧ j = 0 then 10 else if i = 1 ∧ j = 1 then 5 else 0)
    else (if i = 0 ∧ j = 0 then 1 else 0)
  let U₀ : Tensor3 2 2 2 ℂ := projIdentity Q₀ 2
  let B₀ : Tensor3 2 2 2 ℂ := fun i j l ↦
    if l = 0 then (if i = 0 ∧ j = 0 then 10 else if i = 1 ∧ j = 1 then 5 else 0) else 0
  let κ₀ : Fin 2 → ℕ := fun _ ↦ 1
  have hκ₀ : ∀ i : Fin 2, κ₀ i ≤ min 2 2 := fun _ ↦ by decide
  have hsumκ : ∑ i : Fin 2, κ₀ i = 2 := by decide
  have hSVD : IsOrderedProjSVD Q₀ A₀ U₀ A₀ U₀ := by
    rw [isOrderedProjSVD_iff_slicewise_isMatrixSVD hQ₀]; refine ⟨by simp [Q₀], fun i ↦ ?_⟩
    rw [frontalSlice_mode3Prod_projIdentity hQ₀ 2 i]; fin_cases i
    · simpa [Q₀, A₀, frontalSlice_def] using
        isMatrixSVD_diag_two (by norm_num : (0 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) ≤ 5) (by norm_num)
    · simpa [Q₀, A₀, frontalSlice_def] using
        isMatrixSVD_diag_two (by norm_num : (0 : ℝ) ≤ 1) (le_refl (0 : ℝ)) (by norm_num)
  have hr0 : (frontalSlice A₀ 0).rank = 2 := by
    simpa [A₀, frontalSlice_def] using
      rank_diag_two_pos (by norm_num : (10 : ℂ) ≠ 0) (by norm_num : (5 : ℂ) ≠ 0)
  have hr1 : (frontalSlice A₀ 1).rank = 1 := by
    simpa [A₀, frontalSlice_def] using rank_single_diag_two (one_ne_zero (α := ℂ))
  have himpA : projImplicitRank Q₀ A₀ = 3 := by
    rw [projImplicitRank_def, Fin.sum_univ_two, projMultirank_apply, projMultirank_apply]
    simp only [Q₀, conjTranspose_one, mode3Prod_one]; omega
  have hprA : projRank Q₀ A₀ = 2 := by
    refine le_antisymm (projRank_le_min Q₀ A₀) ?_
    simpa [Q₀, hr0] using projMultirank_le_projRank Q₀ A₀ 0
  have himpB : projImplicitRank Q₀ B₀ ≤ ∑ i : Fin 2, κ₀ i := by
    rw [hsumκ, projImplicitRank_def, Fin.sum_univ_two, projMultirank_apply, projMultirank_apply]
    simp only [Q₀, conjTranspose_one, mode3Prod_one]
    have hrB0 : (frontalSlice B₀ 0).rank ≤ 2 := Matrix.rank_le_width _
    have hslice1 : frontalSlice B₀ 1 = 0 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [B₀]
    rw [hslice1, Matrix.rank_zero]; omega
  have herrB : tensorFrobNorm (A₀ - B₀) ^ 2 = 1 := by
    rw [tensorFrobNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Pi.sub_apply]; norm_num [A₀, B₀]
  have herrTrunc : 25 ≤ tensorFrobNorm (A₀ - projMultiTruncatedSVD Q₀ U₀ A₀ U₀ κ₀ hκ₀) ^ 2 := by
    rw [tensorFrobNorm_sub_projMultiTruncatedSVD_sq hQ₀ hSVD κ₀ hκ₀]
    let j₁ : Fin (projRank Q₀ A₀) := ⟨1, by omega⟩
    let f0 : Fin (projRank Q₀ A₀) → ℝ := fun j ↦ RCLike.re (mode3Prod A₀ Q₀ᴴ
      (Fin.castLE ((projRank_le_min Q₀ A₀).trans (min_le_left 2 2)) j)
      (Fin.castLE ((projRank_le_min Q₀ A₀).trans (min_le_right 2 2)) j) 0) ^ 2
    have hj1_le : (25 : ℝ) ≤ ∑ j : Fin (projRank Q₀ A₀) with κ₀ 0 ≤ j.1, f0 j := by
      have hcast1 :
          Fin.castLE ((projRank_le_min Q₀ A₀).trans (min_le_left 2 2)) j₁ = (1 : Fin 2) := rfl
      have hval : f0 j₁ = 25 := by
        dsimp only [f0]; rw [hcast1]; simp [Q₀, A₀]; norm_num
      rw [← hval]
      exact Finset.single_le_sum (f := f0) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, le_rfl⟩)
    have hi_le := Finset.single_le_sum (f := fun i : Fin 2 ↦
      ∑ j : Fin (projRank Q₀ A₀) with κ₀ i ≤ j.1, RCLike.re (mode3Prod A₀ Q₀ᴴ
        (Fin.castLE ((projRank_le_min Q₀ A₀).trans (min_le_left 2 2)) j)
        (Fin.castLE ((projRank_le_min Q₀ A₀).trans (min_le_right 2 2)) j) i) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    linarith [sq_nonneg (tensorFrobNorm (mode3Prod A₀ (1 - Q₀ * Q₀ᴴ)))]
  have hlt : tensorFrobNorm (A₀ - B₀) <
      tensorFrobNorm (A₀ - projMultiTruncatedSVD Q₀ U₀ A₀ U₀ κ₀ hκ₀) := by
    by_contra hnot
    linarith [herrB, herrTrunc, pow_le_pow_left₀ (tensorFrobNorm_nonneg _) (not_lt.mp hnot) 2]
  exact ⟨Q₀, A₀, U₀, A₀, U₀, B₀, κ₀, hκ₀, hQ₀, hSVD, himpA, hsumκ, by omega,
    by simp [Q₀], himpB, hlt⟩

end Erratum4Disproofs

/-! ### 3. `⋆_{Q^H}'`-SVDII vs. `⋆_{Q^H}'`-SVD -/

section SVDIIvsSVD

variable {n₁ n₂ n₃ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- **`⋆_{Q^H}'`-SVDII vs. `⋆_{Q^H}'`-SVD**: for `Q ∈ stiefelSet n₃ p 𝕜`, an ordered
`⋆_{Q^H}'`-SVD `IsOrderedProjSVD Q A U S V`, `k ≤ projRank Q A`, and `mode3Prod A Qᴴ ≠ 0`, setting
`γ = ‖A_k ×₃ Qᴴ‖_F ^ 2 / ‖A ×₃ Qᴴ‖_F ^ 2` where `A_k` is the rank-`k` truncated `⋆_{Q^H}'`-SVD and
`K = projEnergyCutoff Q A γ`, `κ = projGlobalSliceRanks Q A K` yields `0 ≤ γ ≤ 1`, `K ≤ k * p`,
`projImplicitRank Q A_κ ≤ k * p`, and `‖A - A_κ‖_F ≤ ‖A - A_k‖_F`. -/
theorem projMultiTruncatedSVD_energy_le_projTruncatedSVD
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) {k : ℕ} (hk : k ≤ projRank Q A)
    (hA : mode3Prod A Qᴴ ≠ 0) :
    let hk_min := hk.trans (projRank_le_min Q A)
    let γ := tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V hk_min) Qᴴ) ^ 2 /
      tensorFrobNorm (mode3Prod A Qᴴ) ^ 2
    let K := projEnergyCutoff Q A γ; let κ := projGlobalSliceRanks Q A K
    (0 ≤ γ ∧ γ ≤ 1) ∧ K ≤ k * p ∧
      projImplicitRank Q
          (projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤ k * p ∧
      tensorFrobNorm
          (A - projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤
        tensorFrobNorm (A - projTruncatedSVD Q U S V hk_min) := by
  intro hk_min γ K κ
  let g : Fin (projRank Q A * p) → ℝ := fun ℓ ↦ projSortedSingularValues Q A ℓ ^ 2
  have hg_anti : Antitone g := fun ℓ₁ ℓ₂ hℓ ↦ pow_le_pow_left₀
    (projSortedSingularValues_nonneg Q A ℓ₂) (projSortedSingularValues_antitone Q A hℓ) 2
  let Pk : Fin (projRank Q A * p) → Prop := fun ℓ ↦
    (((projSingularValueEquiv Q A).symm ℓ).1 : ℕ) < k
  obtain ⟨hcard_eq, hsplitPk⟩ := card_lt_slice_and_split Q A (fun _ ↦ k)
  have hTk_card : (Finset.univ.filter Pk).card ≤ k * p := by
    dsimp only [Pk]; rw [hcard_eq]; simp [min_eq_right hk, Nat.mul_comm]
  have hAk_norm_sq : tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V hk_min) Qᴴ) ^ 2 =
      ∑ ℓ : Fin (projRank Q A * p) with Pk ℓ, g ℓ := by
    rw [tensorFrobNorm_sq_eq_sum_frontalSlice, Finset.sum_filter,
      ← (projSingularValueEquiv Q A).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hM := isMatrixSVD_iff.mp (hSVD.isMatrixSVD_frontalSlice hQ i)
    have hU_st : takeColsMat (frontalSlice (mode3Prod U Qᴴ) i)
        (hk_min.trans (min_le_left n₁ n₂)) ∈ stiefelSet n₁ k 𝕜 := takeColsMat_mem_stiefelSet hM.1 _
    have hV_st : takeColsMat (frontalSlice (mode3Prod V Qᴴ) i)
        (hk_min.trans (min_le_right n₁ n₂)) ∈ stiefelSet n₂ k 𝕜 :=
      takeColsMat_mem_stiefelSet hM.2.1 _
    rw [frontalSlice_mode3Prod_projTruncatedSVD hQ,
      matrixFrobNorm_mul_conjTranspose_right_of_mem_stiefelSet hV_st,
      matrixFrobNorm_mul_left_of_mem_stiefelSet hU_st, matrixFrobNorm_sq]
    have hdiag (r : Fin k) :
        (∑ c : Fin k, ‖takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i)
          (hk_min.trans (min_le_left n₁ n₂)) (hk_min.trans (min_le_right n₁ n₂)) r c‖ ^ 2) =
          ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues r.1) ^ 2 := by
      rw [Finset.sum_eq_single r]
      · simp [hM.2.2.2, abs_of_nonneg
          ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues_nonneg r.1)]
      · intro c _ hc; simp [hM.2.2.2, show r.1 ≠ c.1 from fun hval ↦ hc (Fin.ext hval.symm)]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hdiag]; symm
    simp only [Pk, Equiv.symm_apply_apply, g, projSortedSingularValues_equiv, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (j : Fin (projRank Q A)) hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
      (fun r _ ↦ ⟨Fin.castLE hk r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, by ext; rfl⟩)
      (fun _ _ ↦ rfl)
  have hA_pos : 0 < tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 :=
    sq_pos_of_ne_zero (mt tensorFrobNorm_eq_zero_iff.mp hA)
  have hTk_le_tot :
      (∑ ℓ : Fin (projRank Q A * p) with Pk ℓ, g ℓ) ≤ tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 := by
    rw [← sum_projSortedSingularValues_sq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hγ0 : 0 ≤ γ := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hγ1 : γ ≤ 1 := by
    dsimp only [γ]; rw [hAk_norm_sq]; exact div_le_one_of_le₀ hTk_le_tot hA_pos.le
  have hγ_mul : γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 =
      ∑ ℓ : Fin (projRank Q A * p) with Pk ℓ, g ℓ := by
    dsimp only [γ]; rw [div_mul_cancel₀ _ hA_pos.ne', hAk_norm_sq]
  have hK_le : K ≤ k * p := projEnergyCutoff_le_of_bound (Nat.mul_le_mul_right p hk)
    (hγ_mul ▸ sum_le_prefix_of_antitone (fun _ ↦ sq_nonneg _) hg_anti hTk_card)
  have hImp_le : projImplicitRank Q
      (projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤ k * p :=
    (projImplicitRank_projMultiTruncatedSVD_le hQ U S V κ _).trans
      ((sum_projGlobalSliceRanks_le Q A K).trans hK_le)
  have herr_le : tensorFrobNorm
      (A - projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤
      tensorFrobNorm (A - projTruncatedSVD Q U S V hk_min) := by
    refine (pow_le_pow_iff_left₀ (tensorFrobNorm_nonneg _) (tensorFrobNorm_nonneg _)
      two_ne_zero).mp ?_
    rw [tensorFrobNorm_sub_globalSliceRanks_sq hQ hSVD K,
      ← projMultiTruncatedSVD_const_eq_projTruncatedSVD hQ U S V hk_min,
      tensorFrobNorm_sub_projMultiTruncatedSVD_sq_singularValues hQ hSVD (fun _ ↦ k)
        (fun _ ↦ hk_min)]
    have hK_spec := projEnergyCutoff_spec Q A hγ1
    change γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
      ∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, g ℓ at hK_spec
    rw [hγ_mul] at hK_spec
    have hsplitK : (∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, g ℓ) +
        (∑ ℓ : Fin (projRank Q A * p) with K ≤ ℓ.1, g ℓ) = ∑ ℓ : Fin (projRank Q A * p), g ℓ := by
      simpa [not_lt] using
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin _ ↦ ℓ.1 < K) g
    linarith
  exact ⟨⟨hγ0, hγ1⟩, hK_le, hImp_le, herr_le⟩

/-- Positive-rank specialization of `projMultiTruncatedSVD_energy_le_projTruncatedSVD`:
when `1 ≤ k` and `k ≤ projRank Q A`, `mode3Prod A Qᴴ ≠ 0` and `0 < γ ≤ 1` hold automatically
without an auxiliary non-vanishing hypothesis. -/
theorem projMultiTruncatedSVD_pos_energy_le_projTruncatedSVD
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD Q A U S V) {k : ℕ} (hk_pos : 1 ≤ k) (hk : k ≤ projRank Q A) :
    let hk_min := hk.trans (projRank_le_min Q A)
    let γ := tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V hk_min) Qᴴ) ^ 2 /
      tensorFrobNorm (mode3Prod A Qᴴ) ^ 2
    let K := projEnergyCutoff Q A γ; let κ := projGlobalSliceRanks Q A K
    (0 < γ ∧ γ ≤ 1) ∧ K ≤ k * p ∧
      projImplicitRank Q
          (projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤ k * p ∧
      tensorFrobNorm
          (A - projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤
        tensorFrobNorm (A - projTruncatedSVD Q U S V hk_min) := by
  intro hk_min γ K κ
  have hr_pos : 0 < projRank Q A := lt_of_lt_of_le Nat.zero_lt_one (hk_pos.trans hk)
  obtain ⟨i₀, _, hi₀_pos⟩ : ∃ i ∈ (Finset.univ : Finset (Fin p)),
      0 < (frontalSlice (mode3Prod A Qᴴ) i).rank := by
    rw [← Finset.lt_sup_iff, ← projRank_def]; exact hr_pos
  have hA : mode3Prod A Qᴴ ≠ 0 := fun h0 ↦ by
    rw [h0, frontalSlice_zero, Matrix.rank_zero] at hi₀_pos; exact lt_irrefl 0 hi₀_pos
  obtain ⟨⟨_, hγ1⟩, hK_le, hImp_le, herr_le⟩ :=
    projMultiTruncatedSVD_energy_le_projTruncatedSVD hQ hSVD hk hA
  have hAk_pos : 0 < tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V hk_min) Qᴴ) ^ 2 := by
    rw [tensorFrobNorm_sq_eq_sum_frontalSlice]
    have hM := isMatrixSVD_iff.mp (hSVD.isMatrixSVD_frontalSlice hQ i₀)
    have hU_st := takeColsMat_mem_stiefelSet hM.1 (hk_min.trans (min_le_left n₁ n₂))
    have hV_st := takeColsMat_mem_stiefelSet hM.2.1 (hk_min.trans (min_le_right n₁ n₂))
    have hσ0_ne : (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i₀)).singularValues 0 ≠ 0 :=
      fun h0 ↦ by
        have hle := (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i₀)
          ).singularValues_eq_zero_iff_le_finrank_range.mp h0
        rw [← rank_eq_finrank_range_toEuclideanLin] at hle; omega
    have h0_pos : 0 < matrixFrobNorm
        (frontalSlice (mode3Prod (projTruncatedSVD Q U S V hk_min) Qᴴ) i₀) ^ 2 := by
      rw [frontalSlice_mode3Prod_projTruncatedSVD hQ,
        matrixFrobNorm_mul_conjTranspose_right_of_mem_stiefelSet hV_st,
        matrixFrobNorm_mul_left_of_mem_stiefelSet hU_st, matrixFrobNorm_sq]
      let r₀ : Fin k := ⟨0, hk_pos⟩
      have hterm : ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i₀)).singularValues 0) ^ 2 ≤
          ‖takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i₀)
            (hk_min.trans (min_le_left n₁ n₂)) (hk_min.trans (min_le_right n₁ n₂)) r₀ r₀‖ ^ 2 := by
        simp [r₀, hM.2.2.2, abs_of_nonneg
          ((toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i₀)).singularValues_nonneg 0)]
      have hrow := Finset.single_le_sum (f := fun c : Fin k ↦
        ‖takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i₀)
          (hk_min.trans (min_le_left n₁ n₂)) (hk_min.trans (min_le_right n₁ n₂)) r₀ c‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
      have hall := Finset.single_le_sum (f := fun r : Fin k ↦ ∑ c : Fin k,
        ‖takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i₀)
          (hk_min.trans (min_le_left n₁ n₂)) (hk_min.trans (min_le_right n₁ n₂)) r c‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
      linarith [sq_pos_of_ne_zero hσ0_ne]
    exact lt_of_lt_of_le h0_pos (Finset.single_le_sum
      (f := fun i : Fin p ↦ matrixFrobNorm
        (frontalSlice (mode3Prod (projTruncatedSVD Q U S V hk_min) Qᴴ) i) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  have hA_pos : 0 < tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 :=
    sq_pos_of_ne_zero (mt tensorFrobNorm_eq_zero_iff.mp hA)
  exact ⟨⟨div_pos hAk_pos hA_pos, hγ1⟩, hK_le, hImp_le, herr_le⟩

end SVDIIvsSVD

end Papers.arxiv_2409_19402
