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

public import Papers.arxiv_2409_19402.EckartYoung

/-!
# Block-Diagonal Transform Presentation, Global Singular-Value Sorting, and `⋆_{Q^H}'`-Multirank

Formalization of the algebraic, sorting, energy-cutoff, and rank foundations of Section 4.1 of
Keegan–Newman (`arXiv:2409.19402`), proved under standard Lean axioms:
1. **Block-diagonal transform presentation**: `frontalBlockDiag`, `frontalBlockDiag_facewiseProd`,
   `frontalBlockDiag_facewiseConjTranspose`, and `frontalBlockDiag_mode3Prod_eq_of_isProjSVD`.
2. **Global singular-value reordering and energy truncation**: `projSingularValueEquiv`,
   `projSortedSingularValues`, `sum_projSortedSingularValues_sq`,
   `exists_tensorFrobNorm_mode3Prod_conjTranspose_ne`, `projGlobalSliceRanks`, and
   `projEnergyCutoff`.
3. **`⋆_{Q^H}'`-multirank, implicit rank, and multi-rank truncated SVD**: `projMultirank`,
   `projImplicitRank`, `projImplicitRank_le_projRank_mul`,
   `projImplicitRank_eq_card_pos_projSortedSingularValues`, and `projMultiTruncatedSVD`.

## Main declarations

- `Papers.arxiv_2409_19402.frontalBlockDiag`,
  `Papers.arxiv_2409_19402.frontalBlockDiag_facewiseProd`,
  `Papers.arxiv_2409_19402.frontalBlockDiag_facewiseConjTranspose`,
  `Papers.arxiv_2409_19402.frontalBlockDiag_mode3Prod_eq_of_isProjSVD`.
- `Papers.arxiv_2409_19402.projSingularValueEquiv`,
  `Papers.arxiv_2409_19402.projSortedSingularValues`,
  `Papers.arxiv_2409_19402.projSortedSingularValues_equiv`,
  `Papers.arxiv_2409_19402.projSortedSingularValues_equiv_eq_re`,
  `Papers.arxiv_2409_19402.projSortedSingularValues_antitone`,
  `Papers.arxiv_2409_19402.sum_projSortedSingularValues_sq`,
  `Papers.arxiv_2409_19402.exists_tensorFrobNorm_mode3Prod_conjTranspose_ne`.
- `Papers.arxiv_2409_19402.projGlobalSliceRanks`,
  `Papers.arxiv_2409_19402.projSingularValueEquiv_lt_iff_lt_projGlobalSliceRanks`,
  `Papers.arxiv_2409_19402.sum_projGlobalSliceRanks_eq_min`,
  `Papers.arxiv_2409_19402.projEnergyCutoff`, `Papers.arxiv_2409_19402.projEnergyCutoff_spec`,
  `Papers.arxiv_2409_19402.projEnergyCutoff_ratio_spec`.
- `Papers.arxiv_2409_19402.projMultirank`, `Papers.arxiv_2409_19402.projImplicitRank`,
  `Papers.arxiv_2409_19402.projImplicitRank_le_projRank_mul`,
  `Papers.arxiv_2409_19402.projImplicitRank_eq_card_pos_projSortedSingularValues`,
  `Papers.arxiv_2409_19402.projMultiTruncatedSVD`.

## Source correspondence

- `\label{eq:blkdiag}` (`04_01_tsvdqII.tex:6–31`): `frontalBlockDiag`,
  `frontalBlockDiag_facewiseProd`, `frontalBlockDiag_facewiseConjTranspose`,
  `frontalBlockDiag_mode3Prod_eq_of_isProjSVD`.
- `\label{eq:singvalreorder}` (`04_01_tsvdqII.tex:35–41`): `projSingularValueEquiv`,
  `projSortedSingularValues`, `projSortedSingularValues_equiv`,
  `projSortedSingularValues_equiv_eq_re`, `projSortedSingularValues_antitone`.
- `\label{alg:tsvdqII_multirank}`, `\label{alg:energy_truncation}` (`04_01_tsvdqII.tex:45–75`):
  `projGlobalSliceRanks`, `projSingularValueEquiv_lt_iff_lt_projGlobalSliceRanks`,
  `projEnergyCutoff`, `projEnergyCutoff_spec`, `projEnergyCutoff_ratio_spec`,
  `exists_tensorFrobNorm_mode3Prod_conjTranspose_ne`.
- `\label{def:multirank}`, `\label{def:implicit_rank}` (`04_01_tsvdqII.tex:79–86`):
  `projMultirank`, `projImplicitRank`, `projImplicitRank_le_projRank_mul`,
  `projImplicitRank_eq_card_pos_projSortedSingularValues`, `projMultiTruncatedSVD`.

## Formalization notes

None in this module; see `Papers.arxiv_2409_19402.SVDII` and `## Formalization Notes` in
`Papers/arxiv_2409_19402/README.md` for the optimality counterexamples and repaired theorems
consuming these definitions.
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix

/-! ### 1. Block-Diagonal Transform Presentation -/

section BlockDiag

variable {n₁ m n₂ n₃ p : ℕ} {R : Type*}

/-- Block-diagonal `(p n₁) × (p n₂)` matrix placing the frontal slices of `A` on the diagonal. -/
def frontalBlockDiag [Zero R] (A : Tensor3 n₁ n₂ p R) :
    Matrix (Fin p × Fin n₁) (Fin p × Fin n₂) R :=
  Matrix.of fun a b ↦ if a.1 = b.1 then frontalSlice A a.1 a.2 b.2 else 0
theorem frontalBlockDiag_def [Zero R] (A : Tensor3 n₁ n₂ p R) :
    frontalBlockDiag A =
      Matrix.of fun a b ↦ if a.1 = b.1 then frontalSlice A a.1 a.2 b.2 else 0 := by rfl
@[simp, grind =] theorem frontalBlockDiag_apply [Zero R] (A : Tensor3 n₁ n₂ p R)
    (a : Fin p × Fin n₁) (b : Fin p × Fin n₂) :
    frontalBlockDiag A a b = if a.1 = b.1 then frontalSlice A a.1 a.2 b.2 else 0 := by rfl

/-- `frontalBlockDiag` converts `facewiseProd` into standard matrix multiplication. -/
theorem frontalBlockDiag_facewiseProd [Semiring R] (A : Tensor3 n₁ m p R) (B : Tensor3 m n₂ p R) :
    frontalBlockDiag (facewiseProd A B) = frontalBlockDiag A * frontalBlockDiag B := by
  ext ⟨i₁, r⟩ ⟨i₂, c⟩; rw [frontalBlockDiag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hi : i₁ = i₂
  · subst hi; simp only [↓reduceIte, frontalSlice_facewiseProd, Matrix.mul_apply]
    rw [Finset.sum_eq_single i₁ (fun k _ hk ↦ by simp [Ne.symm hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  · simp only [hi, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hk : i₁ = k
    · subst hk; simp [hi]
    · simp [hk]

/-- `frontalBlockDiag` intertwines `facewiseConjTranspose` with `Matrix.conjTranspose`. -/
theorem frontalBlockDiag_facewiseConjTranspose [AddMonoid R] [StarAddMonoid R]
    (A : Tensor3 n₁ n₂ p R) :
    frontalBlockDiag (facewiseConjTranspose A) = (frontalBlockDiag A)ᴴ := by
  ext ⟨i₁, c⟩ ⟨i₂, r⟩; rw [frontalBlockDiag_apply, conjTranspose_apply, frontalBlockDiag_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp
  · simp [hi, Ne.symm hi]

/-- Transform-domain block-diagonal presentation of a projected `⋆_{Q^H}'`-SVD. -/
theorem frontalBlockDiag_mode3Prod_eq_of_isProjSVD {𝕜 : Type*} [RCLike 𝕜]
    {Q : Matrix (Fin n₃) (Fin p) 𝕜} (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsProjSVD Q A U S V) :
    frontalBlockDiag (mode3Prod A Qᴴ) = frontalBlockDiag (mode3Prod U Qᴴ) *
      frontalBlockDiag (mode3Prod S Qᴴ) * (frontalBlockDiag (mode3Prod V Qᴴ))ᴴ := by
  have hfact := congrArg (fun Z ↦ mode3Prod Z Qᴴ) (isProjSVD_iff.mp hSVD).1
  rw [mode3Prod_mode3Prod, ← Matrix.mul_assoc Qᴴ Q Qᴴ, mem_stiefelSet_iff.mp hQ, Matrix.one_mul,
    mode3Prod_projProd_conjTranspose hQ, mode3Prod_projProd_conjTranspose hQ] at hfact
  have hVH : mode3Prod (projConjTranspose Q V) Qᴴ = facewiseConjTranspose (mode3Prod V Qᴴ) := by
    rw [projConjTranspose_def, mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one]
  rw [hfact, hVH, frontalBlockDiag_facewiseProd, frontalBlockDiag_facewiseProd,
    frontalBlockDiag_facewiseConjTranspose]

end BlockDiag

/-! ### 2. Global Singular-Value Reordering, Slice-Rank Allocation, and Energy Cutoff -/

section GlobalSorting

variable {n₁ n₂ n₃ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- Bijection `Fin (projRank Q A) × Fin p ≃ Fin (projRank Q A * p)` sorting transform singular
values in nonincreasing order, breaking ties stably along `finProdFinEquiv`. -/
noncomputable def projSingularValueEquiv (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) : Fin (projRank Q A) × Fin p ≃ Fin (projRank Q A * p) :=
  finProdFinEquiv.trans (Tuple.sortDesc fun k : Fin (projRank Q A * p) ↦
    (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) (finProdFinEquiv.symm k).2)).singularValues
      (finProdFinEquiv.symm k).1.1).symm
theorem projSingularValueEquiv_def (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    projSingularValueEquiv Q A = finProdFinEquiv.trans
      (Tuple.sortDesc fun k : Fin (projRank Q A * p) ↦
        (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) (finProdFinEquiv.symm k).2)).singularValues
          (finProdFinEquiv.symm k).1.1).symm := by rfl

/-- Globally sorted vector of the `projRank Q A * p` leading transform singular values of `A`. -/
noncomputable def projSortedSingularValues (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) : Fin (projRank Q A * p) → ℝ :=
  fun ℓ ↦ (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ)
    ((projSingularValueEquiv Q A).symm ℓ).2)).singularValues
      ((projSingularValueEquiv Q A).symm ℓ).1.1
theorem projSortedSingularValues_def (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    projSortedSingularValues Q A = fun ℓ ↦ (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ)
      ((projSingularValueEquiv Q A).symm ℓ).2)).singularValues
        ((projSingularValueEquiv Q A).symm ℓ).1.1 := by rfl

/-- Evaluating `projSortedSingularValues` at `projSingularValueEquiv Q A (j, i)` recovers the `j`-th
singular value of `(A ×₃ Qᴴ)_{:,:,i}`. -/
@[simp, grind =] theorem projSortedSingularValues_equiv (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (j : Fin (projRank Q A)) (i : Fin p) :
    projSortedSingularValues Q A (projSingularValueEquiv Q A (j, i)) =
      (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues j.1 := by
  rw [projSortedSingularValues_def]; simp only [Equiv.symm_apply_apply]

/-- Under `Q ∈ stiefelSet n₃ p 𝕜` and `IsOrderedProjSVD Q A U S V`, the `(j, i)` reordered singular
value equals the real diagonal entry `(S ×₃ Qᴴ)_{j, j, i}`. -/
theorem projSortedSingularValues_equiv_eq_re {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) {A : Tensor3 n₁ n₂ n₃ 𝕜} {U : Tensor3 n₁ n₁ n₃ 𝕜}
    {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜} (hSVD : IsOrderedProjSVD Q A U S V)
    (j : Fin (projRank Q A)) (i : Fin p) :
    projSortedSingularValues Q A (projSingularValueEquiv Q A (j, i)) = RCLike.re (mode3Prod S Qᴴ
      (Fin.castLE ((projRank_le_min Q A).trans (min_le_left n₁ n₂)) j)
      (Fin.castLE ((projRank_le_min Q A).trans (min_le_right n₁ n₂)) j) i) := by
  rw [projSortedSingularValues_equiv]
  have hS := congrArg (fun M ↦ M (Fin.castLE ((projRank_le_min Q A).trans (min_le_left n₁ n₂)) j)
      (Fin.castLE ((projRank_le_min Q A).trans (min_le_right n₁ n₂)) j))
    (isMatrixSVD_iff.mp (hSVD.isMatrixSVD_frontalSlice hQ i)).2.2.2
  simp only [frontalSlice_apply, singularValueDiagMatrix_apply, Fin.val_castLE, ↓reduceIte] at hS
  rw [hS, RCLike.ofReal_re]

/-- Every entry of `projSortedSingularValues` is nonnegative. -/
theorem projSortedSingularValues_nonneg (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (ℓ : Fin (projRank Q A * p)) : 0 ≤ projSortedSingularValues Q A ℓ := by
  rw [projSortedSingularValues_def]
  exact (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ)
    ((projSingularValueEquiv Q A).symm ℓ).2)).singularValues_nonneg _

/-- `projSortedSingularValues Q A` is antitone across `Fin (projRank Q A * p)`. -/
theorem projSortedSingularValues_antitone (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) : Antitone (projSortedSingularValues Q A) := by
  let f : Fin (projRank Q A * p) → ℝ := fun k ↦
    (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) (finProdFinEquiv.symm k).2)).singularValues
      (finProdFinEquiv.symm k).1.1
  have heq : projSortedSingularValues Q A = f ∘ Tuple.sortDesc f := by
    funext ℓ; rw [projSortedSingularValues_def, projSingularValueEquiv_def]; rfl
  rw [heq]; exact Tuple.antitone_sortDesc f

/-- For each slice `i : Fin p`, `j ↦ projSingularValueEquiv Q A (j, i)` is strictly increasing. -/
theorem projSingularValueEquiv_strictMono_left (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (i : Fin p) :
    StrictMono fun j : Fin (projRank Q A) ↦ projSingularValueEquiv Q A (j, i) := by
  let f : Fin (projRank Q A * p) → ℝ := fun k ↦
    (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) (finProdFinEquiv.symm k).2)).singularValues
      (finProdFinEquiv.symm k).1.1
  let σ : Equiv.Perm (Fin (projRank Q A * p)) := Tuple.sortDesc f
  intro j₁ j₂ hj₁₂; rw [projSingularValueEquiv_def]
  change σ⁻¹ (finProdFinEquiv (j₁, i)) < σ⁻¹ (finProdFinEquiv (j₂, i))
  set k₁ : Fin (projRank Q A * p) := finProdFinEquiv (j₁, i)
  set k₂ : Fin (projRank Q A * p) := finProdFinEquiv (j₂, i)
  have hk₁₂ : k₁ < k₂ := by
    rw [Fin.lt_def]; change i.1 + p * j₁.1 < i.1 + p * j₂.1
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hj₁₂ i.pos) i.1
  have hf_ge : f k₂ ≤ f k₁ := by
    dsimp only [f, k₁, k₂]; simp only [Equiv.symm_apply_apply]
    exact (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues_antitone
      (Fin.val_le_of_le hj₁₂.le)
  by_contra hnot; have hle : σ⁻¹ k₂ ≤ σ⁻¹ k₁ := not_lt.mp hnot
  have hf_le : f k₁ ≤ f k₂ := by simpa [σ] using Tuple.antitone_sortDesc f hle
  exact (not_le_of_gt hk₁₂)
    (((Tuple.isStable_iff f σ).mp (Tuple.isStable_sortDesc f) (le_antisymm hf_ge hf_le)).mpr hle)

/-- Transform-slice singular values at index `m ≥ projRank Q A` vanish. -/
theorem singularValues_frontalSlice_eq_zero_of_projRank_le (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (i : Fin p) {m : ℕ} (hm : projRank Q A ≤ m) :
    (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)).singularValues m = 0 := by
  have hrank : (frontalSlice (mode3Prod A Qᴴ) i).rank ≤ projRank Q A := by
    rw [projRank_def]
    exact Finset.le_sup (f := fun l : Fin p ↦ (frontalSlice (mode3Prod A Qᴴ) l).rank)
      (Finset.mem_univ i)
  refine (toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)
      ).singularValues_eq_zero_iff_le_finrank_range.mpr ?_
  rw [← rank_eq_finrank_range_toEuclideanLin]; exact hrank.trans hm

/-- The sum of squares of `projSortedSingularValues Q A` equals `‖A ×₃ Qᴴ‖_F ^ 2`. -/
theorem sum_projSortedSingularValues_sq (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    ∑ ℓ : Fin (projRank Q A * p), projSortedSingularValues Q A ℓ ^ 2 =
      tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 := by
  rw [← (projSingularValueEquiv Q A).sum_comp (fun ℓ ↦ projSortedSingularValues Q A ℓ ^ 2),
    Fintype.sum_prod_type, Finset.sum_comm, tensorFrobNorm_sq_eq_sum_frontalSlice]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [projSortedSingularValues_equiv]; rw [matrixFrobNorm_sq_eq_sum_singularValues_sq]
  have hr₁ : projRank Q A ≤ n₁ := (projRank_le_min Q A).trans (min_le_left n₁ n₂)
  refine Finset.sum_bij_ne_zero (fun (j : Fin (projRank Q A)) _ _ ↦ Fin.castLE hr₁ j)
    (fun _ _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ _ _ h ↦ Fin.castLE_injective hr₁ h)
    (fun j _ hne ↦ ?_) (fun _ _ _ ↦ rfl)
  have hjlt : j.1 < projRank Q A := by
    by_contra hnot
    exact hne (by rw [singularValues_frontalSlice_eq_zero_of_projRank_le Q A i (not_lt.mp hnot),
      zero_pow two_ne_zero])
  exact ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, hne, by ext; rfl⟩

/-- Explicit complex Stiefel witness (`2 × 2 × 2`, `p = 1 < n₃ = 2`) where `‖A ×₃ Qᴴ‖_F ≠ ‖A‖_F`. -/
theorem exists_tensorFrobNorm_mode3Prod_conjTranspose_ne :
    ∃ (Q : Matrix (Fin 2) (Fin 1) ℂ) (A : Tensor3 2 2 2 ℂ),
      Q ∈ stiefelSet 2 1 ℂ ∧ tensorFrobNorm (mode3Prod A Qᴴ) ≠ tensorFrobNorm A := by
  have hp : 1 ≤ 2 := by decide
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ stiefelSet 2 2 ℂ := by simp [mem_stiefelSet_iff]
  let Q₀ : Matrix (Fin 2) (Fin 1) ℂ := takeColsMat 1 hp
  let A₀ : Tensor3 2 2 2 ℂ := fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 1 then 1 else 0
  refine ⟨Q₀, A₀, takeColsMat_mem_stiefelSet hI hp, ?_⟩
  have hAQ : mode3Prod A₀ Q₀ᴴ = 0 := by
    funext i j l; rw [mode3Prod_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [A₀, Q₀, Matrix.one_apply]
  have hAne : A₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun X : Tensor3 2 2 2 ℂ ↦ X 0 0 1) h0; simp [A₀] at hval
  rw [hAQ, tensorFrobNorm_zero]; exact fun hEq ↦ hAne (tensorFrobNorm_eq_zero_iff.mp hEq.symm)

/-- Slice-rank tuple counting singular values on slice `i` among the globally top `K` entries. -/
noncomputable def projGlobalSliceRanks (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (K : ℕ) : Fin p → ℕ :=
  fun i ↦ (Finset.univ.filter fun j : Fin (projRank Q A) ↦
    (projSingularValueEquiv Q A (j, i)).1 < K).card
theorem projGlobalSliceRanks_def (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (K : ℕ) :
    projGlobalSliceRanks Q A K = fun i ↦ (Finset.univ.filter fun j : Fin (projRank Q A) ↦
      (projSingularValueEquiv Q A (j, i)).1 < K).card := by rfl
@[simp, grind =] theorem projGlobalSliceRanks_apply (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (K : ℕ) (i : Fin p) :
    projGlobalSliceRanks Q A K i = (Finset.univ.filter fun j : Fin (projRank Q A) ↦
      (projSingularValueEquiv Q A (j, i)).1 < K).card := by rfl

/-- Each entry of `projGlobalSliceRanks Q A K` is at most `projRank Q A`. -/
theorem projGlobalSliceRanks_le_projRank (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (K : ℕ) (i : Fin p) : projGlobalSliceRanks Q A K i ≤ projRank Q A := by
  rw [projGlobalSliceRanks_apply]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Each entry of `projGlobalSliceRanks Q A K` is at most `min n₁ n₂`. -/
theorem projGlobalSliceRanks_le_min (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (K : ℕ) (i : Fin p) : projGlobalSliceRanks Q A K i ≤ min n₁ n₂ :=
  (projGlobalSliceRanks_le_projRank Q A K i).trans (projRank_le_min Q A)

/-- Prefix characterization: `(projSingularValueEquiv Q A (j, i)).1 < K` holds iff
`j.1 < projGlobalSliceRanks Q A K i`. -/
theorem projSingularValueEquiv_lt_iff_lt_projGlobalSliceRanks (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (K : ℕ) (j : Fin (projRank Q A)) (i : Fin p) :
    (projSingularValueEquiv Q A (j, i)).1 < K ↔ j.1 < projGlobalSliceRanks Q A K i := by
  rw [projGlobalSliceRanks_apply]
  refine (Fin.lt_card_filter_univ_iff_apply_of_imp
    (fun j' : Fin (projRank Q A) ↦ (projSingularValueEquiv Q A (j', i)).1 < K) ?_).symm
  exact fun j₁ j₂ hj₁₂ hj₂ ↦ lt_of_le_of_lt
    (Fin.val_le_of_le ((projSingularValueEquiv_strictMono_left Q A i).monotone hj₁₂)) hj₂

private lemma sum_card_filter_prod_equiv {a b c : ℕ} (e : Fin a × Fin b ≃ Fin c)
    (P : Fin c → Prop) [DecidablePred P] :
    (∑ i : Fin b, (Finset.univ.filter fun j : Fin a ↦ P (e (j, i))).card) =
      (Finset.univ.filter P).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm,
    ← Fintype.sum_prod_type (f := fun x : Fin a × Fin b ↦ if P (e x) then 1 else 0),
    e.sum_comp (fun y : Fin c ↦ if P y then 1 else 0)]

/-- The sum of `projGlobalSliceRanks Q A K` across slices is `min (projRank Q A * p) K`. -/
theorem sum_projGlobalSliceRanks_eq_min (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (K : ℕ) : ∑ i : Fin p, projGlobalSliceRanks Q A K i = min (projRank Q A * p) K := by
  simp_rw [projGlobalSliceRanks_apply]
  rw [sum_card_filter_prod_equiv (projSingularValueEquiv Q A) (fun ℓ ↦ ℓ.1 < K),
    Fin.card_filter_val_lt]

/-- The total slice-rank budget `∑ i, projGlobalSliceRanks Q A K i` never exceeds `K`. -/
theorem sum_projGlobalSliceRanks_le (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (K : ℕ) : ∑ i : Fin p, projGlobalSliceRanks Q A K i ≤ K := by
  rw [sum_projGlobalSliceRanks_eq_min]; exact min_le_right _ _

/-- When `K ≤ projRank Q A * p`, `∑ i, projGlobalSliceRanks Q A K i` equals `K` exactly. -/
theorem sum_projGlobalSliceRanks_eq (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    {K : ℕ} (hK : K ≤ projRank Q A * p) : ∑ i : Fin p, projGlobalSliceRanks Q A K i = K := by
  rw [sum_projGlobalSliceRanks_eq_min]; exact min_eq_right hK

/-- First global cutoff `K ≤ projRank Q A * p` capturing at least `γ * ‖A ×₃ Qᴴ‖_F ^ 2`. -/
noncomputable def projEnergyCutoff (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (γ : ℝ) : ℕ :=
  sInf {K : ℕ | K ≤ projRank Q A * p ∧ γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
    ∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, projSortedSingularValues Q A ℓ ^ 2}
theorem projEnergyCutoff_def (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) (γ : ℝ) :
    projEnergyCutoff Q A γ = sInf {K : ℕ | K ≤ projRank Q A * p ∧
      γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
        ∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, projSortedSingularValues Q A ℓ ^ 2} := by rfl

private lemma projEnergyCutoff_set_nonempty (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) {γ : ℝ} (hγ : γ ≤ 1) :
    {K : ℕ | K ≤ projRank Q A * p ∧ γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
      ∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, projSortedSingularValues Q A ℓ ^ 2}.Nonempty := by
  refine ⟨projRank Q A * p, le_rfl, ?_⟩
  have hfilt : (Finset.univ.filter fun ℓ : Fin (projRank Q A * p) ↦
      ℓ.1 < projRank Q A * p) = Finset.univ := by ext ℓ; simp
  rw [hfilt, sum_projSortedSingularValues_sq]
  nlinarith [sq_nonneg (tensorFrobNorm (mode3Prod A Qᴴ))]

/-- For `γ ≤ 1`, `projEnergyCutoff Q A γ` is at most `projRank Q A * p`. -/
theorem projEnergyCutoff_le (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) {γ : ℝ}
    (hγ : γ ≤ 1) : projEnergyCutoff Q A γ ≤ projRank Q A * p := by
  rw [projEnergyCutoff_def]; exact (Nat.sInf_mem (projEnergyCutoff_set_nonempty Q A hγ)).1

/-- For `γ ≤ 1`, the top `projEnergyCutoff Q A γ` squared singular values capture at least
`γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2`. -/
theorem projEnergyCutoff_spec (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) {γ : ℝ}
    (hγ : γ ≤ 1) : γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
      ∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < projEnergyCutoff Q A γ,
        projSortedSingularValues Q A ℓ ^ 2 := by
  rw [projEnergyCutoff_def]; exact (Nat.sInf_mem (projEnergyCutoff_set_nonempty Q A hγ)).2

/-- Minimality of `projEnergyCutoff` among `K ≤ projRank Q A * p` meeting the bound. -/
theorem projEnergyCutoff_le_of_bound {Q : Matrix (Fin n₃) (Fin p) 𝕜} {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {γ : ℝ} {K : ℕ} (hK : K ≤ projRank Q A * p)
    (hsum : γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
      ∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, projSortedSingularValues Q A ℓ ^ 2) :
    projEnergyCutoff Q A γ ≤ K := by
  rw [projEnergyCutoff_def]; exact Nat.sInf_le ⟨hK, hsum⟩

/-- Guarded relative-energy equivalence when `mode3Prod A Qᴴ ≠ 0`. -/
theorem le_div_sum_projSortedSingularValues_sq_iff {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    {A : Tensor3 n₁ n₂ n₃ 𝕜} (hA : mode3Prod A Qᴴ ≠ 0) (γ : ℝ) (K : ℕ) :
    γ ≤ (∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, projSortedSingularValues Q A ℓ ^ 2) /
        (∑ ℓ : Fin (projRank Q A * p), projSortedSingularValues Q A ℓ ^ 2) ↔
      γ * tensorFrobNorm (mode3Prod A Qᴴ) ^ 2 ≤
        ∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < K, projSortedSingularValues Q A ℓ ^ 2 := by
  rw [sum_projSortedSingularValues_sq]
  exact le_div_iff₀ (sq_pos_of_ne_zero (mt tensorFrobNorm_eq_zero_iff.mp hA))

/-- Normalized relative-energy ratio inequality for `projEnergyCutoff Q A γ`. -/
theorem projEnergyCutoff_ratio_spec {Q : Matrix (Fin n₃) (Fin p) 𝕜} {A : Tensor3 n₁ n₂ n₃ 𝕜}
    (hA : mode3Prod A Qᴴ ≠ 0) {γ : ℝ} (hγ : γ ≤ 1) :
    γ ≤ (∑ ℓ : Fin (projRank Q A * p) with ℓ.1 < projEnergyCutoff Q A γ,
          projSortedSingularValues Q A ℓ ^ 2) /
        (∑ ℓ : Fin (projRank Q A * p), projSortedSingularValues Q A ℓ ^ 2) :=
  (le_div_sum_projSortedSingularValues_sq_iff hA γ (projEnergyCutoff Q A γ)).mpr
    (projEnergyCutoff_spec Q A hγ)

/-! ### 3. `⋆_{Q^H}'`-Multirank, `⋆_{Q^H}'`-Implicit Rank, and Multi-Rank Truncated SVD -/

/-- The `⋆_{Q^H}'`-multirank tuple `i ↦ ((A ×₃ Qᴴ)_{:,:,i}).rank` of an order-`3` tensor `A`. -/
noncomputable def projMultirank (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    Fin p → ℕ := fun i ↦ (frontalSlice (mode3Prod A Qᴴ) i).rank
theorem projMultirank_def (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    projMultirank Q A = fun i ↦ (frontalSlice (mode3Prod A Qᴴ) i).rank := by rfl
@[simp, grind =] theorem projMultirank_apply (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) (i : Fin p) :
    projMultirank Q A i = (frontalSlice (mode3Prod A Qᴴ) i).rank := by rfl

/-- Each slice rank `projMultirank Q A i` is bounded above by `projRank Q A`. -/
theorem projMultirank_le_projRank (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (i : Fin p) : projMultirank Q A i ≤ projRank Q A := by
  rw [projMultirank_apply, projRank_def]
  exact Finset.le_sup (f := fun l : Fin p ↦ (frontalSlice (mode3Prod A Qᴴ) l).rank)
    (Finset.mem_univ i)

/-- The `⋆_{Q^H}'`-implicit rank `∑ i : Fin p, projMultirank Q A i` of an order-`3` tensor `A`. -/
noncomputable def projImplicitRank (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) : ℕ :=
  ∑ i : Fin p, projMultirank Q A i
theorem projImplicitRank_def (Q : Matrix (Fin n₃) (Fin p) 𝕜) (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    projImplicitRank Q A = ∑ i : Fin p, projMultirank Q A i := by rfl

/-- Any tensor `A` of `⋆_{Q^H}'`-rank `r = projRank Q A` has `projImplicitRank Q A ≤ r * p`. -/
theorem projImplicitRank_le_projRank_mul (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) : projImplicitRank Q A ≤ projRank Q A * p := by
  rw [projImplicitRank_def]
  calc ∑ i : Fin p, projMultirank Q A i
      ≤ ∑ _ : Fin p, projRank Q A := Finset.sum_le_sum fun i _ ↦ projMultirank_le_projRank Q A i
    _ = projRank Q A * p := by simp [Nat.mul_comm]

/-- `projImplicitRank Q A` counts positive entries in `projSortedSingularValues Q A`. -/
theorem projImplicitRank_eq_card_pos_projSortedSingularValues (Q : Matrix (Fin n₃) (Fin p) 𝕜)
    (A : Tensor3 n₁ n₂ n₃ 𝕜) :
    projImplicitRank Q A = (Finset.univ.filter fun ℓ : Fin (projRank Q A * p) ↦
      0 < projSortedSingularValues Q A ℓ).card := by
  rw [← sum_card_filter_prod_equiv (projSingularValueEquiv Q A)
    (fun ℓ ↦ 0 < projSortedSingularValues Q A ℓ), projImplicitRank_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let L := toEuclideanLin (frontalSlice (mode3Prod A Qᴴ) i)
  have hfilt : (Finset.univ.filter fun j : Fin (projRank Q A) ↦
      0 < projSortedSingularValues Q A (projSingularValueEquiv Q A (j, i))) =
      Finset.univ.filter (fun j : Fin (projRank Q A) ↦ j.1 < projMultirank Q A i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, projSortedSingularValues_equiv,
      projMultirank_apply]
    refine ⟨fun hpos ↦ ?_, fun hlt ↦ lt_of_le_of_ne (L.singularValues_nonneg j.1)
      (Ne.symm fun h0 ↦ ?_)⟩
    · by_contra hnot
      have hge : Module.finrank 𝕜 (LinearMap.range L) ≤ j.1 := by
        rw [← rank_eq_finrank_range_toEuclideanLin]; exact not_lt.mp hnot
      exact hpos.ne' (L.singularValues_eq_zero_iff_le_finrank_range.mpr hge)
    · have hle := L.singularValues_eq_zero_iff_le_finrank_range.mp h0
      rw [← rank_eq_finrank_range_toEuclideanLin] at hle; exact (not_le_of_gt hlt) hle
  rw [hfilt, Fin.card_filter_val_lt]; exact (min_eq_right (projMultirank_le_projRank Q A i)).symm

end GlobalSorting

section ProjMultiTruncatedSVD

variable {n₁ n₂ n₃ p : ℕ}

section Algebraic

variable {R : Type*}

/-- Multi-rank truncated `⋆_{Q^H}'`-SVDII approximant retaining the top `κ i` singular vectors and
values on each transform-domain frontal slice `i : Fin p` and returning via `×₃ Q`. -/
def projMultiTruncatedSVD [Semiring R] [StarRing R] (Q : Matrix (Fin n₃) (Fin p) R)
    (U : Tensor3 n₁ n₁ n₃ R) (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R)
    (κ : Fin p → ℕ) (hκ : ∀ i, κ i ≤ min n₁ n₂) : Tensor3 n₁ n₂ n₃ R :=
  mode3Prod (ofFrontalSlices fun i : Fin p ↦
    takeColsMat (frontalSlice (mode3Prod U Qᴴ) i) ((hκ i).trans (min_le_left n₁ n₂)) *
      takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i)
        ((hκ i).trans (min_le_left n₁ n₂)) ((hκ i).trans (min_le_right n₁ n₂)) *
      (takeColsMat (frontalSlice (mode3Prod V Qᴴ) i) ((hκ i).trans (min_le_right n₁ n₂)))ᴴ) Q
theorem projMultiTruncatedSVD_def [Semiring R] [StarRing R] (Q : Matrix (Fin n₃) (Fin p) R)
    (U : Tensor3 n₁ n₁ n₃ R) (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R)
    (κ : Fin p → ℕ) (hκ : ∀ i, κ i ≤ min n₁ n₂) :
    projMultiTruncatedSVD Q U S V κ hκ = mode3Prod (ofFrontalSlices fun i : Fin p ↦
      takeColsMat (frontalSlice (mode3Prod U Qᴴ) i) ((hκ i).trans (min_le_left n₁ n₂)) *
        takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i)
          ((hκ i).trans (min_le_left n₁ n₂)) ((hκ i).trans (min_le_right n₁ n₂)) *
        (takeColsMat (frontalSlice (mode3Prod V Qᴴ) i) ((hκ i).trans (min_le_right n₁ n₂)))ᴴ)
      Q := by rfl

/-- For `Q ∈ stiefelSet n₃ p R`, the `i`-th transform slice of `projMultiTruncatedSVD` is the
rank-`κ i` truncated slice product. -/
theorem frontalSlice_mode3Prod_projMultiTruncatedSVD [Semiring R] [StarRing R]
    {Q : Matrix (Fin n₃) (Fin p) R} (hQ : Q ∈ stiefelSet n₃ p R) (U : Tensor3 n₁ n₁ n₃ R)
    (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R) (κ : Fin p → ℕ)
    (hκ : ∀ i, κ i ≤ min n₁ n₂) (i : Fin p) :
    frontalSlice (mode3Prod (projMultiTruncatedSVD Q U S V κ hκ) Qᴴ) i =
      takeColsMat (frontalSlice (mode3Prod U Qᴴ) i) ((hκ i).trans (min_le_left n₁ n₂)) *
        takeTopLeftMat (frontalSlice (mode3Prod S Qᴴ) i)
          ((hκ i).trans (min_le_left n₁ n₂)) ((hκ i).trans (min_le_right n₁ n₂)) *
        (takeColsMat (frontalSlice (mode3Prod V Qᴴ) i) ((hκ i).trans (min_le_right n₁ n₂)))ᴴ := by
  rw [projMultiTruncatedSVD_def, mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one,
    frontalSlice_ofFrontalSlices]

/-- For `Q ∈ stiefelSet n₃ p R`, `projMultiTruncatedSVD` vanishes along `1 - Q * Qᴴ`. -/
theorem mode3Prod_projMultiTruncatedSVD_orth_eq_zero [Ring R] [StarRing R]
    {Q : Matrix (Fin n₃) (Fin p) R} (hQ : Q ∈ stiefelSet n₃ p R) (U : Tensor3 n₁ n₁ n₃ R)
    (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R) (κ : Fin p → ℕ)
    (hκ : ∀ i, κ i ≤ min n₁ n₂) :
    mode3Prod (projMultiTruncatedSVD Q U S V κ hκ) (1 - Q * Qᴴ) = 0 := by
  rw [projMultiTruncatedSVD_def, mode3Prod_mode3Prod, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc Q Qᴴ Q, mem_stiefelSet_iff.mp hQ, Matrix.mul_one, sub_self,
    mode3Prod_zero_right]

/-- With constant multirank `fun _ ↦ k`, `projMultiTruncatedSVD` equals `projTruncatedSVD`. -/
theorem projMultiTruncatedSVD_const_eq_projTruncatedSVD [Semiring R] [StarRing R]
    {Q : Matrix (Fin n₃) (Fin p) R} (hQ : Q ∈ stiefelSet n₃ p R) (U : Tensor3 n₁ n₁ n₃ R)
    (S : Tensor3 n₁ n₂ n₃ R) (V : Tensor3 n₂ n₂ n₃ R) {k : ℕ} (hk : k ≤ min n₁ n₂) :
    projMultiTruncatedSVD Q U S V (fun _ ↦ k) (fun _ ↦ hk) = projTruncatedSVD Q U S V hk := by
  rw [projMultiTruncatedSVD_def, projTruncatedSVD_eq_mode3Prod_transform hQ]

end Algebraic

section RCLikeBounds

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Each slice of `projMultiTruncatedSVD Q U S V κ hκ` has `⋆_{Q^H}'`-multirank at most `κ i`. -/
theorem projMultirank_projMultiTruncatedSVD_le {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (U : Tensor3 n₁ n₁ n₃ 𝕜) (S : Tensor3 n₁ n₂ n₃ 𝕜)
    (V : Tensor3 n₂ n₂ n₃ 𝕜) (κ : Fin p → ℕ) (hκ : ∀ i, κ i ≤ min n₁ n₂) (i : Fin p) :
    projMultirank Q (projMultiTruncatedSVD Q U S V κ hκ) i ≤ κ i := by
  rw [projMultirank_apply, frontalSlice_mode3Prod_projMultiTruncatedSVD hQ]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- The `⋆_{Q^H}'`-implicit rank of `projMultiTruncatedSVD Q U S V κ hκ` is at most `∑ i, κ i`. -/
theorem projImplicitRank_projMultiTruncatedSVD_le {Q : Matrix (Fin n₃) (Fin p) 𝕜}
    (hQ : Q ∈ stiefelSet n₃ p 𝕜) (U : Tensor3 n₁ n₁ n₃ 𝕜) (S : Tensor3 n₁ n₂ n₃ 𝕜)
    (V : Tensor3 n₂ n₂ n₃ 𝕜) (κ : Fin p → ℕ) (hκ : ∀ i, κ i ≤ min n₁ n₂) :
    projImplicitRank Q (projMultiTruncatedSVD Q U S V κ hκ) ≤ ∑ i : Fin p, κ i := by
  rw [projImplicitRank_def]
  exact Finset.sum_le_sum fun i _ ↦ projMultirank_projMultiTruncatedSVD_le hQ U S V κ hκ i

end RCLikeBounds

end ProjMultiTruncatedSVD

end Papers.arxiv_2409_19402
