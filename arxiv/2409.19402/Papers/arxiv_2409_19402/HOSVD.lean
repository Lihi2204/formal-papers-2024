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

public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Papers.arxiv_2409_19402.SVDII

/-!
# Comparison of `⋆_{Q^H}'`-SVD and `⋆_{Q^H}'`-SVDII to Truncated Higher-Order SVD

Formalization of Section 4.2 (`\label{sec:hosvd}`, `04_02_hosvd.tex`) of Keegan–Newman
(`arXiv:2409.19402`), proved under standard Lean axioms:
1. **HOSVD core tensor, truncated HOSVD, and `TuckerDecomp` bridge**: `hosvdCore`,
   `hosvdCore_eq_mode1_mode2_mode3`, `truncatedHOSVD`, `truncatedHOSVD_eq_mode_proj`,
   `hosvdTuckerDecomp`, `eval_hosvdTuckerDecomp`, orthogonal mode-`3` complement vanishing
   `mode3Prod_truncatedHOSVD_orth_eq_zero`, transform-slice factorization
   `frontalSlice_mode3Prod_truncatedHOSVD`, and transform-slice / `⋆_{Q^H}'`-rank bounds
   `rank_frontalSlice_mode3Prod_truncatedHOSVD_le`, `projRank_truncatedHOSVD_le`.
2. **`⋆_{Q^H}'`-SVD / `⋆_{Q^H}'`-SVDII dominance and mode-SVD tail bounds**:
   `projTruncatedSVD_le_truncatedHOSVD`, energy-matched dominance
   `projMultiTruncatedSVD_energy_le_truncatedHOSVD` and positive-rank dominance
   `projMultiTruncatedSVD_pos_energy_le_truncatedHOSVD` combining `\label{thm:projhosvd}` with
   `\label{thm:tsvdqII_vs_tsvdq}`, mode-unfolding singular-value tail bound
   `tensorFrobNorm_sub_truncatedHOSVD_sq_le`, and combined bound
   `tensorFrobNorm_sub_projTruncatedSVD_sq_le_modeSVD_tails`.

## Main declarations

- `Papers.arxiv_2409_19402.hosvdCore`,
  `Papers.arxiv_2409_19402.hosvdCore_eq_mode1_mode2_mode3`,
  `Papers.arxiv_2409_19402.truncatedHOSVD`,
  `Papers.arxiv_2409_19402.truncatedHOSVD_eq_mode_proj`,
  `Papers.arxiv_2409_19402.hosvdTuckerDecomp`,
  `Papers.arxiv_2409_19402.eval_hosvdTuckerDecomp`,
  `Papers.arxiv_2409_19402.mode3Prod_truncatedHOSVD_orth_eq_zero`,
  `Papers.arxiv_2409_19402.frontalSlice_mode3Prod_truncatedHOSVD`,
  `Papers.arxiv_2409_19402.rank_frontalSlice_mode3Prod_truncatedHOSVD_le`,
  `Papers.arxiv_2409_19402.projRank_truncatedHOSVD_le`.
- `Papers.arxiv_2409_19402.projTruncatedSVD_le_truncatedHOSVD`,
  `Papers.arxiv_2409_19402.projMultiTruncatedSVD_energy_le_truncatedHOSVD`,
  `Papers.arxiv_2409_19402.projMultiTruncatedSVD_pos_energy_le_truncatedHOSVD`,
  `Papers.arxiv_2409_19402.tensorFrobNorm_sub_truncatedHOSVD_sq_le`,
  `Papers.arxiv_2409_19402.tensorFrobNorm_sub_projTruncatedSVD_sq_le_modeSVD_tails`.

## Source correspondence

- `04_02_hosvd.tex`, `\label{sec:hosvd}`:
  - `\label{eq:modek_svd}` (`04_02_hosvd.tex:4–14, 25–32`): `hosvdCore`,
    `hosvdCore_eq_mode1_mode2_mode3`, `truncatedHOSVD`, `truncatedHOSVD_eq_mode_proj`,
    `hosvdTuckerDecomp`, `eval_hosvdTuckerDecomp`, `mode3Prod_truncatedHOSVD_orth_eq_zero`,
    `frontalSlice_mode3Prod_truncatedHOSVD`, `rank_frontalSlice_mode3Prod_truncatedHOSVD_le`,
    `projRank_truncatedHOSVD_le`, `tensorFrobNorm_sub_truncatedHOSVD_sq_le`,
    `tensorFrobNorm_sub_projTruncatedSVD_sq_le_modeSVD_tails`.
  - `\label{thm:projhosvd}` and concluding `⋆_{Q^H}'`-SVDII comparison (`04_02_hosvd.tex:15–36`):
    `projTruncatedSVD_le_truncatedHOSVD`, `projMultiTruncatedSVD_energy_le_truncatedHOSVD`,
    `projMultiTruncatedSVD_pos_energy_le_truncatedHOSVD`.

## Formalization Notes

None. (`04_02_hosvd.tex:8` writes `\mathbb{R}^{k_1 \times k_2 \times k_3}` for the core-tensor
ambient space of `\mathcal{A} \in \mathbb{C}^{n_1 \times n_2 \times n_3}`; `hosvdCore` types the
core tensor over the ambient scalar ring `R`, covering `ℂ` and general `RCLike` scalars.)
-/

public section

namespace Papers.arxiv_2409_19402

open Matrix

/-! ### 1. HOSVD Core Tensor, Truncated HOSVD, `TuckerDecomp` Bridge, and Slice Rank -/

section HOSVDDefs

variable {n₁ n₂ n₃ k₁ k₂ k₃ : ℕ} {R : Type*}

section Semiring

variable [Semiring R] [StarRing R]

/-- Core tensor `((A ×₃ U₃(:, 1:k₃)ᴴ) ×₁ U₁(:, 1:k₁)ᴴ) ×₂ U₂(:, 1:k₂)ᴴ` of the truncated
higher-order SVD. -/
def hosvdCore (A : Tensor3 n₁ n₂ n₃ R) (U₁ : Matrix (Fin n₁) (Fin n₁) R)
    (U₂ : Matrix (Fin n₂) (Fin n₂) R) (U₃ : Matrix (Fin n₃) (Fin n₃) R)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) : Tensor3 k₁ k₂ k₃ R :=
  mode2Prod (mode1Prod (mode3Prod A (takeColsMat U₃ hk₃)ᴴ) (takeColsMat U₁ hk₁)ᴴ)
    (takeColsMat U₂ hk₂)ᴴ
theorem hosvdCore_def (A : Tensor3 n₁ n₂ n₃ R) (U₁ : Matrix (Fin n₁) (Fin n₁) R)
    (U₂ : Matrix (Fin n₂) (Fin n₂) R) (U₃ : Matrix (Fin n₃) (Fin n₃) R)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) :
    hosvdCore A U₁ U₂ U₃ hk₁ hk₂ hk₃ =
      mode2Prod (mode1Prod (mode3Prod A (takeColsMat U₃ hk₃)ᴴ) (takeColsMat U₁ hk₁)ᴴ)
        (takeColsMat U₂ hk₂)ᴴ := by rfl

/-- Truncated higher-order SVD approximant
`((G ×₁ U₁(:, 1:k₁)) ×₂ U₂(:, 1:k₂)) ×₃ U₃(:, 1:k₃)` of multilinear target dimensions
`(k₁, k₂, k₃)`. -/
def truncatedHOSVD (A : Tensor3 n₁ n₂ n₃ R) (U₁ : Matrix (Fin n₁) (Fin n₁) R)
    (U₂ : Matrix (Fin n₂) (Fin n₂) R) (U₃ : Matrix (Fin n₃) (Fin n₃) R)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) : Tensor3 n₁ n₂ n₃ R :=
  mode3Prod
    (mode2Prod (mode1Prod (hosvdCore A U₁ U₂ U₃ hk₁ hk₂ hk₃) (takeColsMat U₁ hk₁))
      (takeColsMat U₂ hk₂))
    (takeColsMat U₃ hk₃)
theorem truncatedHOSVD_def (A : Tensor3 n₁ n₂ n₃ R) (U₁ : Matrix (Fin n₁) (Fin n₁) R)
    (U₂ : Matrix (Fin n₂) (Fin n₂) R) (U₃ : Matrix (Fin n₃) (Fin n₃) R)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) :
    truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hk₃ =
      mode3Prod
        (mode2Prod (mode1Prod (hosvdCore A U₁ U₂ U₃ hk₁ hk₂ hk₃) (takeColsMat U₁ hk₁))
          (takeColsMat U₂ hk₂))
        (takeColsMat U₃ hk₃) := by rfl

/-- Bundled `Matrix.TuckerDecomp` representation of the `(k₁, k₂, k₃)`-truncated HOSVD with core
`hosvdCore A U₁ U₂ U₃ hk₁ hk₂ hk₃` and truncated mode factors `takeColsMat Uᵢ hkᵢ`. -/
def hosvdTuckerDecomp (A : Tensor3 n₁ n₂ n₃ R) (U₁ : Matrix (Fin n₁) (Fin n₁) R)
    (U₂ : Matrix (Fin n₂) (Fin n₂) R) (U₃ : Matrix (Fin n₃) (Fin n₃) R)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) :
    TuckerDecomp 3 ![n₁, n₂, n₃] ![k₁, k₂, k₃] R where
  core idx := hosvdCore A U₁ U₂ U₃ hk₁ hk₂ hk₃ (idx 0) (idx 1) (idx 2)
  factors
    | ⟨0, _⟩ => takeColsMat U₁ hk₁
    | ⟨1, _⟩ => takeColsMat U₂ hk₂
    | ⟨2, _⟩ => takeColsMat U₃ hk₃
    | ⟨_ + 3, h⟩ => absurd h (by omega)

end Semiring

section CommSemiring

variable [CommSemiring R] [StarRing R]

/-- Over a commutative `*`-semiring, `hosvdCore` equals the mode-`1`, mode-`2`, mode-`3`
contraction `((A ×₁ U₁(:, 1:k₁)ᴴ) ×₂ U₂(:, 1:k₂)ᴴ) ×₃ U₃(:, 1:k₃)ᴴ`. -/
theorem hosvdCore_eq_mode1_mode2_mode3 (A : Tensor3 n₁ n₂ n₃ R)
    (U₁ : Matrix (Fin n₁) (Fin n₁) R) (U₂ : Matrix (Fin n₂) (Fin n₂) R)
    (U₃ : Matrix (Fin n₃) (Fin n₃) R) (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) :
    hosvdCore A U₁ U₂ U₃ hk₁ hk₂ hk₃ =
      mode3Prod (mode2Prod (mode1Prod A (takeColsMat U₁ hk₁)ᴴ) (takeColsMat U₂ hk₂)ᴴ)
        (takeColsMat U₃ hk₃)ᴴ := by
  rw [hosvdCore_def, mode1Prod_mode3Prod_comm, mode2Prod_mode3Prod_comm]

/-- Over a commutative `*`-semiring, `truncatedHOSVD` applies the three mode projections
`Uᵢ(:, 1:kᵢ) * Uᵢ(:, 1:kᵢ)ᴴ` sequentially along modes `1`, `2`, and `3`. -/
theorem truncatedHOSVD_eq_mode_proj (A : Tensor3 n₁ n₂ n₃ R)
    (U₁ : Matrix (Fin n₁) (Fin n₁) R) (U₂ : Matrix (Fin n₂) (Fin n₂) R)
    (U₃ : Matrix (Fin n₃) (Fin n₃) R) (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃) :
    truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hk₃ =
      mode3Prod
        (mode2Prod
          (mode1Prod A (takeColsMat U₁ hk₁ * (takeColsMat U₁ hk₁)ᴴ))
          (takeColsMat U₂ hk₂ * (takeColsMat U₂ hk₂)ᴴ))
        (takeColsMat U₃ hk₃ * (takeColsMat U₃ hk₃)ᴴ) := by
  rw [truncatedHOSVD_def, hosvdCore_eq_mode1_mode2_mode3, mode1Prod_mode3Prod_comm,
    mode1Prod_mode2Prod_comm, mode1Prod_mode1Prod, mode2Prod_mode3Prod_comm,
    mode2Prod_mode2Prod, mode3Prod_mode3Prod]

private def fin3PiEquiv (r₁ r₂ r₃ : ℕ) :
    (Fin r₃ × Fin r₂ × Fin r₁) ≃ ((d : Fin 3) → Fin (![r₁, r₂, r₃] d)) where
  toFun t
    | ⟨0, _⟩ => t.2.2
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.1
    | ⟨_ + 3, h⟩ => absurd h (by omega)
  invFun f := (f 2, f 1, f 0)
  left_inv _ := rfl
  right_inv f := by funext ⟨m, hm⟩; interval_cases m <;> rfl

/-- Evaluating `(hosvdTuckerDecomp A U₁ U₂ U₃ hk₁ hk₂ hk₃).eval` at `idx` agrees entrywise with
`truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hk₃ (idx 0) (idx 1) (idx 2)`. -/
theorem eval_hosvdTuckerDecomp (A : Tensor3 n₁ n₂ n₃ R)
    (U₁ : Matrix (Fin n₁) (Fin n₁) R) (U₂ : Matrix (Fin n₂) (Fin n₂) R)
    (U₃ : Matrix (Fin n₃) (Fin n₃) R) (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hk₃ : k₃ ≤ n₃)
    (idx : (d : Fin 3) → Fin (![n₁, n₂, n₃] d)) :
    (hosvdTuckerDecomp A U₁ U₂ U₃ hk₁ hk₂ hk₃).eval idx =
      truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hk₃ (idx 0) (idx 1) (idx 2) := by
  let i₀ : Fin n₁ := idx 0
  let j₀ : Fin n₂ := idx 1
  let l₀ : Fin n₃ := idx 2
  trans ∑ c : Fin k₃, ∑ a : Fin k₂, ∑ b : Fin k₁,
      takeColsMat U₁ hk₁ i₀ b * takeColsMat U₂ hk₂ j₀ a * takeColsMat U₃ hk₃ l₀ c *
        hosvdCore A U₁ U₂ U₃ hk₁ hk₂ hk₃ b a c
  · rw [TuckerDecomp.eval_apply, ← (fin3PiEquiv k₁ k₂ k₃).sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Fin.prod_univ_three]
    rfl
  · symm
    change truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hk₃ i₀ j₀ l₀ = _
    rw [truncatedHOSVD_def, mode3Prod_apply]
    simp_rw [mode2Prod_apply, mode1Prod_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    ring

end CommSemiring

end HOSVDDefs

section HOSVDTransformRank

variable {n₁ n₂ n₃ k₁ k₂ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- For `U₃ ∈ stiefelSet n₃ n₃ 𝕜` and `hp : p ≤ n₃`, `truncatedHOSVD` has zero component in the
orthogonal mode-`3` complement `1 - U₃(:, 1:p) * U₃(:, 1:p)ᴴ`. -/
theorem mode3Prod_truncatedHOSVD_orth_eq_zero (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} (hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃) :
    mode3Prod (truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp)
        (1 - takeColsMat U₃ hp * (takeColsMat U₃ hp)ᴴ) = 0 := by
  have hQ : takeColsMat U₃ hp ∈ stiefelSet n₃ p 𝕜 := takeColsMat_mem_stiefelSet hU₃ hp
  rw [truncatedHOSVD_def, mode3Prod_mode3Prod, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc (takeColsMat U₃ hp) (takeColsMat U₃ hp)ᴴ (takeColsMat U₃ hp),
    mem_stiefelSet_iff.mp hQ, Matrix.mul_one, sub_self, mode3Prod_zero_right]

/-- Transforming `truncatedHOSVD` by `(takeColsMat U₃ hp)ᴴ` along mode `3` recovers the factored
frontal slices `U₁(:, 1:k₁) * G(:,:,i) * U₂(:, 1:k₂)ᵀ`. -/
theorem frontalSlice_mode3Prod_truncatedHOSVD (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} (hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃) (i : Fin p) :
    frontalSlice (mode3Prod (truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp) (takeColsMat U₃ hp)ᴴ) i =
      takeColsMat U₁ hk₁ * frontalSlice (hosvdCore A U₁ U₂ U₃ hk₁ hk₂ hp) i *
        (takeColsMat U₂ hk₂)ᵀ := by
  have hQ : takeColsMat U₃ hp ∈ stiefelSet n₃ p 𝕜 := takeColsMat_mem_stiefelSet hU₃ hp
  rw [truncatedHOSVD_def, mode3Prod_mode3Prod, mem_stiefelSet_iff.mp hQ, mode3Prod_one,
    frontalSlice_mode2Prod, frontalSlice_mode1Prod]

/-- Every frontal slice of `mode3Prod (truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp) (takeColsMat U₃ hp)ᴴ`
has matrix rank at most `min k₁ k₂`. -/
theorem rank_frontalSlice_mode3Prod_truncatedHOSVD_le (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} (hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃) (i : Fin p) :
    (frontalSlice (mode3Prod (truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp) (takeColsMat U₃ hp)ᴴ) i).rank ≤
      min k₁ k₂ := by
  rw [frontalSlice_mode3Prod_truncatedHOSVD A U₁ U₂ hU₃ hk₁ hk₂ hp i]
  refine le_min ?_ ?_
  · rw [Matrix.mul_assoc]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- For `U₃ ∈ stiefelSet n₃ n₃ 𝕜`, the `⋆_{Q^H}'`-rank of `truncatedHOSVD` with respect to
`Q = takeColsMat U₃ hp` is bounded above by `min k₁ k₂`. -/
theorem projRank_truncatedHOSVD_le (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} (hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃) :
    projRank (takeColsMat U₃ hp) (truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp) ≤ min k₁ k₂ := by
  rw [projRank_def]
  exact Finset.sup_le fun i _ ↦
    rank_frontalSlice_mode3Prod_truncatedHOSVD_le A U₁ U₂ hU₃ hk₁ hk₂ hp i

end HOSVDTransformRank

/-! ### 2. `⋆_{Q^H}'`-SVD / `⋆_{Q^H}'`-SVDII vs. HOSVD and Mode-SVD Tail Bounds -/

section ComparisonAndBounds

variable {n₁ n₂ n₃ k₁ k₂ p : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- **`⋆_{Q^H}'`-SVD vs. Truncated HOSVD**: for `Q = takeColsMat U₃ hp` with
`U₃ ∈ stiefelSet n₃ n₃ 𝕜` and `k = min k₁ k₂`, the rank-`k` truncated `⋆_{Q^H}'`-SVD approximant is
at least as accurate in Frobenius norm as the `(k₁, k₂, p)`-truncated HOSVD. -/
theorem projTruncatedSVD_le_truncatedHOSVD (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} (hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃)
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD (takeColsMat U₃ hp) A U S V) :
    tensorFrobNorm (A - projTruncatedSVD (takeColsMat U₃ hp) U S V (min_le_min hk₁ hk₂)) ≤
      tensorFrobNorm (A - truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp) :=
  projTruncatedSVD_le_of_projRank_le (takeColsMat_mem_stiefelSet hU₃ hp) hSVD (min_le_min hk₁ hk₂)
    (mode3Prod_truncatedHOSVD_orth_eq_zero A U₁ U₂ hU₃ hk₁ hk₂ hp)
    (projRank_truncatedHOSVD_le A U₁ U₂ hU₃ hk₁ hk₂ hp)

/-- **`⋆_{Q^H}'`-SVDII vs. Truncated HOSVD**: for `Q = takeColsMat U₃ hp` with
`U₃ ∈ stiefelSet n₃ n₃ 𝕜`, an ordered `⋆_{Q^H}'`-SVD `IsOrderedProjSVD Q A U S V`,
`min k₁ k₂ ≤ projRank Q A`, and `mode3Prod A Qᴴ ≠ 0`, matching the relative transform energy `γ` of
the rank-`min k₁ k₂` truncated `⋆_{Q^H}'`-SVD via `K = projEnergyCutoff Q A γ` and
`κ = projGlobalSliceRanks Q A K` yields `0 ≤ γ ≤ 1`, `K ≤ min k₁ k₂ * p`,
`projImplicitRank Q A_κ ≤ min k₁ k₂ * p`, and Frobenius error at most that of the
`(k₁, k₂, p)`-truncated HOSVD. -/
theorem projMultiTruncatedSVD_energy_le_truncatedHOSVD (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} (hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃)
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD (takeColsMat U₃ hp) A U S V)
    (hk : min k₁ k₂ ≤ projRank (takeColsMat U₃ hp) A)
    (hA : mode3Prod A (takeColsMat U₃ hp)ᴴ ≠ 0) :
    let Q := takeColsMat U₃ hp
    let γ :=
      tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)) Qᴴ) ^ 2 /
        tensorFrobNorm (mode3Prod A Qᴴ) ^ 2
    let K := projEnergyCutoff Q A γ
    let κ := projGlobalSliceRanks Q A K
    (0 ≤ γ ∧ γ ≤ 1) ∧ K ≤ min k₁ k₂ * p ∧
      projImplicitRank Q
          (projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤
        min k₁ k₂ * p ∧
      tensorFrobNorm
          (A - projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤
        tensorFrobNorm (A - truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp) := by
  intro Q γ K κ
  have hQ : Q ∈ stiefelSet n₃ p 𝕜 := takeColsMat_mem_stiefelSet hU₃ hp
  obtain ⟨hγ, hK, himp, herr⟩ :=
    projMultiTruncatedSVD_energy_le_projTruncatedSVD hQ hSVD hk hA
  exact ⟨hγ, hK, himp, herr.trans (projTruncatedSVD_le_truncatedHOSVD A U₁ U₂ hU₃ hk₁ hk₂ hp hSVD)⟩

/-- Positive-rank specialization of `projMultiTruncatedSVD_energy_le_truncatedHOSVD`: when
`1 ≤ min k₁ k₂` and `min k₁ k₂ ≤ projRank (takeColsMat U₃ hp) A`, `mode3Prod A Qᴴ ≠ 0` and
`0 < γ ≤ 1` hold automatically without an explicit non-vanishing assumption. -/
theorem projMultiTruncatedSVD_pos_energy_le_truncatedHOSVD (A : Tensor3 n₁ n₂ n₃ 𝕜)
    (U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜) (U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜)
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} (hU₃ : U₃ ∈ stiefelSet n₃ n₃ 𝕜)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃)
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD (takeColsMat U₃ hp) A U S V)
    (hk_pos : 1 ≤ min k₁ k₂) (hk : min k₁ k₂ ≤ projRank (takeColsMat U₃ hp) A) :
    let Q := takeColsMat U₃ hp
    let γ :=
      tensorFrobNorm (mode3Prod (projTruncatedSVD Q U S V (min_le_min hk₁ hk₂)) Qᴴ) ^ 2 /
        tensorFrobNorm (mode3Prod A Qᴴ) ^ 2
    let K := projEnergyCutoff Q A γ
    let κ := projGlobalSliceRanks Q A K
    (0 < γ ∧ γ ≤ 1) ∧ K ≤ min k₁ k₂ * p ∧
      projImplicitRank Q
          (projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤
        min k₁ k₂ * p ∧
      tensorFrobNorm
          (A - projMultiTruncatedSVD Q U S V κ (fun i ↦ projGlobalSliceRanks_le_min Q A K i)) ≤
        tensorFrobNorm (A - truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp) := by
  intro Q γ K κ
  have hQ : Q ∈ stiefelSet n₃ p 𝕜 := takeColsMat_mem_stiefelSet hU₃ hp
  obtain ⟨hγ, hK, himp, herr⟩ :=
    projMultiTruncatedSVD_pos_energy_le_projTruncatedSVD hQ hSVD hk_pos hk
  exact ⟨hγ, hK, himp, herr.trans (projTruncatedSVD_le_truncatedHOSVD A U₁ U₂ hU₃ hk₁ hk₂ hp hSVD)⟩

private lemma matrixFrobNorm_sq_eq_stiefel_proj_add_orth {m q c : ℕ}
    {W : Matrix (Fin m) (Fin q) 𝕜} (hW : W ∈ stiefelSet m q 𝕜)
    (M : Matrix (Fin m) (Fin c) 𝕜) :
    matrixFrobNorm M ^ 2 =
      matrixFrobNorm ((W * Wᴴ) * M) ^ 2 + matrixFrobNorm ((1 - W * Wᴴ) * M) ^ 2 := by
  let P : Matrix (Fin m) (Fin m) 𝕜 := W * Wᴴ
  have hPH : Pᴴ = P := by simp [P, conjTranspose_mul]
  have hPP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc W Wᴴ (W * Wᴴ), ← Matrix.mul_assoc Wᴴ W Wᴴ,
      mem_stiefelSet_iff.mp hW, Matrix.one_mul]
  have h1P : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hPH, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hPP]; abel
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  change RCLike.re (Mᴴ * M).trace =
    RCLike.re ((P * M)ᴴ * (P * M)).trace + RCLike.re (((1 - P) * M)ᴴ * ((1 - P) * M)).trace
  have htrP : ((P * M)ᴴ * (P * M)).trace = (Mᴴ * P * M).trace := by
    rw [conjTranspose_mul, hPH, ← Matrix.mul_assoc, Matrix.mul_assoc Mᴴ P P, hPP]
  have htr1P : (((1 - P) * M)ᴴ * ((1 - P) * M)).trace = (Mᴴ * (1 - P) * M).trace := by
    rw [conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Mᴴ (1 - P)ᴴ (1 - P), h1P]
  have hsum : Mᴴ * P * M + Mᴴ * (1 - P) * M = Mᴴ * M := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]; abel
  rw [htrP, htr1P, ← map_add RCLike.re, ← trace_add, hsum]

private lemma matrixFrobNorm_sub_stiefel_proj_sq_le {m q c : ℕ}
    {W : Matrix (Fin m) (Fin q) 𝕜} (hW : W ∈ stiefelSet m q 𝕜)
    (M N : Matrix (Fin m) (Fin c) 𝕜) :
    matrixFrobNorm (M - (W * Wᴴ) * N) ^ 2 ≤
      matrixFrobNorm (M - N) ^ 2 + matrixFrobNorm ((1 - W * Wᴴ) * M) ^ 2 := by
  let P : Matrix (Fin m) (Fin m) 𝕜 := W * Wᴴ
  have hPP : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc W Wᴴ (W * Wᴴ), ← Matrix.mul_assoc Wᴴ W Wᴴ,
      mem_stiefelSet_iff.mp hW, Matrix.one_mul]
  have h1PP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have hsplit := matrixFrobNorm_sq_eq_stiefel_proj_add_orth hW (M - P * N)
  have hproj : P * (M - P * N) = P * (M - N) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc P P N, hPP]
  have horth : (1 - P) * (M - P * N) = (1 - P) * M := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (1 - P) P N, h1PP, Matrix.zero_mul, sub_zero]
  have hcontr := matrixFrobNorm_sq_eq_stiefel_proj_add_orth hW (M - N)
  have hnonneg : 0 ≤ matrixFrobNorm ((1 - P) * (M - N)) ^ 2 := sq_nonneg _
  change matrixFrobNorm (M - P * N) ^ 2 ≤
    matrixFrobNorm (M - N) ^ 2 + matrixFrobNorm ((1 - P) * M) ^ 2
  rw [hproj, horth] at hsplit
  linarith

/-- **Mode-SVD Quasi-Optimality Bound**: when `U₁, U₂, U₃` come from the SVDs of `mode1Unfold A`,
`mode2Unfold A`, and `mode3Unfold A`, the squared Frobenius error of
`truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp` is bounded by the sum of the three mode singular-value tail
energies. -/
theorem tensorFrobNorm_sub_truncatedHOSVD_sq_le {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜} {S₁ : Matrix (Fin n₁) (Fin (n₂ * n₃)) 𝕜}
    {V₁ : Matrix (Fin (n₂ * n₃)) (Fin (n₂ * n₃)) 𝕜}
    {U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜} {S₂ : Matrix (Fin n₂) (Fin (n₁ * n₃)) 𝕜}
    {V₂ : Matrix (Fin (n₁ * n₃)) (Fin (n₁ * n₃)) 𝕜}
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} {S₃ : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜}
    {V₃ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) 𝕜}
    (hSVD₁ : IsMatrixSVD (mode1Unfold A) U₁ S₁ V₁)
    (hSVD₂ : IsMatrixSVD (mode2Unfold A) U₂ S₂ V₂)
    (hSVD₃ : IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃) :
    tensorFrobNorm (A - truncatedHOSVD A U₁ U₂ U₃ hk₁ hk₂ hp) ^ 2 ≤
      (∑ j : Fin n₁ with k₁ ≤ j.1, ((toEuclideanLin (mode1Unfold A)).singularValues j.1) ^ 2) +
      (∑ j : Fin n₂ with k₂ ≤ j.1, ((toEuclideanLin (mode2Unfold A)).singularValues j.1) ^ 2) +
      (∑ j : Fin n₃ with p ≤ j.1, ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2) := by
  let W₁ := takeColsMat U₁ hk₁; let W₂ := takeColsMat U₂ hk₂; let W₃ := takeColsMat U₃ hp
  have hW₂ : W₂ ∈ stiefelSet n₂ k₂ 𝕜 := takeColsMat_mem_stiefelSet (isMatrixSVD_iff.mp hSVD₂).1 hk₂
  have hW₃ : W₃ ∈ stiefelSet n₃ p 𝕜 := takeColsMat_mem_stiefelSet (isMatrixSVD_iff.mp hSVD₃).1 hp
  let Z₁ := mode1Prod A (W₁ * W₁ᴴ); let Z₂ := mode2Prod Z₁ (W₂ * W₂ᴴ)
  have hstep₃ : tensorFrobNorm (A - mode3Prod Z₂ (W₃ * W₃ᴴ)) ^ 2 ≤
      tensorFrobNorm (A - Z₂) ^ 2 + matrixFrobNorm ((1 - W₃ * W₃ᴴ) * mode3Unfold A) ^ 2 := by
    have hunfold : mode3Unfold (A - mode3Prod Z₂ (W₃ * W₃ᴴ)) =
        mode3Unfold A - (W₃ * W₃ᴴ) * mode3Unfold Z₂ := by
      simpa only [mode3UnfoldLinearEquiv_apply, mode3Unfold_mode3Prod] using
        map_sub (mode3UnfoldLinearEquiv (R := 𝕜)) A (mode3Prod Z₂ (W₃ * W₃ᴴ))
    have hunfold₂ : mode3Unfold (A - Z₂) = mode3Unfold A - mode3Unfold Z₂ := by
      simpa only [mode3UnfoldLinearEquiv_apply] using
        map_sub (mode3UnfoldLinearEquiv (R := 𝕜)) A Z₂
    rw [← matrixFrobNorm_mode3Unfold (A - mode3Prod Z₂ (W₃ * W₃ᴴ)), hunfold,
      ← matrixFrobNorm_mode3Unfold (A - Z₂), hunfold₂]
    exact matrixFrobNorm_sub_stiefel_proj_sq_le hW₃ (mode3Unfold A) (mode3Unfold Z₂)
  have hstep₂ : tensorFrobNorm (A - Z₂) ^ 2 ≤
      tensorFrobNorm (A - Z₁) ^ 2 + matrixFrobNorm ((1 - W₂ * W₂ᴴ) * mode2Unfold A) ^ 2 := by
    have hunfold : mode2Unfold (A - Z₂) = mode2Unfold A - (W₂ * W₂ᴴ) * mode2Unfold Z₁ := by
      simpa only [mode2UnfoldLinearEquiv_apply, mode2Unfold_mode2Prod] using
        map_sub (mode2UnfoldLinearEquiv (R := 𝕜)) A (mode2Prod Z₁ (W₂ * W₂ᴴ))
    have hunfold₁ : mode2Unfold (A - Z₁) = mode2Unfold A - mode2Unfold Z₁ := by
      simpa only [mode2UnfoldLinearEquiv_apply] using
        map_sub (mode2UnfoldLinearEquiv (R := 𝕜)) A Z₁
    rw [← matrixFrobNorm_mode2Unfold (A - Z₂), hunfold,
      ← matrixFrobNorm_mode2Unfold (A - Z₁), hunfold₁]
    exact matrixFrobNorm_sub_stiefel_proj_sq_le hW₂ (mode2Unfold A) (mode2Unfold Z₁)
  have hstep₁ : tensorFrobNorm (A - Z₁) ^ 2 =
      matrixFrobNorm ((1 - W₁ * W₁ᴴ) * mode1Unfold A) ^ 2 := by
    have hunfold : mode1Unfold (A - Z₁) = (1 - W₁ * W₁ᴴ) * mode1Unfold A := by
      have hsub : mode1Unfold (A - Z₁) = mode1Unfold A - (W₁ * W₁ᴴ) * mode1Unfold A := by
        simpa only [mode1UnfoldLinearEquiv_apply, mode1Unfold_mode1Prod] using
          map_sub (mode1UnfoldLinearEquiv (R := 𝕜)) A (mode1Prod A (W₁ * W₁ᴴ))
      rw [hsub, Matrix.sub_mul, Matrix.one_mul]
    rw [← matrixFrobNorm_mode1Unfold (A - Z₁), hunfold]
  rw [truncatedHOSVD_eq_mode_proj]
  change tensorFrobNorm (A - mode3Prod Z₂ (W₃ * W₃ᴴ)) ^ 2 ≤ _
  rw [← matrixFrobNorm_sub_takeCols_proj_sq hSVD₁ hk₁,
    ← matrixFrobNorm_sub_takeCols_proj_sq hSVD₂ hk₂,
    ← matrixFrobNorm_sub_takeCols_proj_sq hSVD₃ hp]
  linarith

/-- When `U₁, U₂, U₃` come from the SVDs of `mode1Unfold A`, `mode2Unfold A`, and `mode3Unfold A`,
the squared Frobenius error of `projTruncatedSVD` with `Q = takeColsMat U₃ hp` and `k = min k₁ k₂`
is bounded above by the sum of the three mode-unfolding singular-value tail energies. -/
theorem tensorFrobNorm_sub_projTruncatedSVD_sq_le_modeSVD_tails {A : Tensor3 n₁ n₂ n₃ 𝕜}
    {U₁ : Matrix (Fin n₁) (Fin n₁) 𝕜} {S₁ : Matrix (Fin n₁) (Fin (n₂ * n₃)) 𝕜}
    {V₁ : Matrix (Fin (n₂ * n₃)) (Fin (n₂ * n₃)) 𝕜}
    {U₂ : Matrix (Fin n₂) (Fin n₂) 𝕜} {S₂ : Matrix (Fin n₂) (Fin (n₁ * n₃)) 𝕜}
    {V₂ : Matrix (Fin (n₁ * n₃)) (Fin (n₁ * n₃)) 𝕜}
    {U₃ : Matrix (Fin n₃) (Fin n₃) 𝕜} {S₃ : Matrix (Fin n₃) (Fin (n₁ * n₂)) 𝕜}
    {V₃ : Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) 𝕜}
    (hSVD₁ : IsMatrixSVD (mode1Unfold A) U₁ S₁ V₁)
    (hSVD₂ : IsMatrixSVD (mode2Unfold A) U₂ S₂ V₂)
    (hSVD₃ : IsMatrixSVD (mode3Unfold A) U₃ S₃ V₃)
    (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) (hp : p ≤ n₃)
    {U : Tensor3 n₁ n₁ n₃ 𝕜} {S : Tensor3 n₁ n₂ n₃ 𝕜} {V : Tensor3 n₂ n₂ n₃ 𝕜}
    (hSVD : IsOrderedProjSVD (takeColsMat U₃ hp) A U S V) :
    tensorFrobNorm (A - projTruncatedSVD (takeColsMat U₃ hp) U S V (min_le_min hk₁ hk₂)) ^ 2 ≤
      (∑ j : Fin n₁ with k₁ ≤ j.1, ((toEuclideanLin (mode1Unfold A)).singularValues j.1) ^ 2) +
      (∑ j : Fin n₂ with k₂ ≤ j.1, ((toEuclideanLin (mode2Unfold A)).singularValues j.1) ^ 2) +
      (∑ j : Fin n₃ with p ≤ j.1, ((toEuclideanLin (mode3Unfold A)).singularValues j.1) ^ 2) := by
  have hle := pow_le_pow_left₀ (tensorFrobNorm_nonneg _)
    (projTruncatedSVD_le_truncatedHOSVD A U₁ U₂ (isMatrixSVD_iff.mp hSVD₃).1 hk₁ hk₂ hp hSVD) 2
  exact hle.trans (tensorFrobNorm_sub_truncatedHOSVD_sq_le hSVD₁ hSVD₂ hSVD₃ hk₁ hk₂ hp)

end ComparisonAndBounds

end Papers.arxiv_2409_19402
