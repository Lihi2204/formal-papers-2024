module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-Gen Xia, Wei Wang, "Discrete Spectrum
   Analysis of Vector OFDM Signals", arXiv:2407.19503 (v1), https://arxiv.org/abs/2407.19503.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19503.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Linear Precoding for Zero Discrete Spectrum Components in VOFDM

This module formalizes the local linear precoding method from Section II, the arbitrary-subset
precoding property stated in the Abstract, Introduction, and Conclusion, and the band-avoidance
construction from Section III of Xiang-Gen Xia and Wei Wang, *Discrete Spectrum Analysis of Vector
OFDM Signals* (`arXiv:2407.19503v1`), proved under standard Lean axioms.

Given a vector size partition `M = M₁ + M₂`, an arbitrary uncoded information symbol block
`x₁ : Fin M₁ → ℂ` on subcarrier `k : Fin N` can be uniquely completed by a precoded tail
`x₂ : Fin M₂ → ℂ` so that either the last `M₂` components—or more generally any injective
selection `σ : Fin M₂ → Fin (M₁ + M₂)` of `M₂` components—of the `k`-th discrete spectrum vector
`y_k` vanish. For the trailing block `(7)`–`(10)`, `(y₁, x̂₂)` solves `(I_{M,1}, -W_{M,2})
(y₁, x̂₂) = (W_{M,1}, -I_{M,2}) (x̂₁, 0)`, whose left-hand side is nonsingular because the trailing
DFT subblock `W₂₂` is a row-scaled Vandermonde matrix at distinct roots of unity; more generally,
every `M₂ × M₂` row-selected subblock `W_{σ,2}` with contiguous trailing columns is row-scaled
Vandermonde and nonsingular. We also formalize the over-allocated PAPR degrees-of-freedom remark
(`M₂ = r + z`), the Section III `(M = 8, N = 64)` example nulling the last 32 of the 512 spectrum
frequencies, and arbitrary `Finset` frequency-nulling across the full `(M * N)`-point spectrum.

## Main declarations

* `Papers.«arxiv-2407.19503».dftMatrix_mulVec_append`,
  `Papers.«arxiv-2407.19503».one_mulVec_append`: column-block decompositions `(9)`.
* `Papers.«arxiv-2407.19503».modulatedHead`, `Papers.«arxiv-2407.19503».modulatedTail`,
  `Papers.«arxiv-2407.19503».demodulatedTail`, `Papers.«arxiv-2407.19503».modulatedVec_append`:
  partitioned twiddle modulation and demodulation.
* `Papers.«arxiv-2407.19503».dft_append_eq_iff_precoding_system`,
  `Papers.«arxiv-2407.19503».dft_append_zero_eq_iff_precoding_system`: equivalence between
  `y = W_M *ᵥ x̂` and the block linear system `(10)`.
* `Papers.«arxiv-2407.19503».dftSubblock₁₁`, `Papers.«arxiv-2407.19503».dftSubblock₁₂`,
  `Papers.«arxiv-2407.19503».dftSubblock₂₁`, `Papers.«arxiv-2407.19503».dftSubblock₂₂`,
  `Papers.«arxiv-2407.19503».det_dftSubblock₂₂_ne_zero`,
  `Papers.«arxiv-2407.19503».det_precodingLHS_ne_zero`,
  `Papers.«arxiv-2407.19503».precodingLHS_mulVec_bijective`: Vandermonde nonsingularity of `W₂₂`
  and invertibility of `precodingLHS`.
* `Papers.«arxiv-2407.19503».existsUnique_precoding_solution`,
  `Papers.«arxiv-2407.19503».precodedModulatedTail`, `Papers.«arxiv-2407.19503».precodedTail`,
  `Papers.«arxiv-2407.19503».precodedSpectrumHead`, `Papers.«arxiv-2407.19503».precodedInfoVec`,
  `Papers.«arxiv-2407.19503».dftMatrix_mulVec_modulatedVec_precodedInfoVec`,
  `Papers.«arxiv-2407.19503».eq_precodedTail_of_dftMatrix_mulVec_modulatedVec_natAdd_eq_zero`,
  `Papers.«arxiv-2407.19503».vofdmSpectrumVec_precodedInfoVec`: unique existence and closed-form
  precoding on both the `M`-point DFT and the full VOFDM spectrum.
* `Papers.«arxiv-2407.19503».overAllocatedTail`,
  `Papers.«arxiv-2407.19503».overAllocatedTail_injective`,
  `Papers.«arxiv-2407.19503».vofdmSpectrum_last_32_zero_of_precoded`: over-allocated precoding
  for PAPR degrees of freedom and the Section III `(M = 8, N = 64)` 32-frequency nulling result.
* `Papers.«arxiv-2407.19503».dftSubblockRow₂₁`, `Papers.«arxiv-2407.19503».dftSubblockRow₂₂`,
  `Papers.«arxiv-2407.19503».det_dftSubblockRow₂₂_ne_zero`,
  `Papers.«arxiv-2407.19503».precodedModulatedTailOn`,
  `Papers.«arxiv-2407.19503».precodedTailOn`,
  `Papers.«arxiv-2407.19503».precodedInfoVecOn`,
  `Papers.«arxiv-2407.19503».vofdmSpectrumVec_precodedInfoVecOn`,
  `Papers.«arxiv-2407.19503».existsUnique_precoded_infoVec_finset`,
  `Papers.«arxiv-2407.19503».existsUnique_precoded_vofdmSpectrum_finset_eq_zero`:
  arbitrary frequency subset precoding per subcarrier and across the full `(M * N)`-point spectrum.

## Source correspondence

* `paper_1c.tex`, Abstract (lines 89–93), Section I (lines 147–153), Section II, equations `(7)`–
  `(10)` and lines 267–351, and Section IV (lines 484–488) (`arXiv:2407.19503v1`).
* `paper_1c.tex`, Section III, lines 420–436 (`arXiv:2407.19503v1`).

## Formalization notes

* In `paper_1c.tex`, lines 431–432 and 444 (and compiled Fig. 7 caption, line 469),
  the `(M = 8, N = 64)` example writes "first 31 components" of each vector `x_k` (`32 ≤ k ≤ 63`)
  and "`31 ≤ k ≤ 63`"; each `x_k` has length `M = 8`, so `M - 1 = 7` components are free and the
  index range is `32 ≤ k ≤ 63`. `vofdmSpectrum_last_32_zero_of_precoded` formalizes the exact
  statement.
-/

public section

namespace Papers.arxiv_2407_19503

open Matrix Complex

/-! ### Section 1: Column-Block Decompositions and Partitioned Modulation -/

private lemma matrix_mulVec_append {M₁ M₂ : ℕ}
    (A : Matrix (Fin (M₁ + M₂)) (Fin (M₁ + M₂)) ℂ) (u₁ : Fin M₁ → ℂ) (u₂ : Fin M₂ → ℂ) :
    A *ᵥ Fin.append u₁ u₂ =
      A.submatrix id (Fin.castAdd M₂) *ᵥ u₁ + A.submatrix id (Fin.natAdd M₁) *ᵥ u₂ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.submatrix_apply, id_eq,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Column-block decomposition of `(M₁ + M₂)`-point DFT multiplication on `Fin.append u₁ u₂`
into left and right column blocks `dftBlockLeft M₁ M₂` and `dftBlockRight M₁ M₂`. -/
theorem dftMatrix_mulVec_append {M₁ M₂ : ℕ} (u₁ : Fin M₁ → ℂ) (u₂ : Fin M₂ → ℂ) :
    dftMatrix (M₁ + M₂) *ᵥ Fin.append u₁ u₂ =
      dftBlockLeft M₁ M₂ *ᵥ u₁ + dftBlockRight M₁ M₂ *ᵥ u₂ := by
  rw [dftBlockLeft_def, dftBlockRight_def]
  exact matrix_mulVec_append (dftMatrix (M₁ + M₂)) u₁ u₂

/-- Column-block decomposition of the identity on `Fin.append u₁ u₂` into left and right column
blocks `idBlockLeft M₁ M₂` and `idBlockRight M₁ M₂`. -/
theorem one_mulVec_append {M₁ M₂ : ℕ} (u₁ : Fin M₁ → ℂ) (u₂ : Fin M₂ → ℂ) :
    Fin.append u₁ u₂ = idBlockLeft M₁ M₂ *ᵥ u₁ + idBlockRight M₁ M₂ *ᵥ u₂ := by
  rw [idBlockLeft_def, idBlockRight_def, ← matrix_mulVec_append 1 u₁ u₂, Matrix.one_mulVec]

/-- Twiddle-modulated head block `x̂_{k,1}(j) = x_{k,1}(j) * W_{(M₁+M₂)N}^{j k}`. -/
@[nolint defsWithUnderscore]
noncomputable def modulatedHead {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) : Fin M₁ → ℂ :=
  fun j ↦ x₁ j * dftRoot ((M₁ + M₂) * N) ^ (j.1 * k.1)

theorem modulatedHead_def {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    modulatedHead M₂ k x₁ = fun j ↦ x₁ j * dftRoot ((M₁ + M₂) * N) ^ (j.1 * k.1) := by
  rfl

@[simp, grind =]
theorem modulatedHead_apply {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (j : Fin M₁) :
    modulatedHead M₂ k x₁ j = x₁ j * dftRoot ((M₁ + M₂) * N) ^ (j.1 * k.1) := by
  rfl

@[simp]
theorem modulatedHead_zero {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N) :
    modulatedHead M₂ k (0 : Fin M₁ → ℂ) = 0 := by
  ext j
  simp

/-- Twiddle-modulated tail block `x̂_{k,2}(j) = x_{k,2}(j) * W_{(M₁+M₂)N}^{(M₁+j) k}`. -/
@[nolint defsWithUnderscore]
noncomputable def modulatedTail (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N)
    (x₂ : Fin M₂ → ℂ) : Fin M₂ → ℂ :=
  fun j ↦ x₂ j * dftRoot ((M₁ + M₂) * N) ^ ((M₁ + j.1) * k.1)

theorem modulatedTail_def (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N) (x₂ : Fin M₂ → ℂ) :
    modulatedTail M₁ k x₂ = fun j ↦ x₂ j * dftRoot ((M₁ + M₂) * N) ^ ((M₁ + j.1) * k.1) := by
  rfl

@[simp, grind =]
theorem modulatedTail_apply (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N)
    (x₂ : Fin M₂ → ℂ) (j : Fin M₂) :
    modulatedTail M₁ k x₂ j = x₂ j * dftRoot ((M₁ + M₂) * N) ^ ((M₁ + j.1) * k.1) := by
  rfl

@[simp]
theorem modulatedTail_zero (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N) :
    modulatedTail M₁ k (0 : Fin M₂ → ℂ) = 0 := by
  ext j
  simp

/-- Inverse twiddle demodulation on the tail block:
`x_{k,2}(j) = x̂_{k,2}(j) * (W_{(M₁+M₂)N}^{(M₁+j) k})⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def demodulatedTail (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N)
    (xHat₂ : Fin M₂ → ℂ) : Fin M₂ → ℂ :=
  fun j ↦ xHat₂ j * (dftRoot ((M₁ + M₂) * N) ^ ((M₁ + j.1) * k.1))⁻¹

theorem demodulatedTail_def (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N) (xHat₂ : Fin M₂ → ℂ) :
    demodulatedTail M₁ k xHat₂ =
      fun j ↦ xHat₂ j * (dftRoot ((M₁ + M₂) * N) ^ ((M₁ + j.1) * k.1))⁻¹ := by
  rfl

@[simp, grind =]
theorem demodulatedTail_apply (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N)
    (xHat₂ : Fin M₂ → ℂ) (j : Fin M₂) :
    demodulatedTail M₁ k xHat₂ j =
      xHat₂ j * (dftRoot ((M₁ + M₂) * N) ^ ((M₁ + j.1) * k.1))⁻¹ := by
  rfl

@[simp]
theorem demodulatedTail_zero (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N) :
    demodulatedTail M₁ k (0 : Fin M₂ → ℂ) = 0 := by
  ext j
  simp

/-- Compatibility of `modulatedVec` with `Fin.append`. -/
theorem modulatedVec_append {M₁ M₂ N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (x₂ : Fin M₂ → ℂ) :
    modulatedVec k (Fin.append x₁ x₂) =
      Fin.append (modulatedHead M₂ k x₁) (modulatedTail M₁ k x₂) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp [modulatedVec_apply, Fin.append_left]
  · simp [modulatedVec_apply, Fin.append_right]

@[simp]
theorem modulatedTail_demodulatedTail (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N) (xHat₂ : Fin M₂ → ℂ) :
    modulatedTail M₁ k (demodulatedTail M₁ k xHat₂) = xHat₂ := by
  ext j
  rw [modulatedTail_apply, demodulatedTail_apply, mul_assoc,
    inv_mul_cancel₀ (dftRoot_pow_ne_zero ((M₁ + M₂) * N) ((M₁ + j.1) * k.1)), mul_one]

@[simp]
theorem demodulatedTail_modulatedTail (M₁ : ℕ) {M₂ N : ℕ} (k : Fin N) (x₂ : Fin M₂ → ℂ) :
    demodulatedTail M₁ k (modulatedTail M₁ k x₂) = x₂ := by
  ext j
  rw [demodulatedTail_apply, modulatedTail_apply, mul_assoc,
    mul_inv_cancel₀ (dftRoot_pow_ne_zero ((M₁ + M₂) * N) ((M₁ + j.1) * k.1)), mul_one]

/-! ### Section 2: Equivalence with the Block Linear Precoding System -/

/-- General equivalence between the partitioned DFT equation `y = W_M *ᵥ x̂` and the block linear
precoding system `(I_{M,1}, -W_{M,2}) (y₁, x̂₂) = (W_{M,1}, -I_{M,2}) (x̂₁, y₂)`. -/
theorem dft_append_eq_iff_precoding_system {M₁ M₂ : ℕ}
    (y₁ xHat₁ : Fin M₁ → ℂ) (y₂ xHat₂ : Fin M₂ → ℂ) :
    Fin.append y₁ y₂ = dftMatrix (M₁ + M₂) *ᵥ Fin.append xHat₁ xHat₂ ↔
      precodingLHS M₁ M₂ *ᵥ Sum.elim y₁ xHat₂ = precodingRHS M₁ M₂ *ᵥ Sum.elim xHat₁ y₂ := by
  rw [precodingLHS_def, precodingRHS_def, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromCols_mulVec_sumElim, Matrix.neg_mulVec, Matrix.neg_mulVec, ← sub_eq_add_neg,
    ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, ← one_mulVec_append, ← dftMatrix_mulVec_append]

/-- Evaluating `precodingRHS M₁ M₂ *ᵥ Sum.elim xHat₁ 0` simplifies to
`dftBlockLeft M₁ M₂ *ᵥ xHat₁`. -/
@[simp]
theorem precodingRHS_mulVec_elim_zero {M₁ M₂ : ℕ} (xHat₁ : Fin M₁ → ℂ) :
    precodingRHS M₁ M₂ *ᵥ Sum.elim xHat₁ 0 = dftBlockLeft M₁ M₂ *ᵥ xHat₁ := by
  rw [precodingRHS_def, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero]

/-- Zero-tail equivalence `(y₁, 0) = W_M *ᵥ (x̂₁, x̂₂)` iff
`precodingLHS *ᵥ (y₁, x̂₂) = W_{M,1} *ᵥ x̂₁`. -/
theorem dft_append_zero_eq_iff_precoding_system {M₁ M₂ : ℕ}
    (y₁ xHat₁ : Fin M₁ → ℂ) (xHat₂ : Fin M₂ → ℂ) :
    Fin.append y₁ 0 = dftMatrix (M₁ + M₂) *ᵥ Fin.append xHat₁ xHat₂ ↔
      precodingLHS M₁ M₂ *ᵥ Sum.elim y₁ xHat₂ = dftBlockLeft M₁ M₂ *ᵥ xHat₁ := by
  rw [dft_append_eq_iff_precoding_system, precodingRHS_mulVec_elim_zero]

/-- Modulated zero-tail equivalence in terms of `x₁ : Fin M₁ → ℂ` and `x₂ : Fin M₂ → ℂ`. -/
theorem dft_modulatedVec_append_zero_iff_precoding_system {M₁ M₂ N : ℕ} (k : Fin N)
    (y₁ x₁ : Fin M₁ → ℂ) (x₂ : Fin M₂ → ℂ) :
    Fin.append y₁ 0 = dftMatrix (M₁ + M₂) *ᵥ modulatedVec k (Fin.append x₁ x₂) ↔
      precodingLHS M₁ M₂ *ᵥ Sum.elim y₁ (modulatedTail M₁ k x₂) =
        precodingRHS M₁ M₂ *ᵥ Sum.elim (modulatedHead M₂ k x₁) 0 := by
  rw [modulatedVec_append, dft_append_eq_iff_precoding_system]

/-! ### Section 3: Vandermonde Nonsingularity of `W₂₂` and `precodingLHS` -/

/-- Upper-left `M₁ × M₁` subblock `W₁₁` of `dftMatrix (M₁ + M₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def dftSubblock₁₁ (M₁ M₂ : ℕ) : Matrix (Fin M₁) (Fin M₁) ℂ :=
  (dftMatrix (M₁ + M₂)).submatrix (Fin.castAdd M₂) (Fin.castAdd M₂)

private lemma dftSubblock₁₁_def (M₁ M₂ : ℕ) :
    dftSubblock₁₁ M₁ M₂ = (dftMatrix (M₁ + M₂)).submatrix (Fin.castAdd M₂) (Fin.castAdd M₂) := by
  rfl

@[simp, grind =]
theorem dftSubblock₁₁_apply (M₁ M₂ : ℕ) (i j : Fin M₁) :
    dftSubblock₁₁ M₁ M₂ i j = dftMatrix (M₁ + M₂) (Fin.castAdd M₂ i) (Fin.castAdd M₂ j) := by
  rfl

/-- Upper-right `M₁ × M₂` subblock `W₁₂` of `dftMatrix (M₁ + M₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def dftSubblock₁₂ (M₁ M₂ : ℕ) : Matrix (Fin M₁) (Fin M₂) ℂ :=
  (dftMatrix (M₁ + M₂)).submatrix (Fin.castAdd M₂) (Fin.natAdd M₁)

private lemma dftSubblock₁₂_def (M₁ M₂ : ℕ) :
    dftSubblock₁₂ M₁ M₂ = (dftMatrix (M₁ + M₂)).submatrix (Fin.castAdd M₂) (Fin.natAdd M₁) := by
  rfl

@[simp, grind =]
theorem dftSubblock₁₂_apply (M₁ M₂ : ℕ) (i : Fin M₁) (j : Fin M₂) :
    dftSubblock₁₂ M₁ M₂ i j = dftMatrix (M₁ + M₂) (Fin.castAdd M₂ i) (Fin.natAdd M₁ j) := by
  rfl

/-- Lower-left `M₂ × M₁` subblock `W₂₁` of `dftMatrix (M₁ + M₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def dftSubblock₂₁ (M₁ M₂ : ℕ) : Matrix (Fin M₂) (Fin M₁) ℂ :=
  (dftMatrix (M₁ + M₂)).submatrix (Fin.natAdd M₁) (Fin.castAdd M₂)

private lemma dftSubblock₂₁_def (M₁ M₂ : ℕ) :
    dftSubblock₂₁ M₁ M₂ = (dftMatrix (M₁ + M₂)).submatrix (Fin.natAdd M₁) (Fin.castAdd M₂) := by
  rfl

@[simp, grind =]
theorem dftSubblock₂₁_apply (M₁ M₂ : ℕ) (i : Fin M₂) (j : Fin M₁) :
    dftSubblock₂₁ M₁ M₂ i j = dftMatrix (M₁ + M₂) (Fin.natAdd M₁ i) (Fin.castAdd M₂ j) := by
  rfl

/-- Lower-right `M₂ × M₂` subblock `W₂₂` of `dftMatrix (M₁ + M₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def dftSubblock₂₂ (M₁ M₂ : ℕ) : Matrix (Fin M₂) (Fin M₂) ℂ :=
  (dftMatrix (M₁ + M₂)).submatrix (Fin.natAdd M₁) (Fin.natAdd M₁)

private lemma dftSubblock₂₂_def (M₁ M₂ : ℕ) :
    dftSubblock₂₂ M₁ M₂ = (dftMatrix (M₁ + M₂)).submatrix (Fin.natAdd M₁) (Fin.natAdd M₁) := by
  rfl

@[simp, grind =]
theorem dftSubblock₂₂_apply (M₁ M₂ : ℕ) (i j : Fin M₂) :
    dftSubblock₂₂ M₁ M₂ i j = dftMatrix (M₁ + M₂) (Fin.natAdd M₁ i) (Fin.natAdd M₁ j) := by
  rfl

private lemma dftSubblock₂₂_eq_diagonal_mul_vandermonde (M₁ M₂ : ℕ) :
    dftSubblock₂₂ M₁ M₂ =
      Matrix.diagonal (fun a : Fin M₂ ↦
        ((Real.sqrt (M₁ + M₂) : ℂ)⁻¹) * dftRoot (M₁ + M₂) ^ ((M₁ + a.1) * M₁)) *
      Matrix.vandermonde (fun a : Fin M₂ ↦ dftRoot (M₁ + M₂) ^ (M₁ + a.1)) := by
  ext a b
  rw [dftSubblock₂₂_apply, dftMatrix_eq_inv_sqrt_mul_dftRoot_pow, Matrix.diagonal_mul,
    Matrix.vandermonde_apply]
  simp only [Fin.val_natAdd, Nat.cast_add]
  rw [mul_add, pow_add, ← pow_mul, mul_assoc]

private lemma dftRoot_shift_injective (M₁ M₂ : ℕ) :
    Function.Injective (fun a : Fin M₂ ↦ dftRoot (M₁ + M₂) ^ (M₁ + a.1)) := by
  intro a b hab
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hK_pos : 0 < M₁ + M₂ := by omega
  have hK_ne : ((M₁ : ℂ) + (M₂ : ℂ)) ≠ 0 := by exact_mod_cast hK_pos.ne'
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  dsimp only at hab
  rw [dftRoot_pow, dftRoot_pow] at hab
  have hsub1 : Complex.exp
      (-2 * Real.pi * Complex.I * ((M₁ + a.1 : ℕ) : ℂ) / ((M₁ + M₂ : ℕ) : ℂ) -
       -2 * Real.pi * Complex.I * ((M₁ + b.1 : ℕ) : ℂ) / ((M₁ + M₂ : ℕ) : ℂ)) = 1 := by
    rw [Complex.exp_sub, hab, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hsub1
  have hmul : (((b.1 : ℤ) - (a.1 : ℤ) : ℤ) : ℂ) = ((m * ((M₁ + M₂ : ℕ) : ℤ) : ℤ) : ℂ) := by
    push_cast at hm ⊢
    field_simp [hK_ne, h2piI] at hm
    linear_combination hm
  have hint : (b.1 : ℤ) - (a.1 : ℤ) = m * ((M₁ + M₂ : ℕ) : ℤ) := by exact_mod_cast hmul
  have hm0 : m = 0 := by
    have ha := Int.ofNat_lt.mpr (lt_of_lt_of_le ha_lt (Nat.le_add_left M₂ M₁))
    have hb := Int.ofNat_lt.mpr (lt_of_lt_of_le hb_lt (Nat.le_add_left M₂ M₁))
    nlinarith
  rw [hm0, zero_mul] at hint
  exact Fin.ext (by omega)

/-- The trailing `M₂ × M₂` subblock `W₂₂` of `dftMatrix (M₁ + M₂)` has nonzero determinant for all
`M₁, M₂ : ℕ`. -/
theorem det_dftSubblock₂₂_ne_zero (M₁ M₂ : ℕ) : (dftSubblock₂₂ M₁ M₂).det ≠ 0 := by
  rw [dftSubblock₂₂_eq_diagonal_mul_vandermonde, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_) ?_
  · have ha_lt := a.isLt
    have hK_pos : (0 : ℝ) < ((M₁ + M₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M₁ + M₂)
    have hsqrt_ne : (Real.sqrt (M₁ + M₂) : ℂ) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hK_pos).ne'
    exact mul_ne_zero (inv_ne_zero hsqrt_ne) (dftRoot_pow_ne_zero (M₁ + M₂) ((M₁ + a.1) * M₁))
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr (dftRoot_shift_injective M₁ M₂)

/-- `dftSubblock₂₂ M₁ M₂` is invertible (a unit in `Matrix (Fin M₂) (Fin M₂) ℂ`). -/
theorem isUnit_dftSubblock₂₂ (M₁ M₂ : ℕ) : IsUnit (dftSubblock₂₂ M₁ M₂) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_dftSubblock₂₂_ne_zero M₁ M₂))

/-- Reindexing the rows of `precodingLHS M₁ M₂` by `finSumFinEquiv` yields the block upper
triangular matrix `fromBlocks 1 (-W₁₂) 0 (-W₂₂)`. -/
theorem precodingLHS_submatrix_finSumFinEquiv (M₁ M₂ : ℕ) :
    (precodingLHS M₁ M₂).submatrix finSumFinEquiv id =
      Matrix.fromBlocks (1 : Matrix (Fin M₁) (Fin M₁) ℂ) (-dftSubblock₁₂ M₁ M₂)
        0 (-dftSubblock₂₂ M₁ M₂) := by
  ext (i | i) (j | j)
  · simp [finSumFinEquiv_apply_left, Matrix.one_apply, Fin.castAdd_inj]
  · simp [finSumFinEquiv_apply_left]
  · simp only [Matrix.submatrix_apply, id_eq, finSumFinEquiv_apply_right,
      precodingLHS_apply_inl, idBlockLeft_apply, Matrix.one_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
    have hne : Fin.natAdd M₁ i ≠ Fin.castAdd M₂ j := by
      intro h
      have hv := congr_arg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega
    simp [hne]
  · simp [finSumFinEquiv_apply_right]

/-- Determinant formula for the row-reindexed `precodingLHS M₁ M₂`. -/
theorem det_precodingLHS_eq (M₁ M₂ : ℕ) :
    ((precodingLHS M₁ M₂).submatrix finSumFinEquiv id).det =
      (-1 : ℂ) ^ M₂ * (dftSubblock₂₂ M₁ M₂).det := by
  rw [precodingLHS_submatrix_finSumFinEquiv, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul, Matrix.det_neg, Fintype.card_fin]

/-- The row-reindexed matrix `precodingLHS M₁ M₂` has nonzero determinant for all `M₁, M₂ : ℕ`. -/
theorem det_precodingLHS_ne_zero (M₁ M₂ : ℕ) :
    ((precodingLHS M₁ M₂).submatrix finSumFinEquiv id).det ≠ 0 := by
  rw [det_precodingLHS_eq]
  exact mul_ne_zero (pow_ne_zero M₂ (by norm_num)) (det_dftSubblock₂₂_ne_zero M₁ M₂)

/-- Linear map `(precodingLHS M₁ M₂).mulVec` is bijective for all `M₁, M₂ : ℕ`. -/
theorem precodingLHS_mulVec_bijective (M₁ M₂ : ℕ) :
    Function.Bijective (precodingLHS M₁ M₂).mulVec := by
  let L' : Matrix (Fin M₁ ⊕ Fin M₂) (Fin M₁ ⊕ Fin M₂) ℂ :=
    (precodingLHS M₁ M₂).submatrix finSumFinEquiv id
  have hunit : IsUnit L' :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (det_precodingLHS_ne_zero M₁ M₂))
  have hbijL' : Function.Bijective L'.mulVec :=
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hunit,
      Matrix.mulVec_surjective_iff_isUnit.mpr hunit⟩
  let e : (Fin (M₁ + M₂) → ℂ) ≃ (Fin M₁ ⊕ Fin M₂ → ℂ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℂ) finSumFinEquiv.symm
  have hcomp (v : Fin M₁ ⊕ Fin M₂ → ℂ) : e (precodingLHS M₁ M₂ *ᵥ v) = L' *ᵥ v := by
    ext i
    simp [L', e, Matrix.mulVec, dotProduct]
  refine ⟨fun u v h ↦ hbijL'.1 ?_, fun w ↦ ?_⟩
  · rw [← hcomp, ← hcomp, h]
  · obtain ⟨v, hv⟩ := hbijL'.2 (e w)
    exact ⟨v, e.injective (by rw [hcomp, hv])⟩

/-! ### Section 4: Unique Existence and Closed-Form Precoded Signal -/

/-- For every information block `x₁ : Fin M₁ → ℂ` and subcarrier `k : Fin N`, the linear precoding
system admits a unique solution `(y₁, x̂₂)`. -/
theorem existsUnique_precoding_solution {M₁ M₂ N : ℕ} (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    ∃! p : (Fin M₁ → ℂ) × (Fin M₂ → ℂ),
      precodingLHS M₁ M₂ *ᵥ Sum.elim p.1 p.2 =
        precodingRHS M₁ M₂ *ᵥ Sum.elim (modulatedHead M₂ k x₁) 0 := by
  let b := precodingRHS M₁ M₂ *ᵥ Sum.elim (modulatedHead M₂ k x₁) 0
  obtain ⟨u, hu, hu_uniq⟩ := (precodingLHS_mulVec_bijective M₁ M₂).existsUnique b
  refine ⟨(u ∘ Sum.inl, u ∘ Sum.inr), ?_, ?_⟩
  · simpa [b, Sum.elim_comp_inl_inr] using hu
  · intro q hq
    have hsum : Sum.elim q.1 q.2 = u := hu_uniq (Sum.elim q.1 q.2) hq
    ext i
    · exact congr_fun hsum (Sum.inl i)
    · exact congr_fun hsum (Sum.inr i)

/-- Closed-form modulated precoded tail `x̂_{k,2} = - W₂₂⁻¹ *ᵥ (W₂₁ *ᵥ x̂_{k,1})`. -/
@[nolint defsWithUnderscore]
noncomputable def precodedModulatedTail {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) : Fin M₂ → ℂ :=
  -((dftSubblock₂₂ M₁ M₂)⁻¹ *ᵥ (dftSubblock₂₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁))

theorem precodedModulatedTail_def {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    precodedModulatedTail M₂ k x₁ =
      -((dftSubblock₂₂ M₁ M₂)⁻¹ *ᵥ (dftSubblock₂₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁)) := by
  rfl

@[simp, grind =]
theorem precodedModulatedTail_apply {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (j : Fin M₂) :
    precodedModulatedTail M₂ k x₁ j =
      -((dftSubblock₂₂ M₁ M₂)⁻¹ *ᵥ (dftSubblock₂₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁)) j := by
  rfl

/-- Applying `W₂₂` to `precodedModulatedTail M₂ k x₁` cancels `W₂₁ *ᵥ x̂_{k,1}`. -/
@[simp]
theorem dftSubblock₂₂_mulVec_precodedModulatedTail {M₁ : ℕ} (M₂ : ℕ) {N : ℕ}
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    dftSubblock₂₂ M₁ M₂ *ᵥ precodedModulatedTail M₂ k x₁ =
      -(dftSubblock₂₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁) := by
  rw [precodedModulatedTail_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_dftSubblock₂₂_ne_zero M₁ M₂)),
    Matrix.one_mulVec]

/-- Closed-form precoded tail `x_{k,2}` obtained by inverse twiddle demodulation of
`precodedModulatedTail`. -/
@[nolint defsWithUnderscore]
noncomputable def precodedTail {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) : Fin M₂ → ℂ :=
  demodulatedTail M₁ k (precodedModulatedTail M₂ k x₁)

theorem precodedTail_def {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    precodedTail M₂ k x₁ = demodulatedTail M₁ k (precodedModulatedTail M₂ k x₁) := by
  rfl

@[simp, grind =]
theorem precodedTail_apply {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (j : Fin M₂) :
    precodedTail M₂ k x₁ j =
      precodedModulatedTail M₂ k x₁ j * (dftRoot ((M₁ + M₂) * N) ^ ((M₁ + j.1) * k.1))⁻¹ := by
  rfl

@[simp]
theorem modulatedTail_precodedTail {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    modulatedTail M₁ k (precodedTail M₂ k x₁) = precodedModulatedTail M₂ k x₁ := by
  rw [precodedTail_def, modulatedTail_demodulatedTail]

/-- Resulting head spectrum `y_{k,1} = W₁₁ *ᵥ x̂_{k,1} + W₁₂ *ᵥ x̂_{k,2}` of the precoded
vector. -/
@[nolint defsWithUnderscore]
noncomputable def precodedSpectrumHead {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) : Fin M₁ → ℂ :=
  dftSubblock₁₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁ +
    dftSubblock₁₂ M₁ M₂ *ᵥ precodedModulatedTail M₂ k x₁

theorem precodedSpectrumHead_def {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    precodedSpectrumHead M₂ k x₁ =
      dftSubblock₁₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁ +
        dftSubblock₁₂ M₁ M₂ *ᵥ precodedModulatedTail M₂ k x₁ := by
  rfl

@[simp, grind =]
theorem precodedSpectrumHead_apply {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (i : Fin M₁) :
    precodedSpectrumHead M₂ k x₁ i =
      (dftSubblock₁₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁ +
        dftSubblock₁₂ M₁ M₂ *ᵥ precodedModulatedTail M₂ k x₁) i := by
  rfl

/-- Full precoded information symbol vector `x_k = (x_{k,1}^T, x_{k,2}^T)^T` of length
`M₁ + M₂`. -/
@[nolint defsWithUnderscore]
noncomputable def precodedInfoVec {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) : Fin (M₁ + M₂) → ℂ :=
  Fin.append x₁ (precodedTail M₂ k x₁)

theorem precodedInfoVec_def {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    precodedInfoVec M₂ k x₁ = Fin.append x₁ (precodedTail M₂ k x₁) := by
  rfl

@[simp, grind =]
theorem precodedInfoVec_left {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (i : Fin M₁) :
    precodedInfoVec M₂ k x₁ (Fin.castAdd M₂ i) = x₁ i := by
  simp [precodedInfoVec_def]

@[simp, grind =]
theorem precodedInfoVec_right {M₁ : ℕ} (M₂ : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (j : Fin M₂) :
    precodedInfoVec M₂ k x₁ (Fin.natAdd M₁ j) = precodedTail M₂ k x₁ j := by
  simp [precodedInfoVec_def]

private lemma dftBlock_mulVec_add_eq_append {M₁ M₂ : ℕ}
    (u₁ : Fin M₁ → ℂ) (u₂ : Fin M₂ → ℂ) :
    dftBlockLeft M₁ M₂ *ᵥ u₁ + dftBlockRight M₁ M₂ *ᵥ u₂ =
      Fin.append (dftSubblock₁₁ M₁ M₂ *ᵥ u₁ + dftSubblock₁₂ M₁ M₂ *ᵥ u₂)
        (dftSubblock₂₁ M₁ M₂ *ᵥ u₁ + dftSubblock₂₂ M₁ M₂ *ᵥ u₂) := by
  ext i
  refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) i
  · simp [Matrix.mulVec, dotProduct]
  · simp [Matrix.mulVec, dotProduct]

/-- Applying the `(M₁ + M₂)`-point DFT to the twiddle-modulated precoded vector zeroes out
all `M₂` trailing spectrum components. -/
theorem dftMatrix_mulVec_modulatedVec_precodedInfoVec {M₁ : ℕ} (M₂ : ℕ) {N : ℕ}
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    dftMatrix (M₁ + M₂) *ᵥ modulatedVec k (precodedInfoVec M₂ k x₁) =
      Fin.append (precodedSpectrumHead M₂ k x₁) 0 := by
  rw [precodedInfoVec_def, modulatedVec_append, modulatedTail_precodedTail,
    dftMatrix_mulVec_append, dftBlock_mulVec_add_eq_append,
    dftSubblock₂₂_mulVec_precodedModulatedTail, add_neg_cancel, precodedSpectrumHead_def]

/-- `(precodedSpectrumHead M₂ k x₁, precodedModulatedTail M₂ k x₁)` explicitly solves the block
linear precoding system with `y₂ = 0`. -/
theorem precoding_system_precodedSpectrumHead_precodedModulatedTail {M₁ : ℕ} (M₂ : ℕ) {N : ℕ}
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    precodingLHS M₁ M₂ *ᵥ
        Sum.elim (precodedSpectrumHead M₂ k x₁) (precodedModulatedTail M₂ k x₁) =
      precodingRHS M₁ M₂ *ᵥ Sum.elim (modulatedHead M₂ k x₁) 0 := by
  rw [← modulatedTail_precodedTail M₂ k x₁,
    ← dft_modulatedVec_append_zero_iff_precoding_system k (precodedSpectrumHead M₂ k x₁) x₁
      (precodedTail M₂ k x₁),
    ← precodedInfoVec_def, dftMatrix_mulVec_modulatedVec_precodedInfoVec]

/-- Uniqueness of the precoded tail: `precodedTail M₂ k x₁` is the unique `x₂ : Fin M₂ → ℂ`
whose `(M₁ + M₂)`-point modulated DFT vanishes on the last `M₂` indices. -/
theorem eq_precodedTail_of_dftMatrix_mulVec_modulatedVec_natAdd_eq_zero {M₁ M₂ N : ℕ}
    (k : Fin N) (x₁ : Fin M₁ → ℂ) (x₂ : Fin M₂ → ℂ)
    (hzero : ∀ i : Fin M₂,
      (dftMatrix (M₁ + M₂) *ᵥ modulatedVec k (Fin.append x₁ x₂)) (Fin.natAdd M₁ i) = 0) :
    x₂ = precodedTail M₂ k x₁ := by
  have hblk : dftSubblock₂₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁ +
      dftSubblock₂₂ M₁ M₂ *ᵥ modulatedTail M₁ k x₂ = 0 := by
    ext i
    have hi := hzero i
    rwa [modulatedVec_append, dftMatrix_mulVec_append, dftBlock_mulVec_add_eq_append,
      Fin.append_right] at hi
  have hmul : dftSubblock₂₂ M₁ M₂ *ᵥ modulatedTail M₁ k x₂ =
      -(dftSubblock₂₁ M₁ M₂ *ᵥ modulatedHead M₂ k x₁) :=
    eq_neg_of_add_eq_zero_right hblk
  have hmod : modulatedTail M₁ k x₂ = precodedModulatedTail M₂ k x₁ := by
    have hinv := congr_arg ((dftSubblock₂₂ M₁ M₂)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_dftSubblock₂₂_ne_zero M₁ M₂)),
      Matrix.one_mulVec, ← Matrix.mulVec_neg] at hinv
    simpa [precodedModulatedTail_def, Matrix.mulVec_neg] using hinv
  have hdem := congr_arg (demodulatedTail M₁ k) hmod
  simpa [precodedTail_def] using hdem

/-- Unique existence of the precoding tail `x₂ : Fin M₂ → ℂ` zeroing the trailing `M₂` DFT
components. -/
theorem existsUnique_precodedTail {M₁ M₂ N : ℕ} (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    ∃! x₂ : Fin M₂ → ℂ, ∀ i : Fin M₂,
      (dftMatrix (M₁ + M₂) *ᵥ modulatedVec k (Fin.append x₁ x₂)) (Fin.natAdd M₁ i) = 0 := by
  refine ⟨precodedTail M₂ k x₁, fun i ↦ ?_,
    fun x₂ hx₂ ↦ eq_precodedTail_of_dftMatrix_mulVec_modulatedVec_natAdd_eq_zero k x₁ x₂ hx₂⟩
  rw [← precodedInfoVec_def, dftMatrix_mulVec_modulatedVec_precodedInfoVec, Fin.append_right]
  rfl

/-! ### Section 5: End-to-End Link to `vofdmSpectrumVec` and `vofdmSpectrum` -/

private lemma dftMatrix_mul_posDFTMatrix (N : ℕ) [NeZero N] :
    dftMatrix N * posDFTMatrix N = 1 := by
  rw [← Matrix.conjTranspose_posDFTMatrix]
  exact Matrix.posDFTMatrix_conjTranspose_mul_self N

private lemma dftMatrix_MN_entry_factor {M N : ℕ} [NeZero M] [NeZero N]
    (m j : Fin M) (k n : Fin N) :
    dftMatrix (M * N) (freqFlatIndex m k) (timeFlatIndex n j) =
      dftMatrix M m j * dftMatrix N k n * dftRoot (M * N) ^ (j.1 * k.1) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsqrt : (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ) = (Real.sqrt M : ℂ) * (Real.sqrt N : ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg M), Complex.ofReal_mul]
  rw [dftMatrix_apply, dftMatrix_apply, dftMatrix_apply, dftRoot_pow, hsqrt, mul_inv]
  simp only [val_freqFlatIndex, val_timeFlatIndex]
  have hexp :
      -2 * Real.pi * Complex.I * ((m.1 * N + k.1 : ℕ) : ℂ) * ((n.1 * M + j.1 : ℕ) : ℂ) /
          ((M * N : ℕ) : ℂ) =
        ((-((m.1 * n.1 : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-2 * Real.pi * Complex.I * (m.1 : ℂ) * (j.1 : ℂ) / (M : ℂ) +
            (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ) +
              -2 * Real.pi * Complex.I * ((j.1 * k.1 : ℕ) : ℂ) / ((M * N : ℕ) : ℂ))) := by
    push_cast
    field_simp [hM, hN]
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add,
    Complex.exp_add]
  ring

private lemma vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux {M N : ℕ}
    (x : Fin N → Fin M → ℂ) (k : Fin N) :
    vofdmSpectrumVec x k = dftMatrix M *ᵥ modulatedVec k (x k) := by
  by_cases hM : M = 0
  · subst hM
    ext m
    exact m.elim0
  · have : NeZero M := ⟨hM⟩
    have : NeZero N := ⟨fun h ↦ by subst h; exact k.elim0⟩
    ext m
    rw [vofdmSpectrumVec_apply, vofdmSpectrum_apply,
      (Fintype.sum_equiv (timeFlatEquiv M N) (fun p : Fin N × Fin M ↦
        dftMatrix (M * N) (freqFlatIndex m k) (timeFlatIndex p.1 p.2) *
          vofdmTimeBlock x p.1 p.2)
        (fun idx ↦ dftMatrix (M * N) (freqFlatIndex m k) idx * vofdmSignal x idx)
        (fun p ↦ by rw [timeFlatEquiv_apply, vofdmSignal_timeFlatIndex])).symm,
      Fintype.sum_prod_type, Finset.sum_comm]
    simp only [vofdmTimeBlock_apply, dftMatrix_MN_entry_factor, Finset.mul_sum]
    have hinner (j : Fin M) :
        ∑ n : Fin N, ∑ l : Fin N,
            dftMatrix M m j * dftMatrix N k n * dftRoot (M * N) ^ (j.1 * k.1) *
              (posDFTMatrix N n l * x l j) =
          dftMatrix M m j * modulatedVec k (x k) j := by
      rw [Finset.sum_comm]
      have hterm (l : Fin N) :
          ∑ n : Fin N,
              dftMatrix M m j * dftMatrix N k n * dftRoot (M * N) ^ (j.1 * k.1) *
                (posDFTMatrix N n l * x l j) =
            dftMatrix M m j * dftRoot (M * N) ^ (j.1 * k.1) * x l j *
              ((dftMatrix N * posDFTMatrix N) k l) := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
      simp only [hterm, dftMatrix_mul_posDFTMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, modulatedVec_apply]
      ring
    simp_rw [hinner, Matrix.mulVec, dotProduct]

/-- End-to-end precoding on the `k`-th discrete spectrum vector `vofdmSpectrumVec`: setting
`x k = precodedInfoVec M₂ k x₁` forces the trailing `M₂` spectrum components to vanish. -/
theorem vofdmSpectrumVec_precodedInfoVec {M₁ M₂ N : ℕ} (x : Fin N → Fin (M₁ + M₂) → ℂ)
    (k : Fin N) (x₁ : Fin M₁ → ℂ) (hx : x k = precodedInfoVec M₂ k x₁) :
    vofdmSpectrumVec x k = Fin.append (precodedSpectrumHead M₂ k x₁) 0 := by
  rw [vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux, hx,
    dftMatrix_mulVec_modulatedVec_precodedInfoVec]

/-- End-to-end vanishing of the trailing `M₂` frequency bins of `vofdmSpectrum` on
subcarrier `k`. -/
theorem vofdmSpectrum_precodedInfoVec_natAdd_eq_zero {M₁ M₂ N : ℕ}
    (x : Fin N → Fin (M₁ + M₂) → ℂ) (k : Fin N) (x₁ : Fin M₁ → ℂ)
    (hx : x k = precodedInfoVec M₂ k x₁) (i : Fin M₂) :
    vofdmSpectrum x (freqFlatIndex (Fin.natAdd M₁ i) k) = 0 := by
  rw [← vofdmSpectrumVec_apply, vofdmSpectrumVec_precodedInfoVec x k x₁ hx, Fin.append_right]
  rfl

/-- End-to-end uniqueness on `vofdmSpectrumVec`: for fixed head `x₁`, `precodedTail M₂ k x₁` is
the unique completion zeroing the last `M₂` entries of `vofdmSpectrumVec x k`. -/
theorem vofdmSpectrumVec_natAdd_eq_zero_iff_eq_precodedTail {M₁ M₂ N : ℕ}
    (x : Fin N → Fin (M₁ + M₂) → ℂ) (k : Fin N) (x₁ : Fin M₁ → ℂ) (x₂ : Fin M₂ → ℂ)
    (hx : x k = Fin.append x₁ x₂) :
    (∀ i : Fin M₂, vofdmSpectrumVec x k (Fin.natAdd M₁ i) = 0) ↔
      x₂ = precodedTail M₂ k x₁ := by
  simp_rw [vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux, hx]
  refine ⟨fun h ↦ eq_precodedTail_of_dftMatrix_mulVec_modulatedVec_natAdd_eq_zero k x₁ x₂ h,
    fun h i ↦ ?_⟩
  rw [h, ← precodedInfoVec_def, dftMatrix_mulVec_modulatedVec_precodedInfoVec, Fin.append_right]
  rfl

/-! ### Section 6: Over-Allocated Precoding (PAPR Remark) and Section III Example -/

/-- Over-allocated precoded tail of length `r + z` with `r` free extra coordinates `xExtra` and
`z` trailing zeroed-spectrum coordinates (`M₂ = r + z`). -/
@[nolint defsWithUnderscore]
noncomputable def overAllocatedTail {M₁ : ℕ} (r z : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (xExtra : Fin r → ℂ) : Fin (r + z) → ℂ :=
  Fin.append xExtra (precodedTail z k (Fin.append x₁ xExtra))

theorem overAllocatedTail_def {M₁ : ℕ} (r z : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (xExtra : Fin r → ℂ) :
    overAllocatedTail r z k x₁ xExtra =
      Fin.append xExtra (precodedTail z k (Fin.append x₁ xExtra)) := by
  rfl

@[simp, grind =]
theorem overAllocatedTail_left {M₁ : ℕ} (r z : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (xExtra : Fin r → ℂ) (i : Fin r) :
    overAllocatedTail r z k x₁ xExtra (Fin.castAdd z i) = xExtra i := by
  simp [overAllocatedTail_def]

@[simp, grind =]
theorem overAllocatedTail_right {M₁ : ℕ} (r z : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (xExtra : Fin r → ℂ) (j : Fin z) :
    overAllocatedTail r z k x₁ xExtra (Fin.natAdd r j) =
      precodedTail z k (Fin.append x₁ xExtra) j := by
  simp [overAllocatedTail_def]

/-- Distinct choices of the `r` extra PAPR coordinates produce distinct precoded tails. -/
theorem overAllocatedTail_injective {M₁ : ℕ} (r z : ℕ) {N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) : Function.Injective (overAllocatedTail r z k x₁) := by
  intro a b hab
  ext i
  simpa using congr_fun hab (Fin.castAdd z i)

/-- Whenever `0 < r`, there are infinitely many valid over-allocated precoded tails achieving the
same `z` trailing spectrum zeroes. -/
theorem infinite_range_overAllocatedTail {M₁ : ℕ} (r : ℕ) (hr : 0 < r) (z : ℕ) {N : ℕ}
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    Set.Infinite (Set.range (overAllocatedTail r z k x₁)) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact Set.infinite_range_of_injective (overAllocatedTail_injective r z k x₁)

private lemma append_overAllocatedTail_eq_precodedInfoVec_cast {M₁ r z N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (xExtra : Fin r → ℂ) :
    Fin.append x₁ (overAllocatedTail r z k x₁ xExtra) =
      precodedInfoVec z k (Fin.append x₁ xExtra) ∘ Fin.cast (Nat.add_assoc M₁ r z).symm := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · have hcast : Fin.cast (Nat.add_assoc M₁ r z).symm (Fin.castAdd (r + z) a) =
        Fin.castAdd z (Fin.castAdd r a) := Fin.ext (by simp)
    rw [Fin.append_left, Function.comp_apply, hcast, precodedInfoVec_left, Fin.append_left]
  · rw [Fin.append_right, overAllocatedTail_def, Function.comp_apply]
    refine Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) b
    · have hcast : Fin.cast (Nat.add_assoc M₁ r z).symm (Fin.natAdd M₁ (Fin.castAdd z c)) =
          Fin.castAdd z (Fin.natAdd M₁ c) := Fin.ext (by simp)
      rw [Fin.append_left, hcast, precodedInfoVec_left, Fin.append_right]
    · have hcast : Fin.cast (Nat.add_assoc M₁ r z).symm (Fin.natAdd M₁ (Fin.natAdd r d)) =
          Fin.natAdd (M₁ + r) d := Fin.ext (by simp [add_assoc])
      rw [Fin.append_right, hcast, precodedInfoVec_right]

private lemma dftMatrix_mulVec_modulatedVec_cast {K K' N : ℕ} (h : K' = K) (k : Fin N)
    (u : Fin K → ℂ) (i : Fin K') :
    (dftMatrix K' *ᵥ modulatedVec k (u ∘ Fin.cast h)) i =
      (dftMatrix K *ᵥ modulatedVec k u) (Fin.cast h i) := by
  subst h
  rfl

/-- Every over-allocated precoded completion `Fin.append x₁ (overAllocatedTail r z k x₁ xExtra)`
zeroes out the last `z` DFT-modulated spectrum components. -/
theorem dftMatrix_mulVec_modulatedVec_overAllocatedTail_eq_zero {M₁ r z N : ℕ} (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (xExtra : Fin r → ℂ) (j : Fin z) :
    (dftMatrix (M₁ + (r + z)) *ᵥ
        modulatedVec k (Fin.append x₁ (overAllocatedTail r z k x₁ xExtra)))
      (Fin.natAdd M₁ (Fin.natAdd r j)) = 0 := by
  rw [append_overAllocatedTail_eq_precodedInfoVec_cast,
    dftMatrix_mulVec_modulatedVec_cast (Nat.add_assoc M₁ r z).symm,
    dftMatrix_mulVec_modulatedVec_precodedInfoVec]
  have hcast : Fin.cast (Nat.add_assoc M₁ r z).symm (Fin.natAdd M₁ (Fin.natAdd r j)) =
      Fin.natAdd (M₁ + r) j := Fin.ext (by simp [add_assoc])
  rw [hcast, Fin.append_right]
  rfl

/-- End-to-end VOFDM spectrum zeroing under over-allocated precoding. -/
theorem vofdmSpectrumVec_overAllocatedTail_eq_zero {M₁ r z N : ℕ}
    (x : Fin N → Fin (M₁ + (r + z)) → ℂ) (k : Fin N) (x₁ : Fin M₁ → ℂ)
    (xExtra : Fin r → ℂ) (hx : x k = Fin.append x₁ (overAllocatedTail r z k x₁ xExtra))
    (j : Fin z) :
    vofdmSpectrumVec x k (Fin.natAdd M₁ (Fin.natAdd r j)) = 0 := by
  rw [vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux, hx]
  exact dftMatrix_mulVec_modulatedVec_overAllocatedTail_eq_zero k x₁ xExtra j

/-- Band-avoidance property for `M = 8, N = 64`: if for the second half of subcarriers
`32 ≤ k < 64` only the last entry `x k ⟨7, _⟩` is precoded via
`precodedTail 1 k (fun i : Fin 7 ↦ x k (Fin.castAdd 1 i)) 0` (leaving the first `7` entries of
`x k` for `32 ≤ k < 64` and all `8` entries for `0 ≤ k < 32` completely free), then the last
`32` frequencies (`480 ≤ r < 512`) of the `512`-point VOFDM spectrum `vofdmSpectrum x` vanish. -/
theorem vofdmSpectrum_last_32_zero_of_precoded (x : Fin 64 → Fin 8 → ℂ)
    (hprec : ∀ k : Fin 64, 32 ≤ k.1 →
      x k ⟨7, by decide⟩ = precodedTail 1 k (fun i : Fin 7 ↦ x k (Fin.castAdd 1 i)) 0)
    (r : Fin (8 * 64)) (hr : 480 ≤ r.1) :
    vofdmSpectrum x r = 0 := by
  let k : Fin 64 := ⟨r.1 - 448, by omega⟩
  have hk : 32 ≤ k.1 := by dsimp [k]; omega
  have hfreq : r = freqFlatIndex (Fin.natAdd 7 (0 : Fin 1)) k := by
    apply Fin.ext
    rw [val_freqFlatIndex]
    dsimp [k]
    omega
  have hx : x k = precodedInfoVec 1 k (fun i : Fin 7 ↦ x k (Fin.castAdd 1 i)) := by
    ext i
    refine Fin.addCases (m := 7) (n := 1) (fun a ↦ ?_) (fun b ↦ ?_) i
    · rw [precodedInfoVec_left]
    · have hb0 : b = 0 := Fin.ext (by omega)
      subst hb0
      change x k (Fin.natAdd 7 (0 : Fin 1)) =
        precodedInfoVec 1 k (fun i : Fin 7 ↦ x k (Fin.castAdd 1 i)) (Fin.natAdd 7 0)
      rw [precodedInfoVec_right]
      exact hprec k hk
  rw [hfreq]
  exact vofdmSpectrum_precodedInfoVec_natAdd_eq_zero (M₁ := 7) (M₂ := 1) x k
    (fun i : Fin 7 ↦ x k (Fin.castAdd 1 i)) hx 0

/-! ### Section 7: Precoding for Arbitrary Frequency Subsets -/

/-- Row-selected lower-left `M₂ × M₁` submatrix `W_{σ,1}` of `dftMatrix (M₁ + M₂)` for an
arbitrary target frequency map `σ : Fin M₂ → Fin (M₁ + M₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def dftSubblockRow₂₁ (M₁ : ℕ) {M₂ : ℕ}
    (σ : Fin M₂ → Fin (M₁ + M₂)) : Matrix (Fin M₂) (Fin M₁) ℂ :=
  (dftMatrix (M₁ + M₂)).submatrix σ (Fin.castAdd M₂)

private lemma dftSubblockRow₂₁_def (M₁ : ℕ) {M₂ : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂)) :
    dftSubblockRow₂₁ M₁ σ = (dftMatrix (M₁ + M₂)).submatrix σ (Fin.castAdd M₂) := by
  rfl

@[simp, grind =]
theorem dftSubblockRow₂₁_apply (M₁ : ℕ) {M₂ : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (i : Fin M₂) (j : Fin M₁) :
    dftSubblockRow₂₁ M₁ σ i j = dftMatrix (M₁ + M₂) (σ i) (Fin.castAdd M₂ j) := by
  rfl

/-- Row-selected lower-right `M₂ × M₂` submatrix `W_{σ,2}` of `dftMatrix (M₁ + M₂)` for an
arbitrary target frequency map `σ : Fin M₂ → Fin (M₁ + M₂)`. -/
@[nolint defsWithUnderscore]
noncomputable def dftSubblockRow₂₂ (M₁ : ℕ) {M₂ : ℕ}
    (σ : Fin M₂ → Fin (M₁ + M₂)) : Matrix (Fin M₂) (Fin M₂) ℂ :=
  (dftMatrix (M₁ + M₂)).submatrix σ (Fin.natAdd M₁)

private lemma dftSubblockRow₂₂_def (M₁ : ℕ) {M₂ : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂)) :
    dftSubblockRow₂₂ M₁ σ = (dftMatrix (M₁ + M₂)).submatrix σ (Fin.natAdd M₁) := by
  rfl

@[simp, grind =]
theorem dftSubblockRow₂₂_apply (M₁ : ℕ) {M₂ : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (i j : Fin M₂) :
    dftSubblockRow₂₂ M₁ σ i j = dftMatrix (M₁ + M₂) (σ i) (Fin.natAdd M₁ j) := by
  rfl

private lemma dftSubblockRow₂₂_eq_diagonal_mul_vandermonde (M₁ : ℕ) {M₂ : ℕ}
    (σ : Fin M₂ → Fin (M₁ + M₂)) :
    dftSubblockRow₂₂ M₁ σ =
      Matrix.diagonal (fun i : Fin M₂ ↦
        ((Real.sqrt (M₁ + M₂) : ℂ)⁻¹) * dftRoot (M₁ + M₂) ^ ((σ i).1 * M₁)) *
      Matrix.vandermonde (fun i : Fin M₂ ↦ dftRoot (M₁ + M₂) ^ (σ i).1) := by
  ext i j
  rw [dftSubblockRow₂₂_apply, dftMatrix_eq_inv_sqrt_mul_dftRoot_pow, Matrix.diagonal_mul,
    Matrix.vandermonde_apply]
  simp only [Fin.val_natAdd, Nat.cast_add]
  rw [mul_add, pow_add, ← pow_mul, mul_assoc]

private lemma dftRoot_map_injective {M₁ M₂ : ℕ} {σ : Fin M₂ → Fin (M₁ + M₂)}
    (hσ : Function.Injective σ) :
    Function.Injective (fun i : Fin M₂ ↦ dftRoot (M₁ + M₂) ^ (σ i).1) := by
  intro a b hab
  have hK_pos : 0 < M₁ + M₂ := lt_of_le_of_lt (Nat.zero_le _) (σ a).isLt
  have hK_ne : ((M₁ : ℂ) + (M₂ : ℂ)) ≠ 0 := by exact_mod_cast hK_pos.ne'
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  dsimp only at hab
  rw [dftRoot_pow, dftRoot_pow] at hab
  have hsub1 : Complex.exp
      (-2 * Real.pi * Complex.I * ((σ a).1 : ℂ) / ((M₁ + M₂ : ℕ) : ℂ) -
       -2 * Real.pi * Complex.I * ((σ b).1 : ℂ) / ((M₁ + M₂ : ℕ) : ℂ)) = 1 := by
    rw [Complex.exp_sub, hab, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hsub1
  have hmul : ((((σ b).1 : ℤ) - ((σ a).1 : ℤ) : ℤ) : ℂ) =
      ((m * ((M₁ + M₂ : ℕ) : ℤ) : ℤ) : ℂ) := by
    push_cast at hm ⊢
    field_simp [hK_ne, h2piI] at hm
    linear_combination hm
  have hint : ((σ b).1 : ℤ) - ((σ a).1 : ℤ) = m * ((M₁ + M₂ : ℕ) : ℤ) := by
    exact_mod_cast hmul
  have hm0 : m = 0 := by
    have ha := Int.ofNat_lt.mpr (σ a).isLt
    have hb := Int.ofNat_lt.mpr (σ b).isLt
    nlinarith
  rw [hm0, zero_mul] at hint
  exact hσ (Fin.ext (by omega))

/-- For any injective target frequency map `σ : Fin M₂ → Fin (M₁ + M₂)`, the `M₂ × M₂` submatrix
`dftSubblockRow₂₂ M₁ σ` of `dftMatrix (M₁ + M₂)` has nonzero determinant. -/
theorem det_dftSubblockRow₂₂_ne_zero {M₁ M₂ : ℕ} {σ : Fin M₂ → Fin (M₁ + M₂)}
    (hσ : Function.Injective σ) : (dftSubblockRow₂₂ M₁ σ).det ≠ 0 := by
  rw [dftSubblockRow₂₂_eq_diagonal_mul_vandermonde, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) ?_
  · have hK_pos : (0 : ℝ) < ((M₁ + M₂ : ℕ) : ℝ) :=
      by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (σ i).isLt
    have hsqrt_ne : (Real.sqrt (M₁ + M₂) : ℂ) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hK_pos).ne'
    exact mul_ne_zero (inv_ne_zero hsqrt_ne)
      (dftRoot_pow_ne_zero (M₁ + M₂) ((σ i).1 * M₁))
  · exact Matrix.det_vandermonde_ne_zero_iff.mpr (dftRoot_map_injective hσ)

/-- Closed-form modulated precoded tail `x̂_{k,2} = - W_{σ,2}⁻¹ *ᵥ (W_{σ,1} *ᵥ x̂_{k,1})` for
zeroing an arbitrary injective selection `σ : Fin M₂ → Fin (M₁ + M₂)` of spectrum indices. -/
@[nolint defsWithUnderscore]
noncomputable def precodedModulatedTailOn (M₁ : ℕ) {M₂ N : ℕ}
    (σ : Fin M₂ → Fin (M₁ + M₂)) (k : Fin N) (x₁ : Fin M₁ → ℂ) : Fin M₂ → ℂ :=
  -((dftSubblockRow₂₂ M₁ σ)⁻¹ *ᵥ (dftSubblockRow₂₁ M₁ σ *ᵥ modulatedHead M₂ k x₁))

theorem precodedModulatedTailOn_def (M₁ : ℕ) {M₂ N : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    precodedModulatedTailOn M₁ σ k x₁ =
      -((dftSubblockRow₂₂ M₁ σ)⁻¹ *ᵥ (dftSubblockRow₂₁ M₁ σ *ᵥ modulatedHead M₂ k x₁)) := by
  rfl

/-- Applying `W_{σ,2}` to `precodedModulatedTailOn M₁ σ k x₁` cancels
`W_{σ,1} *ᵥ modulatedHead M₂ k x₁` whenever `σ` is injective. -/
theorem dftSubblockRow₂₂_mulVec_precodedModulatedTailOn {M₁ M₂ N : ℕ}
    {σ : Fin M₂ → Fin (M₁ + M₂)} (hσ : Function.Injective σ)
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    dftSubblockRow₂₂ M₁ σ *ᵥ precodedModulatedTailOn M₁ σ k x₁ =
      -(dftSubblockRow₂₁ M₁ σ *ᵥ modulatedHead M₂ k x₁) := by
  rw [precodedModulatedTailOn_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_dftSubblockRow₂₂_ne_zero hσ)),
    Matrix.one_mulVec]

/-- Closed-form precoded tail `x_{k,2}` for an arbitrary frequency selection `σ`. -/
@[nolint defsWithUnderscore]
noncomputable def precodedTailOn (M₁ : ℕ) {M₂ N : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (k : Fin N) (x₁ : Fin M₁ → ℂ) : Fin M₂ → ℂ :=
  demodulatedTail M₁ k (precodedModulatedTailOn M₁ σ k x₁)

theorem precodedTailOn_def (M₁ : ℕ) {M₂ N : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    precodedTailOn M₁ σ k x₁ = demodulatedTail M₁ k (precodedModulatedTailOn M₁ σ k x₁) := by
  rfl

@[simp]
theorem modulatedTail_precodedTailOn (M₁ : ℕ) {M₂ N : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    modulatedTail M₁ k (precodedTailOn M₁ σ k x₁) = precodedModulatedTailOn M₁ σ k x₁ := by
  rw [precodedTailOn_def, modulatedTail_demodulatedTail]

/-- Full precoded information symbol vector `x_k = Fin.append x₁ (precodedTailOn M₁ σ k x₁)` for
an arbitrary target frequency selection `σ`. -/
@[nolint defsWithUnderscore]
noncomputable def precodedInfoVecOn (M₁ : ℕ) {M₂ N : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (k : Fin N) (x₁ : Fin M₁ → ℂ) : Fin (M₁ + M₂) → ℂ :=
  Fin.append x₁ (precodedTailOn M₁ σ k x₁)

theorem precodedInfoVecOn_def (M₁ : ℕ) {M₂ N : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (k : Fin N) (x₁ : Fin M₁ → ℂ) :
    precodedInfoVecOn M₁ σ k x₁ = Fin.append x₁ (precodedTailOn M₁ σ k x₁) := by
  rfl

@[simp, grind =]
theorem precodedInfoVecOn_left (M₁ : ℕ) {M₂ N : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (k : Fin N) (x₁ : Fin M₁ → ℂ) (i : Fin M₁) :
    precodedInfoVecOn M₁ σ k x₁ (Fin.castAdd M₂ i) = x₁ i := by
  simp [precodedInfoVecOn_def]

@[simp, grind =]
theorem precodedInfoVecOn_right (M₁ : ℕ) {M₂ N : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (k : Fin N) (x₁ : Fin M₁ → ℂ) (j : Fin M₂) :
    precodedInfoVecOn M₁ σ k x₁ (Fin.natAdd M₁ j) = precodedTailOn M₁ σ k x₁ j := by
  simp [precodedInfoVecOn_def]

private lemma dftMatrix_mulVec_append_row {M₁ M₂ : ℕ} (σ : Fin M₂ → Fin (M₁ + M₂))
    (u₁ : Fin M₁ → ℂ) (u₂ : Fin M₂ → ℂ) (i : Fin M₂) :
    (dftMatrix (M₁ + M₂) *ᵥ Fin.append u₁ u₂) (σ i) =
      (dftSubblockRow₂₁ M₁ σ *ᵥ u₁ + dftSubblockRow₂₂ M₁ σ *ᵥ u₂) i := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, dftSubblockRow₂₁_apply, dftSubblockRow₂₂_apply]

/-- Applying `dftMatrix (M₁ + M₂)` to `modulatedVec k (precodedInfoVecOn M₁ σ k x₁)` zeroes out
every selected frequency index `σ i`. -/
theorem dftMatrix_mulVec_modulatedVec_precodedInfoVecOn {M₁ M₂ N : ℕ}
    {σ : Fin M₂ → Fin (M₁ + M₂)} (hσ : Function.Injective σ) (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (i : Fin M₂) :
    (dftMatrix (M₁ + M₂) *ᵥ modulatedVec k (precodedInfoVecOn M₁ σ k x₁)) (σ i) = 0 := by
  rw [precodedInfoVecOn_def, modulatedVec_append, modulatedTail_precodedTailOn,
    dftMatrix_mulVec_append_row, dftSubblockRow₂₂_mulVec_precodedModulatedTailOn hσ,
    add_neg_cancel, Pi.zero_apply]

/-- Uniqueness of the precoded tail for an arbitrary injective frequency map `σ`. -/
theorem eq_precodedTailOn_of_dftMatrix_mulVec_modulatedVec_eq_zero {M₁ M₂ N : ℕ}
    {σ : Fin M₂ → Fin (M₁ + M₂)} (hσ : Function.Injective σ) (k : Fin N)
    (x₁ : Fin M₁ → ℂ) (x₂ : Fin M₂ → ℂ)
    (hzero : ∀ i : Fin M₂,
      (dftMatrix (M₁ + M₂) *ᵥ modulatedVec k (Fin.append x₁ x₂)) (σ i) = 0) :
    x₂ = precodedTailOn M₁ σ k x₁ := by
  have hblk : dftSubblockRow₂₁ M₁ σ *ᵥ modulatedHead M₂ k x₁ +
      dftSubblockRow₂₂ M₁ σ *ᵥ modulatedTail M₁ k x₂ = 0 := by
    ext i
    have hi := hzero i
    rwa [modulatedVec_append, dftMatrix_mulVec_append_row] at hi
  have hmul : dftSubblockRow₂₂ M₁ σ *ᵥ modulatedTail M₁ k x₂ =
      -(dftSubblockRow₂₁ M₁ σ *ᵥ modulatedHead M₂ k x₁) :=
    eq_neg_of_add_eq_zero_right hblk
  have hmod : modulatedTail M₁ k x₂ = precodedModulatedTailOn M₁ σ k x₁ := by
    have hinv := congr_arg ((dftSubblockRow₂₂ M₁ σ)⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_dftSubblockRow₂₂_ne_zero hσ)),
      Matrix.one_mulVec, ← Matrix.mulVec_neg] at hinv
    simpa [precodedModulatedTailOn_def, Matrix.mulVec_neg] using hinv
  have hdem := congr_arg (demodulatedTail M₁ k) hmod
  simpa [precodedTailOn_def] using hdem

/-- End-to-end precoding on `vofdmSpectrumVec` for an arbitrary injective subset of frequency
components `σ : Fin M₂ → Fin (M₁ + M₂)`. -/
theorem vofdmSpectrumVec_precodedInfoVecOn {M₁ M₂ N : ℕ}
    {σ : Fin M₂ → Fin (M₁ + M₂)} (hσ : Function.Injective σ)
    (x : Fin N → Fin (M₁ + M₂) → ℂ) (k : Fin N) (x₁ : Fin M₁ → ℂ)
    (hx : x k = precodedInfoVecOn M₁ σ k x₁) (i : Fin M₂) :
    vofdmSpectrumVec x k (σ i) = 0 := by
  rw [vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux, hx]
  exact dftMatrix_mulVec_modulatedVec_precodedInfoVecOn hσ k x₁ i

/-- End-to-end uniqueness on `vofdmSpectrumVec` for an arbitrary injective subset of frequency
components `σ : Fin M₂ → Fin (M₁ + M₂)`. -/
theorem vofdmSpectrumVec_apply_eq_zero_iff_eq_precodedTailOn {M₁ M₂ N : ℕ}
    {σ : Fin M₂ → Fin (M₁ + M₂)} (hσ : Function.Injective σ)
    (x : Fin N → Fin (M₁ + M₂) → ℂ) (k : Fin N) (x₁ : Fin M₁ → ℂ) (x₂ : Fin M₂ → ℂ)
    (hx : x k = Fin.append x₁ x₂) :
    (∀ i : Fin M₂, vofdmSpectrumVec x k (σ i) = 0) ↔ x₂ = precodedTailOn M₁ σ k x₁ := by
  simp_rw [vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux, hx]
  exact ⟨eq_precodedTailOn_of_dftMatrix_mulVec_modulatedVec_eq_zero hσ k x₁ x₂,
    fun h i ↦ by rw [h]; exact dftMatrix_mulVec_modulatedVec_precodedInfoVecOn hσ k x₁ i⟩

private lemma dftMatrix_mulVec_modulatedVec_finCongr {K K' N : ℕ} (h : K' = K) (k : Fin N)
    (u : Fin K → ℂ) (a : Fin K) :
    (dftMatrix K *ᵥ modulatedVec k u) a =
      (dftMatrix K' *ᵥ modulatedVec k (u ∘ finCongr h)) ((finCongr h).symm a) := by
  subst h
  rfl

/-- Arbitrary subset precoding on a single subcarrier `k`: for any subset `S : Finset (Fin M)` of
spectrum components and any free choice of the first `M - S.card` entries `x₁`, there exists a
unique information symbol vector `xk : Fin M → ℂ` extending `x₁` such that `vofdmSpectrumVec x k`
vanishes on all `m ∈ S`. -/
theorem existsUnique_precoded_infoVec_finset (M N : ℕ) (S : Finset (Fin M)) (k : Fin N)
    (x₁ : Fin (M - S.card) → ℂ) :
    ∃! xk : Fin M → ℂ,
      (∀ i : Fin (M - S.card),
        xk ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le M S.card)⟩ = x₁ i) ∧
      (∀ x : Fin N → Fin M → ℂ, x k = xk → ∀ m ∈ S, vofdmSpectrumVec x k m = 0) := by
  have hcard : S.card ≤ M := by simpa using S.card_le_univ
  have hadd : (M - S.card) + S.card = M := Nat.sub_add_cancel hcard
  let e : Fin ((M - S.card) + S.card) ≃ Fin M := finCongr hadd
  let q : S ≃ Fin S.card := S.equivFin
  let σ : Fin S.card → Fin ((M - S.card) + S.card) :=
    fun j ↦ e.symm (q.symm j).1
  have hσ : Function.Injective σ :=
    e.symm.injective.comp (Subtype.val_injective.comp q.symm.injective)
  let xk0 : Fin M → ℂ := precodedInfoVecOn (M - S.card) σ k x₁ ∘ e.symm
  have hx1_eq (u : Fin M → ℂ)
      (hu : ∀ i : Fin (M - S.card),
        u ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le M S.card)⟩ = x₁ i) :
      u ∘ e = Fin.append x₁ (fun j : Fin S.card ↦ u (e (Fin.natAdd (M - S.card) j))) := by
    ext idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Function.comp_apply, Fin.append_left, e, finCongr_apply]
      exact hu i
    · simp only [Function.comp_apply, Fin.append_right]
  refine ⟨xk0, ⟨fun i ↦ ?_, fun x hx m hm ↦ ?_⟩, fun xk' ⟨hxk'₁, hxk'₂⟩ ↦ ?_⟩
  · have he : e.symm ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le M S.card)⟩ =
        Fin.castAdd S.card i := Fin.ext (by simp [e])
    simp [xk0, he]
  · let j : Fin S.card := q ⟨m, hm⟩
    have hj : (q.symm j).1 = m := congr_arg Subtype.val (q.symm_apply_apply ⟨m, hm⟩)
    have hx_e : (x k ∘ e) = precodedInfoVecOn (M - S.card) σ k x₁ := by
      ext idx
      simp [hx, xk0]
    have hm_zero :
        (dftMatrix ((M - S.card) + S.card) *ᵥ
          modulatedVec k (precodedInfoVecOn (M - S.card) σ k x₁)) (σ j) = 0 :=
      dftMatrix_mulVec_modulatedVec_precodedInfoVecOn hσ k x₁ j
    rw [vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux,
      dftMatrix_mulVec_modulatedVec_finCongr hadd k (x k) m, hx_e]
    simpa [σ, e, hj] using hm_zero
  · let x₂ : Fin S.card → ℂ := fun j ↦ xk' (e (Fin.natAdd (M - S.card) j))
    have hcomp : xk' ∘ e = Fin.append x₁ x₂ := hx1_eq xk' hxk'₁
    let x' : Fin N → Fin M → ℂ := fun _ ↦ xk'
    have hzero : ∀ j : Fin S.card,
        (dftMatrix ((M - S.card) + S.card) *ᵥ modulatedVec k (Fin.append x₁ x₂)) (σ j) = 0 := by
      intro j
      have hspec_zero := hxk'₂ x' rfl (q.symm j).1 (q.symm j).2
      rw [vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux,
        dftMatrix_mulVec_modulatedVec_finCongr hadd k (x' k) (q.symm j).1] at hspec_zero
      change (dftMatrix ((M - S.card) + S.card) *ᵥ modulatedVec k (xk' ∘ e)) (σ j) = 0
        at hspec_zero
      rwa [hcomp] at hspec_zero
    have hx2_eq := eq_precodedTailOn_of_dftMatrix_mulVec_modulatedVec_eq_zero hσ k x₁ x₂ hzero
    ext a
    have ha := congr_fun hcomp (e.symm a)
    rw [Function.comp_apply, e.apply_symm_apply, hx2_eq] at ha
    simpa [xk0, precodedInfoVecOn_def] using ha

/-- Full-spectrum arbitrary-subset precoding: for any `M, N : ℕ` and any target subset
`F : Finset (Fin (M * N))` of discrete frequencies to null, let `S k` be the frequencies in `F`
falling in subcarrier `k` (`m * N + k ∈ F`). For any free assignment `x₁ k` to the first
`M - (S k).card` entries of each `x k`, there exists a unique information symbol array
`x : Fin N → Fin M → ℂ` extending `x₁` such that `vofdmSpectrum x r = 0` for every `r ∈ F`. -/
theorem existsUnique_precoded_vofdmSpectrum_finset_eq_zero (M N : ℕ)
    (F : Finset (Fin (M * N)))
    (x₁ : ∀ k : Fin N,
      Fin (M - (Finset.univ.filter fun m : Fin M ↦ freqFlatIndex m k ∈ F).card) → ℂ) :
    ∃! x : Fin N → Fin M → ℂ,
      (∀ k : Fin N, ∀ i : Fin (M -
          (Finset.univ.filter fun m : Fin M ↦ freqFlatIndex m k ∈ F).card),
        x k ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le M _)⟩ = x₁ k i) ∧
      (∀ r ∈ F, vofdmSpectrum x r = 0) := by
  let S : Fin N → Finset (Fin M) := fun k ↦
    Finset.univ.filter fun m : Fin M ↦ freqFlatIndex m k ∈ F
  have huniq (k : Fin N) := existsUnique_precoded_infoVec_finset M N (S k) k (x₁ k)
  choose x0 hx0_spec hx0_uniq using huniq
  refine ⟨x0, ⟨fun k ↦ (hx0_spec k).1, fun r hr ↦ ?_⟩, fun x' ⟨hx'₁, hx'₂⟩ ↦ ?_⟩
  · obtain ⟨⟨m, k⟩, hmk⟩ := finProdFinEquiv.surjective r
    have hfreq : freqFlatIndex m k = r := by
      apply Fin.ext
      rw [val_freqFlatIndex, ← hmk]
      simp [finProdFinEquiv]
      ring
    have hm : m ∈ S k := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [hfreq]
    rw [← hfreq, ← vofdmSpectrumVec_apply]
    exact (hx0_spec k).2 x0 rfl m hm
  · ext k m
    have hxk' : x' k = x0 k := by
      refine hx0_uniq k (x' k) ⟨hx'₁ k, fun y hy m' hm' ↦ ?_⟩
      have hr : freqFlatIndex m' k ∈ F := by
        simpa [S, Finset.mem_filter] using hm'
      have hy_spec : vofdmSpectrum y (freqFlatIndex m' k) = 0 := by
        have hv : vofdmSpectrum y (freqFlatIndex m' k) =
            vofdmSpectrum x' (freqFlatIndex m' k) := by
          rw [← vofdmSpectrumVec_apply, ← vofdmSpectrumVec_apply,
            vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux,
            vofdmSpectrumVec_eq_dftMatrix_mulVec_modulatedVec_aux, hy]
        rw [hv]
        exact hx'₂ (freqFlatIndex m' k) hr
      simpa [vofdmSpectrumVec_apply] using hy_spec
    exact congr_fun hxk' m

end Papers.arxiv_2407_19503
