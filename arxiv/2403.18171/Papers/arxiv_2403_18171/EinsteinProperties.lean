module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "Higher order multi-dimension reduction methods via Einstein product",
   arXiv:2403.18171v3, https://arxiv.org/abs/2403.18171v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18171.Defs
public import PaperLib.Analysis.Matrix.DeflatedKyFan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# The Einstein Product, Unfolding Dictionary, and Spectral Decompositions

This module formalizes the tensor index-mapping, mode-product, coordinate-diagonal,
Einstein-product, unfolding isomorphism, ordered spectral decomposition, singular value
decomposition, positivity, and generalized-to-standard eigenproblem reduction results of
`arXiv:2403.18171v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18171.paperIvec`,
  `Papers.arxiv_2403_18171.paperIvec_eq_colMajorEquiv_add_one`,
  `Papers.arxiv_2403_18171.unfoldEquiv_apply_of_paperIvec`: 1-based column-major vectorization
  index map `ivec(i, I)` and its bridge to `colMajorEquiv` and `EinsteinTensor.unfoldEquiv`.
* `Papers.arxiv_2403_18171.idxUpdateMode`, `Papers.arxiv_2403_18171.modeProd_apply_eq_sum`,
  `Papers.arxiv_2403_18171.update_append_singleDim_last`,
  `Papers.arxiv_2403_18171.modeProd_last_eq_lastModeProd`: coordinate expansion of the `m`-mode
  matrix–tensor product and trailing-mode bridge to `EinsteinTensor.lastModeProd`.
* `Papers.arxiv_2403_18171.literalDisplayedInnerProd`,
  `Papers.arxiv_2403_18171.literalDisplayedInnerProd_counterexample`: counterexample to the
  typographical inner-product formula `∑ X_i X_i` contrasted with `Matrix.frobeniusInner`.
* `Papers.arxiv_2403_18171.frobeniusNorm_mul_unitary_right`,
  `Papers.arxiv_2403_18171.frobeniusNorm_mul_unitary_left_and_right`,
  `Papers.arxiv_2403_18171.frobeniusInner_eq_trace_conjugate`,
  `Papers.arxiv_2403_18171.unfoldEquiv_einstein_dictionary`,
  `Papers.arxiv_2403_18171.tensorEigenvaluesInc`,
  `Papers.arxiv_2403_18171.tensorEigenvaluesDesc`,
  `Papers.arxiv_2403_18171.exists_spectral_inc`,
  `Papers.arxiv_2403_18171.exists_spectral_desc`,
  `Papers.arxiv_2403_18171.trace_mul_cyclic_three`,
  `Papers.arxiv_2403_18171.trace_mul_transpose_four_factor`,
  `Papers.arxiv_2403_18171.trace_mul_lagrangian_variation`: unitary Frobenius invariance,
  inner-product trace conjugacy, the `Ψ`-isomorphism dictionary, ascending/descending Einstein
  spectral decompositions, and cyclic trace identities.
* `Papers.arxiv_2403_18171.coordDiagonal`,
  `Papers.arxiv_2403_18171.IsCoordDiagonal`,
  `Papers.arxiv_2403_18171.isCoordDiagonal_coordDiagonal`,
  `Papers.arxiv_2403_18171.isCoordDiagonal_iff_exists_coordDiagonal`,
  `Papers.arxiv_2403_18171.isCoordDiagonal_iff_isDiagonal`,
  `Papers.arxiv_2403_18171.coordDiagonal_self_eq_diagonal`,
  `Papers.arxiv_2403_18171.isCoordDiagonal_id`,
  `Papers.arxiv_2403_18171.isCoordDiagonal_transpose_iff`,
  `Papers.arxiv_2403_18171.definition_three_einstein_dictionary`: rectangular equal-order
  coordinate-diagonal tensors, square diagonal coincidence, identity and transpose bridges, and
  complete Definition 3.3 dictionary.
* `Papers.arxiv_2403_18171.literalPrefixEsvdCore`,
  `Papers.arxiv_2403_18171.not_exists_literalPrefixEsvd_counterexample`,
  `Papers.arxiv_2403_18171.rectDiagTensor_eq_diagonal_of_same_shape`,
  `Papers.arxiv_2403_18171.singleDimVecEquiv`,
  `Papers.arxiv_2403_18171.isEigenpair_singleDim_iff_matrix`,
  `Papers.arxiv_2403_18171.isGenEigenpair_singleDim_iff_matrix`,
  `Papers.arxiv_2403_18171.esvd_singular_eigen_relations`: E-SVD core analysis, `N = 1`
  matrix-eigenproblem coincidence, and squared singular-value / Gram eigen-tensor identities.
* `Papers.arxiv_2403_18171.frobeniusInner_mulVec_mul_transpose`,
  `Papers.arxiv_2403_18171.mode_congruence_transpose_and_gram_factorization`,
  `Papers.arxiv_2403_18171.einstein_positivity_and_mode_congruence`,
  `Papers.arxiv_2403_18171.not_isPosDef_mul_transpose_of_leftPsiInvertible_counterexample`,
  `Papers.arxiv_2403_18171.not_isPosDef_mul_lastModeProd_of_leftPsiInvertible_counterexample`,
  `Papers.arxiv_2403_18171.not_isPosDef_split_of_prefix_rightPsiInvertible_counterexample`,
  `Papers.arxiv_2403_18171.isGenEigenpair_iff_reduced_with_recovery`: positive-(semi)definite
  factorizations, complex eigenvalue reality, mode-weighted Gram congruences, sharpness
  counterexamples for left vs. right `Ψ`-invertibility and `Ψ_j` vs. `Ψ_{N-j}` split indices, and
  generalized-to-standard eigenproblem reduction.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2403.18171v3`), Section 3
(, lines 141--354):
* Lines 143--146 (`ivec` and `Ψ`): `paperIvec`, `paperIvec_eq_colMajorEquiv_add_one`,
  `unfoldEquiv_apply_of_paperIvec`.
* Lines 150--156 (Definition 3.1, `m`-mode product): `idxUpdateMode`, `modeProd_apply_eq_sum`,
  `modeProd_last_eq_lastModeProd`.
* Lines 168--176 (Definition 3.3, transpose, rectangular coordinate-diagonal, identity, and
  symmetric tensors): `coordDiagonal`, `IsCoordDiagonal`, `isCoordDiagonal_coordDiagonal`,
  `isCoordDiagonal_iff_exists_coordDiagonal`, `isCoordDiagonal_iff_isDiagonal`,
  `coordDiagonal_self_eq_diagonal`, `isCoordDiagonal_id`, `isCoordDiagonal_transpose_iff`,
  `definition_three_einstein_dictionary`.
* Lines 182--201 (Definitions 3.4--3.5): `literalDisplayedInnerProd`,
  `literalDisplayedInnerProd_counterexample`, `isPosSemidef_iff_forall_ne_zero`.
* Lines 206--264 (Proposition 3.6, Proposition 3.7 ,
  Proposition 3.8 , Proposition 3.9 ,
  Theorem 3.10 , Proposition 3.11 ,
  ): `frobeniusNorm_mul_unitary_right`,
  `frobeniusNorm_mul_unitary_left_and_right`, `frobeniusInner_eq_trace_conjugate`,
  `unfoldEquiv_einstein_dictionary`, `tensorEigenvaluesInc`, `tensorEigenvaluesDesc`,
  `exists_spectral_inc`, `exists_spectral_desc`, `trace_mul_cyclic_three`,
  `trace_mul_transpose_four_factor`, `trace_mul_lagrangian_variation`.
* Lines 267--312 (Theorem 3.12, Definition 3.13, Remark on `N = 1`, Proposition 3.14):
  `literalPrefixEsvdCore`, `not_exists_literalPrefixEsvd_counterexample`,
  `rectDiagTensor_eq_diagonal_of_same_shape`, `singleDimVecEquiv`,
  `isEigenpair_singleDim_iff_matrix`, `isGenEigenpair_singleDim_iff_matrix`,
  `esvd_singular_eigen_relations`.
* Lines 315--354 (Remark on `Ψ_j`-invertibility, Proposition 3.15 ,
  Proposition 3.16): `frobeniusInner_mulVec_mul_transpose`,
  `mode_congruence_transpose_and_gram_factorization`, `einstein_positivity_and_mode_congruence`,
  `not_isPosDef_mul_transpose_of_leftPsiInvertible_counterexample`,
  `not_isPosDef_mul_lastModeProd_of_leftPsiInvertible_counterexample`,
  `not_isPosDef_split_of_prefix_rightPsiInvertible_counterexample`,
  `isGenEigenpair_iff_reduced_with_recovery`.

## Formalization notes

See `Papers/arxiv_2403_18171/README.md` (`## Formalization Notes`) for full details on verified
source discrepancies:

1. **Definition 3.4 inner-product typo (`Main.tex:186`)**: the displayed formula writes
   `∑ X_{i₁…i_N} X_{i₁…i_N}` (ignoring `Y`), which violates symmetry, bilinearity in the second
   slot, and Proposition 3.7 (`literalDisplayedInnerProd_counterexample`); all downstream proofs
   use the standard Frobenius inner product `Matrix.frobeniusInner` (`∑ X_i Y_i`).
2. **Theorem 3.12 E-SVD core for `N < M` (`Main.tex:274--277`)**: placing `d_{k₁…k_N}` only on
   the coordinate prefix `(i₁,…,i_N) = (k₁,…,k_N)` with `(i_{N+1},…,i_M) = (1,…,1)` restricts
   rank to `∏_{r=1}^N min(I_r, K_r)` instead of `min(|I|, |K|)` and fails on full-rank tensors
   with `I = (1, 2)`, `K = (2)` (`not_exists_literalPrefixEsvd_counterexample`); the true E-SVD
   core is the unfolded diagonal `EinsteinTensor.rectDiagTensor`, coinciding with
   `EinsteinTensor.diagonal` when `M = N` and `I = K`
   (`rectDiagTensor_eq_diagonal_of_same_shape`).
3. **Proposition 3.15 parts 2 & 6 one-sided `Ψ`-invertibility and `Ψ_j` vs. `Ψ_{N-j}` split
   (`Main.tex:324, 328`)**: for non-square tensors, `X *_j Xᵀ` and `X ×_{N+1} M *_1 Xᵀ` are
   positive definite if and only if the contraction-aligned unfolding is *right* `Ψ`-invertible
   (`surjective` row map / injective `Xᵀ`), whereas left `Ψ`-invertibility alone fails
   (`not_isPosDef_mul_transpose_of_leftPsiInvertible_counterexample` and
   `not_isPosDef_mul_lastModeProd_of_leftPsiInvertible_counterexample`). Moreover,
   Proposition 3.15 part 2 (`Main.tex:324`) contracts the last `j` modes (`Ψ_{N-j}`) while
   assuming literal `Ψ_j`-invertibility; when `j ≠ N - j`, right `Ψ_j`-invertibility fails to
   make `X *_j Xᵀ` positive definite
   (`not_isPosDef_split_of_prefix_rightPsiInvertible_counterexample`).
-/

public section

namespace Papers.arxiv_2403_18171

open Matrix EinsteinTensor
open scoped InnerProductSpace

/-! ### 1. 1-Based `ivec` Vectorization Map and Unfolding Bridge -/

section IvecAndUnfolding

/-- 1-based column-major vectorization index map
`1 + ∑ k : Fin N, (i k : ℕ) * ∏ l ∈ Finset.univ.filter (· < k), I l`. -/
def paperIvec {N : ℕ} (I : Fin N → ℕ) (i : MultiIdx I) : ℕ :=
  1 + ∑ k : Fin N, (i k : ℕ) * ∏ l ∈ Finset.univ.filter (· < k), I l

/-- Definitional expansion of `paperIvec`. -/
theorem paperIvec_def {N : ℕ} (I : Fin N → ℕ) :
    paperIvec I = fun i ↦
      1 + ∑ k : Fin N, (i k : ℕ) * ∏ l ∈ Finset.univ.filter (· < k), I l := by rfl

@[simp, grind =]
theorem paperIvec_apply {N : ℕ} (I : Fin N → ℕ) (i : MultiIdx I) :
    paperIvec I i =
      1 + ∑ k : Fin N, (i k : ℕ) * ∏ l ∈ Finset.univ.filter (· < k), I l := by rfl

/-- Decomposition of `paperIvec` for `N = M + 1` into `(i 0 : ℕ) + 1` plus the higher-mode stride
sum. -/
theorem paperIvec_succ {M : ℕ} (I : Fin (M + 1) → ℕ) (i : MultiIdx I) :
    paperIvec I i = ((i 0 : ℕ) + 1) +
      ∑ k : Fin M, (i k.succ : ℕ) * ∏ l ∈ Finset.univ.filter (· < k.succ), I l := by
  rw [paperIvec_apply, Fin.sum_univ_succ]
  have h0 : Finset.univ.filter (· < (0 : Fin (M + 1))) = ∅ := by ext l; simp
  rw [h0, Finset.prod_empty, mul_one]; omega

/-- `paperIvec I i` equals `(colMajorEquiv I i : ℕ) + 1`. -/
theorem paperIvec_eq_colMajorEquiv_add_one {N : ℕ} (I : Fin N → ℕ) (i : MultiIdx I) :
    paperIvec I i = (colMajorEquiv I i : ℕ) + 1 := by
  rw [paperIvec_apply, val_colMajorEquiv, Nat.add_comm 1]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ congrArg ((i k : ℕ) * ·) ?_
  refine (Finset.prod_bij (fun (j : Fin k) _ ↦ Fin.castLE k.is_lt.le j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.is_lt⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun l hl ↦ ⟨⟨l.1, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)).symm

/-- Range bounds `1 ≤ paperIvec I i ≤ ∏ r, I r` and coordinate bridge showing that the unfolding
matrix entry at 1-based indices `p.1 + 1 = paperIvec I i` and `q.1 + 1 = paperIvec J j` equals
`A (multiIdxAppend I J i j)`. -/
theorem unfoldEquiv_apply_of_paperIvec {R : Type*} [Semiring R] {N M : ℕ}
    (I : Fin N → ℕ) (J : Fin M → ℕ) (A : Tensor (Fin.append I J) R)
    (i : MultiIdx I) (j : MultiIdx J) {p : Fin (∏ r, I r)} {q : Fin (∏ s, J s)}
    (hp : p.1 + 1 = paperIvec I i) (hq : q.1 + 1 = paperIvec J j) :
    (1 ≤ paperIvec I i ∧ paperIvec I i ≤ ∏ r, I r) ∧
      unfoldEquiv R I J A p q = A (multiIdxAppend I J i j) := by
  rw [paperIvec_eq_colMajorEquiv_add_one] at hp hq ⊢
  have hp_eq : p = colMajorEquiv I i := Fin.ext (by omega)
  have hq_eq : q = colMajorEquiv J j := Fin.ext (by omega)
  exact ⟨⟨by omega, Nat.succ_le_of_lt (colMajorEquiv I i).2⟩,
    by rw [hp_eq, hq_eq, unfoldEquiv_apply_colMajorEquiv]⟩

end IvecAndUnfolding

/-! ### 2. Mode Product Coordinate Formula and Trailing-Mode Bridge -/

section ModeProductBridge

/-- Replace the `m`-th coordinate of a multi-index `i : MultiIdx I` by `j : Fin J` to obtain a
multi-index in `MultiIdx (Function.update I m J)`. -/
def idxUpdateMode {M : ℕ} {I : Fin M → ℕ} (m : Fin M) {J : ℕ} (i : MultiIdx I) (j : Fin J) :
    MultiIdx (Function.update I m J) :=
  fun r ↦
    if h : r = m then
      Fin.cast ((Function.update_self m J I).symm.trans
        (congrArg (Function.update I m J) h.symm)) j
    else
      Fin.cast (Function.update_of_ne h J I).symm (i r)

/-- Definitional expansion of `idxUpdateMode`. -/
theorem idxUpdateMode_def {M : ℕ} {I : Fin M → ℕ} (m : Fin M) {J : ℕ} (i : MultiIdx I)
    (j : Fin J) :
    idxUpdateMode m i j = fun r ↦
      if h : r = m then
        Fin.cast ((Function.update_self m J I).symm.trans
          (congrArg (Function.update I m J) h.symm)) j
      else
        Fin.cast (Function.update_of_ne h J I).symm (i r) := by rfl

/-- Coordinate expansion of the `m`-mode matrix–tensor product at `idxUpdateMode m i j` as
`∑ im : Fin (I m), U j im * X (Function.update i m im)`. -/
theorem modeProd_apply_eq_sum {R : Type*} [CommSemiring R] {M J : ℕ} {I : Fin M → ℕ}
    (m : Fin M) (U : Matrix (Fin J) (Fin (I m)) R) (X : Tensor I R) (i : MultiIdx I) (j : Fin J) :
    modeProd m U X (idxUpdateMode m i j) =
      ∑ im : Fin (I m), U j im * X (Function.update i m im) := by
  rw [modeProd_apply]
  refine Finset.sum_congr rfl fun im _ ↦ ?_
  have hcast : Fin.cast (Function.update_self m J I) (idxUpdateMode m i j m) = j := by
    ext; simp [idxUpdateMode_def]
  have hupd : updateModeIndex m (idxUpdateMode m i j) im = Function.update i m im := by
    funext r
    by_cases hrm : r = m
    · subst hrm; simp [updateModeIndex_same]
    · ext
      rw [updateModeIndex_ne hrm, Function.update_of_ne hrm im i]
      simp [idxUpdateMode_def, hrm]
  rw [hcast, hupd]

/-- Updating the trailing dimension of `Fin.append I (singleDim n)` to `J` yields
`Fin.append I (singleDim J)`. -/
theorem update_append_singleDim_last {M : ℕ} (I : Fin M → ℕ) (n J : ℕ) :
    Function.update (Fin.append I (singleDim n)) (Fin.last M) J =
      Fin.append I (singleDim J) := by
  funext t
  refine Fin.lastCases (by rw [Function.update_self, append_singleDim_last]) (fun r ↦ ?_) t
  rw [Function.update_of_ne (Fin.castSucc_ne_last r)]
  change Fin.append I (singleDim n) (Fin.castAdd 1 r) =
    Fin.append I (singleDim J) (Fin.castAdd 1 r)
  rw [Fin.append_left, Fin.append_left]

private lemma val_multiIdx_congr {N : ℕ} {K : Fin N → ℕ} (f : MultiIdx K) {d₁ d₂ : Fin N}
    (h : d₁ = d₂) : (f d₁ : ℕ) = (f d₂ : ℕ) := by
  subst h; rfl

/-- Trailing-mode bridge: applying `Matrix.modeProd` along `Fin.last M` with any rectangular
`U : Matrix (Fin J) (Fin n) R` coincides with `EinsteinTensor.lastModeProd X U` up to
`castDimTensor (update_append_singleDim_last I n J)`. -/
theorem modeProd_last_eq_lastModeProd {R : Type*} [CommSemiring R] {M n J : ℕ} (I : Fin M → ℕ)
    (X : Tensor (Fin.append I (singleDim n)) R) (U : Matrix (Fin J) (Fin n) R) :
    castDimTensor (update_append_singleDim_last I n J)
      (modeProd (Fin.last M)
        (U.submatrix (fun a ↦ a) (finCongr (append_singleDim_last I n))) X) =
      lastModeProd X U := by
  have hl : Fin.last M = Fin.natAdd M (0 : Fin 1) := Fin.ext (by simp)
  rw [← ofFrontalSlices_frontalSlice (castDimTensor _ _), lastModeProd_def]
  congr 1; funext a i
  rw [frontalSlice_apply, castDimTensor_apply, modeProd_apply]
  refine Fintype.sum_equiv (finCongr (append_singleDim_last I n)) _ _ fun s ↦ ?_
  simp only [submatrix_apply, finCongr_apply]
  congr 1
  · congr 1
    ext
    simp only [Fin.val_cast]
    rw [val_multiIdx_congr _ hl, multiIdxAppend_natAdd]
    simp
  · rw [frontalSlice_apply]
    congr 1; funext d
    refine Fin.lastCases ?_ ?_ d
    · ext
      rw [updateModeIndex_same, val_multiIdx_congr _ hl, multiIdxAppend_natAdd]
      simp
    · intro r
      ext
      rw [updateModeIndex_ne (Fin.castSucc_ne_last r)]
      simp only [Fin.val_cast]
      change (multiIdxAppend I (singleDim J) i (fun _ ↦ a) (Fin.castAdd 1 r) : ℕ) =
        (multiIdxAppend I (singleDim n) i _ (Fin.castAdd 1 r) : ℕ)
      rw [multiIdxAppend_castAdd, multiIdxAppend_castAdd]
      simp

end ModeProductBridge

/-! ### 3. Typographical Inner-Product Formula Counterexample vs. `frobeniusInner` -/

section InnerProductDiscrepancy

/-- Literal transcription `∑ i, X i * X i` of the displayed inner-product formula with `X`
repeated in both factors. -/
def literalDisplayedInnerProd {N : ℕ} {I : Fin N → ℕ} (X _Y : Tensor I ℝ) : ℝ :=
  ∑ i : MultiIdx I, X i * X i

/-- Definitional expansion of `literalDisplayedInnerProd`. -/
theorem literalDisplayedInnerProd_def {N : ℕ} {I : Fin N → ℕ} :
    literalDisplayedInnerProd (I := I) = fun X _Y ↦ ∑ i : MultiIdx I, X i * X i := by rfl

@[simp, grind =]
theorem literalDisplayedInnerProd_apply {N : ℕ} {I : Fin N → ℕ} (X Y : Tensor I ℝ) :
    literalDisplayedInnerProd X Y = ∑ i : MultiIdx I, X i * X i := by rfl

/-- Nonzero order-2 and order-4 tensors demonstrating that `literalDisplayedInnerProd` violates
symmetry, linearity in the second argument, and `⟨A, B⟩ = Tr(Aᵀ *_N B)`, whereas
`Matrix.frobeniusInner` satisfies all four inner-product and norm laws. -/
theorem literalDisplayedInnerProd_counterexample {N M : ℕ} {I : Fin N → ℕ} {K : Fin M → ℕ} :
    (∃ X Y : Tensor dimTwoTwo ℝ,
      X ≠ 0 ∧ Y ≠ 0 ∧
      literalDisplayedInnerProd X Y ≠ literalDisplayedInnerProd Y X ∧
      literalDisplayedInnerProd X (Y + Y) ≠ 2 * literalDisplayedInnerProd X Y) ∧
    (∃ A B : Tensor (Fin.append dimTwoTwo dimTwoTwo) ℝ,
      A ≠ 0 ∧ B ≠ 0 ∧
      literalDisplayedInnerProd A B ≠ trace (mul (transpose A) B)) ∧
    (∀ U V : Tensor I ℝ, frobeniusInner U V = frobeniusInner V U) ∧
    (∀ (c : ℝ) (U V W : Tensor I ℝ),
      frobeniusInner U (c • V + W) = c * frobeniusInner U V + frobeniusInner U W) ∧
    (∀ U : Tensor I ℝ, frobeniusNorm U = Real.sqrt (frobeniusInner U U)) ∧
    (∀ P Q : Tensor (Fin.append I K) ℝ, frobeniusInner P Q = trace (mul (transpose P) Q)) := by
  have hcard : Fintype.card (MultiIdx dimTwoTwo) = 4 := by
    rw [Fintype.card_congr (colMajorEquiv dimTwoTwo), Fintype.card_fin, dimTwoTwo_def,
      Fin.prod_univ_two]
    norm_num
  have htr4 : trace (id dimTwoTwo ℝ) = 4 := by
    rw [trace_def]; simp [id_apply_multiIdxAppend, hcard]
  refine ⟨?_, ?_, frobeniusInner_comm, fun c U V W ↦ by
    rw [frobeniusInner_add_right, frobeniusInner_smul_right], frobeniusNorm_def,
    frobeniusInner_eq_trace_transpose_mul⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ 2, ?_, ?_, ?_, ?_⟩
    · intro h
      have h0 := congr_fun h (fun r ↦ ⟨0, by fin_cases r <;> simp [dimTwoTwo_def]⟩)
      norm_num at h0
    · intro h
      have h0 := congr_fun h (fun r ↦ ⟨0, by fin_cases r <;> simp [dimTwoTwo_def]⟩)
      norm_num at h0
    · simp [literalDisplayedInnerProd_apply, hcard]; norm_num
    · simp [literalDisplayedInnerProd_apply, hcard]
  · refine ⟨id dimTwoTwo ℝ, (2 : ℝ) • id dimTwoTwo ℝ, ?_, ?_, ?_⟩
    · intro h; have h0 : trace (id dimTwoTwo ℝ) = 0 := by rw [h, EinsteinTensor.trace_zero]
      linarith
    · intro h
      have h0 : trace ((2 : ℝ) • id dimTwoTwo ℝ) = 0 := by rw [h, EinsteinTensor.trace_zero]
      rw [EinsteinTensor.trace_smul, smul_eq_mul, htr4] at h0; norm_num at h0
    · have hAA : literalDisplayedInnerProd (id dimTwoTwo ℝ) ((2 : ℝ) • id dimTwoTwo ℝ) =
          trace (id dimTwoTwo ℝ) := by
        rw [literalDisplayedInnerProd_apply, ← frobeniusInner_def,
          frobeniusInner_eq_trace_transpose_mul, transpose_id, id_mul]
      have hAB : trace (mul (transpose (id dimTwoTwo ℝ)) ((2 : ℝ) • id dimTwoTwo ℝ)) =
          (2 : ℝ) * trace (id dimTwoTwo ℝ) := by
        rw [transpose_id, id_mul, EinsteinTensor.trace_smul, smul_eq_mul]
      rw [hAA, hAB, htr4]; norm_num

/-- A symmetric square tensor is positive semidefinite if and only if its quadratic form
`⟨X, A *_N X⟩` is nonnegative on all nonzero tensors `X ≠ 0`. -/
theorem isPosSemidef_iff_forall_ne_zero {N : ℕ} {I : Fin N → ℕ}
    (A : Tensor (Fin.append I I) ℝ) :
    IsPosSemidef A ↔
      IsSymmetric A ∧ ∀ X : Tensor I ℝ, X ≠ 0 → 0 ≤ frobeniusInner X (mulVec A X) := by
  rw [isPosSemidef_iff]
  refine and_congr_right fun _ ↦ ⟨fun h X _ ↦ h X, fun h X ↦ ?_⟩
  by_cases hX : X = 0
  · subst hX; simp [EinsteinTensor.mulVec_zero]
  · exact h X hX

end InnerProductDiscrepancy

/-! ### 4. Unitary Stability, Unfolding Dictionary, Spectral Decompositions, and Cyclic Trace -/

section BasicEinsteinProperties

/-- Right-unitary invariance of the Frobenius norm: `‖Y *_N V‖_F = ‖Y‖_F` whenever `V` is
unitary. -/
theorem frobeniusNorm_mul_unitary_right {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}
    {V : Tensor (Fin.append J J) ℝ} (hV : IsUnitary V) (Y : Tensor (Fin.append I J) ℝ) :
    frobeniusNorm (mul Y V) = frobeniusNorm Y := by
  have hinner : frobeniusInner (mul Y V) (mul Y V) = frobeniusInner Y Y := by
    rw [frobeniusInner_eq_trace_mul_transpose, EinsteinTensor.transpose_mul,
      ← EinsteinTensor.mul_assoc, EinsteinTensor.mul_assoc Y V (transpose V),
      (isUnitary_iff.mp hV).2, mul_id, ← frobeniusInner_eq_trace_mul_transpose]
  rw [frobeniusNorm_def, frobeniusNorm_def, hinner]

/-- Left- and right-unitary stability of both the Frobenius self-inner-product and Frobenius norm,
proved directly via the trace inner-product representation. -/
theorem frobeniusNorm_mul_unitary_left_and_right {M N L : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}
    {K : Fin L → ℕ} {U : Tensor (Fin.append I I) ℝ} (hU : IsUnitary U)
    (X : Tensor (Fin.append I J) ℝ) {V : Tensor (Fin.append K K) ℝ} (hV : IsUnitary V)
    (Y : Tensor (Fin.append I K) ℝ) :
    (frobeniusInner (mul U X) (mul U X) = frobeniusInner X X ∧
      frobeniusNorm (mul U X) = frobeniusNorm X) ∧
    (frobeniusInner (mul Y V) (mul Y V) = frobeniusInner Y Y ∧
      frobeniusNorm (mul Y V) = frobeniusNorm Y) := by
  have hleft : frobeniusInner (mul U X) (mul U X) = frobeniusInner X X := by
    rw [frobeniusInner_eq_trace_transpose_mul, EinsteinTensor.transpose_mul,
      EinsteinTensor.mul_assoc, ← EinsteinTensor.mul_assoc (transpose U) U X,
      (isUnitary_iff.mp hU).1, id_mul, ← frobeniusInner_eq_trace_transpose_mul]
  have hright : frobeniusInner (mul Y V) (mul Y V) = frobeniusInner Y Y := by
    rw [frobeniusInner_eq_trace_mul_transpose, EinsteinTensor.transpose_mul,
      ← EinsteinTensor.mul_assoc, EinsteinTensor.mul_assoc Y V (transpose V),
      (isUnitary_iff.mp hV).2, mul_id, ← frobeniusInner_eq_trace_mul_transpose]
  exact ⟨⟨hleft, by rw [frobeniusNorm_def, frobeniusNorm_def, hleft]⟩,
    ⟨hright, by rw [frobeniusNorm_def, frobeniusNorm_def, hright]⟩⟩

/-- Inner-product and trace-conjugacy equalities `⟨X, Y⟩ = Tr(Xᵀ *_N Y) = Tr(Y *_M Xᵀ)` for
even-order tensors. -/
theorem frobeniusInner_eq_trace_conjugate {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}
    (X Y : Tensor (Fin.append I J) ℝ) :
    frobeniusInner X Y = trace (mul (transpose X) Y) ∧
      trace (mul (transpose X) Y) = trace (mul Y (transpose X)) := by
  have h1 : frobeniusInner X Y = trace (mul (transpose X) Y) := by
    rw [frobeniusInner_def, ← (multiIdxAppendEquiv I J).sum_comp]
    simp only [multiIdxAppendEquiv_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm, trace_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_apply_multiIdxAppend]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_apply_multiIdxAppend]
  have h2 : trace (mul (transpose X) Y) = trace (mul Y (transpose X)) := by
    rw [trace_def, trace_def]
    simp_rw [mul_apply_multiIdxAppend]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact ⟨h1, h2⟩

/-- Complete unfolding isomorphism dictionary connecting Einstein multiplication, transpose,
identity, unitarity, symmetry, and diagonality to matrix algebra under `unfoldEquiv`. -/
theorem unfoldEquiv_einstein_dictionary {N K_len M : ℕ} {I : Fin N → ℕ} {K : Fin K_len → ℕ}
    {J : Fin M → ℕ} (X : Tensor (Fin.append I K) ℝ) (Y : Tensor (Fin.append K J) ℝ)
    (A : Tensor (Fin.append I I) ℝ) :
    transpose (mul X Y) = mul (transpose Y) (transpose X) ∧
    unfoldEquiv ℝ I J (mul X Y) = unfoldEquiv ℝ I K X * unfoldEquiv ℝ K J Y ∧
    unfoldEquiv ℝ K I (transpose X) = (unfoldEquiv ℝ I K X)ᵀ ∧
    unfoldEquiv ℝ I I (id I ℝ) = 1 ∧
    (IsUnitary A ↔
      (unfoldEquiv ℝ I I A)ᵀ * unfoldEquiv ℝ I I A = 1 ∧
        unfoldEquiv ℝ I I A * (unfoldEquiv ℝ I I A)ᵀ = 1) ∧
    (IsSymmetric A ↔ (unfoldEquiv ℝ I I A).IsSymm) ∧
    (IsDiagonal A ↔ ∃ d, unfoldEquiv ℝ I I A = Matrix.diagonal d) := by
  refine ⟨EinsteinTensor.transpose_mul X Y, unfoldEquiv_mul X Y, unfoldEquiv_transpose X,
    unfoldEquiv_id I ℝ, ?_, isSymmetric_iff_unfoldEquiv A,
    isDiagonal_iff_unfoldEquiv_eq_diagonal A⟩
  rw [isUnitary_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by simpa [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id] using
        congrArg (unfoldEquiv ℝ I I) h1,
      by simpa [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id] using
        congrArg (unfoldEquiv ℝ I I) h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(unfoldEquiv ℝ I I).injective
        (by simpa [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id] using h1),
      (unfoldEquiv ℝ I I).injective
        (by simpa [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id] using h2)⟩

/-- Ascendingly ordered eigenvalues of a real symmetric square tensor `A`. -/
noncomputable def tensorEigenvaluesInc {N : ℕ} {I : Fin N → ℕ}
    {A : Tensor (Fin.append I I) ℝ} (hA : IsSymmetric A) : Fin (∏ r, I r) → ℝ :=
  fun k ↦ ((isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA).eigenvaluesInc
    (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k)

/-- Definitional expansion of `tensorEigenvaluesInc`. -/
theorem tensorEigenvaluesInc_def {N : ℕ} {I : Fin N → ℕ}
    {A : Tensor (Fin.append I I) ℝ} (hA : IsSymmetric A) :
    tensorEigenvaluesInc hA = fun k ↦
      ((isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k) := by rfl

@[simp, grind =]
theorem tensorEigenvaluesInc_apply {N : ℕ} {I : Fin N → ℕ}
    {A : Tensor (Fin.append I I) ℝ} (hA : IsSymmetric A) (k : Fin (∏ r, I r)) :
    tensorEigenvaluesInc hA k =
      ((isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k) := by rfl

/-- Descendingly ordered eigenvalues of a real symmetric square tensor `A`. -/
noncomputable def tensorEigenvaluesDesc {N : ℕ} {I : Fin N → ℕ}
    {A : Tensor (Fin.append I I) ℝ} (hA : IsSymmetric A) : Fin (∏ r, I r) → ℝ :=
  fun k ↦ ((isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA).eigenvalues₀
    (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k)

/-- Definitional expansion of `tensorEigenvaluesDesc`. -/
theorem tensorEigenvaluesDesc_def {N : ℕ} {I : Fin N → ℕ}
    {A : Tensor (Fin.append I I) ℝ} (hA : IsSymmetric A) :
    tensorEigenvaluesDesc hA = fun k ↦
      ((isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k) := by rfl

@[simp, grind =]
theorem tensorEigenvaluesDesc_apply {N : ℕ} {I : Fin N → ℕ}
    {A : Tensor (Fin.append I I) ℝ} (hA : IsSymmetric A) (k : Fin (∏ r, I r)) :
    tensorEigenvaluesDesc hA k =
      ((isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA).eigenvalues₀
        (Fin.cast (Fintype.card_fin (∏ r, I r)).symm k) := by rfl

/-- `tensorEigenvaluesInc hA` is monotone, `tensorEigenvaluesDesc hA` is antitone, and the two
sequences are reverses of one another. -/
theorem tensorEigenvalues_order {N : ℕ} {I : Fin N → ℕ} {A : Tensor (Fin.append I I) ℝ}
    (hA : IsSymmetric A) :
    Monotone (tensorEigenvaluesInc hA) ∧
      Antitone (tensorEigenvaluesDesc hA) ∧
      ∀ k : Fin (∏ r, I r),
        tensorEigenvaluesInc hA k = tensorEigenvaluesDesc hA (Fin.rev k) := by
  let hAH := (isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA
  refine ⟨fun k₁ k₂ hk ↦ hAH.eigenvaluesInc_mono (show Fin.cast _ k₁ ≤ Fin.cast _ k₂ from hk),
    fun k₁ k₂ hk ↦ hAH.eigenvalues₀_antitone (show Fin.cast _ k₁ ≤ Fin.cast _ k₂ from hk),
    fun k ↦ ?_⟩
  rw [tensorEigenvaluesInc_apply, tensorEigenvaluesDesc_apply,
    ← hAH.eigenvaluesInc_rev_eq_eigenvalues₀]
  congr 1
  ext
  simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]
  have := k.2
  omega

/-- Both ascending and descending eigenvalue sequences of a positive semidefinite tensor are
nonnegative. -/
theorem tensorEigenvalues_nonneg_of_isPosSemidef {N : ℕ} {I : Fin N → ℕ}
    {A : Tensor (Fin.append I I) ℝ} (hA : IsPosSemidef A) (k : Fin (∏ r, I r)) :
    0 ≤ tensorEigenvaluesInc (isPosSemidef_iff.mp hA).1 k ∧
      0 ≤ tensorEigenvaluesDesc (isPosSemidef_iff.mp hA).1 k := by
  have hM : (unfoldEquiv ℝ I I A).PosSemidef := (isPosSemidef_iff_unfoldEquiv A).mp hA
  refine ⟨hM.eigenvaluesInc_nonneg _, ?_⟩
  rw [← Fin.rev_rev k, ← (tensorEigenvalues_order (isPosSemidef_iff.mp hA).1).2.2 (Fin.rev k)]
  exact hM.eigenvaluesInc_nonneg _

private lemma spectral_from_orthonormal_eigenmatrix {N : ℕ} {I : Fin N → ℕ}
    {A : Tensor (Fin.append I I) ℝ} {P : Matrix (Fin (∏ r, I r)) (Fin (∏ r, I r)) ℝ}
    (hP : Pᵀ * P = 1) {lam : Fin (∏ r, I r) → ℝ}
    (heig : ∀ r : Fin (∏ r, I r),
      unfoldEquiv ℝ I I A *ᵥ (fun p ↦ P p r) = lam r • (fun p ↦ P p r)) :
    let U : Tensor (Fin.append I I) ℝ := (unfoldEquiv ℝ I I).symm P
    let d : MultiIdx I → ℝ := fun i ↦ lam (colMajorEquiv I i)
    IsUnitary U ∧
      A = mul (mul U (EinsteinTensor.diagonal d)) (transpose U) ∧
      mul (mul (transpose U) A) U = EinsteinTensor.diagonal d ∧
      (∀ i : MultiIdx I, IsEigenpair A (d i) (colSlice U i)) ∧
      (∀ i i' : MultiIdx I,
        frobeniusInner (colSlice U i) (colSlice U i') = if i = i' then 1 else 0) := by
  intro U d
  have hPPt : P * Pᵀ = 1 := mul_eq_one_comm.mp hP
  have hU : IsUnitary U := by
    rw [isUnitary_iff]
    exact ⟨(unfoldEquiv ℝ I I).injective
        (by simpa [U, unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id] using hP),
      (unfoldEquiv ℝ I I).injective
        (by simpa [U, unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id] using hPPt)⟩
  have hAP : unfoldEquiv ℝ I I A * P = P * Matrix.diagonal lam := by
    ext p r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm] using
      congr_fun (heig r) p
  have hfac_mat : unfoldEquiv ℝ I I A = P * Matrix.diagonal lam * Pᵀ := by
    calc unfoldEquiv ℝ I I A
        = unfoldEquiv ℝ I I A * (P * Pᵀ) := by rw [hPPt, Matrix.mul_one]
      _ = (unfoldEquiv ℝ I I A * P) * Pᵀ := by rw [Matrix.mul_assoc]
      _ = P * Matrix.diagonal lam * Pᵀ := by rw [hAP]
  have hd_comp : d ∘ (colMajorEquiv I).symm = lam := by funext r; simp [d]
  have hfac : A = mul (mul U (EinsteinTensor.diagonal d)) (transpose U) := by
    apply (unfoldEquiv ℝ I I).injective
    simpa [U, unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_diagonal, hd_comp] using
      hfac_mat
  have hdiag : mul (mul (transpose U) A) U = EinsteinTensor.diagonal d := by
    calc mul (mul (transpose U) A) U
        = mul (mul (transpose U) (mul (mul U (EinsteinTensor.diagonal d)) (transpose U))) U := by
          rw [← hfac]
      _ = mul (mul (mul (transpose U) U) (EinsteinTensor.diagonal d)) (mul (transpose U) U) := by
          simp only [EinsteinTensor.mul_assoc]
      _ = EinsteinTensor.diagonal d := by rw [(isUnitary_iff.mp hU).1, id_mul, mul_id]
  have heig_slice : ∀ i : MultiIdx I, IsEigenpair A (d i) (colSlice U i) := fun i ↦ by
    rw [isEigenpair_iff]
    refine ⟨colSlice_ne_zero_of_transpose_mul_eq_id (isUnitary_iff.mp hU).1 i, ?_⟩
    have hAU : mul A U = mul U (EinsteinTensor.diagonal d) := by
      calc mul A U = mul (mul (mul U (EinsteinTensor.diagonal d)) (transpose U)) U := by
            rw [← hfac]
        _ = mul (mul U (EinsteinTensor.diagonal d)) (mul (transpose U) U) := by
            simp only [EinsteinTensor.mul_assoc]
        _ = mul U (EinsteinTensor.diagonal d) := by rw [(isUnitary_iff.mp hU).1, mul_id]
    have hslice := congrArg (fun T ↦ colSlice T i) hAU
    rw [colSlice_mul] at hslice
    refine hslice.trans ?_
    funext i'
    rw [colSlice_apply, mul_apply_multiIdxAppend]
    rw [Finset.sum_eq_single i
      (fun k _ hk ↦ by simp [diagonal_apply_multiIdxAppend, hk])
      (fun hm ↦ False.elim (hm (Finset.mem_univ i)))]
    simp only [diagonal_apply_multiIdxAppend, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      colSlice_apply, mul_comm]
  exact ⟨hU, hfac, hdiag, heig_slice,
    frobeniusInner_colSlice_of_transpose_mul_eq_id (isUnitary_iff.mp hU).1⟩

/-- Ascendingly ordered Einstein spectral theorem: every real symmetric square tensor `A` admits a
unitary tensor `U` with orthonormal eigen-tensor slices `colSlice U i` diagonalizing `A` with
ascending eigenvalues `tensorEigenvaluesInc hA`. -/
theorem exists_spectral_inc {N : ℕ} {I : Fin N → ℕ} {A : Tensor (Fin.append I I) ℝ}
    (hA : IsSymmetric A) :
    ∃ U : Tensor (Fin.append I I) ℝ,
      IsUnitary U ∧
      A = mul (mul U (EinsteinTensor.diagonal
        (fun i ↦ tensorEigenvaluesInc hA (colMajorEquiv I i)))) (transpose U) ∧
      mul (mul (transpose U) A) U =
        EinsteinTensor.diagonal (fun i ↦ tensorEigenvaluesInc hA (colMajorEquiv I i)) ∧
      (∀ i : MultiIdx I,
        IsEigenpair A (tensorEigenvaluesInc hA (colMajorEquiv I i)) (colSlice U i)) ∧
      (∀ i i' : MultiIdx I,
        frobeniusInner (colSlice U i) (colSlice U i') = if i = i' then 1 else 0) := by
  let hAH := (isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA
  have hd : (∏ r, I r) ≤ Fintype.card (Fin (∏ r, I r)) := (Fintype.card_fin (∏ r, I r)).ge
  obtain ⟨P, hP, heig, _⟩ := hAH.exists_orthonormalCols_trace_eq_sum_eigenvaluesInc hd
  have heig' : ∀ r : Fin (∏ r, I r),
      unfoldEquiv ℝ I I A *ᵥ (fun p ↦ P p r) =
        tensorEigenvaluesInc hA r • (fun p ↦ P p r) := fun r ↦ by
    simpa [tensorEigenvaluesInc_apply, show Fin.castLE hd r =
        Fin.cast (Fintype.card_fin (∏ r, I r)).symm r from Fin.ext rfl] using heig r
  exact ⟨(unfoldEquiv ℝ I I).symm P, spectral_from_orthonormal_eigenmatrix hP heig'⟩

/-- Descendingly ordered Einstein spectral theorem: every real symmetric square tensor `A` admits
a unitary tensor `U` with orthonormal eigen-tensor slices `colSlice U i` diagonalizing `A` with
descending eigenvalues `tensorEigenvaluesDesc hA`. -/
theorem exists_spectral_desc {N : ℕ} {I : Fin N → ℕ} {A : Tensor (Fin.append I I) ℝ}
    (hA : IsSymmetric A) :
    ∃ U : Tensor (Fin.append I I) ℝ,
      IsUnitary U ∧
      A = mul (mul U (EinsteinTensor.diagonal
        (fun i ↦ tensorEigenvaluesDesc hA (colMajorEquiv I i)))) (transpose U) ∧
      mul (mul (transpose U) A) U =
        EinsteinTensor.diagonal (fun i ↦ tensorEigenvaluesDesc hA (colMajorEquiv I i)) ∧
      (∀ i : MultiIdx I,
        IsEigenpair A (tensorEigenvaluesDesc hA (colMajorEquiv I i)) (colSlice U i)) ∧
      (∀ i i' : MultiIdx I,
        frobeniusInner (colSlice U i) (colSlice U i') = if i = i' then 1 else 0) := by
  let hAH := (isSymmetric_iff_isHermitian_unfoldEquiv A).mp hA
  have hd : (∏ r, I r) ≤ Fintype.card (Fin (∏ r, I r)) := (Fintype.card_fin (∏ r, I r)).ge
  obtain ⟨P, hP, heig, _⟩ := hAH.exists_orthonormalCols_trace_eq_sum_eigenvalues₀ hd
  have heig' : ∀ r : Fin (∏ r, I r),
      unfoldEquiv ℝ I I A *ᵥ (fun p ↦ P p r) =
        tensorEigenvaluesDesc hA r • (fun p ↦ P p r) := fun r ↦ by
    simpa [tensorEigenvaluesDesc_apply, show Fin.castLE hd r =
        Fin.cast (Fintype.card_fin (∏ r, I r)).symm r from Fin.ext rfl] using heig r
  exact ⟨(unfoldEquiv ℝ I I).symm P, spectral_from_orthonormal_eigenmatrix hP heig'⟩

/-- Three-factor cyclic invariance of the Einstein trace:
`Tr(X *_N Z *_N Y) = Tr(Y *_M X *_N Z) = Tr(Z *_N Y *_M X)`. -/
theorem trace_mul_cyclic_three {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ}
    (X : Tensor (Fin.append I K) ℝ) (Z : Tensor (Fin.append K K) ℝ)
    (Y : Tensor (Fin.append K I) ℝ) :
    trace (mul (mul X Z) Y) = trace (mul (mul Y X) Z) ∧
      trace (mul (mul X Z) Y) = trace (mul (mul Z Y) X) := by
  refine ⟨?_, ?_⟩
  · rw [trace_mul_comm (mul X Z) Y, EinsteinTensor.mul_assoc]
  · rw [EinsteinTensor.mul_assoc X Z Y, trace_mul_comm X (mul Z Y)]

/-- Four-factor cyclic trace identity
`Tr(Λᵀ *_D (Hᵀ *_M B *_K P)) = Tr(Hᵀ *_M (B *_K P *_D Λᵀ))`. -/
theorem trace_mul_transpose_four_factor {M K_len L : ℕ} {I : Fin M → ℕ} {K : Fin K_len → ℕ}
    {D : Fin L → ℕ} (Λ : Tensor (Fin.append D D) ℝ) (H : Tensor (Fin.append I D) ℝ)
    (B : Tensor (Fin.append I K) ℝ) (P : Tensor (Fin.append K D) ℝ) :
    trace (mul (transpose Λ) (mul (mul (transpose H) B) P)) =
      trace (mul (transpose H) (mul (mul B P) (transpose Λ))) := by
  rw [trace_mul_comm (transpose Λ) (mul (mul (transpose H) B) P)]
  simp only [EinsteinTensor.mul_assoc]

/-- Combined Lagrangian variation trace identity
`Tr(Λᵀ *_D (Hᵀ *_M B *_M P + Pᵀ *_M B *_M H)) =
  Tr(Hᵀ *_M (B *_M P *_D Λᵀ + Bᵀ *_M P *_D Λ))`. -/
theorem trace_mul_lagrangian_variation {M L : ℕ} {I : Fin M → ℕ} {D : Fin L → ℕ}
    (Λ : Tensor (Fin.append D D) ℝ) (H P : Tensor (Fin.append I D) ℝ)
    (B : Tensor (Fin.append I I) ℝ) :
    trace (mul (transpose Λ) (mul (mul (transpose H) B) P + mul (mul (transpose P) B) H)) =
      trace (mul (transpose H)
        (mul (mul B P) (transpose Λ) + mul (mul (transpose B) P) Λ)) := by
  rw [EinsteinTensor.mul_add, EinsteinTensor.trace_add, trace_mul_transpose_four_factor,
    EinsteinTensor.mul_add, EinsteinTensor.trace_add]
  congr 1
  rw [← trace_transpose (mul (transpose Λ) (mul (mul (transpose P) B) H))]
  simp only [EinsteinTensor.transpose_mul, EinsteinTensor.transpose_transpose,
    EinsteinTensor.mul_assoc]

end BasicEinsteinProperties

/-! ### 5. Rectangular Coordinate-Diagonal Tensors and Definition 3.3 -/

section CoordDiagonal

/-- Rectangular equal-order coordinate-diagonal tensor of shape `I₁ × ⋯ × I_N × J₁ × ⋯ × J_N`
whose entries equal `d` on the coordinate diagonal `(i₁,…,i_N) = (j₁,…,j_N)` (with
`i_r < min (I r) (J r)` in 0-based indexing) and `0` elsewhere. -/
def coordDiagonal {N : ℕ} {R : Type*} [Zero R] (I J : Fin N → ℕ)
    (d : MultiIdx (fun r ↦ min (I r) (J r)) → R) : Tensor (Fin.append I J) R :=
  fun ij ↦
    let i := multiIdxLeft I J ij
    let j := multiIdxRight I J ij
    if h : ∀ r : Fin N, (i r : ℕ) = (j r : ℕ) then
      d (fun r ↦ ⟨(i r : ℕ), lt_min (i r).isLt (h r ▸ (j r).isLt)⟩)
    else
      0

/-- Definitional expansion of `coordDiagonal`. -/
theorem coordDiagonal_def {N : ℕ} {R : Type*} [Zero R] (I J : Fin N → ℕ)
    (d : MultiIdx (fun r ↦ min (I r) (J r)) → R) :
    coordDiagonal I J d = fun ij ↦
      let i := multiIdxLeft I J ij
      let j := multiIdxRight I J ij
      if h : ∀ r : Fin N, (i r : ℕ) = (j r : ℕ) then
        d (fun r ↦ ⟨(i r : ℕ), lt_min (i r).isLt (h r ▸ (j r).isLt)⟩)
      else
        0 := by rfl

/-- Evaluation of `coordDiagonal I J d` at a concatenated multi-index `multiIdxAppend I J i j`. -/
@[simp, grind =]
theorem coordDiagonal_apply_multiIdxAppend {N : ℕ} {R : Type*} [Zero R] (I J : Fin N → ℕ)
    (d : MultiIdx (fun r ↦ min (I r) (J r)) → R) (i : MultiIdx I) (j : MultiIdx J) :
    coordDiagonal I J d (multiIdxAppend I J i j) =
      if h : ∀ r : Fin N, (i r : ℕ) = (j r : ℕ) then
        d (fun r ↦ ⟨(i r : ℕ), lt_min (i r).isLt (h r ▸ (j r).isLt)⟩)
      else
        0 := by
  rw [coordDiagonal_def]
  dsimp only
  rw [multiIdxLeft_multiIdxAppend, multiIdxRight_multiIdxAppend]

/-- A rectangular equal-order tensor `A` of shape `I₁ × ⋯ × I_N × J₁ × ⋯ × J_N` is
coordinate-diagonal if all entries off the coordinate diagonal `(i₁,…,i_N) = (j₁,…,j_N)` vanish. -/
def IsCoordDiagonal {N : ℕ} {I J : Fin N → ℕ} {R : Type*} [Zero R]
    (A : Tensor (Fin.append I J) R) : Prop :=
  ∀ (i : MultiIdx I) (j : MultiIdx J),
    (∃ r : Fin N, (i r : ℕ) ≠ (j r : ℕ)) → A (multiIdxAppend I J i j) = 0

/-- Definitional expansion of `IsCoordDiagonal`. -/
theorem isCoordDiagonal_def {N : ℕ} {I J : Fin N → ℕ} {R : Type*} [Zero R]
    (A : Tensor (Fin.append I J) R) :
    IsCoordDiagonal A ↔
      ∀ (i : MultiIdx I) (j : MultiIdx J),
        (∃ r : Fin N, (i r : ℕ) ≠ (j r : ℕ)) → A (multiIdxAppend I J i j) = 0 := by rfl

/-- Characterization of `IsCoordDiagonal` via vanishing off the coordinate diagonal. -/
theorem isCoordDiagonal_iff {N : ℕ} {I J : Fin N → ℕ} {R : Type*} [Zero R]
    {A : Tensor (Fin.append I J) R} :
    IsCoordDiagonal A ↔
      ∀ (i : MultiIdx I) (j : MultiIdx J),
        (∃ r : Fin N, (i r : ℕ) ≠ (j r : ℕ)) → A (multiIdxAppend I J i j) = 0 := by rfl

/-- Every `coordDiagonal I J d` tensor is coordinate-diagonal. -/
theorem isCoordDiagonal_coordDiagonal {N : ℕ} {I J : Fin N → ℕ} {R : Type*} [Zero R]
    (d : MultiIdx (fun r ↦ min (I r) (J r)) → R) :
    IsCoordDiagonal (coordDiagonal I J d) := by
  intro i j ⟨r, hr⟩
  rw [coordDiagonal_apply_multiIdxAppend]
  exact dite_eq_right_iff.mpr fun h ↦ False.elim (hr (h r))

/-- A rectangular equal-order tensor is coordinate-diagonal if and only if it equals
`coordDiagonal I J d` for some diagonal array `d : MultiIdx (fun r ↦ min (I r) (J r)) → R`. -/
theorem isCoordDiagonal_iff_exists_coordDiagonal {N : ℕ} {I J : Fin N → ℕ} {R : Type*} [Zero R]
    (A : Tensor (Fin.append I J) R) :
    IsCoordDiagonal A ↔
      ∃ d : MultiIdx (fun r ↦ min (I r) (J r)) → R, A = coordDiagonal I J d := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · refine ⟨fun k ↦ A (multiIdxAppend I J
        (fun r ↦ ⟨(k r : ℕ), lt_of_lt_of_le (k r).isLt (min_le_left _ _)⟩)
        (fun r ↦ ⟨(k r : ℕ), lt_of_lt_of_le (k r).isLt (min_le_right _ _)⟩)), ?_⟩
    funext ij
    rw [← multiIdxAppend_left_right I J ij, coordDiagonal_apply_multiIdxAppend]
    split_ifs with h
    · exact congrArg A (congrArg₂ (multiIdxAppend I J) (funext fun _ ↦ Fin.ext rfl)
        (funext fun r ↦ Fin.ext (h r).symm))
    · exact hA (multiIdxLeft I J ij) (multiIdxRight I J ij) (not_forall.mp h)
  · rintro ⟨d, rfl⟩
    exact isCoordDiagonal_coordDiagonal d

/-- On square shape `(I, I)`, coordinate-diagonality coincides with `EinsteinTensor.IsDiagonal`. -/
theorem isCoordDiagonal_iff_isDiagonal {N : ℕ} {I : Fin N → ℕ} {R : Type*} [Zero R]
    (A : Tensor (Fin.append I I) R) :
    IsCoordDiagonal A ↔ IsDiagonal A := by
  rw [isCoordDiagonal_iff, isDiagonal_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j ⟨r, hr⟩ ↦ ?_⟩
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hij
    exact h i j ⟨r, fun hval ↦ hr (Fin.ext hval)⟩
  · exact h i j fun heq ↦ hr (congrArg (fun f : MultiIdx I ↦ (f r : ℕ)) heq)

/-- On square shape `(I, I)`, `coordDiagonal` agrees with `EinsteinTensor.diagonal`. -/
theorem coordDiagonal_self_eq_diagonal {N : ℕ} {R : Type*} [Zero R] (I : Fin N → ℕ)
    (d : MultiIdx I → R) :
    coordDiagonal I I
        (fun k ↦ d (fun r ↦ ⟨(k r : ℕ), lt_of_lt_of_le (k r).isLt (min_le_left _ _)⟩)) =
      EinsteinTensor.diagonal d := by
  funext ij
  rw [← multiIdxAppend_left_right I I ij, coordDiagonal_apply_multiIdxAppend,
    diagonal_apply_multiIdxAppend]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (funext fun r ↦ Fin.ext (h₁ r)) h₂
  · exact absurd (fun r ↦ congrArg (fun f : MultiIdx I ↦ (f r : ℕ)) h₂) h₁
  · rfl

/-- The identity tensor `EinsteinTensor.id I R` is coordinate-diagonal and equals
`coordDiagonal I I (fun _ ↦ 1)`. -/
theorem isCoordDiagonal_id {N : ℕ} (I : Fin N → ℕ) (R : Type*) [Zero R] [One R] :
    IsCoordDiagonal (id I R) ∧ id I R = coordDiagonal I I (fun _ ↦ (1 : R)) := by
  refine ⟨(isCoordDiagonal_iff_isDiagonal (id I R)).mpr (isDiagonal_id I R), ?_⟩
  funext ij
  rw [← multiIdxAppend_left_right I I ij, id_apply_multiIdxAppend,
    coordDiagonal_apply_multiIdxAppend]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (fun r ↦ congrArg (fun f : MultiIdx I ↦ (f r : ℕ)) h₁) h₂
  · exact absurd (funext fun r ↦ Fin.ext (h₂ r)) h₁
  · rfl

/-- Coordinate-diagonality is invariant under tensor transpose. -/
theorem isCoordDiagonal_transpose_iff {N : ℕ} {I J : Fin N → ℕ} {R : Type*} [Zero R]
    (A : Tensor (Fin.append I J) R) :
    IsCoordDiagonal (transpose A) ↔ IsCoordDiagonal A := by
  rw [isCoordDiagonal_iff, isCoordDiagonal_iff]
  refine ⟨fun h i j ⟨r, hr⟩ ↦ ?_, fun h j i ⟨r, hr⟩ ↦ ?_⟩
  · exact (transpose_apply_multiIdxAppend A j i).symm.trans (h j i ⟨r, hr.symm⟩)
  · exact (transpose_apply_multiIdxAppend A j i).trans (h i j ⟨r, hr.symm⟩)

/-- Complete Definition 3.3 dictionary (`Main.tex:168--176`) covering all four bullets:
(1) entrywise transpose law for arbitrary shape `(I', J')`,
(2) rectangular equal-order `coordDiagonal` representation, off-diagonal zero characterization,
and square `IsDiagonal` equivalence,
(3) identity tensor coordinate-diagonality and unit diagonal entries, and
(4) symmetry characterization `IsSymmetric S ↔ transpose S = S`. -/
theorem definition_three_einstein_dictionary {N M : ℕ} {R : Type*} [Zero R] [One R]
    {I' : Fin N → ℕ} {J' : Fin M → ℕ} {I J : Fin N → ℕ}
    (A : Tensor (Fin.append I' J') R) (B : Tensor (Fin.append I J) R)
    (S : Tensor (Fin.append I I) R) :
    (∀ (i : MultiIdx I') (j : MultiIdx J'),
      transpose A (multiIdxAppend J' I' j i) = A (multiIdxAppend I' J' i j)) ∧
    ((IsCoordDiagonal B ↔
        ∃ d : MultiIdx (fun r ↦ min (I r) (J r)) → R, B = coordDiagonal I J d) ∧
      (IsCoordDiagonal B ↔
        ∀ (i : MultiIdx I) (j : MultiIdx J),
          (∃ r : Fin N, (i r : ℕ) ≠ (j r : ℕ)) → B (multiIdxAppend I J i j) = 0) ∧
      (IsCoordDiagonal S ↔ IsDiagonal S)) ∧
    (IsCoordDiagonal (id I R) ∧ ∀ i : MultiIdx I, id I R (multiIdxAppend I I i i) = 1) ∧
    (IsSymmetric S ↔ transpose S = S) := by
  refine ⟨fun i j ↦ transpose_apply_multiIdxAppend A j i,
    ⟨isCoordDiagonal_iff_exists_coordDiagonal B, isCoordDiagonal_iff,
      isCoordDiagonal_iff_isDiagonal S⟩,
    ⟨(isCoordDiagonal_id I R).1, fun i ↦ by simp⟩,
    isSymmetric_iff⟩

-- Concrete rectangular `2 × 3 × 3 × 2` non-vacuity witness for `coordDiagonal` and
-- `IsCoordDiagonal`.
example :
    let I : Fin 2 → ℕ := ![2, 3]
    let J : Fin 2 → ℕ := ![3, 2]
    let A : Tensor (Fin.append I J) ℝ :=
      coordDiagonal I J (fun k ↦ ((k 0 : ℕ) + (k 1 : ℕ) + 1 : ℝ))
    let i₁ : MultiIdx I := fun r ↦ ⟨1, by fin_cases r <;> simp [I]⟩
    let j₁ : MultiIdx J := fun r ↦ ⟨1, by fin_cases r <;> simp [J]⟩
    let i₂ : MultiIdx I := fun r ↦ ⟨if r = 0 then 1 else 2, by fin_cases r <;> simp [I]⟩
    let j₀ : MultiIdx J := fun r ↦ ⟨if r = 0 then 1 else 0, by fin_cases r <;> simp [J]⟩
    IsCoordDiagonal A ∧
      A (multiIdxAppend I J i₁ j₁) = 3 ∧
      A (multiIdxAppend I J i₂ j₀) = 0 := by
  intro I J A i₁ j₁ i₂ j₀
  refine ⟨isCoordDiagonal_coordDiagonal _, ?_, ?_⟩
  · dsimp only [A]
    rw [coordDiagonal_apply_multiIdxAppend]
    have hdiag : ∀ r : Fin 2, (i₁ r : ℕ) = (j₁ r : ℕ) := fun r ↦ by
      fin_cases r <;> rfl
    rw [dite_eq_left_of_eq_true (eq_true hdiag)]
    dsimp only [i₁]
    norm_num
  · exact isCoordDiagonal_coordDiagonal _ i₂ j₀ ⟨1, by decide⟩

end CoordDiagonal

/-! ### 6. E-SVD Core Discrepancy, `N = 1` Matrix Coincidence, and Gram Eigen-Relations -/

section EsvdAndEigenRelations

/-- Literal coordinate-prefix E-SVD core for `N < M`, placing `d k` at `(i, k)` only when
`(i₁,…,i_N) = (k₁,…,k_N)` and all trailing coordinates `i_s` (`N ≤ s`) equal `0`. -/
def literalPrefixEsvdCore {M N : ℕ} (hNM : N < M) (I : Fin M → ℕ) (K : Fin N → ℕ)
    (d : MultiIdx K → ℝ) : Tensor (Fin.append I K) ℝ :=
  fun ik ↦
    let i := multiIdxLeft I K ik
    let k := multiIdxRight I K ik
    if (∀ r : Fin N, (i ⟨r.1, lt_trans r.2 hNM⟩ : ℕ) = (k r : ℕ)) ∧
        (∀ s : Fin M, N ≤ s.1 → (i s : ℕ) = 0) then
      d k
    else
      0

/-- Definitional expansion of `literalPrefixEsvdCore`. -/
theorem literalPrefixEsvdCore_def {M N : ℕ} (hNM : N < M) (I : Fin M → ℕ) (K : Fin N → ℕ)
    (d : MultiIdx K → ℝ) :
    literalPrefixEsvdCore hNM I K d = fun ik ↦
      let i := multiIdxLeft I K ik
      let k := multiIdxRight I K ik
      if (∀ r : Fin N, (i ⟨r.1, lt_trans r.2 hNM⟩ : ℕ) = (k r : ℕ)) ∧
          (∀ s : Fin M, N ≤ s.1 → (i s : ℕ) = 0) then
        d k
      else
        0 := by rfl

@[simp, grind =]
theorem literalPrefixEsvdCore_apply_multiIdxAppend {M N : ℕ} (hNM : N < M) (I : Fin M → ℕ)
    (K : Fin N → ℕ) (d : MultiIdx K → ℝ) (i : MultiIdx I) (k : MultiIdx K) :
    literalPrefixEsvdCore hNM I K d (multiIdxAppend I K i k) =
      if (∀ r : Fin N, (i ⟨r.1, lt_trans r.2 hNM⟩ : ℕ) = (k r : ℕ)) ∧
          (∀ s : Fin M, N ≤ s.1 → (i s : ℕ) = 0) then
        d k
      else
        0 := by
  rw [literalPrefixEsvdCore_def]
  dsimp only
  rw [multiIdxLeft_multiIdxAppend, multiIdxRight_multiIdxAppend]

/-- Counterexample to the literal prefix-diagonal E-SVD core when `N = 1 < 2 = M`, `I = ![1, 2]`,
and `K = ![2]`: the unfolded identity tensor `X` has determinant `1`, whereas every
`literalPrefixEsvdCore` tensor has vanishing second row in its `2 × 2` unfolding and hence
determinant `0`, so no unitary `U, V` and `d` can factor `X`. -/
theorem not_exists_literalPrefixEsvd_counterexample :
    let I : Fin 2 → ℕ := ![1, 2]
    let K : Fin 1 → ℕ := ![2]
    let eI : Fin 2 ≃ Fin (∏ r, I r) := finCongr (by decide)
    let eK : Fin 2 ≃ Fin (∏ s, K s) := finCongr (by decide)
    let X : Tensor (Fin.append I K) ℝ :=
      (unfoldEquiv ℝ I K).symm ((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix eI.symm eK.symm)
    ¬ ∃ (U : Tensor (Fin.append I I) ℝ) (V : Tensor (Fin.append K K) ℝ) (d : MultiIdx K → ℝ),
        IsUnitary U ∧ IsUnitary V ∧
        X = mul (mul U (literalPrefixEsvdCore (by decide : 1 < 2) I K d)) (transpose V) := by
  intro I K eI eK X
  rintro ⟨U, V, d, hU, hV, hX⟩
  let S := literalPrefixEsvdCore (by decide : 1 < 2) I K d
  let U₂ : Matrix (Fin 2) (Fin 2) ℝ := (unfoldEquiv ℝ I I U).submatrix eI eI
  let V₂ : Matrix (Fin 2) (Fin 2) ℝ := (unfoldEquiv ℝ K K V).submatrix eK eK
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := (unfoldEquiv ℝ I K S).submatrix eI eK
  have hfac_unf := congrArg (unfoldEquiv ℝ I K) hX
  rw [unfoldEquiv_mul, unfoldEquiv_mul, unfoldEquiv_transpose] at hfac_unf
  have h1_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) = U₂ * S₂ * V₂ᵀ := by
    ext a b
    have hab := congr_fun (congr_fun hfac_unf (eI a)) (eK b)
    have hLHS : unfoldEquiv ℝ I K X (eI a) (eK b) = (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
      dsimp only [X]
      rw [LinearEquiv.apply_symm_apply, submatrix_apply, eI.symm_apply_apply, eK.symm_apply_apply]
    rw [hLHS] at hab
    refine hab.trans ?_
    simp only [U₂, V₂, S₂, S, Matrix.mul_apply, submatrix_apply, transpose_apply]
    refine (Fintype.sum_equiv eK.symm _ _ fun q ↦ ?_).trans rfl
    simp only [Equiv.apply_symm_apply]
    exact congrArg (· * unfoldEquiv ℝ K K V (eK b) (eK (eK.symm q)))
      (Fintype.sum_equiv eI.symm _ _ fun p ↦ by simp)
  have hrow1 : ∀ b : Fin 2, S₂ 1 b = 0 := fun b ↦ by
    change unfoldEquiv ℝ I K S (eI 1) (eK b) = 0
    rw [unfoldEquiv_apply]
    let i₁ : MultiIdx I := (colMajorEquiv I).symm (eI 1)
    have hi₁_val : (colMajorEquiv I i₁ : ℕ) = 1 := by simp [i₁, eI]
    have hi₁_1 : (i₁ 1 : ℕ) = 1 := by
      rw [val_colMajorEquiv, Fin.sum_univ_two] at hi₁_val
      have h0_lt : (i₁ 0 : ℕ) < 1 := by simpa [I] using (i₁ 0).2
      have hprod0 : (∏ j : Fin (0 : Fin 2), I (Fin.castLE (by decide) j)) = 1 := by decide
      have hprod1 : (∏ j : Fin (1 : Fin 2), I (Fin.castLE (by decide) j)) = 1 := by decide
      rw [hprod0, hprod1] at hi₁_val
      omega
    dsimp only [S]
    change literalPrefixEsvdCore (by decide : 1 < 2) I K d
      (multiIdxAppend I K i₁ ((colMajorEquiv K).symm (eK b))) = 0
    rw [literalPrefixEsvdCore_apply_multiIdxAppend]
    refine ite_eq_right_iff.mpr fun hcond ↦ ?_
    have hzero := hcond.2 1 (by decide)
    omega
  have hdetS : S₂.det = 0 := by rw [Matrix.det_fin_two, hrow1 0, hrow1 1]; ring
  have hdet1 : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [h1_eq, Matrix.det_mul, Matrix.det_mul, hdetS]; ring
  simp at hdet1

/-- When `M = N` and `I = K`, the E-SVD core `rectDiagTensor I I σ` equals the square diagonal
tensor `EinsteinTensor.diagonal (fun i ↦ σ (Fin.cast (min_self _).symm (colMajorEquiv I i)))`. -/
theorem rectDiagTensor_eq_diagonal_of_same_shape {N : ℕ} (I : Fin N → ℕ)
    (σ : Fin (min (∏ r, I r) (∏ r, I r)) → ℝ) :
    rectDiagTensor I I σ = EinsteinTensor.diagonal
      (fun i : MultiIdx I ↦ σ (Fin.cast (min_self (∏ r, I r)).symm (colMajorEquiv I i))) := by
  funext ij
  rw [← multiIdxAppend_left_right I I ij, rectDiagTensor_apply_multiIdxAppend,
    diagonal_apply_multiIdxAppend]
  by_cases h : multiIdxLeft I I ij = multiIdxRight I I ij
  · simp only [h, ↓reduceIte, ↓reduceDIte]; rfl
  · have hval : (colMajorEquiv I (multiIdxLeft I I ij)).1 ≠
        (colMajorEquiv I (multiIdxRight I I ij)).1 := fun heq ↦
      h ((colMajorEquiv I).injective (Fin.ext heq))
    simp only [h, hval, ↓reduceIte, ↓reduceDIte]

/-- Canonical linear equivalence `Tensor (singleDim m) R ≃ₗ[R] (Fin m → R)` identifying order-1
tensors with coordinate vectors. -/
def singleDimVecEquiv (R : Type*) [Semiring R] (m : ℕ) :
    Tensor (singleDim m) R ≃ₗ[R] (Fin m → R) where
  toFun X r := X (fun _ ↦ r)
  invFun v idx := v (idx 0)
  left_inv X := by
    funext idx; dsimp only; congr 1; funext t
    have ht : t = 0 := Subsingleton.elim t 0
    subst ht; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of the forward map of `singleDimVecEquiv`. -/
theorem singleDimVecEquiv_def (R : Type*) [Semiring R] (m : ℕ) (X : Tensor (singleDim m) R) :
    (singleDimVecEquiv R m : Tensor (singleDim m) R → (Fin m → R)) X =
      fun r ↦ X (fun _ ↦ r) := by rfl

@[simp, grind =]
theorem singleDimVecEquiv_apply {R : Type*} [Semiring R] (m : ℕ) (X : Tensor (singleDim m) R)
    (r : Fin m) :
    singleDimVecEquiv R m X r = X (fun _ ↦ r) := by rfl

@[simp, grind =]
theorem singleDimVecEquiv_symm_apply {R : Type*} [Semiring R] (m : ℕ) (v : Fin m → R)
    (idx : MultiIdx (singleDim m)) :
    (singleDimVecEquiv R m).symm v idx = v (idx 0) := by rfl

/-- Under `singleDimVecEquiv` and `unfoldMatrix`, order-1 Einstein action `mulVec A X` coincides
with matrix–vector multiplication `unfoldMatrix R m n A *ᵥ singleDimVecEquiv R n X`. -/
theorem singleDimVecEquiv_mulVec {R : Type*} [CommSemiring R] {m n : ℕ}
    (A : Tensor (Fin.append (singleDim m) (singleDim n)) R) (X : Tensor (singleDim n) R) :
    singleDimVecEquiv R m (mulVec A X) = unfoldMatrix R m n A *ᵥ singleDimVecEquiv R n X := by
  funext r
  rw [singleDimVecEquiv_apply, EinsteinTensor.mulVec_apply, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun k ↦ ?_
  have hk : (fun _ : Fin 1 ↦ k 0) = k := by
    funext t; exact congrArg k (Subsingleton.elim 0 t)
  simp [Equiv.funUnique_apply, unfoldMatrix_apply, hk]

/-- For `N = 1`, the tensor eigenvalue problem coincides with the standard matrix eigenvalue
problem under `unfoldMatrix` and `singleDimVecEquiv`. -/
theorem isEigenpair_singleDim_iff_matrix {m : ℕ}
    (A : Tensor (Fin.append (singleDim m) (singleDim m)) ℝ) (lam : ℝ)
    (X : Tensor (singleDim m) ℝ) :
    IsEigenpair A lam X ↔
      singleDimVecEquiv ℝ m X ≠ 0 ∧
        unfoldMatrix ℝ m m A *ᵥ singleDimVecEquiv ℝ m X = lam • singleDimVecEquiv ℝ m X := by
  rw [isEigenpair_iff]
  refine and_congr (singleDimVecEquiv ℝ m).map_ne_zero_iff.symm ?_
  rw [← (singleDimVecEquiv ℝ m).injective.eq_iff, map_smul, singleDimVecEquiv_mulVec]

/-- For `N = 1`, the generalized tensor eigenvalue problem coincides with the generalized matrix
eigenvalue problem under `unfoldMatrix` and `singleDimVecEquiv`. -/
theorem isGenEigenpair_singleDim_iff_matrix {m : ℕ}
    (A B : Tensor (Fin.append (singleDim m) (singleDim m)) ℝ) (lam : ℝ)
    (X : Tensor (singleDim m) ℝ) :
    IsGenEigenpair A B lam X ↔
      singleDimVecEquiv ℝ m X ≠ 0 ∧
        unfoldMatrix ℝ m m A *ᵥ singleDimVecEquiv ℝ m X =
          lam • (unfoldMatrix ℝ m m B *ᵥ singleDimVecEquiv ℝ m X) := by
  rw [isGenEigenpair_iff]
  refine and_congr (singleDimVecEquiv ℝ m).map_ne_zero_iff.symm ?_
  rw [← (singleDimVecEquiv ℝ m).injective.eq_iff, map_smul, singleDimVecEquiv_mulVec,
    singleDimVecEquiv_mulVec]

private lemma isHermitian_real_diagonal {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal d).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isSymm_diagonal d

private lemma eigenvalues₀_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : Antitone d) :
    (isHermitian_real_diagonal d).eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm = d := by
  let hDiag : (Matrix.diagonal d).IsHermitian := isHermitian_real_diagonal d
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hT : (Matrix.toEuclideanLin (Matrix.diagonal d)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hDiag
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hb : ∀ i : Fin n, (Matrix.diagonal d).toEuclideanLin (b i) = (d i : ℝ) • b i := fun i ↦ by
    ext j
    change ((Matrix.diagonal d) *ᵥ (b i).ofLp) j = d i * (b i).ofLp j
    by_cases hij : j = i <;>
      simp [b, EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal, hij]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hT hn b hd hb
  funext k
  have hcast := hT.eigenvalues_cast
    finrank_euclideanSpace hn (Fintype.card_fin n) (Fin.cast (Fintype.card_fin n).symm k)
  have hfin : Fin.cast (Fintype.card_fin n) (Fin.cast (Fintype.card_fin n).symm k) = k :=
    Fin.ext rfl
  change hDiag.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) = d k
  have hdesc :
      hDiag.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) = hT.eigenvalues hn k := by
    rw [Matrix.IsHermitian.eigenvalues₀, hcast, hfin]
  rw [hdesc, congr_fun heq k]

private lemma eigenvalues₀_eq_of_unitary_conj_diagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1)
    {d : Fin n → ℝ} (hd : Antitone d) (hfac : A = U * Matrix.diagonal d * Uᵀ) :
    hA.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm = d := by
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let hDiag : (Matrix.diagonal d).IsHermitian := isHermitian_real_diagonal d
  have hDiag_desc : hDiag.eigenvalues₀ ∘ Fin.cast (Fintype.card_fin n).symm = d :=
    eigenvalues₀_diagonal_of_antitone hd
  have hsum_eq : ∀ (m : ℕ) (hm : m ≤ n),
      (∑ r : Fin m, hA.eigenvalues₀ (Fin.castLE (hm.trans (Fintype.card_fin n).ge) r)) =
        ∑ r : Fin m, d ⟨r.1, lt_of_lt_of_le r.2 hm⟩ := fun m hm ↦ by
    have hm' : m ≤ Fintype.card (Fin n) := hm.trans (Fintype.card_fin n).ge
    let Pm : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun i (r : Fin m) ↦ U i ⟨r.1, lt_of_lt_of_le r.2 hm⟩
    have hPm : Pmᵀ * Pm = 1 := by
      ext r s
      simpa [Pm, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
        congr_fun (congr_fun hU ⟨r.1, lt_of_lt_of_le r.2 hm⟩) ⟨s.1, lt_of_lt_of_le s.2 hm⟩
    have hPm_stiefel : Pm ∈ stiefelMatrixSet (Fin n) (Fin m) :=
      mem_stiefelMatrixSet_iff.mpr (isOrthonormalCols_iff.mpr hPm)
    have hUtAU : Uᵀ * A * U = Matrix.diagonal d := by
      rw [hfac]
      calc Uᵀ * (U * Matrix.diagonal d * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    have hPm_tr : (Pmᵀ * A * Pm).trace = ∑ r : Fin m, d ⟨r.1, lt_of_lt_of_le r.2 hm⟩ := by
      have hsub : Pmᵀ * A * Pm =
          (Uᵀ * A * U).submatrix (fun r : Fin m ↦ ⟨r.1, lt_of_lt_of_le r.2 hm⟩)
            (fun r : Fin m ↦ ⟨r.1, lt_of_lt_of_le r.2 hm⟩) := by
        ext r s; simp [Pm, Matrix.mul_apply]
      rw [hsub, hUtAU]; simp [Matrix.trace, Matrix.diag]
    have hle1 : (∑ r : Fin m, d ⟨r.1, lt_of_lt_of_le r.2 hm⟩) ≤
        ∑ r : Fin m, hA.eigenvalues₀ (Fin.castLE hm' r) := by
      rw [← hPm_tr]
      exact hA.trace_transpose_mul_le_sum_eigenvalues₀ hm' hPm_stiefel
    obtain ⟨Qm, hQm, _, hQm_tr⟩ := hA.exists_orthonormalCols_trace_eq_sum_eigenvalues₀ hm'
    let Wm : Matrix (Fin n) (Fin m) ℝ := Uᵀ * Qm
    have hWm : Wmᵀ * Wm = 1 := by
      dsimp [Wm]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Qmᵀ * U * (Uᵀ * Qm) = Qmᵀ * (U * Uᵀ) * Qm := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUUt, Matrix.mul_one, hQm]
    have hWm_stiefel : Wm ∈ stiefelMatrixSet (Fin n) (Fin m) :=
      mem_stiefelMatrixSet_iff.mpr (isOrthonormalCols_iff.mpr hWm)
    have hWm_tr : (Wmᵀ * Matrix.diagonal d * Wm).trace = (Qmᵀ * A * Qm).trace := by
      dsimp [Wm]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hfac]
      simp only [Matrix.mul_assoc]
    have hdiag_sum : (∑ r : Fin m, hDiag.eigenvalues₀ (Fin.castLE hm' r)) =
        ∑ r : Fin m, d ⟨r.1, lt_of_lt_of_le r.2 hm⟩ := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcast : Fin.castLE hm' r =
          Fin.cast (Fintype.card_fin n).symm ⟨r.1, lt_of_lt_of_le r.2 hm⟩ := Fin.ext rfl
      rw [hcast]
      exact congr_fun hDiag_desc ⟨r.1, lt_of_lt_of_le r.2 hm⟩
    have hle2 : (∑ r : Fin m, hA.eigenvalues₀ (Fin.castLE hm' r)) ≤
        ∑ r : Fin m, d ⟨r.1, lt_of_lt_of_le r.2 hm⟩ := by
      rw [← hQm_tr, ← hWm_tr, ← hdiag_sum]
      exact hDiag.trace_transpose_mul_le_sum_eigenvalues₀ hm' hWm_stiefel
    exact le_antisymm hle2 hle1
  funext k
  have hk1 := hsum_eq (k.1 + 1) k.2
  have hk0 := hsum_eq k.1 k.2.le
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hk1
  have hk1_le : k.1 + 1 ≤ Fintype.card (Fin n) := Nat.le_trans k.2 (Fintype.card_fin n).ge
  have hk0_le : k.1 ≤ Fintype.card (Fin n) := Nat.le_trans k.2.le (Fintype.card_fin n).ge
  have hinit1 : (∑ i : Fin k.1,
      hA.eigenvalues₀ (Fin.castLE hk1_le (Fin.castSucc i))) =
      ∑ r : Fin k.1, hA.eigenvalues₀ (Fin.castLE hk0_le r) := by
    refine Finset.sum_congr rfl fun i _ ↦ congrArg hA.eigenvalues₀ (Fin.ext rfl)
  have hinit2 : (∑ i : Fin k.1, d ⟨(Fin.castSucc i).1, lt_of_lt_of_le (Fin.castSucc i).2 k.2⟩) =
      ∑ r : Fin k.1, d ⟨r.1, lt_of_lt_of_le r.2 k.2.le⟩ := rfl
  have hlast1 : Fin.castLE hk1_le (Fin.last k.1) = Fin.cast (Fintype.card_fin n).symm k :=
    Fin.ext rfl
  have hlast2 : (⟨(Fin.last k.1).1, lt_of_lt_of_le (Fin.last k.1).2 k.2⟩ : Fin n) = k :=
    Fin.ext rfl
  rw [hinit1, hinit2, hlast1, hlast2, hk0] at hk1
  change hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm k) = d k
  linarith

private lemma sq_trunc_antitone {n r : ℕ} {σ : Fin r → ℝ} (hσ_nn : ∀ t, 0 ≤ σ t)
    (hσ_anti : Antitone σ) :
    Antitone (fun p : Fin n ↦ if h : p.1 < r then σ ⟨p.1, h⟩ ^ 2 else 0) := fun p₁ p₂ hp ↦ by
  dsimp only
  by_cases h₂ : p₂.1 < r
  · have h₁ : p₁.1 < r := lt_of_le_of_lt hp h₂
    simp only [h₁, h₂, ↓reduceDIte]
    have hle : σ ⟨p₂.1, h₂⟩ ≤ σ ⟨p₁.1, h₁⟩ :=
      hσ_anti (show (⟨p₁.1, h₁⟩ : Fin r) ≤ ⟨p₂.1, h₂⟩ from hp)
    nlinarith [hσ_nn ⟨p₂.1, h₂⟩, hσ_nn ⟨p₁.1, h₁⟩]
  · simp only [h₂, ↓reduceDIte]
    by_cases h₁ : p₁.1 < r
    · simp only [h₁, ↓reduceDIte]; exact sq_nonneg _
    · simp [h₁]

/-- Singular-value / Gram-eigenvalue relations for any E-SVD
`X = U *_M rectDiagTensor I K σ *_N Vᵀ` with unitary `U, V` and nonnegative antitone `σ`:
(1) the descending eigenvalues of `X *_N Xᵀ` and `Xᵀ *_M X` are `σ t ^ 2` for `t < min |I| |K|`
and `0` beyond, (2) every left singular tensor `colSlice U i` is an eigen-tensor of `X *_N Xᵀ`,
and (3) every right singular tensor `colSlice V k` is an eigen-tensor of `Xᵀ *_M X`. -/
theorem esvd_singular_eigen_relations {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ}
    {X : Tensor (Fin.append I K) ℝ} {U : Tensor (Fin.append I I) ℝ}
    {V : Tensor (Fin.append K K) ℝ} {σ : Fin (min (∏ r, I r) (∏ s, K s)) → ℝ}
    (hU : IsUnitary U) (hV : IsUnitary V) (hσ_nn : ∀ t, 0 ≤ σ t) (hσ_anti : Antitone σ)
    (hX : X = mul (mul U (rectDiagTensor I K σ)) (transpose V)) :
    (∀ p : Fin (∏ r, I r),
      tensorEigenvaluesDesc (isSymmetric_mul_transpose X) p =
        if h : p.1 < min (∏ r, I r) (∏ s, K s) then σ ⟨p.1, h⟩ ^ 2 else 0) ∧
    (∀ q : Fin (∏ s, K s),
      tensorEigenvaluesDesc (isSymmetric_transpose_mul X) q =
        if h : q.1 < min (∏ r, I r) (∏ s, K s) then σ ⟨q.1, h⟩ ^ 2 else 0) ∧
    (∀ i : MultiIdx I,
      IsEigenpair (mul X (transpose X))
        (if h : (colMajorEquiv I i).1 < min (∏ r, I r) (∏ s, K s) then
          σ ⟨(colMajorEquiv I i).1, h⟩ ^ 2
        else 0)
        (colSlice U i)) ∧
    (∀ k : MultiIdx K,
      IsEigenpair (mul (transpose X) X)
        (if h : (colMajorEquiv K k).1 < min (∏ r, I r) (∏ s, K s) then
          σ ⟨(colMajorEquiv K k).1, h⟩ ^ 2
        else 0)
        (colSlice V k)) := by
  let dL : Fin (∏ r, I r) → ℝ :=
    fun p ↦ if h : p.1 < min (∏ r, I r) (∏ s, K s) then σ ⟨p.1, h⟩ ^ 2 else 0
  let dR : Fin (∏ s, K s) → ℝ :=
    fun q ↦ if h : q.1 < min (∏ r, I r) (∏ s, K s) then σ ⟨q.1, h⟩ ^ 2 else 0
  have hUmat : (unfoldEquiv ℝ I I U)ᵀ * unfoldEquiv ℝ I I U = 1 := by
    simpa [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id] using
      congrArg (unfoldEquiv ℝ I I) (isUnitary_iff.mp hU).1
  have hVmat : (unfoldEquiv ℝ K K V)ᵀ * unfoldEquiv ℝ K K V = 1 := by
    simpa [unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_id] using
      congrArg (unfoldEquiv ℝ K K) (isUnitary_iff.mp hV).1
  have hL_fac : unfoldEquiv ℝ I I (mul X (transpose X)) =
      unfoldEquiv ℝ I I U * Matrix.diagonal dL * (unfoldEquiv ℝ I I U)ᵀ := by
    have ht := mul_transpose_of_eq_esvd hV hX
    rw [rectDiagTensor_mul_transpose] at ht
    rw [ht, unfoldEquiv_mul, unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_diagonal]
    congr 2
    exact congrArg Matrix.diagonal
      (funext fun p ↦ by simp only [Function.comp_apply, Equiv.apply_symm_apply, dL])
  have hR_fac : unfoldEquiv ℝ K K (mul (transpose X) X) =
      unfoldEquiv ℝ K K V * Matrix.diagonal dR * (unfoldEquiv ℝ K K V)ᵀ := by
    have ht := transpose_mul_of_eq_esvd hU hX
    rw [transpose_mul_rectDiagTensor] at ht
    rw [ht, unfoldEquiv_mul, unfoldEquiv_mul, unfoldEquiv_transpose, unfoldEquiv_diagonal]
    congr 2
    exact congrArg Matrix.diagonal
      (funext fun q ↦ by simp only [Function.comp_apply, Equiv.apply_symm_apply, dR])
  have hL_eig := eigenvalues₀_eq_of_unitary_conj_diagonal
    ((isSymmetric_iff_isHermitian_unfoldEquiv _).mp (isSymmetric_mul_transpose X))
    hUmat (sq_trunc_antitone hσ_nn hσ_anti) hL_fac
  have hR_eig := eigenvalues₀_eq_of_unitary_conj_diagonal
    ((isSymmetric_iff_isHermitian_unfoldEquiv _).mp (isSymmetric_transpose_mul X))
    hVmat (sq_trunc_antitone hσ_nn hσ_anti) hR_fac
  exact ⟨fun p ↦ congr_fun hL_eig p, fun q ↦ congr_fun hR_eig q,
    colSlice_left_isEigenpair_of_eq_esvd hU hV hX,
    colSlice_right_isEigenpair_of_eq_esvd hU hV hX⟩

end EsvdAndEigenRelations

/-! ### 7. Gram Positivity, Mode Congruences, Counterexamples, and Eigenproblem Reduction -/

section PositivityCongruenceAndReduction

/-- Quadratic-form norm identity `⟨Y, (X *_K Xᵀ) *_M Y⟩ = ‖Xᵀ *_M Y‖_F^2`. -/
theorem frobeniusInner_mulVec_mul_transpose {M N : ℕ} {I : Fin M → ℕ} {K : Fin N → ℕ}
    (X : Tensor (Fin.append I K) ℝ) (Y : Tensor I ℝ) :
    frobeniusInner Y (mulVec (mul X (transpose X)) Y) =
      frobeniusNorm (mulVec (transpose X) Y) ^ 2 := by
  have hadj : ∀ Z : Tensor K ℝ, frobeniusInner Y (mulVec X Z) =
      frobeniusInner (mulVec (transpose X) Y) Z := fun Z ↦ by
    rw [frobeniusInner_def, frobeniusInner_def]
    simp_rw [EinsteinTensor.mulVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [transpose_apply_multiIdxAppend]; ring
  rw [← EinsteinTensor.mulVec_mulVec, hadj, sq_frobeniusNorm]

/-- General transpose law `(X ×_{M+1} M *_1 Xᵀ)ᵀ = (X ×_{M+1} Mᵀ) *_1 Xᵀ` and Gram factorization
`X ×_{M+1} (B * Bᵀ) *_1 Xᵀ = (X ×_{M+1} Bᵀ) *_1 (X ×_{M+1} Bᵀ)ᵀ`. -/
theorem mode_congruence_transpose_and_gram_factorization {M K L : ℕ} {I : Fin M → ℕ}
    (X : Tensor (Fin.append I (singleDim K)) ℝ) (S : Matrix (Fin K) (Fin K) ℝ)
    (B : Matrix (Fin K) (Fin L) ℝ) :
    transpose (mul (lastModeProd X S) (transpose X)) =
      mul (lastModeProd X Sᵀ) (transpose X) ∧
    mul (lastModeProd X (B * Bᵀ)) (transpose X) =
      mul (lastModeProd X Bᵀ) (transpose (lastModeProd X Bᵀ)) := by
  refine ⟨?_, ?_⟩
  · apply (unfoldEquiv ℝ I I).injective
    rw [unfoldEquiv_transpose, unfoldEquiv_mul_lastModeProd_transpose,
      unfoldEquiv_mul_lastModeProd_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  · apply (unfoldEquiv ℝ I I).injective
    rw [unfoldEquiv_mul_lastModeProd_transpose, unfoldEquiv_mul_transpose_slice,
      unfoldSliceMatrix_lastModeProd, Matrix.transpose_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Six-part positivity, complex-eigenvalue reality, and mode-weighted congruence synthesis:
(1) `B *_N Bᵀ` characterizations of `IsPosSemidef` and `IsPosDef`;
(2) positive semidefiniteness and right-`Ψ`-invertibility positive-definiteness criterion for
split-order Gram tensors `X' *_j X'ᵀ`;
(3) reality (`lam.im = 0` and `star lam = lam`) of every complex eigenvalue of a symmetric tensor;
(4) symmetry of `X ×_{M+1} S *_1 Xᵀ` for symmetric `S`;
(5) positive semidefiniteness of `X ×_{M+1} S *_1 Xᵀ` for positive semidefinite `S`; and
(6) positive definiteness of `X ×_{M+1} S *_1 Xᵀ` for positive definite `S` iff `X` is right
`Ψ`-invertible. -/
theorem einstein_positivity_and_mode_congruence {M N_ord K : ℕ} {I : Fin M → ℕ}
    {d : Fin N_ord → ℕ} (A : Tensor (Fin.append I I) ℝ) (j : ℕ) (W : Tensor d ℝ)
    (X : Tensor (Fin.append I (singleDim K)) ℝ) :
    let W' := splitTensorEquiv ℝ d (N_ord - j) (Nat.sub_le N_ord j) W
    ((IsPosSemidef A ↔ ∃ B : Tensor (Fin.append I I) ℝ, A = mul B (transpose B)) ∧
      (IsPosDef A ↔ ∃ B : Tensor (Fin.append I I) ℝ, IsInvertible B ∧ A = mul B (transpose B))) ∧
    (IsPosSemidef (mul W' (transpose W')) ∧
      (IsPosDef (mul W' (transpose W')) ↔ IsRightPsiInvertible W')) ∧
    (IsSymmetric A → ∀ (lam : ℂ) (Z : Tensor I ℂ), Z ≠ 0 →
      mulVec (ofRealTensor A) Z = lam • Z → star lam = lam ∧ lam.im = 0) ∧
    (∀ S : Matrix (Fin K) (Fin K) ℝ, S.IsSymm →
      IsSymmetric (mul (lastModeProd X S) (transpose X))) ∧
    (∀ S : Matrix (Fin K) (Fin K) ℝ, S.PosSemidef →
      IsPosSemidef (mul (lastModeProd X S) (transpose X))) ∧
    (∀ S : Matrix (Fin K) (Fin K) ℝ, S.PosDef →
      (IsPosDef (mul (lastModeProd X S) (transpose X)) ↔ IsRightPsiInvertible X)) := by
  refine ⟨⟨isPosSemidef_iff_exists_mul_transpose A,
      isPosDef_iff_exists_invertible_mul_transpose A⟩,
    ⟨isPosSemidef_split_mul_transpose j W, isPosDef_split_mul_transpose_iff j W⟩,
    fun hA lam Z hZ heig ↦ ?_,
    fun _ hS ↦ isSymmetric_mul_lastModeProd_transpose X hS,
    fun _ hS ↦ isPosSemidef_mul_lastModeProd_transpose X hS,
    fun _ hS ↦ isPosDef_mul_lastModeProd_transpose_iff X hS⟩
  have hconj : star lam = lam := eq_conj_of_isSymmetric_mulVec hA hZ heig
  have him : lam.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at h; linarith
  exact ⟨hconj, him⟩

/-- Left-vs.-right `Ψ`-invertibility counterexample for `X *_1 Xᵀ`: there exists a `2 × 1` tensor
`X` that is left `Ψ`-invertible (`IsLeftPsiInvertible X`) yet not right `Ψ`-invertible, so
`X *_1 Xᵀ` is positive semidefinite but not positive definite. -/
theorem not_isPosDef_mul_transpose_of_leftPsiInvertible_counterexample :
    ∃ X : Tensor (Fin.append (singleDim 2) (singleDim 1)) ℝ,
      IsLeftPsiInvertible X ∧
      ¬ IsRightPsiInvertible X ∧
      IsPosSemidef (mul X (transpose X)) ∧
      ¬ IsPosDef (mul X (transpose X)) :=
  ⟨leftPsiOnlyWitness, isLeftPsiInvertible_leftPsiOnlyWitness,
    not_isRightPsiInvertible_leftPsiOnlyWitness,
    isPosSemidef_mul_transpose leftPsiOnlyWitness,
    not_isPosDef_mul_transpose_leftPsiOnlyWitness⟩

/-- Left-vs.-right `Ψ`-invertibility counterexample for mode-weighted Gram congruences
`X ×_{N+1} M *_1 Xᵀ`: for `M = 1 : Matrix (Fin 1) (Fin 1) ℝ` (`M.PosDef`) and a
left-`Ψ`-invertible `X : Tensor (Fin.append (singleDim 2) (singleDim 1)) ℝ`,
`mul (lastModeProd X M) (transpose X)` is not positive definite. -/
theorem not_isPosDef_mul_lastModeProd_of_leftPsiInvertible_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    M.PosDef ∧
    ∃ X : Tensor (Fin.append (singleDim 2) (singleDim 1)) ℝ,
      IsLeftPsiInvertible X ∧
      ¬ IsRightPsiInvertible X ∧
      ¬ IsPosDef (mul (lastModeProd X M) (transpose X)) := by
  refine ⟨Matrix.PosDef.one, leftPsiOnlyWitness, isLeftPsiInvertible_leftPsiOnlyWitness,
    not_isRightPsiInvertible_leftPsiOnlyWitness, ?_⟩
  rw [lastModeProd_one]
  exact not_isPosDef_mul_transpose_leftPsiOnlyWitness

/-- Counterexample to the literal `Ψ_j`-invertibility assumption in Proposition 3.15 part 2
(`Main.tex:324`): for `d = ![2, 2, 1]` and `j = 1` (`j ≠ 3 - j`), there exists `W : Tensor d ℝ`
whose literal prefix splitting `splitTensorEquiv ℝ d 1 (by decide) W` (`2 × 2`) is right
`Ψ`-invertible, whereas the proof-aligned contraction splitting
`W' = splitTensorEquiv ℝ d (3 - 1) (by decide) W` (`4 × 1`) is not right `Ψ`-invertible and
`mul W' (transpose W')` fails to be positive definite. -/
theorem not_isPosDef_split_of_prefix_rightPsiInvertible_counterexample :
    let d : Fin 3 → ℕ := ![2, 2, 1]
    1 ≠ 3 - 1 ∧
    ∃ W : Tensor d ℝ,
      IsRightPsiInvertible (splitTensorEquiv ℝ d 1 (by decide) W) ∧
      let W' := splitTensorEquiv ℝ d (3 - 1) (by decide) W
      ¬ IsRightPsiInvertible W' ∧ ¬ IsPosDef (mul W' (transpose W')) := by
  intro d
  refine ⟨by decide, ?_⟩
  have hpre1 : (∏ r : Fin 1, prefixDim d 1 (by decide) r) = 2 := by
    simp [prefixDim_apply, d]
  have hsuf1 : (∏ s : Fin (3 - 1), suffixDim d 1 (by decide) s) = 2 := by
    simp [Fin.prod_univ_two, suffixDim_apply, d]
  let e1 : Fin (∏ r, prefixDim d 1 (by decide) r) ≃ Fin 2 := finCongr hpre1
  let e2 : Fin (∏ s, suffixDim d 1 (by decide) s) ≃ Fin 2 := finCongr hsuf1
  let W : Tensor d ℝ :=
    (unfoldAtEquiv ℝ d 1 (by decide)).symm ((1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix e1 e2)
  refine ⟨W, ?_, ?_⟩
  · rw [isRightPsiInvertible_iff]
    refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix e2 e1, ?_⟩
    have hunf : unfoldEquiv ℝ (prefixDim d 1 (by decide)) (suffixDim d 1 (by decide))
        (splitTensorEquiv ℝ d 1 (by decide) W) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix e1 e2 := by
      ext p q
      rw [← unfoldAtEquiv_apply, LinearEquiv.apply_symm_apply]
    rw [hunf]
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, ← e2.symm.sum_comp]
    simp [Matrix.submatrix_apply, Matrix.one_apply, e1.injective.eq_iff]
  · intro W'
    have hnotR : ¬ IsRightPsiInvertible W' := by
      intro hR
      obtain ⟨B, hB⟩ := isRightPsiInvertible_iff.mp hR
      have hpre2 : (∏ r : Fin (3 - 1), prefixDim d (3 - 1) (by decide) r) = 4 := by
        simp [Fin.prod_univ_two, prefixDim_apply, d]
      have hsuf2 : (∏ s : Fin (3 - (3 - 1)), suffixDim d (3 - 1) (by decide) s) = 1 := by
        simp [suffixDim_apply, d]
      let eP : Fin (∏ r, prefixDim d (3 - 1) (by decide) r) ≃ Fin 4 := finCongr hpre2
      let eQ : Fin (∏ s, suffixDim d (3 - 1) (by decide) s) ≃ Fin 1 := finCongr hsuf2
      let A' := unfoldEquiv ℝ (prefixDim d (3 - 1) (by decide))
        (suffixDim d (3 - 1) (by decide)) W'
      let p₀ := eP.symm 0
      let p₁ := eP.symm 1
      let q₀ := eQ.symm 0
      have hpne : p₀ ≠ p₁ := fun heq ↦ absurd (eP.symm.injective heq) (by decide)
      have hsum : ∀ p p' : Fin (∏ r, prefixDim d (3 - 1) (by decide) r),
          (A' * B) p p' = A' p q₀ * B q₀ p' := fun p p' ↦ by
        rw [Matrix.mul_apply, ← eQ.symm.sum_comp, Fin.sum_univ_one]
      have h00 : A' p₀ q₀ * B q₀ p₀ = 1 := by
        have h : (A' * B) p₀ p₀ = (1 : Matrix _ _ ℝ) p₀ p₀ := congr_fun (congr_fun hB p₀) p₀
        rw [hsum, Matrix.one_apply_eq] at h
        exact h
      have h11 : A' p₁ q₀ * B q₀ p₁ = 1 := by
        have h : (A' * B) p₁ p₁ = (1 : Matrix _ _ ℝ) p₁ p₁ := congr_fun (congr_fun hB p₁) p₁
        rw [hsum, Matrix.one_apply_eq] at h
        exact h
      have h01 : A' p₀ q₀ * B q₀ p₁ = 0 := by
        have h : (A' * B) p₀ p₁ = (1 : Matrix _ _ ℝ) p₀ p₁ := congr_fun (congr_fun hB p₀) p₁
        rw [hsum, Matrix.one_apply_ne hpne] at h
        exact h
      have hmul : (A' p₀ q₀ * B q₀ p₀) * (A' p₁ q₀ * B q₀ p₁) =
          (A' p₀ q₀ * B q₀ p₁) * (A' p₁ q₀ * B q₀ p₀) := by ring
      rw [h00, h11, h01, MulZeroClass.zero_mul] at hmul
      norm_num at hmul
    exact ⟨hnotR, fun hpd ↦ hnotR ((isPosDef_mul_transpose_iff W').mp hpd)⟩

/-- Generalized-to-standard tensor eigenproblem reduction for invertible `M`: `(lam, X)` is a
generalized eigenpair of `(A, M)` if and only if `(lam, mulVec M X)` is an eigenpair of
`mul A (inv M)`, with exact inverse recovery `X = mulVec (inv M) (mulVec M X)`. -/
theorem isGenEigenpair_iff_reduced_with_recovery {N : ℕ} {I : Fin N → ℕ}
    {A M : Tensor (Fin.append I I) ℝ} (hM : IsInvertible M) (lam : ℝ) (X : Tensor I ℝ) :
    (IsGenEigenpair A M lam X ↔ IsEigenpair (mul A (inv M)) lam (mulVec M X)) ∧
      X = mulVec (inv M) (mulVec M X) := by
  refine ⟨isGenEigenpair_iff_isEigenpair_mul_inv hM lam X, ?_⟩
  rw [EinsteinTensor.mulVec_mulVec, inv_mul_of_isInvertible hM, mulVec_id]

end PositivityCongruenceAndReduction

end Papers.arxiv_2403_18171
