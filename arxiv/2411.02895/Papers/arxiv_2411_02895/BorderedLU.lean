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

public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2411_02895.PencilDefs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bordered LU Factorization for Singular Matrix Pencils (Sections 4.1)

Formalizes the algebraic and structural theory of Section 4.1 of Meerbergen & Wang
(`arXiv:2411.02895`) on the right-looking bordered LU factorization for singular matrices and
matrix pencils $A - \sigma B$ (see `BorderedLUAlgorithm.lean` for Algorithm 1 and its constructive
correctness theorems):

1. **Bordered LU step equations**: extending an intermediate LU factorization by a border row/column
   (`borderedLU_addVW`, `\eqref{eq:addVW}`), breakdown row pivoting (`borderedLU_pivot_step`,
   `\eqref{eq:pivot step i}`), and post-factorization construction of $W = \alpha P_{2,1}^*$
   (`borderedLU_choose_W`, `borderedLU_PnLU`, `borderedLU_W_full_rank`, `\eqref{eq:PnLU}`).
2. **Permutation block invariant**: `BorderedPermInvariant`, `borderedPermInvariant_one`,
   `borderedPermInvariant_swap`, `extendBorderPerm`, `borderedPermInvariant_extend_swap`, and
   `borderedPermInvariant_toBlocks₂₂_zero` (Lemma `\label{le:P}`, `\eqref{eq:proof le}`).
3. **Breakdown $L$-identities, permutation orthogonality, and $\widetilde{P}$ identities**:
   `perm_block_orthog`, `borderedLU_L_breakdown_identities`, `borderedLU_tildeP`,
   `borderedLU_tildeP_mul_conjTranspose`, `borderedLU_tildeP_mul_P`,
   `borderedLU_tildeP_mul_L_mul_tildeP_conjTranspose`, and `borderedLU_tildeP_mul_U`
   (Lemma `\label{le:aux}`).
4. **Rank detection and pencil specialization**: `borderedLU_tilde_decomp`,
   `borderedLU_exists_perm_upperTriangular`, `borderedLU_rank_eq`, and
   `borderedLU_evalPencil_rank` (Theorem `\label{th:rank AsigmaB}`).

## Main declarations

* `pivotSwapPerm`, `pivotReassoc`, `borderedLU_addVW`, `borderedLU_pivot_step`,
  `borderedLU_pivot_step_isUnitLowerTriangular`: block-extension identity `\eqref{eq:addVW}`,
  breakdown pivot-row swap identity `\eqref{eq:pivot step i}`, and preservation of unit lower
  triangularity.
* `borderedLU_choose_W_general`, `borderedLU_choose_W`, `borderedLU_PnLU`,
  `borderedLU_W_full_rank`: choosing $W = \alpha P_{2,1}^*$, `\eqref{eq:PnLU}`, and full rank
  of $W$.
* `BorderedPermInvariant`, `borderedPermInvariant_def`, `borderedPermInvariant_one`,
  `borderedPermInvariant_swap`, `borderExtEquiv`, `extendBorderPerm`, `extendBorderPerm_inl`,
  `extendBorderPerm_inr_castSucc`, `extendBorderPerm_inr_last`,
  `borderedPermInvariant_extend_swap`, `borderedPermInvariant_toBlocks₂₂_zero`: inductive
  permutation structure with $P_{2,2} = 0$.
* `perm_block_orthog`, `borderedLU_L_breakdown_identities`: block orthogonality and breakdown
  cross-section identities for $P$ and $L$.
* `borderedLU_tildeP`, `borderedLU_tildeP_eq_mul_conjTranspose`,
  `borderedLU_tildeP_mul_conjTranspose`, `borderedLU_tildeP_mul_P`,
  `borderedLU_tildeP_mul_L_mul_tildeP_conjTranspose`, `borderedLU_tildeP_mul_U`: $\widetilde{P}$
  identities for reordering augmented rows back to the bottom.
* `borderedLU_tilde_decomp`, `borderedLU_exists_perm_upperTriangular`, `borderedLU_rank_eq`,
  `borderedLU_evalPencil_rank`: rank-detection theorem and specialization to `evalPencil A B σ`.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 4.1
  (lines 1221--1526):
  - `\eqref{eq:lu-step i}` (line 1244), `\eqref{eq:addVW}` (line 1255),
    `\eqref{eq:pivot step i}` (line 1296), `\eqref{eq:PnLU}` (line 1389).
  - Lemma `\label{le:P}` (line 1307), `\eqref{eq:proof le}` (line 1317).
  - Lemma `\label{le:aux}` (line 1419).
  - Theorem `\label{th:rank AsigmaB}` (line 1443).

## Formalization Notes

None (a notation typo $L_{1,2} P_{1,2} = 0$ for $L_{2,1} P_{1,2} = 0$ in `main.tex` lines
1423--1424 is noted on `borderedLU_L_breakdown_identities`).
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix

/-! ### Section 1: Algebraic Bordered LU Step Equations -/

section StepEquations

/-- Algebraic border extension step (`\eqref{eq:addVW}`): extending `P * A * Qtilde = L * U`
with `g, f` satisfying `L * u = P * g` yields the bordered block factorization before row
pivoting. -/
theorem borderedLU_addVW {ι₁ ι₂ κ 𝕜 : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    [DecidableEq κ] [Semiring 𝕜] [Star 𝕜]
    {P L : Matrix ι₁ ι₁ 𝕜} {Qtilde : Matrix ι₂ ι₂ 𝕜} {A U : Matrix ι₁ ι₂ 𝕜}
    {g u : Matrix ι₁ κ 𝕜} {f : Matrix ι₂ κ 𝕜}
    (hLU : P * A * Qtilde = L * U) (hu : L * u = P * g) :
    fromBlocks P 0 0 (1 : Matrix κ κ 𝕜) * fromBlocks A g fᴴ 0 *
        fromBlocks Qtilde 0 0 (1 : Matrix κ κ 𝕜) =
      fromBlocks L 0 0 (1 : Matrix κ κ 𝕜) * fromBlocks U u (fᴴ * Qtilde) 0 := by
  simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.one_mul, Matrix.mul_one]
  rw [hLU, hu]

/-- Permutation swapping the active block `κ` in `ι₁ ⊕ (κ ⊕ ι₃)` with the trailing `κ` block in
`\eqref{eq:pivot step i}`. -/
def pivotSwapPerm (ι₁ κ ι₃ : Type*) :
    Equiv.Perm ((ι₁ ⊕ (κ ⊕ ι₃)) ⊕ κ) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr b
    | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inl (Sum.inr (Sum.inr c))
    | Sum.inr b => Sum.inl (Sum.inr (Sum.inl b))
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr b
    | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inl (Sum.inr (Sum.inr c))
    | Sum.inr b => Sum.inl (Sum.inr (Sum.inl b))
  left_inv x := by rcases x with ((a | (b | c)) | b) <;> rfl
  right_inv x := by rcases x with ((a | (b | c)) | b) <;> rfl

/-- Block reassociation equivalence `(ι₁ ⊕ (κ ⊕ ι₃)) ⊕ κ' ≃ (ι₁ ⊕ κ) ⊕ (ι₃ ⊕ κ')` used in
`\eqref{eq:pivot step i}`. -/
def pivotReassoc (ι₁ κ ι₃ κ' : Type*) :
    (ι₁ ⊕ (κ ⊕ ι₃)) ⊕ κ' ≃ (ι₁ ⊕ κ) ⊕ (ι₃ ⊕ κ') where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inl (Sum.inr b)
    | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inl c)
    | Sum.inr d => Sum.inr (Sum.inr d)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inl (Sum.inr (Sum.inl b))
    | Sum.inr (Sum.inl c) => Sum.inl (Sum.inr (Sum.inr c))
    | Sum.inr (Sum.inr d) => Sum.inr d
  left_inv x := by rcases x with ((a | (b | c)) | d) <;> rfl
  right_inv x := by rcases x with ((a | b) | (c | d)) <;> rfl

private lemma pivotSwapPerm_mul_self (ι₁ κ ι₃ : Type*) [DecidableEq ι₁] [DecidableEq κ]
    [DecidableEq ι₃] [Fintype ι₁] [Fintype κ] [Fintype ι₃] {𝕜 : Type*} [Semiring 𝕜] :
    (pivotSwapPerm ι₁ κ ι₃).permMatrix 𝕜 * (pivotSwapPerm ι₁ κ ι₃).permMatrix 𝕜 = 1 := by
  rw [← Matrix.permMatrix_mul]
  have hsq : pivotSwapPerm ι₁ κ ι₃ * pivotSwapPerm ι₁ κ ι₃ = 1 := by
    ext x
    rcases x with ((a | (b | c)) | b) <;> rfl
  rw [hsq, Matrix.permMatrix_one]

/-- Breakdown row-pivot identity (`\eqref{eq:pivot step i}`): swapping the current pivot row `i`
with the newly added border row when the active pivot column of `U₂₂` vanishes and
`fᴴ * Qtilde = α • e₀^*` produces a valid step-`i` LU factorization with pivot `α` at `(i, i)`
and zeros in column `i` of `L` below row `i`. -/
theorem borderedLU_pivot_step {ι₁ ι₃ ι₃c κ 𝕜 : Type*}
    [Fintype ι₁] [Fintype ι₃] [Fintype κ]
    [DecidableEq ι₁] [DecidableEq ι₃] [DecidableEq κ]
    [Semiring 𝕜]
    {Pext Aext : Matrix ((ι₁ ⊕ (κ ⊕ ι₃)) ⊕ κ) ((ι₁ ⊕ (κ ⊕ ι₃)) ⊕ κ) 𝕜}
    {Qext : Matrix ((ι₁ ⊕ (κ ⊕ ι₃)) ⊕ κ) ((ι₁ ⊕ (κ ⊕ ι₃c)) ⊕ κ) 𝕜}
    {L₁₁ : Matrix ι₁ ι₁ 𝕜} {ℓ : Matrix κ ι₁ 𝕜} {L'₂₁ : Matrix ι₃ ι₁ 𝕜}
    {U₁₁ : Matrix ι₁ ι₁ 𝕜} {U₁₂a : Matrix ι₁ κ 𝕜} {U₁₂b : Matrix ι₁ ι₃c 𝕜}
    {r₁₂ : Matrix κ ι₃c 𝕜} {Uhat₂₂ : Matrix ι₃ ι₃c 𝕜}
    {u₁ : Matrix ι₁ κ 𝕜} {u₂a : Matrix κ κ 𝕜} {u₂b : Matrix ι₃ κ 𝕜} (α : 𝕜)
    (hpre : Pext * Aext * Qext =
      fromBlocks (fromBlocks L₁₁ 0 (fromRows ℓ L'₂₁) 1) 0 0 (1 : Matrix κ κ 𝕜) *
        fromBlocks
          (fromBlocks U₁₁ (fromCols U₁₂a U₁₂b) 0
            (fromRows (fromCols 0 r₁₂) (fromCols 0 Uhat₂₂)))
          (fromRows u₁ (fromRows u₂a u₂b))
          (fromCols (0 : Matrix κ ι₁ 𝕜) (fromCols (α • (1 : Matrix κ κ 𝕜)) 0))
          0) :
    let S := (pivotSwapPerm ι₁ κ ι₃).permMatrix 𝕜
    let eR := pivotReassoc ι₁ κ ι₃ κ
    let eC := pivotReassoc ι₁ κ ι₃c κ
    ((S * Pext * Aext * Qext).reindex eR eC) =
      fromBlocks (fromBlocks L₁₁ 0 0 (1 : Matrix κ κ 𝕜)) 0
          (fromCols (fromRows L'₂₁ ℓ) 0) (1 : Matrix (ι₃ ⊕ κ) (ι₃ ⊕ κ) 𝕜) *
        fromBlocks
          (fromBlocks U₁₁ U₁₂a 0 (α • (1 : Matrix κ κ 𝕜)))
          (fromBlocks U₁₂b u₁ 0 0)
          0
          (fromBlocks Uhat₂₂ u₂b r₁₂ u₂a) := by
  intro S eR eC
  let Lpre := fromBlocks (fromBlocks L₁₁ 0 (fromRows ℓ L'₂₁)
    (1 : Matrix (κ ⊕ ι₃) (κ ⊕ ι₃) 𝕜)) 0 0 (1 : Matrix κ κ 𝕜)
  let Upre := fromBlocks
    (fromBlocks U₁₁ (fromCols U₁₂a U₁₂b) 0
      (fromRows (fromCols 0 r₁₂) (fromCols 0 Uhat₂₂)))
    (fromRows u₁ (fromRows u₂a u₂b))
    (fromCols (0 : Matrix κ ι₁ 𝕜) (fromCols (α • (1 : Matrix κ κ 𝕜)) 0))
    0
  have hS : S * Pext * Aext * Qext = (S * Lpre * S) * (S * Upre) := by
    calc S * Pext * Aext * Qext
        = S * (Pext * Aext * Qext) := by simp only [Matrix.mul_assoc]
      _ = S * (Lpre * Upre) := by rw [hpre]
      _ = (S * Lpre) * ((1 : Matrix _ _ 𝕜) * Upre) := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = (S * Lpre) * ((S * S) * Upre) := by rw [pivotSwapPerm_mul_self]
      _ = (S * Lpre * S) * (S * Upre) := by simp only [Matrix.mul_assoc]
  have hL : (S * Lpre * S).reindex eR eR =
      fromBlocks (fromBlocks L₁₁ 0 0 (1 : Matrix κ κ 𝕜)) 0
        (fromCols (fromRows L'₂₁ ℓ) 0) (1 : Matrix (ι₃ ⊕ κ) (ι₃ ⊕ κ) 𝕜) := by
    ext x y
    rcases x with ((a | b) | (c | b)) <;> rcases y with ((a' | b') | (c' | b')) <;>
      simp [S, Lpre, eR, pivotReassoc, pivotSwapPerm, Matrix.mul_apply,
        Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.one_apply]
  have hU : (S * Upre).reindex eR eC =
      fromBlocks (fromBlocks U₁₁ U₁₂a 0 (α • (1 : Matrix κ κ 𝕜)))
        (fromBlocks U₁₂b u₁ 0 0) 0 (fromBlocks Uhat₂₂ u₂b r₁₂ u₂a) := by
    ext x y
    rcases x with ((a | b) | (c | b)) <;> rcases y with ((a' | b') | (c' | b')) <;>
      simp [S, Upre, eR, eC, pivotReassoc, pivotSwapPerm, Matrix.mul_apply,
        Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Matrix.one_apply]
  have hre : ((S * Lpre * S) * (S * Upre)).reindex eR eC =
      (S * Lpre * S).reindex eR eR * (S * Upre).reindex eR eC := by
    simpa only [Matrix.reindex_apply] using
      (Matrix.submatrix_mul_equiv (S * Lpre * S) (S * Upre) eR.symm eR.symm eC.symm).symm
  rw [hS, hre, hL, hU]

/-- Preserving unit lower triangularity when appending a zero-pivot-row border block `1` to
`L₁₁` in `\eqref{eq:pivot step i}`. -/
theorem borderedLU_pivot_step_isUnitLowerTriangular {ι₁ κ 𝕜 : Type*}
    [Preorder ι₁] [Preorder κ] [Fintype ι₁] [Fintype κ]
    [DecidableEq κ] [Zero 𝕜] [One 𝕜] {L₁₁ : Matrix ι₁ ι₁ 𝕜}
    (hL₁₁ : L₁₁.IsUnitLowerTriangular)
    (e : ι₁ ⊕ κ ≃ Fin (Fintype.card ι₁ + Fintype.card κ))
    (hmono : ∀ x y : ι₁ ⊕ κ, e x < e y → match x, y with
      | Sum.inl a, Sum.inl b => a < b
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => False
      | Sum.inr a, Sum.inr b => a < b) :
    ((fromBlocks L₁₁ 0 0 (1 : Matrix κ κ 𝕜)).reindex e e).IsUnitLowerTriangular := by
  refine (Matrix.isUnitLowerTriangular_def _).mpr ⟨?_, ?_⟩
  · intro i j hij
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    have hij' : e x < e y := OrderDual.toDual_lt_toDual.mp hij
    rcases x with a | a <;> rcases y with b | b
    · have hxy : a < b := hmono (Sum.inl a) (Sum.inl b) hij'
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁]
      exact hL₁₁.apply_of_lt hxy
    · simp [Matrix.reindex_apply]
    · exact False.elim (hmono (Sum.inr a) (Sum.inl b) hij')
    · have hxy : a < b := hmono (Sum.inr a) (Sum.inr b) hij'
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₂, Matrix.one_apply, ne_of_lt hxy, ↓reduceIte]
  · intro i
    obtain ⟨x, rfl⟩ := e.surjective i
    rcases x with a | a
    · simp [Matrix.reindex_apply, hL₁₁.apply_diag a]
    · simp [Matrix.reindex_apply]

/-- General block expansion for the trailing columns in `\eqref{eq:PnLU}` when `P₂₂ = 0`. -/
theorem borderedLU_choose_W_general {n b 𝕜 : Type*} [Fintype n] [Fintype b] [DecidableEq b]
    [Semiring 𝕜] [StarRing 𝕜]
    (P₁₁ : Matrix n n 𝕜) (P₁₂ : Matrix n b 𝕜) (P₂₁ : Matrix b n 𝕜)
    (L₁₁ : Matrix n n 𝕜) (L₂₁ : Matrix b n 𝕜)
    (U₁₂ : Matrix n b 𝕜) (U₂₂ : Matrix b b 𝕜) :
    (fromBlocks P₁₁ P₁₂ P₂₁ (0 : Matrix b b 𝕜))ᴴ *
        fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜) * fromRows U₁₂ U₂₂ =
      fromRows (P₁₁ᴴ * L₁₁ * U₁₂ + P₂₁ᴴ * (L₂₁ * U₁₂ + U₂₂)) (P₁₂ᴴ * L₁₁ * U₁₂) := by
  rw [fromBlocks_conjTranspose, conjTranspose_zero, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    fromBlocks_mul_fromRows]
  congr 1 <;> simp [Matrix.mul_assoc, Matrix.mul_add]

/-- Post-factorization choice of `W = α • P₂₁ᴴ`, `U₁₂ = 0`, `U₂₂ = α • 1` (`\eqref{eq:PnLU}`):
when `P₂₂ = 0`, `Pᴴ * L * fromRows 0 (α • 1) = fromRows (α • P₂₁ᴴ) 0`, and when `P * Pᴴ = 1`,
`P * fromRows (α • P₂₁ᴴ) 0 = L * fromRows 0 (α • 1)`. -/
theorem borderedLU_choose_W {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq b] [CommRing 𝕜] [StarRing 𝕜]
    {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜} {L₁₁ : Matrix n n 𝕜} {L₂₁ : Matrix b n 𝕜}
    (hP₂₂ : P.toBlocks₂₂ = 0) (α : 𝕜) :
    let L := fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜)
    fromRows (α • P.toBlocks₂₁ᴴ) (0 : Matrix b b 𝕜) =
      Pᴴ * L * fromRows (0 : Matrix n b 𝕜) (α • (1 : Matrix b b 𝕜)) := by
  intro L
  have hPeq : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ (0 : Matrix b b 𝕜) := by
    rw [← hP₂₂, Matrix.fromBlocks_toBlocks]
  rw [hPeq, borderedLU_choose_W_general]
  ext i j
  rcases i with a | a <;> simp [Matrix.smul_apply]

/-- Full `\eqref{eq:PnLU}` factorization when `P * fromRows A Vᴴ * Qtilde = L * fromRows U₁₁ 0`,
`P₂₂ = 0`, `P * Pᴴ = 1`, and `W = α • P₂₁ᴴ`. -/
theorem borderedLU_PnLU {n m b 𝕜 : Type*} [Fintype n] [Fintype m] [Fintype b]
    [DecidableEq n] [DecidableEq b] [CommRing 𝕜] [StarRing 𝕜]
    {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜} {Qtilde : Matrix m m 𝕜}
    {A : Matrix n m 𝕜} {V : Matrix m b 𝕜}
    {L₁₁ : Matrix n n 𝕜} {L₂₁ : Matrix b n 𝕜} {U₁₁ : Matrix n m 𝕜}
    (hP : P * Pᴴ = 1) (hP₂₂ : P.toBlocks₂₂ = 0) (α : 𝕜)
    (hleft : P * fromRows A Vᴴ * Qtilde =
      fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜) * fromRows U₁₁ (0 : Matrix b m 𝕜)) :
    let L := fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜)
    let W := α • P.toBlocks₂₁ᴴ
    let Q := fromBlocks Qtilde 0 0 (1 : Matrix b b 𝕜)
    let U := fromBlocks U₁₁ (0 : Matrix n b 𝕜) (0 : Matrix b m 𝕜) (α • (1 : Matrix b b 𝕜))
    P * fromBlocks A W Vᴴ 0 * Q = L * U := by
  intro L W Q U
  have hW_col : P * fromRows W (0 : Matrix b b 𝕜) =
      L * fromRows (0 : Matrix n b 𝕜) (α • (1 : Matrix b b 𝕜)) := by
    calc P * fromRows W (0 : Matrix b b 𝕜)
        = P * (Pᴴ * L * fromRows 0 (α • (1 : Matrix b b 𝕜))) := by
          rw [borderedLU_choose_W hP₂₂ α]
      _ = (P * Pᴴ) * (L * fromRows 0 (α • (1 : Matrix b b 𝕜))) := by
          simp only [Matrix.mul_assoc]
      _ = L * fromRows 0 (α • (1 : Matrix b b 𝕜)) := by rw [hP, Matrix.one_mul]
  calc P * fromBlocks A W Vᴴ 0 * Q
      = P * fromCols (fromRows A Vᴴ) (fromRows W 0) * fromBlocks Qtilde 0 0 1 := by
        rw [Matrix.fromCols_fromRows_eq_fromBlocks]
    _ = fromCols (P * fromRows A Vᴴ * Qtilde) (P * fromRows W 0) := by
        rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]
        simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    _ = fromCols (L * fromRows U₁₁ 0) (L * fromRows 0 (α • (1 : Matrix b b 𝕜))) := by
        rw [hleft, hW_col]
    _ = L * fromCols (fromRows U₁₁ 0) (fromRows 0 (α • (1 : Matrix b b 𝕜))) := by
        rw [Matrix.mul_fromCols]
    _ = L * U := by rw [Matrix.fromCols_fromRows_eq_fromBlocks]

/-- Over a field with `α ≠ 0`, `W = α • P₂₁ᴴ` has full column rank `Fintype.card b` whenever
`P * Pᴴ = 1` and `P₂₂ = 0`. -/
theorem borderedLU_W_full_rank {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq n] [DecidableEq b] [Field 𝕜] [StarRing 𝕜]
    {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜} (hP : P * Pᴴ = 1) (hP₂₂ : P.toBlocks₂₂ = 0)
    {α : 𝕜} (hα : α ≠ 0) :
    (α • P.toBlocks₂₁ᴴ).rank = Fintype.card b := by
  have h22 : P.toBlocks₂₁ * P.toBlocks₂₁ᴴ = 1 := by
    have hb := congrArg Matrix.toBlocks₂₂ hP
    rw [← Matrix.fromBlocks_toBlocks P, fromBlocks_conjTranspose, fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₂₂, hP₂₂, Matrix.zero_mul, add_zero,
      ← Matrix.fromBlocks_one (l := n) (m := b) (α := 𝕜), Matrix.toBlocks_fromBlocks₂₂] at hb
    exact hb
  have hcard_le : Fintype.card b ≤ P.toBlocks₂₁ᴴ.rank := by
    calc Fintype.card b
        = (1 : Matrix b b 𝕜).rank := Matrix.rank_one.symm
      _ = (P.toBlocks₂₁ * P.toBlocks₂₁ᴴ).rank := by rw [h22]
      _ ≤ P.toBlocks₂₁ᴴ.rank := Matrix.rank_mul_le_right _ _
  have hrank : P.toBlocks₂₁ᴴ.rank = Fintype.card b :=
    le_antisymm (Matrix.rank_le_card_width _) hcard_le
  have hsmul : (α • P.toBlocks₂₁ᴴ).rank = P.toBlocks₂₁ᴴ.rank := by
    have hmul : α • P.toBlocks₂₁ᴴ = P.toBlocks₂₁ᴴ * (α • (1 : Matrix b b 𝕜)) := by
      simp [Matrix.mul_smul, Matrix.mul_one]
    have hdet : IsUnit (α • (1 : Matrix b b 𝕜)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact (pow_ne_zero _ hα).isUnit
    rw [hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet]
  rw [hsmul, hrank]

end StepEquations

/-! ### Section 2: Permutation Block Invariant (Lemma 4.1) -/

section PermInvariant

/-- Inductive permutation invariant at step `i ≤ n` over `Fin n ⊕ Fin r` (`\eqref{eq:proof le}`):
active original rows `a ≥ i` and all border rows `inr b` are mapped by `σ` into the first `n`
columns (`Sum.inl _`), so blocks `(2,3)` and `(3,3)` of `σ.permMatrix` vanish. -/
def BorderedPermInvariant (i : ℕ) {n r : ℕ} (σ : Equiv.Perm (Fin n ⊕ Fin r)) : Prop :=
  (∀ a : Fin n, i ≤ a.val → ∃ a' : Fin n, σ (Sum.inl a) = Sum.inl a') ∧
  (∀ b : Fin r, ∃ a' : Fin n, σ (Sum.inr b) = Sum.inl a')

/-- Definitional expansion of `BorderedPermInvariant`. -/
theorem borderedPermInvariant_def (i : ℕ) {n r : ℕ} (σ : Equiv.Perm (Fin n ⊕ Fin r)) :
    BorderedPermInvariant i σ ↔
      (∀ a : Fin n, i ≤ a.val → ∃ a' : Fin n, σ (Sum.inl a) = Sum.inl a') ∧
      (∀ b : Fin r, ∃ a' : Fin n, σ (Sum.inr b) = Sum.inl a') :=
  Iff.rfl

/-- Base case (`i = 0`, `r = 0`): the identity permutation satisfies `BorderedPermInvariant 0`. -/
theorem borderedPermInvariant_one (n : ℕ) :
    BorderedPermInvariant 0 (1 : Equiv.Perm (Fin n ⊕ Fin 0)) :=
  ⟨fun a _ ↦ ⟨a, rfl⟩, fun b ↦ b.elim0⟩

/-- Non-breakdown row swap (`p_r ∈ {i..n-1} ∪ border`) preserves `BorderedPermInvariant` from
step `i` to step `i + 1`. -/
theorem borderedPermInvariant_swap {i n r : ℕ} (hi : i < n)
    {σ : Equiv.Perm (Fin n ⊕ Fin r)} (hσ : BorderedPermInvariant i σ)
    {p_r : Fin n ⊕ Fin r}
    (hp : (∃ a : Fin n, p_r = Sum.inl a ∧ i ≤ a.val) ∨ ∃ b : Fin r, p_r = Sum.inr b) :
    BorderedPermInvariant (i + 1) (σ * Equiv.swap (Sum.inl ⟨i, hi⟩) p_r) := by
  have hrowi : ∃ a' : Fin n, σ (Sum.inl ⟨i, hi⟩) = Sum.inl a' := hσ.1 ⟨i, hi⟩ le_rfl
  have hp_inl : ∃ a' : Fin n, σ p_r = Sum.inl a' := by
    rcases hp with ⟨a, rfl, ha⟩ | ⟨b, rfl⟩
    · exact hσ.1 a ha
    · exact hσ.2 b
  refine ⟨fun a ha ↦ ?_, fun b ↦ ?_⟩
  · rw [Equiv.Perm.mul_apply]
    by_cases hap : Sum.inl a = p_r
    · rw [hap, Equiv.swap_apply_right]
      exact hrowi
    · have hne : Sum.inl a ≠ (Sum.inl ⟨i, hi⟩ : Fin n ⊕ Fin r) := by
        intro heq
        have hval := congrArg Fin.val (Sum.inl.inj heq)
        dsimp at hval
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hne hap]
      exact hσ.1 a (Nat.le_of_succ_le ha)
  · rw [Equiv.Perm.mul_apply]
    by_cases hbp : Sum.inr b = p_r
    · rw [hbp, Equiv.swap_apply_right]
      exact hrowi
    · rw [Equiv.swap_apply_of_ne_of_ne (Sum.inr_ne_inl) hbp]
      exact hσ.2 b

/-- Reassociation equivalence `(Fin n ⊕ Fin r) ⊕ Fin 1 ≃ Fin n ⊕ Fin (r + 1)` used to append
one border index at `Fin.last r`. -/
def borderExtEquiv (n r : ℕ) : (Fin n ⊕ Fin r) ⊕ Fin 1 ≃ Fin n ⊕ Fin (r + 1) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl a
    | Sum.inl (Sum.inr b) => Sum.inr b.castSucc
    | Sum.inr _ => Sum.inr (Fin.last r)
  invFun
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr b => Fin.lastCases (Sum.inr (0 : Fin 1)) (fun b' ↦ Sum.inl (Sum.inr b')) b
  left_inv x := by
    rcases x with ((a | b) | i)
    · rfl
    · simp
    · rw [Fin.fin_one_eq_zero i]; simp
  right_inv x := by
    rcases x with (a | b)
    · rfl
    · refine Fin.lastCases ?_ ?_ b <;> simp

@[simp]
theorem borderExtEquiv_inl_inl (n r : ℕ) (a : Fin n) :
    borderExtEquiv n r (Sum.inl (Sum.inl a)) = Sum.inl a := rfl

@[simp]
theorem borderExtEquiv_inl_inr (n r : ℕ) (b : Fin r) :
    borderExtEquiv n r (Sum.inl (Sum.inr b)) = Sum.inr b.castSucc := rfl

@[simp]
theorem borderExtEquiv_inr (n r : ℕ) (i : Fin 1) :
    borderExtEquiv n r (Sum.inr i) = Sum.inr (Fin.last r) := rfl

/-- Extend a permutation `σ` on `Fin n ⊕ Fin r` by the identity on the newly appended border
index `Sum.inr (Fin.last r)` in `Fin n ⊕ Fin (r + 1)`. -/
def extendBorderPerm {n r : ℕ} (σ : Equiv.Perm (Fin n ⊕ Fin r)) :
    Equiv.Perm (Fin n ⊕ Fin (r + 1)) :=
  (borderExtEquiv n r).symm.trans
    ((Equiv.sumCongr σ (Equiv.refl (Fin 1))).trans (borderExtEquiv n r))

/-- Definitional expansion of `extendBorderPerm`. -/
theorem extendBorderPerm_def {n r : ℕ} (σ : Equiv.Perm (Fin n ⊕ Fin r)) :
    extendBorderPerm σ = (borderExtEquiv n r).symm.trans
      ((Equiv.sumCongr σ (Equiv.refl (Fin 1))).trans (borderExtEquiv n r)) := rfl

@[simp]
theorem extendBorderPerm_apply_borderExtEquiv_inl {n r : ℕ} (σ : Equiv.Perm (Fin n ⊕ Fin r))
    (x : Fin n ⊕ Fin r) :
    extendBorderPerm σ (borderExtEquiv n r (Sum.inl x)) = borderExtEquiv n r (Sum.inl (σ x)) := by
  rw [extendBorderPerm_def, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem extendBorderPerm_inl {n r : ℕ} (σ : Equiv.Perm (Fin n ⊕ Fin r)) (a : Fin n) :
    extendBorderPerm σ (Sum.inl a) = Sum.map id Fin.castSucc (σ (Sum.inl a)) := by
  dsimp [extendBorderPerm, borderExtEquiv]
  cases h : σ (Sum.inl a) <;> rfl

@[simp]
theorem extendBorderPerm_inr_castSucc {n r : ℕ} (σ : Equiv.Perm (Fin n ⊕ Fin r)) (b : Fin r) :
    extendBorderPerm σ (Sum.inr b.castSucc) = Sum.map id Fin.castSucc (σ (Sum.inr b)) := by
  dsimp [extendBorderPerm, borderExtEquiv]
  rw [Fin.lastCases_castSucc]
  dsimp [Sum.map]
  cases h : σ (Sum.inr b) <;> rfl

@[simp]
theorem extendBorderPerm_inr_last {n r : ℕ} (σ : Equiv.Perm (Fin n ⊕ Fin r)) :
    extendBorderPerm σ (Sum.inr (Fin.last r)) = Sum.inr (Fin.last r) := by
  dsimp [extendBorderPerm, borderExtEquiv]
  rw [Fin.lastCases_last]
  rfl

/-- Breakdown border extension plus swapping row `i` with `inr (Fin.last r)` preserves
`BorderedPermInvariant` from step `i` to step `i + 1`. -/
theorem borderedPermInvariant_extend_swap {i n r : ℕ} (hi : i < n)
    {σ : Equiv.Perm (Fin n ⊕ Fin r)} (hσ : BorderedPermInvariant i σ) :
    BorderedPermInvariant (i + 1)
      (extendBorderPerm σ * Equiv.swap (Sum.inl ⟨i, hi⟩) (Sum.inr (Fin.last r))) := by
  refine ⟨fun a ha ↦ ?_, fun b ↦ ?_⟩
  · rw [Equiv.Perm.mul_apply]
    have hne1 : (Sum.inl a : Fin n ⊕ Fin (r + 1)) ≠ Sum.inl ⟨i, hi⟩ := by
      intro h
      have hval : a.val = i := congrArg Fin.val (Sum.inl.inj h)
      omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 Sum.inl_ne_inr, extendBorderPerm_inl]
    obtain ⟨a', ha'⟩ := hσ.1 a (Nat.le_of_succ_le ha)
    exact ⟨a', by simp [ha']⟩
  · rw [Equiv.Perm.mul_apply]
    by_cases hlast : b = Fin.last r
    · subst hlast
      rw [Equiv.swap_apply_right, extendBorderPerm_inl]
      obtain ⟨a', ha'⟩ := hσ.1 ⟨i, hi⟩ le_rfl
      exact ⟨a', by simp [ha']⟩
    · have hne : b.val ≠ r := fun h ↦ hlast (Fin.ext h)
      have hb : b.val < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt) hne
      have hbeq : b = (⟨b.val, hb⟩ : Fin r).castSucc := Fin.ext rfl
      rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl (by simp [hlast]), hbeq,
        extendBorderPerm_inr_castSucc]
      obtain ⟨a', ha'⟩ := hσ.2 ⟨b.val, hb⟩
      exact ⟨a', by simp [ha']⟩

/-- Lemma 4.1: `BorderedPermInvariant i σ` implies that the bottom-right
`r × r` block `(σ.permMatrix 𝕜).toBlocks₂₂` is identically zero. -/
theorem borderedPermInvariant_toBlocks₂₂_zero {i n r : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    {σ : Equiv.Perm (Fin n ⊕ Fin r)} (hσ : BorderedPermInvariant i σ) :
    (σ.permMatrix 𝕜).toBlocks₂₂ = 0 := by
  ext b₁ b₂
  obtain ⟨a', ha'⟩ := hσ.2 b₁
  simp [Matrix.toBlocks₂₂, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    ha']

end PermInvariant

/-! ### Section 3: Permutation Orthogonality, Breakdown Identities, and `\tilde{P}` -/

section AuxIdentities

/-- Block orthogonality identities for any unitary (or permutation) block matrix
`P = fromBlocks P₁₁ P₁₂ P₂₁ 0` with `P₂₂ = 0` (`\label{le:aux}` part (4) and dual identities). -/
theorem perm_block_orthog {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq n] [DecidableEq b] [Semiring 𝕜] [StarRing 𝕜]
    {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜}
    (hPP : P * Pᴴ = 1) (hP' : Pᴴ * P = 1) (hP₂₂ : P.toBlocks₂₂ = 0) :
    P.toBlocks₁₂ᴴ * P.toBlocks₁₁ = 0 ∧
      P.toBlocks₁₁ᴴ * P.toBlocks₁₂ = 0 ∧
      P.toBlocks₁₂ᴴ * P.toBlocks₁₂ = 1 ∧
      P.toBlocks₁₁ * P.toBlocks₁₁ᴴ + P.toBlocks₁₂ * P.toBlocks₁₂ᴴ = 1 ∧
      P.toBlocks₁₁ * P.toBlocks₂₁ᴴ = 0 ∧
      P.toBlocks₂₁ * P.toBlocks₁₁ᴴ = 0 ∧
      P.toBlocks₂₁ * P.toBlocks₂₁ᴴ = 1 ∧
      P.toBlocks₁₁ᴴ * P.toBlocks₁₁ + P.toBlocks₂₁ᴴ * P.toBlocks₂₁ = 1 := by
  have hPeq : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ (0 : Matrix b b 𝕜) := by
    rw [← hP₂₂, Matrix.fromBlocks_toBlocks]
  have h1 := hPP
  have h2 := hP'
  rw [hPeq, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at h1 h2
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at h1 h2
  exact ⟨h2.2.2.1, h2.2.1, h2.2.2.2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1⟩

/-- Lemma 4.2 (`\label{le:aux}`, parts (1)--(3)): for `P = σ.permMatrix 𝕜` with `P₂₂ = 0` and
`L = fromBlocks L₁₁ 0 L₂₁ 1` whose breakdown rows and columns equal identity cross-sections
(i.e. whenever `σ (inl a) = inr b`, row `a` and column `a` of `L₁₁` are `e_a^*`, `e_a` and
column `a` of `L₂₁` is `0`), we have `P₁₂ᴴ * L₁₁ = P₁₂ᴴ`, `L₁₁ * P₁₂ = P₁₂`, and
`L₂₁ * P₁₂ = 0`. (Note: `main.tex` lines 1423--1424 wrote $L_{1,2} P_{1,2} = 0$ as a notation
typo for $L_{2,1} P_{1,2} = 0$.) -/
theorem borderedLU_L_breakdown_identities {n b 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq b] [Semiring 𝕜] [StarRing 𝕜]
    {σ : Equiv.Perm (n ⊕ b)} (hP₂₂ : (σ.permMatrix 𝕜).toBlocks₂₂ = 0)
    {L₁₁ : Matrix n n 𝕜} {L₂₁ : Matrix b n 𝕜}
    (hrow : ∀ (a : n) (j : n) (r : b), σ (Sum.inl a) = Sum.inr r →
      L₁₁ a j = if a = j then 1 else 0)
    (hcol : ∀ (k : n) (a : n) (r : b), σ (Sum.inl a) = Sum.inr r →
      L₁₁ k a = if k = a then 1 else 0)
    (hcol21 : ∀ (r' : b) (a : n) (r : b), σ (Sum.inl a) = Sum.inr r → L₂₁ r' a = 0) :
    (σ.permMatrix 𝕜).toBlocks₁₂ᴴ * L₁₁ = (σ.permMatrix 𝕜).toBlocks₁₂ᴴ ∧
      L₁₁ * (σ.permMatrix 𝕜).toBlocks₁₂ = (σ.permMatrix 𝕜).toBlocks₁₂ ∧
      L₂₁ * (σ.permMatrix 𝕜).toBlocks₁₂ = 0 := by
  rcases subsingleton_or_nontrivial 𝕜 with _ | _
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hidx : ∀ r : b, ∃ a : n, σ.symm (Sum.inr r) = Sum.inl a := by
    intro r
    cases h : σ.symm (Sum.inr r) with
    | inl a => exact ⟨a, rfl⟩
    | inr r' =>
      exfalso
      have h0 : (σ.permMatrix 𝕜) (Sum.inr r') (Sum.inr r) = 0 := by
        simpa [Matrix.toBlocks₂₂] using congrFun (congrFun hP₂₂ r') r
      have h1 : σ (Sum.inr r') = Sum.inr r := by
        calc σ (Sum.inr r') = σ (σ.symm (Sum.inr r)) := by rw [← h]
          _ = Sum.inr r := σ.apply_symm_apply _
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h1] at h0
  have hP₁₂_apply : ∀ (a : n) (r : b) {a₀ : n}, σ.symm (Sum.inr r) = Sum.inl a₀ →
      (σ.permMatrix 𝕜).toBlocks₁₂ a r = if a = a₀ then 1 else 0 := by
    intro a r a₀ ha₀
    have hσa₀ : σ (Sum.inl a₀) = Sum.inr r := by rw [← ha₀, σ.apply_symm_apply]
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    by_cases ha : a = a₀
    · subst ha; simp [hσa₀]
    · have hne : σ (Sum.inl a) ≠ Sum.inr r := fun heq ↦
        ha (Sum.inl.inj (σ.injective (heq.trans hσa₀.symm)))
      simp [ha, hne]
  refine ⟨?_, ?_, ?_⟩
  · ext r j
    obtain ⟨a₀, ha₀⟩ := hidx r
    have hσa₀ : σ (Sum.inl a₀) = Sum.inr r := by rw [← ha₀, σ.apply_symm_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single a₀]
    · simp only [Matrix.conjTranspose_apply, hP₁₂_apply a₀ r ha₀, ↓reduceIte, star_one, one_mul,
        hrow a₀ j r hσa₀, hP₁₂_apply j r ha₀]
      by_cases hj : a₀ = j
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · intro a _ ha
      simp [Matrix.conjTranspose_apply, hP₁₂_apply a r ha₀, ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · ext k r
    obtain ⟨a₀, ha₀⟩ := hidx r
    have hσa₀ : σ (Sum.inl a₀) = Sum.inr r := by rw [← ha₀, σ.apply_symm_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single a₀]
    · simp [hP₁₂_apply a₀ r ha₀, hcol k a₀ r hσa₀, hP₁₂_apply k r ha₀]
    · intro a _ ha
      simp [hP₁₂_apply a r ha₀, ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · ext r' r
    obtain ⟨a₀, ha₀⟩ := hidx r
    have hσa₀ : σ (Sum.inl a₀) = Sum.inr r := by rw [← ha₀, σ.apply_symm_apply]
    rw [Matrix.mul_apply, Finset.sum_eq_single a₀]
    · simp [hP₁₂_apply a₀ r ha₀, hcol21 r' a₀ r hσa₀]
    · intro a _ ha
      simp [hP₁₂_apply a r ha₀, ha]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- The permutation matrix `\widetilde{P}` of Theorem 4.3 that
reorders the augmented border rows back to the bottom:
`\widetilde{P} = [[Y P₁₁ᴴ, Y P₂₁ᴴ], [P₁₂ᴴ, 0]] = fromBlocks Y 0 0 1 * Pᴴ` when `P₂₂ = 0`. -/
def borderedLU_tildeP {n b 𝕜 : Type*} [Fintype n] [Semiring 𝕜] [StarRing 𝕜]
    (Y : Matrix n n 𝕜) (P : Matrix (n ⊕ b) (n ⊕ b) 𝕜) : Matrix (n ⊕ b) (n ⊕ b) 𝕜 :=
  fromBlocks (Y * P.toBlocks₁₁ᴴ) (Y * P.toBlocks₂₁ᴴ) P.toBlocks₁₂ᴴ 0

/-- Expansion of `borderedLU_tildeP` as `fromBlocks Y 0 0 1 * Pᴴ` when `P₂₂ = 0`. -/
theorem borderedLU_tildeP_eq_mul_conjTranspose {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq b] [Semiring 𝕜] [StarRing 𝕜]
    (Y : Matrix n n 𝕜) {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜} (hP₂₂ : P.toBlocks₂₂ = 0) :
    borderedLU_tildeP Y P = fromBlocks Y 0 0 (1 : Matrix b b 𝕜) * Pᴴ := by
  have hPeq : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ (0 : Matrix b b 𝕜) := by
    rw [← hP₂₂, Matrix.fromBlocks_toBlocks]
  rw [hPeq, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply]
  simp [borderedLU_tildeP]

/-- `\widetilde{P}` is unitary whenever `Y` and `P` are unitary and `P₂₂ = 0`. -/
theorem borderedLU_tildeP_mul_conjTranspose {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq n] [DecidableEq b] [Semiring 𝕜] [StarRing 𝕜]
    {Y : Matrix n n 𝕜} {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜}
    (hY : Y * Yᴴ = 1) (hP' : Pᴴ * P = 1) (hP₂₂ : P.toBlocks₂₂ = 0) :
    borderedLU_tildeP Y P * (borderedLU_tildeP Y P)ᴴ = 1 := by
  rw [borderedLU_tildeP_eq_mul_conjTranspose Y hP₂₂, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero,
    conjTranspose_one, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ P, hP', Matrix.one_mul,
    fromBlocks_multiply]
  simp [hY]

/-- Left-multiplying `P` by `\widetilde{P}` yields `fromBlocks Y 0 0 1`. -/
theorem borderedLU_tildeP_mul_P {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq n] [DecidableEq b] [Semiring 𝕜] [StarRing 𝕜]
    (Y : Matrix n n 𝕜) {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜}
    (hP' : Pᴴ * P = 1) (hP₂₂ : P.toBlocks₂₂ = 0) :
    borderedLU_tildeP Y P * P = fromBlocks Y 0 0 (1 : Matrix b b 𝕜) := by
  rw [borderedLU_tildeP_eq_mul_conjTranspose Y hP₂₂, Matrix.mul_assoc, hP', Matrix.mul_one]

/-- Conjugating `L = fromBlocks L₁₁ 0 L₂₁ 1` by `\widetilde{P}` annihilates the off-diagonal
blocks and isolates `\widetilde{L}_{1,1}` (`\label{th:rank AsigmaB}`, lines 1488--1508). -/
theorem borderedLU_tildeP_mul_L_mul_tildeP_conjTranspose {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq n] [DecidableEq b] [Semiring 𝕜] [StarRing 𝕜]
    (Y : Matrix n n 𝕜) {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜}
    (hPP : P * Pᴴ = 1) (hP' : Pᴴ * P = 1) (hP₂₂ : P.toBlocks₂₂ = 0)
    {L₁₁ : Matrix n n 𝕜} {L₂₁ : Matrix b n 𝕜}
    (hL₁ : P.toBlocks₁₂ᴴ * L₁₁ = P.toBlocks₁₂ᴴ)
    (hL₂ : L₁₁ * P.toBlocks₁₂ = P.toBlocks₁₂)
    (hL₃ : L₂₁ * P.toBlocks₁₂ = 0) :
    let L := fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜)
    let Ltilde := Y * (P.toBlocks₁₁ᴴ * L₁₁ * P.toBlocks₁₁ + P.toBlocks₂₁ᴴ * L₂₁ * P.toBlocks₁₁ +
      P.toBlocks₂₁ᴴ * P.toBlocks₂₁) * Yᴴ
    borderedLU_tildeP Y P * L * (borderedLU_tildeP Y P)ᴴ = fromBlocks Ltilde 0 0 1 := by
  intro L Ltilde
  obtain ⟨h12_11, h11_12, h12_12, _, _, _, _, _⟩ := perm_block_orthog hPP hP' hP₂₂
  let P₁₁ := P.toBlocks₁₁
  let P₁₂ := P.toBlocks₁₂
  let P₂₁ := P.toBlocks₂₁
  have hPeq : P = fromBlocks P₁₁ P₁₂ P₂₁ (0 : Matrix b b 𝕜) := by
    rw [← hP₂₂, Matrix.fromBlocks_toBlocks]
  have hmid : Pᴴ * L * P =
      fromBlocks (P₁₁ᴴ * L₁₁ * P₁₁ + P₂₁ᴴ * L₂₁ * P₁₁ + P₂₁ᴴ * P₂₁) 0 0 (1 : Matrix b b 𝕜) := by
    calc Pᴴ * L * P
        = (fromBlocks P₁₁ P₁₂ P₂₁ (0 : Matrix b b 𝕜))ᴴ * L *
            fromBlocks P₁₁ P₁₂ P₂₁ (0 : Matrix b b 𝕜) := by rw [← hPeq]
      _ = fromBlocks (P₁₁ᴴ * L₁₁ + P₂₁ᴴ * L₂₁) P₂₁ᴴ (P₁₂ᴴ * L₁₁) 0 *
            fromBlocks P₁₁ P₁₂ P₂₁ (0 : Matrix b b 𝕜) := by
          rw [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply]
          simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
      _ = fromBlocks (P₁₁ᴴ * L₁₁ * P₁₁ + P₂₁ᴴ * L₂₁ * P₁₁ + P₂₁ᴴ * P₂₁) 0 0 1 := by
          rw [fromBlocks_multiply]
          congr 1
          · simp only [Matrix.add_mul, Matrix.mul_assoc, add_assoc]
          · rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hL₂, hL₃, h11_12,
              Matrix.mul_zero, add_zero, add_zero]
          · simp only [Matrix.zero_mul, add_zero]
            rw [hL₁, h12_11]
          · simp only [Matrix.zero_mul, add_zero]
            rw [hL₁, h12_12]
  have hPt_conj : (fromBlocks Y 0 0 (1 : Matrix b b 𝕜) * Pᴴ)ᴴ =
      P * fromBlocks Yᴴ 0 0 (1 : Matrix b b 𝕜) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, fromBlocks_conjTranspose]
    simp only [conjTranspose_zero, conjTranspose_one]
  rw [borderedLU_tildeP_eq_mul_conjTranspose Y hP₂₂, hPt_conj]
  calc (fromBlocks Y 0 0 (1 : Matrix b b 𝕜) * Pᴴ) * L *
        (P * fromBlocks Yᴴ 0 0 (1 : Matrix b b 𝕜))
      = fromBlocks Y 0 0 (1 : Matrix b b 𝕜) * (Pᴴ * L * P) *
          fromBlocks Yᴴ 0 0 (1 : Matrix b b 𝕜) := by
        simp only [Matrix.mul_assoc]
    _ = fromBlocks Ltilde 0 0 1 := by
        rw [hmid, fromBlocks_multiply, fromBlocks_multiply]
        simp [Ltilde, P₁₁, P₂₁, Matrix.mul_assoc]

/-- Left-multiplying the block-diagonal upper factor `U = fromBlocks U₁₁ 0 0 (α • 1)` by
`\widetilde{P}` (`\label{th:rank AsigmaB}`, line 1511). -/
theorem borderedLU_tildeP_mul_U {n m b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq b] [CommRing 𝕜] [StarRing 𝕜]
    (Y : Matrix n n 𝕜) (P : Matrix (n ⊕ b) (n ⊕ b) 𝕜)
    (U₁₁ : Matrix n m 𝕜) (α : 𝕜) :
    borderedLU_tildeP Y P *
        fromBlocks U₁₁ (0 : Matrix n b 𝕜) (0 : Matrix b m 𝕜) (α • (1 : Matrix b b 𝕜)) =
      fromBlocks (Y * P.toBlocks₁₁ᴴ * U₁₁) (α • (Y * P.toBlocks₂₁ᴴ))
        (P.toBlocks₁₂ᴴ * U₁₁) 0 := by
  rw [borderedLU_tildeP, fromBlocks_multiply]
  simp [Matrix.mul_assoc, Matrix.mul_smul]

end AuxIdentities

/-! ### Section 4: Rank Detection (Theorem 4.3) and Pencil Specialization -/

section RankDetection

/-- Reordered factorization in Theorem 4.3: multiplying
`P * fromBlocks A W Vᴴ 0 * Q = L * U` on the left by `\widetilde{P}` yields the decoupled
block factorization `\widetilde{P} P [A, W; Vᴴ, 0] Q = [Ltilde, 0; 0, 1] [Y P₁₁ᴴ U₁₁, α Y P₂₁ᴴ;
P₁₂ᴴ U₁₁, 0]` with `IsUnit Ltilde` and `Y * A * Qtilde = Ltilde * (Y * P₁₁ᴴ * U₁₁)`. -/
theorem borderedLU_tilde_decomp {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq n] [DecidableEq b] [CommRing 𝕜] [StarRing 𝕜]
    (Y : Matrix n n 𝕜) {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜} {Qtilde : Matrix n n 𝕜}
    {A : Matrix n n 𝕜} {W V : Matrix n b 𝕜}
    {L₁₁ : Matrix n n 𝕜} {L₂₁ : Matrix b n 𝕜} {U₁₁ : Matrix n n 𝕜} {α : 𝕜}
    (hY : Y * Yᴴ = 1) (hY' : Yᴴ * Y = 1) (hP : P * Pᴴ = 1) (hP' : Pᴴ * P = 1)
    (hP₂₂ : P.toBlocks₂₂ = 0)
    (hL₁₁ : IsUnit L₁₁)
    (hL₁ : P.toBlocks₁₂ᴴ * L₁₁ = P.toBlocks₁₂ᴴ)
    (hL₂ : L₁₁ * P.toBlocks₁₂ = P.toBlocks₁₂)
    (hL₃ : L₂₁ * P.toBlocks₁₂ = 0)
    (hfac : P * fromBlocks A W Vᴴ 0 * fromBlocks Qtilde 0 0 (1 : Matrix b b 𝕜) =
      fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜) *
        fromBlocks U₁₁ 0 0 (α • (1 : Matrix b b 𝕜))) :
    let Ptilde := borderedLU_tildeP Y P
    let Ltilde := Y * (P.toBlocks₁₁ᴴ * L₁₁ * P.toBlocks₁₁ + P.toBlocks₂₁ᴴ * L₂₁ * P.toBlocks₁₁ +
      P.toBlocks₂₁ᴴ * P.toBlocks₂₁) * Yᴴ
    Ptilde * P * fromBlocks A W Vᴴ 0 * fromBlocks Qtilde 0 0 (1 : Matrix b b 𝕜) =
        fromBlocks Ltilde 0 0 (1 : Matrix b b 𝕜) *
          fromBlocks (Y * P.toBlocks₁₁ᴴ * U₁₁) (α • (Y * P.toBlocks₂₁ᴴ))
            (P.toBlocks₁₂ᴴ * U₁₁) 0 ∧
      IsUnit Ltilde ∧
      Y * A * Qtilde = Ltilde * (Y * P.toBlocks₁₁ᴴ * U₁₁) := by
  intro Ptilde Ltilde
  have hPtilde_mul : Ptilde * Ptildeᴴ = 1 :=
    borderedLU_tildeP_mul_conjTranspose hY hP' hP₂₂
  have hPtilde_orth : Ptildeᴴ * Ptilde = 1 := by
    have hPt_eq : Ptilde = fromBlocks Y 0 0 (1 : Matrix b b 𝕜) * Pᴴ :=
      borderedLU_tildeP_eq_mul_conjTranspose Y hP₂₂
    have hPt_conj : Ptildeᴴ = P * fromBlocks Yᴴ 0 0 (1 : Matrix b b 𝕜) := by
      rw [hPt_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        fromBlocks_conjTranspose]
      simp only [conjTranspose_zero, conjTranspose_one]
    rw [hPt_conj, hPt_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (fromBlocks Yᴴ 0 0 1),
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, hY']
    rw [fromBlocks_one, Matrix.one_mul, hP]
  have hL_conj := borderedLU_tildeP_mul_L_mul_tildeP_conjTranspose Y hP hP' hP₂₂ hL₁ hL₂ hL₃
  have hU_mul := borderedLU_tildeP_mul_U Y P U₁₁ α
  have hmain : Ptilde * P * fromBlocks A W Vᴴ 0 * fromBlocks Qtilde 0 0 (1 : Matrix b b 𝕜) =
      fromBlocks Ltilde 0 0 (1 : Matrix b b 𝕜) *
        fromBlocks (Y * P.toBlocks₁₁ᴴ * U₁₁) (α • (Y * P.toBlocks₂₁ᴴ))
          (P.toBlocks₁₂ᴴ * U₁₁) 0 := by
    calc Ptilde * P * fromBlocks A W Vᴴ 0 * fromBlocks Qtilde 0 0 (1 : Matrix b b 𝕜)
        = Ptilde * (P * fromBlocks A W Vᴴ 0 * fromBlocks Qtilde 0 0 (1 : Matrix b b 𝕜)) := by
          simp only [Matrix.mul_assoc]
      _ = Ptilde * fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜) * ((Ptildeᴴ * Ptilde) *
            fromBlocks U₁₁ 0 0 (α • (1 : Matrix b b 𝕜))) := by
          rw [hfac, hPtilde_orth, Matrix.one_mul, Matrix.mul_assoc]
      _ = (Ptilde * fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜) * Ptildeᴴ) *
            (Ptilde * fromBlocks U₁₁ 0 0 (α • (1 : Matrix b b 𝕜))) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL_conj, hU_mul]
  have hLtilde_unit : IsUnit Ltilde := by
    have hL_unit : IsUnit (fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜)) :=
      Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hL₁₁, isUnit_one⟩
    have hPt : IsUnit Ptilde := ⟨⟨Ptilde, Ptildeᴴ, hPtilde_mul, hPtilde_orth⟩, rfl⟩
    have hPth : IsUnit Ptildeᴴ := ⟨⟨Ptildeᴴ, Ptilde, hPtilde_orth, hPtilde_mul⟩, rfl⟩
    have hprod : IsUnit (fromBlocks Ltilde 0 0 (1 : Matrix b b 𝕜)) := by
      rw [← hL_conj]; exact (hPt.mul hL_unit).mul hPth
    exact (Matrix.isUnit_fromBlocks_zero₂₁.mp hprod).1
  have h11 : Y * A * Qtilde = Ltilde * (Y * P.toBlocks₁₁ᴴ * U₁₁) := by
    have hleft : Ptilde * P * fromBlocks A W Vᴴ 0 * fromBlocks Qtilde 0 0 (1 : Matrix b b 𝕜) =
        fromBlocks (Y * A * Qtilde) (Y * W) (Vᴴ * Qtilde) 0 := by
      rw [borderedLU_tildeP_mul_P Y hP' hP₂₂, fromBlocks_multiply, fromBlocks_multiply]
      simp [Matrix.mul_assoc]
    have hright := hmain
    rw [hleft, fromBlocks_multiply] at hright
    simpa using (fromBlocks_inj.mp hright).1
  exact ⟨hmain, hLtilde_unit, h11⟩

/-- Existence of a row permutation `Y` rendering `Y * P₁₁ᴴ * U₁₁` upper triangular when `U₁₁` is
upper triangular and `P = σ.permMatrix 𝕜` with `P₂₂ = 0` (`\label{th:rank AsigmaB}`, line 1521). -/
theorem borderedLU_exists_perm_upperTriangular {n b : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {σ : Equiv.Perm (Fin n ⊕ Fin b)} (_hP₂₂ : (σ.permMatrix 𝕜).toBlocks₂₂ = 0)
    {U₁₁ : Matrix (Fin n) (Fin n) 𝕜} (hU₁₁ : U₁₁.IsUpperTriangular) :
    ∃ τ : Equiv.Perm (Fin n),
      ((τ.permMatrix 𝕜) * (σ.permMatrix 𝕜).toBlocks₁₁ᴴ * U₁₁).IsUpperTriangular := by
  classical
  let f : Fin n → Option (Fin n) := fun j ↦
    match σ (Sum.inl j) with | Sum.inl k => some k | Sum.inr _ => none
  let S := Finset.univ.filter (fun j : Fin n ↦ (f j).isSome)
  let T := Finset.univ.filter (fun k : Fin n ↦ ∃ j : Fin n, f j = some k)
  have hf_eq : ∀ j k : Fin n, f j = some k ↔ σ (Sum.inl j) = Sum.inl k := fun j k ↦ by
    dsimp [f]; cases σ (Sum.inl j) <;> simp
  have hf_inj : Set.InjOn (fun j ↦ (f j).getD j) S := by
    intro j₁ hj₁ j₂ hj₂ heq
    obtain ⟨k₁, hk₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj₁).2
    obtain ⟨k₂, hk₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj₂).2
    have hk_eq : k₁ = k₂ := by simpa [hk₁, hk₂] using heq
    exact Sum.inl.inj (σ.injective (by rw [(hf_eq j₁ k₁).mp hk₁, (hf_eq j₂ k₂).mp hk₂, hk_eq]))
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun j _ ↦ (f j).getD j) (fun j hj ↦ ?_) hf_inj (fun k hk ↦ ?_)
    · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
      simpa [T, hk] using ⟨j, hk⟩
    · obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hk).2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [hj]⟩, by simp [hj]⟩
  have hcomp_card : Fintype.card {j : Fin n // j ∉ S} = Fintype.card {k : Fin n // k ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hcard]
  have e_comp : {j : Fin n // j ∉ S} ≃ {k : Fin n // k ∉ T} := Fintype.equivOfCardEq hcomp_card
  let toFun : Fin n → Fin n := fun j ↦
    if hj : j ∈ S then (f j).get (Finset.mem_filter.mp hj).2 else (e_comp ⟨j, hj⟩).1
  have htoFun_S : ∀ j ∈ S, ∀ k, f j = some k → toFun j = k := fun j hj k hk ↦ by
    simp only [toFun, hj, ↓reduceDIte]
    exact Option.some.inj ((Option.some_get (Finset.mem_filter.mp hj).2).trans hk)
  have htoFun_inj : Function.Injective toFun := by
    intro j₁ j₂ heq
    by_cases h1 : j₁ ∈ S <;> by_cases h2 : j₂ ∈ S
    · obtain ⟨k₁, hk₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp h1).2
      obtain ⟨k₂, hk₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp h2).2
      rw [htoFun_S j₁ h1 k₁ hk₁, htoFun_S j₂ h2 k₂ hk₂] at heq; subst heq
      exact Sum.inl.inj (σ.injective (((hf_eq j₁ k₁).mp hk₁).trans ((hf_eq j₂ k₁).mp hk₂).symm))
    · obtain ⟨k₁, hk₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp h1).2
      rw [htoFun_S j₁ h1 k₁ hk₁] at heq; simp only [toFun, h2, ↓reduceDIte] at heq
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, ⟨j₁, hk₁⟩⟩ : k₁ ∈ T)
        (by rw [heq]; exact (e_comp ⟨j₂, h2⟩).2)
    · obtain ⟨k₂, hk₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp h2).2
      rw [htoFun_S j₂ h2 k₂ hk₂] at heq; simp only [toFun, h1, ↓reduceDIte] at heq
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, ⟨j₂, hk₂⟩⟩ : k₂ ∈ T)
        (by rw [← heq]; exact (e_comp ⟨j₁, h1⟩).2)
    · simp only [toFun, h1, h2, ↓reduceDIte] at heq
      exact congrArg Subtype.val (e_comp.injective (Subtype.ext heq))
  let τ : Equiv.Perm (Fin n) := Equiv.ofBijective toFun
    ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨htoFun_inj, rfl⟩)
  refine ⟨τ, fun i j hij ↦ ?_⟩
  have hij' : j < i := hij
  rw [Matrix.mul_apply]
  have hrow : ∀ c : Fin n, ((τ.permMatrix 𝕜) * (σ.permMatrix 𝕜).toBlocks₁₁ᴴ) i c =
      if i ∈ S ∧ i = c then 1 else 0 := by
    intro c
    have hτi : ((τ.permMatrix 𝕜) * (σ.permMatrix 𝕜).toBlocks₁₁ᴴ) i c =
        (σ.permMatrix 𝕜).toBlocks₁₁ᴴ (τ i) c := by
      simp [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [hτi]
    by_cases hiS : i ∈ S
    · obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hiS).2
      have hto : τ i = k₀ := htoFun_S i hiS k₀ hk₀
      have hσi : σ (Sum.inl i) = Sum.inl (τ i) := by
        rw [hto]; exact (hf_eq i k₀).mp hk₀
      have hP11 : (σ.permMatrix 𝕜).toBlocks₁₁ᴴ (τ i) c = if i = c then 1 else 0 := by
        simp only [Matrix.conjTranspose_apply, Matrix.toBlocks₁₁, Matrix.of_apply,
          Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
          Option.some.injEq]
        by_cases hic : i = c
        · subst hic; simp [hσi]
        · have hne : σ (Sum.inl c) ≠ Sum.inl (τ i) := fun heq ↦
            hic (Sum.inl.inj (σ.injective (hσi.trans heq.symm)))
          simp [hne, hic]
      rw [hP11]; simp [hiS]
    · have hτ_notT : τ i ∉ T := by dsimp [τ]; simp [toFun, hiS, (e_comp ⟨i, hiS⟩).2]
      have hP11_0 : (σ.permMatrix 𝕜).toBlocks₁₁ᴴ (τ i) c = 0 := by
        simp only [Matrix.conjTranspose_apply, Matrix.toBlocks₁₁, Matrix.of_apply,
          Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
          Option.some.injEq]
        have hne : σ (Sum.inl c) ≠ Sum.inl (τ i) := fun heq ↦
          hτ_notT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨c, (hf_eq c (τ i)).mpr heq⟩⟩)
        simp [hne]
      rw [hP11_0]; simp [hiS]
  simp only [hrow]
  by_cases hiS : i ∈ S <;> simp [hiS, hU₁₁ hij']

/-- Theorem 4.3: in the bordered LU factorization
`P * fromBlocks A W Vᴴ 0 * Q = L * U` with `P, Qtilde` permutations (`P₂₂ = 0`), `L` unit lower
triangular satisfying Lemma 4.2's breakdown conditions, and `U = fromBlocks U₁₁ 0 0 (α • 1)`
with `IsUnit U₁₁` and `α ≠ 0`, we have `A.rank = P₁₁.rank = Fintype.card n - Fintype.card b`,
so the border width `Fintype.card b` equals `Fintype.card n - A.rank`. -/
theorem borderedLU_rank_eq {n b 𝕜 : Type*} [Fintype n] [Fintype b]
    [DecidableEq n] [DecidableEq b] [Field 𝕜] [StarRing 𝕜]
    {P : Matrix (n ⊕ b) (n ⊕ b) 𝕜} {Qtilde : Matrix n n 𝕜}
    {A : Matrix n n 𝕜} {W V : Matrix n b 𝕜}
    {L₁₁ : Matrix n n 𝕜} {L₂₁ : Matrix b n 𝕜} {U₁₁ : Matrix n n 𝕜} {α : 𝕜}
    (hP : P * Pᴴ = 1) (hP' : Pᴴ * P = 1) (hP₂₂ : P.toBlocks₂₂ = 0)
    (hQ : IsUnit Qtilde) (hL₁₁ : IsUnit L₁₁) (hU₁₁ : IsUnit U₁₁)
    (hL₁ : P.toBlocks₁₂ᴴ * L₁₁ = P.toBlocks₁₂ᴴ)
    (hL₂ : L₁₁ * P.toBlocks₁₂ = P.toBlocks₁₂)
    (hL₃ : L₂₁ * P.toBlocks₁₂ = 0)
    (hfac : P * fromBlocks A W Vᴴ 0 * fromBlocks Qtilde 0 0 (1 : Matrix b b 𝕜) =
      fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜) *
        fromBlocks U₁₁ 0 0 (α • (1 : Matrix b b 𝕜))) :
    A.rank = P.toBlocks₁₁.rank ∧
      P.toBlocks₁₁.rank = Fintype.card n - Fintype.card b ∧
      Fintype.card b = Fintype.card n - A.rank := by
  let Ltilde := (1 : Matrix n n 𝕜) * (P.toBlocks₁₁ᴴ * L₁₁ * P.toBlocks₁₁ +
    P.toBlocks₂₁ᴴ * L₂₁ * P.toBlocks₁₁ + P.toBlocks₂₁ᴴ * P.toBlocks₂₁) * (1 : Matrix n n 𝕜)ᴴ
  obtain ⟨_, hLtilde_unit, h11⟩ :=
    borderedLU_tilde_decomp (1 : Matrix n n 𝕜) (by simp) (by simp) hP hP' hP₂₂ hL₁₁ hL₁ hL₂ hL₃
      hfac
  change IsUnit Ltilde at hLtilde_unit
  change (1 : Matrix n n 𝕜) * A * Qtilde =
    Ltilde * ((1 : Matrix n n 𝕜) * P.toBlocks₁₁ᴴ * U₁₁) at h11
  simp only [Matrix.one_mul] at h11
  have hLtilde_det : IsUnit Ltilde.det := (Matrix.isUnit_iff_isUnit_det Ltilde).mp hLtilde_unit
  have hU_det : IsUnit U₁₁.det := (Matrix.isUnit_iff_isUnit_det U₁₁).mp hU₁₁
  have hQ_det : IsUnit Qtilde.det := (Matrix.isUnit_iff_isUnit_det Qtilde).mp hQ
  have hA_eq_P₁₁H : A.rank = P.toBlocks₁₁ᴴ.rank := by
    calc A.rank
        = (A * Qtilde).rank := (Matrix.rank_mul_eq_left_of_isUnit_det Qtilde A hQ_det).symm
      _ = (Ltilde * (P.toBlocks₁₁ᴴ * U₁₁)).rank := by rw [h11]
      _ = (P.toBlocks₁₁ᴴ * U₁₁).rank :=
          Matrix.rank_mul_eq_right_of_isUnit_det Ltilde (P.toBlocks₁₁ᴴ * U₁₁) hLtilde_det
      _ = P.toBlocks₁₁ᴴ.rank := Matrix.rank_mul_eq_left_of_isUnit_det U₁₁ P.toBlocks₁₁ᴴ hU_det
  have hP₁₁_conj : P.toBlocks₁₁ᴴ.rank = P.toBlocks₁₁.rank := Matrix.rank_conjTranspose_of_field _
  have hA_eq : A.rank = P.toBlocks₁₁.rank := hA_eq_P₁₁H.trans hP₁₁_conj
  obtain ⟨_, h11_12, h12_12, h11_sum, _, _, _, _⟩ := perm_block_orthog hP hP' hP₂₂
  have hsplit := Matrix.rank_add_rank_add_card_eq
    (0 : Matrix n n 𝕜) P.toBlocks₁₁ᴴ P.toBlocks₁₂ P.toBlocks₁₂ᴴ
    (0 : Matrix n n 𝕜) P.toBlocks₁₁
    (by rw [Matrix.mul_zero]) h12_12 h11_12 (by rw [Matrix.mul_zero])
    (by rw [Matrix.mul_zero, add_zero, add_comm, h11_sum])
  have h0_rank : (0 : Matrix n n 𝕜).rank = 0 := Matrix.rank_zero
  rw [h0_rank, zero_add, hP₁₁_conj] at hsplit
  refine ⟨hA_eq, by omega, by omega⟩

/-- Specialization of Theorem 4.3 to a matrix pencil `evalPencil A B σ`
with unit lower-triangular `L₁₁` over an ordered index type `n`. -/
theorem borderedLU_evalPencil_rank {n b 𝕜 : Type*} [Fintype n] [LinearOrder n]
    [Fintype b] [DecidableEq b] [Field 𝕜] [StarRing 𝕜]
    (A B : Matrix n n 𝕜) (σ : 𝕜)
    {σP : Equiv.Perm (n ⊕ b)} {σQ : Equiv.Perm n} {W V : Matrix n b 𝕜}
    {L₁₁ : Matrix n n 𝕜} {L₂₁ : Matrix b n 𝕜} {U₁₁ : Matrix n n 𝕜} {α : 𝕜}
    (hP₂₂ : (σP.permMatrix 𝕜).toBlocks₂₂ = 0)
    (hL₁₁ : L₁₁.IsUnitLowerTriangular) (hU₁₁ : IsUnit U₁₁)
    (hL₁ : (σP.permMatrix 𝕜).toBlocks₁₂ᴴ * L₁₁ = (σP.permMatrix 𝕜).toBlocks₁₂ᴴ)
    (hL₂ : L₁₁ * (σP.permMatrix 𝕜).toBlocks₁₂ = (σP.permMatrix 𝕜).toBlocks₁₂)
    (hL₃ : L₂₁ * (σP.permMatrix 𝕜).toBlocks₁₂ = 0)
    (hfac : σP.permMatrix 𝕜 * fromBlocks (evalPencil A B σ) W Vᴴ 0 *
        fromBlocks (σQ.permMatrix 𝕜) 0 0 (1 : Matrix b b 𝕜) =
      fromBlocks L₁₁ 0 L₂₁ (1 : Matrix b b 𝕜) *
        fromBlocks U₁₁ 0 0 (α • (1 : Matrix b b 𝕜))) :
    (evalPencil A B σ).rank = (σP.permMatrix 𝕜).toBlocks₁₁.rank ∧
      (σP.permMatrix 𝕜).toBlocks₁₁.rank = Fintype.card n - Fintype.card b ∧
      Fintype.card b = Fintype.card n - (evalPencil A B σ).rank := by
  have hP : σP.permMatrix 𝕜 * (σP.permMatrix 𝕜)ᴴ = 1 := by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]
  have hP' : (σP.permMatrix 𝕜)ᴴ * σP.permMatrix 𝕜 = 1 := by
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  have hQ : IsUnit (σQ.permMatrix 𝕜) :=
    ⟨⟨σQ.permMatrix 𝕜, (σQ.permMatrix 𝕜)ᴴ,
      by rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one],
      by rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
        Matrix.permMatrix_one]⟩, rfl⟩
  have hL₁₁_det : L₁₁.det = 1 := Matrix.det_of_isUnitLowerTriangular hL₁₁
  have hL₁₁_unit : IsUnit L₁₁ := by
    rw [Matrix.isUnit_iff_isUnit_det, hL₁₁_det]
    exact isUnit_one
  exact borderedLU_rank_eq (P := σP.permMatrix 𝕜) (Qtilde := σQ.permMatrix 𝕜)
    (A := evalPencil A B σ) hP hP' hP₂₂ hQ hL₁₁_unit hU₁₁ hL₁ hL₂ hL₃ hfac

end RankDetection

end Papers.arxiv_2411_02895
