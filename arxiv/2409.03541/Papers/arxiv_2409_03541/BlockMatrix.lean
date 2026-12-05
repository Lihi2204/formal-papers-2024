module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Inaki Esnaola,
   "Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise",
   arXiv:2409.03541 (v1), https://arxiv.org/abs/2409.03541. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Matrix Determinants, Inverses, and Positive-Definite Schur Complements

Formalization of Lemmas 3.1–3.6 in Section 3 ("Proof of Submodularity") of George Crowley and Iñaki
Esnaola, *Submodularity of Mutual Information for Multivariate Gaussian Sources with Additive Noise*
(`arXiv:2409.03541v1`), based on G. A. F. Seber, *A Matrix Handbook for Statisticians* (2007):

1. **Block matrix determinant factorizations (Lemma 3.1)**:
   Schur-complement determinant formulas for `Matrix.fromBlocks A B C D` when $A$ or $D$ is
   invertible (`det_fromBlocks_of_isUnit₁₁`, `det_fromBlocks_of_isUnit₂₂`,
   `det_fromBlocks_schur₁₁_eq_schur₂₂`).
2. **Symmetric block matrix inversion (Lemma 3.2)**:
   outer-product rank-$\gamma$ update decomposition of `(Matrix.fromBlocks A B Bᵀ D)⁻¹` when the
   block matrix and its top-left pivot $A$ are invertible (`inv_fromBlocks_symm_eq_add_outer`) and
   for positive-definite symmetric block matrices (`posDef_inv_fromBlocks_symm_eq_add_outer`),
   together with a `Fin 1 ⊕ Fin 1` counterexample showing that invertibility of $M$ alone without
   invertibility of $A$ does not suffice (`exists_isUnit_fromBlocks_symm_not_inv_eq_add_outer`).
3. **Congruence preservation of positive semidefiniteness (Lemma 3.3)**:
   for $M \succ 0$ (or $M \succeq 0$) and any $p \times n$ matrix $C$ of rank $q \le p$,
   $C M C^\top \succeq 0$ (`posSemidef_mul_mul_transpose_of_posDef`,
   `posSemidef_mul_mul_transpose_of_posSemidef`).
4. **Schur-complement characterizations of positive definiteness (Lemma 3.4)**:
   for a symmetric block matrix $M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$,
   $M \succ 0 \iff A \succ 0 \land D - B^\top A^{-1} B \succ 0$ (`posDef_fromBlocks_iff_schur₁₁`)
   and $M \succ 0 \iff D \succ 0 \land A - B D^{-1} B^\top \succ 0$
   (`posDef_fromBlocks_iff_schur₂₂`), together with a `Fin 1 ⊕ Fin 1` counterexample refuting the
   mixed typographic expression $D - B D^{-1} B^\top \succ 0$ in `main.tex:194`
   (`exists_posDef_fromBlocks_counterexample_lemma4_literal`).
5. **Determinant superadditivity for positive-semidefinite matrices (Lemma 3.5)**:
   $\det(A + B) \ge \det(A) + \det(B)$ for all $n \ge 1$ and $A, B \succeq 0$
   (`det_add_ge_add_det_of_posSemidef`), the equality characterization
   $\det(A + B) = \det(A) + \det(B) \iff \det(A + B) = 0 \lor A = 0 \lor B = 0$ for $n \ge 2$
   (`det_add_eq_add_det_iff_of_posSemidef`), and the $n = 1$ boundary witness where equality holds
   for all $1 \times 1$ matrices (`exists_posDef_fin_one_det_add_eq_add_det`).
6. **General block matrix inversion around the bottom-right pivot (Lemma 3.6)**:
   explicit block inverse of `Matrix.fromBlocks A B C D` in terms of
   $M_{A \cdot D} = A - B D^{-1} C$ when $M$ and $D$ are nonsingular (`inv_fromBlocks_of_isUnit₂₂`).

## Main declarations

* `Papers.arxiv_2409_03541.det_fromBlocks_of_isUnit₁₁`,
  `Papers.arxiv_2409_03541.det_fromBlocks_of_isUnit₂₂`,
  `Papers.arxiv_2409_03541.det_fromBlocks_schur₁₁_eq_schur₂₂`:
  Lemma 3.1.
* `Papers.arxiv_2409_03541.inv_fromBlocks_symm_eq_add_outer`,
  `Papers.arxiv_2409_03541.posDef_inv_fromBlocks_symm_eq_add_outer`,
  `Papers.arxiv_2409_03541.transpose_fromRows_neg_inv_mul`,
  `Papers.arxiv_2409_03541.exists_isUnit_fromBlocks_symm_not_inv_eq_add_outer`: Lemma 3.2.
* `Papers.arxiv_2409_03541.posSemidef_mul_mul_transpose_of_posDef`,
  `Papers.arxiv_2409_03541.posSemidef_mul_mul_transpose_of_posSemidef`: Lemma 3.3.
* `Papers.arxiv_2409_03541.posDef_fromBlocks_iff_schur₁₁`,
  `Papers.arxiv_2409_03541.posDef_fromBlocks_iff_schur₂₂`,
  `Papers.arxiv_2409_03541.exists_posDef_fromBlocks_counterexample_lemma4_literal`: Lemma 3.4.
* `Papers.arxiv_2409_03541.det_add_ge_add_det_of_posSemidef`,
  `Papers.arxiv_2409_03541.det_add_eq_add_det_iff_of_posSemidef`,
  `Papers.arxiv_2409_03541.exists_posDef_fin_one_det_add_eq_add_det`: Lemma 3.5.
* `Papers.arxiv_2409_03541.schurComplement₂₂`,
  `Papers.arxiv_2409_03541.schurComplement₂₂_def`,
  `Papers.arxiv_2409_03541.inv_fromBlocks_of_isUnit₂₂`: Lemma 3.6.

## Source correspondence

* Section 3, Lemma 3.1 (`main.tex:148-163`): `det_fromBlocks_of_isUnit₁₁`,
  `det_fromBlocks_of_isUnit₂₂`, `det_fromBlocks_schur₁₁_eq_schur₂₂`.
* Section 3, Lemma 3.2 (`main.tex:165-181`, and `main.tex:333-358`):
  `inv_fromBlocks_symm_eq_add_outer`, `posDef_inv_fromBlocks_symm_eq_add_outer`,
  `transpose_fromRows_neg_inv_mul`, `exists_isUnit_fromBlocks_symm_not_inv_eq_add_outer`.
* Section 3, Lemma 3.3 (`main.tex:183-188`):
  `posSemidef_mul_mul_transpose_of_posDef`, `posSemidef_mul_mul_transpose_of_posSemidef`.
* Section 3, Lemma 3.4 (`main.tex:190-197`, applied at `main.tex:373` and
  `main.tex:468-469`): `posDef_fromBlocks_iff_schur₁₁`, `posDef_fromBlocks_iff_schur₂₂`,
  `exists_posDef_fromBlocks_counterexample_lemma4_literal`.
* Section 3, Lemma 3.5 (`main.tex:200-207`, applied at `main.tex:423-429`):
  `det_add_ge_add_det_of_posSemidef`, `det_add_eq_add_det_iff_of_posSemidef`,
  `exists_posDef_fin_one_det_add_eq_add_det`.
* Section 3, Lemma 3.6 (`main.tex:209-216`, applied at `main.tex:458-466`):
  `schurComplement₂₂`, `schurComplement₂₂_def`, `inv_fromBlocks_of_isUnit₂₂`.

## Formalization notes

* **Lemma 3.2 (`main.tex:165-181`)**: the stated hypotheses require only that
  $M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$ be invertible, omitting the hypothesis
  from Seber (2007, 14.10(a, iv)) that the top-left pivot block $A$ is also invertible (which holds
  automatically when $M \succ 0$ at `main.tex:331`). The counterexample
  $M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ is symmetric and invertible while $A = 0$ is
  singular (`exists_isUnit_fromBlocks_symm_not_inv_eq_add_outer`).
* **Lemma 3.4(a) (`main.tex:194`)**: the printed Schur-complement condition reads
  $D - B D^{-1} B^\top \succ 0$, conflating the two Seber (2007, 14.26(a)) conditions
  $D - B^\top A^{-1} B \succ 0$ (used at `main.tex:373`) and $A - B D^{-1} B^\top \succ 0$ (used
  at `main.tex:468-469`). Even when $A$ and $D$ have the same dimension ($1 \times 1$),
  $M = \begin{pmatrix} 10 & 2 \\ 2 & 1 \end{pmatrix} \succ 0$ has $A = (10) \succ 0$ and
  $D - B D^{-1} B^\top = (-3) \not\succ 0$
  (`exists_posDef_fromBlocks_counterexample_lemma4_literal`).
* **Lemma 3.5(c) (`main.tex:200-207`)**: the equality characterization
  "with equality if and only if $A + B$ is singular or $A = 0$ or $B = 0$" from Seber (2007,
  10.59(c)) requires matrix order $n \ge 2$; for $1 \times 1$ matrices ($n = 1$),
  $\det(A + B) = \det(A) + \det(B)$ holds identically for all $A, B$, including $A = (1) \succ 0$
  and $B = (1) \succ 0$ (`exists_posDef_fin_one_det_add_eq_add_det`).
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2409_03541

/-! ### Lemma 1: Block matrix determinant factorizations -/

section Lemma1

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- **Block matrix determinant property around the top-left block** (`\label{seber_block_det}`,
`\label{det_property_1}`): if $A$ is invertible, then
$\det\begin{pmatrix} A & B \\ C & D \end{pmatrix} = \det(A)\det(D - C A^{-1} B)$. -/
theorem det_fromBlocks_of_isUnit₁₁ {A : Matrix m m R} (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hA : IsUnit A) :
    (fromBlocks A B C D).det = A.det * (D - C * A⁻¹ * B).det := by
  cases hA.nonempty_invertible
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]

/-- **Block matrix determinant property around the bottom-right block** (`\label{seber_block_det}`,
`\label{det_property_2}`): if $D$ is invertible, then
$\det\begin{pmatrix} A & B \\ C & D \end{pmatrix} = \det(D)\det(A - B D^{-1} C)$. -/
theorem det_fromBlocks_of_isUnit₂₂ (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    {D : Matrix n n R} (hD : IsUnit D) :
    (fromBlocks A B C D).det = D.det * (A - B * D⁻¹ * C).det := by
  cases hD.nonempty_invertible
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]

/-- When both diagonal blocks $A$ and $D$ are invertible, the two Schur-complement determinant
factorizations in Lemma 1 agree (`\label{seber_block_det}`). -/
theorem det_fromBlocks_schur₁₁_eq_schur₂₂ {A : Matrix m m R} (B : Matrix m n R) (C : Matrix n m R)
    {D : Matrix n n R} (hA : IsUnit A) (hD : IsUnit D) :
    A.det * (D - C * A⁻¹ * B).det = D.det * (A - B * D⁻¹ * C).det := by
  rw [← det_fromBlocks_of_isUnit₁₁ B C D hA, det_fromBlocks_of_isUnit₂₂ A B C hD]

end Lemma1

/-! ### Lemma 2 and Lemma 6: Block matrix inversion formulas -/

section SchurComplement₂₂Def

variable {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- The $(2,2)$-pivot Schur complement $M_{A \cdot D} = A - B D^{-1} C$ from Lemma 6
(`\label{lemma_6}`). -/
noncomputable def schurComplement₂₂ (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) : Matrix m m R :=
  A - B * D⁻¹ * C

/-- Definitional formula for `schurComplement₂₂`. -/
theorem schurComplement₂₂_def (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) :
    schurComplement₂₂ A B C D = A - B * D⁻¹ * C := rfl

end SchurComplement₂₂Def

section Lemma2And6

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- **Inverse of a block matrix with nonsingular top-left block**: if `fromBlocks A B C D` and $A$
are invertible, then $D - C A^{-1} B$ is invertible and `(fromBlocks A B C D)⁻¹` is given by the
$(1,1)$-pivot Banachiewicz formula. -/
theorem inv_fromBlocks_of_isUnit₁₁ {A : Matrix m m R} (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) (hM : IsUnit (fromBlocks A B C D)) (hA : IsUnit A) :
    let S := D - C * A⁻¹ * B
    IsUnit S ∧
      (fromBlocks A B C D)⁻¹ =
        fromBlocks (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) (-(A⁻¹ * B * S⁻¹))
          (-(S⁻¹ * C * A⁻¹)) S⁻¹ := by
  dsimp only
  cases hA.nonempty_invertible
  cases hM.nonempty_invertible
  let _ : Invertible (D - C * ⅟A * B) := invertibleOfFromBlocks₁₁Invertible A B C D
  have hS : IsUnit (D - C * A⁻¹ * B) := by
    rw [← invOf_eq_nonsing_inv]
    exact isUnit_of_invertible (D - C * ⅟A * B)
  refine ⟨hS, ?_⟩
  have hinv := invOf_fromBlocks₁₁_eq A B C D
  simpa only [invOf_eq_nonsing_inv] using hinv

/-- **Symmetric block matrix inversion in outer-product form** (`\label{lemma_2}`): if
$M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$ and $A$ are invertible, then
$$M^{-1} = \begin{pmatrix} A^{-1} & 0 \\ 0 & 0 \end{pmatrix} +
  \begin{pmatrix} -A^{-1} B \\ I \end{pmatrix} (D - B^\top A^{-1} B)^{-1}
  \begin{pmatrix} -B^\top A^{-1} & I \end{pmatrix}.$$ -/
theorem inv_fromBlocks_symm_eq_add_outer {A : Matrix m m R} (B : Matrix m n R) (D : Matrix n n R)
    (hM : IsUnit (fromBlocks A B Bᵀ D)) (hA : IsUnit A) :
    (fromBlocks A B Bᵀ D)⁻¹ =
      fromBlocks A⁻¹ 0 0 0 +
        fromRows (-(A⁻¹ * B)) (1 : Matrix n n R) * (D - Bᵀ * A⁻¹ * B)⁻¹ *
          fromCols (-(Bᵀ * A⁻¹)) (1 : Matrix n n R) := by
  rw [(inv_fromBlocks_of_isUnit₁₁ B Bᵀ D hM hA).2]
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_assoc]

omit [Fintype n] in
/-- When $A$ is symmetric, the transpose of $\begin{pmatrix} -A^{-1} B \\ I \end{pmatrix}$ is
$\begin{pmatrix} -B^\top A^{-1} & I \end{pmatrix}$ (`main.tex:353-358`). -/
theorem transpose_fromRows_neg_inv_mul {A : Matrix m m R} (hA : A.IsSymm) (B : Matrix m n R) :
    (fromRows (-(A⁻¹ * B)) (1 : Matrix n n R))ᵀ =
      fromCols (-(Bᵀ * A⁻¹)) (1 : Matrix n n R) := by
  have hAinv : (A⁻¹)ᵀ = A⁻¹ := by
    rw [transpose_nonsing_inv, hA.eq]
  have hmul : (-(A⁻¹ * B))ᵀ = -(Bᵀ * A⁻¹) := by
    rw [transpose_neg, transpose_mul, hAinv]
  ext i (j | j)
  · exact congrFun (congrFun hmul i) j
  · exact congrFun (congrFun (transpose_one (n := n) (α := R)) i) j

/-- **Block matrix inversion around the bottom-right pivot** (`\label{lemma_6}`): if
$M = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$ and $D$ are nonsingular, then
$M_{A \cdot D} = A - B D^{-1} C$ is nonsingular and
$$M^{-1} = \begin{pmatrix} M_{A \cdot D}^{-1} & -M_{A \cdot D}^{-1} B D^{-1} \\
  -D^{-1} C M_{A \cdot D}^{-1} & D^{-1} + D^{-1} C M_{A \cdot D}^{-1} B D^{-1} \end{pmatrix}.$$ -/
theorem inv_fromBlocks_of_isUnit₂₂ (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    {D : Matrix n n R} (hM : IsUnit (fromBlocks A B C D)) (hD : IsUnit D) :
    IsUnit (schurComplement₂₂ A B C D) ∧
      (fromBlocks A B C D)⁻¹ =
        fromBlocks (schurComplement₂₂ A B C D)⁻¹
          (-((schurComplement₂₂ A B C D)⁻¹ * B * D⁻¹))
          (-(D⁻¹ * C * (schurComplement₂₂ A B C D)⁻¹))
          (D⁻¹ + D⁻¹ * C * (schurComplement₂₂ A B C D)⁻¹ * B * D⁻¹) := by
  rw [schurComplement₂₂_def]
  cases hD.nonempty_invertible
  cases hM.nonempty_invertible
  let _ : Invertible (A - B * ⅟D * C) := invertibleOfFromBlocks₂₂Invertible A B C D
  have hS : IsUnit (A - B * D⁻¹ * C) := by
    rw [← invOf_eq_nonsing_inv]
    exact isUnit_of_invertible (A - B * ⅟D * C)
  refine ⟨hS, ?_⟩
  have hinv := invOf_fromBlocks₂₂_eq A B C D
  simpa only [invOf_eq_nonsing_inv] using hinv

end Lemma2And6

section Lemma2Counterexample

/-- Counterexample showing that in Lemma 2 (`\label{lemma_2}`), invertibility of the symmetric
block matrix $M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$ alone (without invertibility
of the top-left block $A$) does not imply the outer-product inverse formula: on `Fin 1 ⊕ Fin 1`,
$M = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ is symmetric and invertible ($M^{-1} = M$),
whereas $A = 0$ is singular (`¬ IsUnit A`), and moreover for *every* choice of $1 \times 1$ matrices
$X, Y$ (independent of any totalization convention for $A^{-1}$ or the Schur inverse),
$\begin{pmatrix} X & 0 \\ 0 & 0 \end{pmatrix} + \begin{pmatrix} -X B \\ I \end{pmatrix} Y
\begin{pmatrix} -B^\top X & I \end{pmatrix} \ne M^{-1}$. -/
theorem exists_isUnit_fromBlocks_symm_not_inv_eq_add_outer :
    ∃ (A B D : Matrix (Fin 1) (Fin 1) ℝ),
      A.IsSymm ∧ D.IsSymm ∧ IsUnit (fromBlocks A B Bᵀ D) ∧ ¬ IsUnit A ∧
        ∀ (X Y : Matrix (Fin 1) (Fin 1) ℝ),
          (fromBlocks A B Bᵀ D)⁻¹ ≠
            fromBlocks X 0 0 0 +
              fromRows (-(X * B)) (1 : Matrix (Fin 1) (Fin 1) ℝ) * Y *
                fromCols (-(Bᵀ * X)) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hsq : fromBlocks Z I Iᵀ Z * fromBlocks Z I Iᵀ Z = 1 := by
    simp [Z, I, fromBlocks_multiply, fromBlocks_one]
  have hnotUnitZ : ¬ IsUnit Z := by
    intro hU
    rw [isUnit_iff_isUnit_det] at hU
    simp [Z] at hU
  refine ⟨Z, I, Z, isSymm_zero, isSymm_zero, isUnit_iff_exists_inv.mpr ⟨_, hsq⟩, hnotUnitZ, ?_⟩
  intro X Y heq
  have hinv : (fromBlocks Z I Iᵀ Z)⁻¹ = fromBlocks Z I Iᵀ Z := inv_eq_right_inv hsq
  rw [hinv] at heq
  have h22 : (0 : ℝ) = Y 0 0 := by
    simpa [Z, I, Matrix.mul_apply] using congrFun (congrFun heq (Sum.inr 0)) (Sum.inr 0)
  have h12 : (1 : ℝ) = -(X 0 0 * Y 0 0) := by
    simpa [Z, I, Matrix.mul_apply] using congrFun (congrFun heq (Sum.inl 0)) (Sum.inr 0)
  rw [← h22] at h12
  norm_num at h12

end Lemma2Counterexample

/-! ### Lemma 3 and Lemma 4: Positive-definite and positive-semidefinite block matrices -/

section Lemma3

variable {n p : Type*} [Fintype n]

/-- **Congruence preservation of positive semidefiniteness** (`\label{lemma_3}`): for any
positive-definite matrix $M : \mathrm{Matrix}\,n\,n\,\mathbb{R}$ and any $p \times n$ matrix $C$
(whose rank satisfies $q = \mathrm{rank}(C) \le p$), $C M C^\top \succeq 0$. -/
theorem posSemidef_mul_mul_transpose_of_posDef [Finite p] {M : Matrix n n ℝ} (hM : M.PosDef)
    (C : Matrix p n ℝ) :
    (C * M * Cᵀ).PosSemidef := by
  let _ : Fintype p := Fintype.ofFinite p
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hM.posSemidef.mul_mul_conjTranspose_same C

/-- Generalized form of Lemma 3 (`\label{lemma_3}`) requiring only $M \succeq 0$. -/
theorem posSemidef_mul_mul_transpose_of_posSemidef [Finite p] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (C : Matrix p n ℝ) :
    (C * M * Cᵀ).PosSemidef := by
  let _ : Fintype p := Fintype.ofFinite p
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hM.mul_mul_conjTranspose_same C

/-- For any $p \times n$ real matrix $C$, its rank $q = \mathrm{rank}(C)$ automatically satisfies
$q \le |p|$ (`main.tex:184`). -/
theorem rank_le_card_rows [Fintype p] (C : Matrix p n ℝ) : C.rank ≤ Fintype.card p :=
  rank_le_card_height C

end Lemma3

section Lemma4

variable {m n : Type*}

/-- **Positive-definite specialization of Lemma 2** (`\label{lemma_2}`, `main.tex:333-340`):
for any positive-definite symmetric block matrix
$M = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$, both $M$ and $A$ are invertible and the
outer-product inverse identity holds. -/
theorem posDef_inv_fromBlocks_symm_eq_add_outer [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} (hM : (fromBlocks A B Bᵀ D).PosDef) :
    (fromBlocks A B Bᵀ D)⁻¹ =
      fromBlocks A⁻¹ 0 0 0 +
        fromRows (-(A⁻¹ * B)) (1 : Matrix n n ℝ) * (D - Bᵀ * A⁻¹ * B)⁻¹ *
          fromCols (-(Bᵀ * A⁻¹)) (1 : Matrix n n ℝ) := by
  have hA : A.PosDef := hM.submatrix Sum.inl_injective
  exact inv_fromBlocks_symm_eq_add_outer B D hM.isUnit hA.isUnit

private lemma posDef_fromBlocks_zero [Finite m] [Finite n] {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [isHermitian_fromBlocks_iff]
    exact ⟨hA.isHermitian, by simp, by simp, hD.isHermitian⟩
  · let x₁ : m → ℝ := x ∘ Sum.inl
    let x₂ : n → ℝ := x ∘ Sum.inr
    have hsplit : star x ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ x =
        star x₁ ⬝ᵥ A *ᵥ x₁ + star x₂ ⬝ᵥ D *ᵥ x₂ := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, x₁, x₂]
    rw [hsplit]
    have h1_nonneg : 0 ≤ star x₁ ⬝ᵥ A *ᵥ x₁ := hA.posSemidef.dotProduct_mulVec_nonneg x₁
    have h2_nonneg : 0 ≤ star x₂ ⬝ᵥ D *ᵥ x₂ := hD.posSemidef.dotProduct_mulVec_nonneg x₂
    by_cases hx₁ : x₁ = 0
    · have hx₂ : x₂ ≠ 0 := fun h0 ↦ hx (by
        ext (i | j)
        · exact congrFun hx₁ i
        · exact congrFun h0 j)
      have h2_pos : 0 < star x₂ ⬝ᵥ D *ᵥ x₂ := (posDef_iff_dotProduct_mulVec.mp hD).2 hx₂
      linarith
    · have h1_pos : 0 < star x₁ ⬝ᵥ A *ᵥ x₁ := (posDef_iff_dotProduct_mulVec.mp hA).2 hx₁
      linarith

/-- **Schur-complement characterization of positive definiteness around the top-left block**
(`\label{lemma_4}`, Seber 2007, 14.26(a), used at `main.tex:373`):
$$\begin{pmatrix} A & B \\ B^\top & D \end{pmatrix} \succ 0 \iff
  A \succ 0 \text{ and } D - B^\top A^{-1} B \succ 0.$$ -/
theorem posDef_fromBlocks_iff_schur₁₁ [Fintype m] [DecidableEq m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (fromBlocks A B Bᵀ D).PosDef ↔ A.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  constructor
  · intro hM
    have hA : A.PosDef := hM.submatrix Sum.inl_injective
    have hM_psd : (fromBlocks A B Bᴴ D).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hM.posSemidef
    have hPAP : A⁻¹ * A * A⁻¹ = A⁻¹ := by
      rw [nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), Matrix.one_mul]
    have hS_psd : (D - Bᵀ * A⁻¹ * B).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        hM_psd.schur_complement₁₁ hA.inv.isHermitian hPAP
    have hdet : (fromBlocks A B Bᵀ D).det = A.det * (D - Bᵀ * A⁻¹ * B).det :=
      det_fromBlocks_of_isUnit₁₁ B Bᵀ D hA.isUnit
    have hS_det_ne : (D - Bᵀ * A⁻¹ * B).det ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hdet
      exact hM.det_pos.ne' hdet
    exact ⟨hA, hS_psd.posDef_iff_det_ne_zero.mpr hS_det_ne⟩
  · rintro ⟨hA, hS⟩
    let L : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks 1 0 (Bᵀ * A⁻¹) 1
    have hAsymm : Aᵀ = A := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
      rw [transpose_nonsing_inv, hAsymm]
    have hL_transpose : Lᴴ = fromBlocks 1 (A⁻¹ * B) 0 1 := by
      rw [conjTranspose_eq_transpose_of_trivial]
      dsimp only [L]
      rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_one, transpose_mul,
        transpose_transpose, hAinv_symm]
    have hA_mul : A * (A⁻¹ * B) = B := by
      rw [← Matrix.mul_assoc, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
        Matrix.one_mul]
    have hmul_A : Bᵀ * A⁻¹ * A = Bᵀ := by
      rw [Matrix.mul_assoc, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
        Matrix.mul_one]
    have hcong : L * fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B) * Lᴴ = fromBlocks A B Bᵀ D := by
      rw [hL_transpose]
      simp only [L, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, zero_add, hA_mul, hmul_A]
      rw [← Matrix.mul_assoc, add_sub_cancel]
    have hL_inj : Function.Injective L.vecMul := by
      intro x y hxy
      have hLinv : L * (fromBlocks 1 0 (-(Bᵀ * A⁻¹)) 1 : Matrix (m ⊕ n) (m ⊕ n) ℝ) = 1 := by
        simp [L, fromBlocks_multiply, fromBlocks_one]
      have h1 := congrArg (fun v ↦ v ᵥ* (fromBlocks 1 0 (-(Bᵀ * A⁻¹)) 1 : Matrix (m ⊕ n) (m ⊕ n) ℝ))
        hxy
      simpa only [vecMul_vecMul, hLinv, vecMul_one] using h1
    rw [← hcong]
    exact (posDef_fromBlocks_zero hA hS).mul_mul_conjTranspose_same hL_inj

/-- **Schur-complement characterization of positive definiteness around the bottom-right block**
(`\label{lemma_4}`, Seber 2007, 14.26(a), used at `main.tex:468-469`):
$$\begin{pmatrix} A & B \\ B^\top & D \end{pmatrix} \succ 0 \iff
  D \succ 0 \text{ and } A - B D^{-1} B^\top \succ 0.$$ -/
theorem posDef_fromBlocks_iff_schur₂₂ [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (fromBlocks A B Bᵀ D).PosDef ↔ D.PosDef ∧ (A - B * D⁻¹ * Bᵀ).PosDef := by
  have hswap : (fromBlocks A B Bᵀ D).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m) =
      fromBlocks D Bᵀ (Bᵀ)ᵀ A := by
    ext (i | i) (j | j) <;> rfl
  have hequiv : (fromBlocks A B Bᵀ D).PosDef ↔
      ((fromBlocks A B Bᵀ D).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m)).PosDef :=
    ⟨fun h ↦ h.submatrix (Equiv.sumComm n m).injective,
      fun h ↦ by simpa using h.submatrix (Equiv.sumComm m n).injective⟩
  rw [hequiv, hswap, posDef_fromBlocks_iff_schur₁₁, transpose_transpose]

/-- Counterexample refuting both directions of the literal typographic formula
$M \succ 0 \iff A \succ 0 \land D - B D^{-1} B^\top \succ 0$ printed in Lemma 4(a)
(`main.tex:194`): on `Fin 1 ⊕ Fin 1`,
1. $A = (10), B = (2), D = (1)$ gives $M = \begin{pmatrix} 10 & 2 \\ 2 & 1 \end{pmatrix} \succ 0$
   and $A \succ 0$, yet $D - B D^{-1} B^\top = (-3) \not\succ 0$;
2. $A' = (1), B' = (2), D' = (3)$ gives $A' \succ 0$ and
   $D' - B' (D')^{-1} (B')^\top = (5/3) \succ 0$, yet
   $M' = \begin{pmatrix} 1 & 2 \\ 2 & 3 \end{pmatrix}$ has $\det(M') = -1 < 0$ so
   $M' \not\succ 0$. -/
theorem exists_posDef_fromBlocks_counterexample_lemma4_literal :
    (∃ A B D : Matrix (Fin 1) (Fin 1) ℝ,
      (fromBlocks A B Bᵀ D).PosDef ∧ A.PosDef ∧ D.PosDef ∧ ¬ (D - B * D⁻¹ * Bᵀ).PosDef) ∧
    (∃ A B D : Matrix (Fin 1) (Fin 1) ℝ,
      A.PosDef ∧ D.PosDef ∧ (D - B * D⁻¹ * Bᵀ).PosDef ∧ ¬ (fromBlocks A B Bᵀ D).PosDef) := by
  have hpd_const : ∀ {c : ℝ}, 0 < c → (Matrix.of fun _ _ : Fin 1 ↦ c).PosDef := fun {c} hc ↦ by
    rw [show (Matrix.of fun _ _ : Fin 1 ↦ c) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      ext i j; fin_cases i; fin_cases j; simp]
    exact PosDef.one.smul hc
  have hinv_const : ∀ {c : ℝ}, c ≠ 0 →
      (Matrix.of fun _ _ : Fin 1 ↦ c)⁻¹ = Matrix.of fun _ _ : Fin 1 ↦ c⁻¹ := fun {c} hc ↦ by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, mul_inv_cancel₀ hc]
  constructor
  · refine ⟨Matrix.of (fun _ _ ↦ 10), Matrix.of (fun _ _ ↦ 2), Matrix.of (fun _ _ ↦ 1),
      ?_, hpd_const (by norm_num), hpd_const (by norm_num), ?_⟩
    · rw [posDef_fromBlocks_iff_schur₁₁]
      refine ⟨hpd_const (by norm_num), ?_⟩
      have h10 : (Matrix.of fun _ _ : Fin 1 ↦ (10 : ℝ))⁻¹ =
          Matrix.of fun _ _ : Fin 1 ↦ (10⁻¹ : ℝ) := hinv_const (by norm_num)
      have hschur : Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ)) -
          (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))ᵀ *
            (Matrix.of fun _ _ : Fin 1 ↦ (10 : ℝ))⁻¹ *
            Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) =
          Matrix.of (fun _ _ : Fin 1 ↦ (3 / 5 : ℝ)) := by
        rw [h10]
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Function.swap]
        norm_num
      rw [hschur]
      exact hpd_const (by norm_num)
    · intro hbad
      have h1 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))⁻¹ =
          Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ) := by
        simpa using hinv_const (one_ne_zero (α := ℝ))
      have hval : (Matrix.of (fun _ _ : Fin 1 ↦ (1 : ℝ)) -
          Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) *
            (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))⁻¹ *
            (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))ᵀ).det = -3 := by
        rw [h1, det_unique]
        simp [Matrix.mul_apply, Function.swap]
        norm_num
      have hpos := hbad.det_pos
      linarith
  · refine ⟨Matrix.of (fun _ _ ↦ 1), Matrix.of (fun _ _ ↦ 2), Matrix.of (fun _ _ ↦ 3),
      hpd_const (by norm_num), hpd_const (by norm_num), ?_, ?_⟩
    · have h3 : (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ))⁻¹ =
          Matrix.of fun _ _ : Fin 1 ↦ (3⁻¹ : ℝ) := hinv_const (by norm_num)
      have hschur' : Matrix.of (fun _ _ : Fin 1 ↦ (3 : ℝ)) -
          Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) *
            (Matrix.of fun _ _ : Fin 1 ↦ (3 : ℝ))⁻¹ *
            (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))ᵀ =
          Matrix.of (fun _ _ : Fin 1 ↦ (5 / 3 : ℝ)) := by
        rw [h3]
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, Function.swap]
        norm_num
      rw [hschur']
      exact hpd_const (by norm_num)
    · rw [posDef_fromBlocks_iff_schur₁₁]
      rintro ⟨_, hS⟩
      have h1 : (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))⁻¹ =
          Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ) := by
        simpa using hinv_const (one_ne_zero (α := ℝ))
      have hval : (Matrix.of (fun _ _ : Fin 1 ↦ (3 : ℝ)) -
          (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))ᵀ *
            (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))⁻¹ *
            Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ))).det = -1 := by
        rw [h1, det_unique]
        simp [Matrix.mul_apply, Function.swap]
        norm_num
      have hpos := hS.det_pos
      linarith

end Lemma4

/-! ### Lemma 5: Determinant inequality for positive-semidefinite matrices -/

section Lemma5

private lemma one_add_prod_le_prod_one_add {n : Type*} {s : Finset n} (hs : s.Nonempty)
    {f : n → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∏ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))
    have hprodt : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    have hih := ih hft
    calc
      1 + f a * ∏ i ∈ t, f i ≤ (1 + f a) * (1 + ∏ i ∈ t, f i) := by
        nlinarith
      _ ≤ (1 + f a) * ∏ i ∈ t, (1 + f i) :=
        mul_le_mul_of_nonneg_left hih (by linarith)

private lemma one_add_sum_add_prod_le_prod_one_add {n : Type*} {s : Finset n} (hs : 2 ≤ s.card)
    {f : n → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + (∑ i ∈ s, f i) + (∏ i ∈ s, f i) ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a t hat ih =>
    rw [Finset.card_insert_of_notMem hat] at hs
    by_cases ht2 : 2 ≤ t.card
    · have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
      have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsumt : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg hft
      have hprodt : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
      have hih := ih ht2 hft
      rw [Finset.sum_insert hat, Finset.prod_insert hat, Finset.prod_insert hat]
      calc
        1 + (f a + ∑ i ∈ t, f i) + f a * ∏ i ∈ t, f i
            ≤ (1 + f a) * (1 + (∑ i ∈ t, f i) + ∏ i ∈ t, f i) := by
          nlinarith
        _ ≤ (1 + f a) * ∏ i ∈ t, (1 + f i) :=
          mul_le_mul_of_nonneg_left hih (by linarith)
    · have ht1 : t.card = 1 := by omega
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp ht1
      have hab : a ≠ b := by simpa using hat
      rw [Finset.sum_pair hab, Finset.prod_pair hab, Finset.prod_pair hab]
      linarith

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Determinant superadditivity for positive-semidefinite Hermitian matrices** (`\label{lemma_5}`,
Seber 2007, 10.59(c)): for any `[RCLike 𝕜]` (in particular `ℝ` or `ℂ`), nonempty finite index type
$n$ (`[Nonempty n]`), and positive-semidefinite Hermitian matrices
$A, B : \mathrm{Matrix}\,n\,n\,\mathbb{k}$,
$$\det(A) + \det(B) \le \det(A + B).$$ -/
theorem det_add_ge_add_det_of_posSemidef [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det + B.det ≤ (A + B).det := by
  by_cases hdetA : A.det = 0
  · rw [hdetA, zero_add, add_comm]
    exact hB.det_le_det_add hA
  · let N : Matrix n n 𝕜 := CFC.sqrt B * A⁻¹ * CFC.sqrt B
    have hroot : (CFC.sqrt B).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
    have hN : N.PosSemidef := by
      simpa only [N, hroot.eq] using hA.inv.mul_mul_conjTranspose_same (CFC.sqrt B)
    have hpencil : (1 + N).det = (1 + A⁻¹ * B).det := by
      simpa [N] using hB.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul A⁻¹ (-1)
    have hfactor : A + B = A * (1 + A⁻¹ * B) := by
      simp [mul_add, ← Matrix.mul_assoc,
        mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA)]
    have hAN : A.det * N.det = B.det := by
      have hBsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
      calc
        A.det * N.det = A.det * ((CFC.sqrt B).det * (A⁻¹).det * (CFC.sqrt B).det) := by
          simp [N, det_mul]
        _ = (A.det * A.det⁻¹) * ((CFC.sqrt B).det * (CFC.sqrt B).det) := by
          rw [det_nonsing_inv, Ring.inverse_eq_inv']
          ring
        _ = B.det := by
          rw [mul_inv_cancel₀ hdetA, one_mul, ← det_mul, hBsq]
    have h1N : (1 + N).det = RCLike.ofReal (∏ i : n, (1 + hN.isHermitian.eigenvalues i)) := by
      have hp : (1 : Matrix n n 𝕜) + N = 1 - (-1 : 𝕜) • N := by simp
      rw [hp, hN.isHermitian.det_one_sub_smul, RCLike.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    have hNdet : N.det = RCLike.ofReal (∏ i : n, hN.isHermitian.eigenvalues i) := by
      rw [hN.isHermitian.det_eq_prod_eigenvalues, RCLike.ofReal_prod]
    have hAdet_eq : A.det = RCLike.ofReal (∏ i : n, hA.isHermitian.eigenvalues i) := by
      rw [hA.isHermitian.det_eq_prod_eigenvalues, RCLike.ofReal_prod]
    have hAdet_real_nonneg : 0 ≤ ∏ i : n, hA.isHermitian.eigenvalues i :=
      Finset.prod_nonneg fun i _ ↦ hA.eigenvalues_nonneg i
    calc
      A.det + B.det = A.det * (1 + N.det) := by rw [mul_add, mul_one, hAN]
      _ ≤ A.det * (1 + N).det := by
        rw [hAdet_eq, hNdet, h1N, ← RCLike.ofReal_one (K := 𝕜), ← RCLike.ofReal_add,
          ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
        exact RCLike.ofReal_le_ofReal.mpr
          (mul_le_mul_of_nonneg_left
            (one_add_prod_le_prod_one_add Finset.univ_nonempty fun i _ ↦ hN.eigenvalues_nonneg i)
            hAdet_real_nonneg)
      _ = (A + B).det := by rw [hpencil, hfactor, det_mul]

private lemma posSemidef_eq_zero_of_det_add_eq {P E : Matrix n n 𝕜} (hP : P.PosDef)
    (hE : E.PosSemidef) (hdet : (P + E).det = P.det) :
    E = 0 := by
  let N : Matrix n n 𝕜 := CFC.sqrt E * P⁻¹ * CFC.sqrt E
  have hroot : (CFC.sqrt E).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian
  have hN : N.PosSemidef := by
    simpa only [N, hroot.eq] using hP.posSemidef.inv.mul_mul_conjTranspose_same (CFC.sqrt E)
  have hpencil : (1 + N).det = (1 + P⁻¹ * E).det := by
    simpa [N] using hE.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul P⁻¹ (-1)
  have hfactor : P + E = P * (1 + P⁻¹ * E) := by
    simp [mul_add, ← Matrix.mul_assoc,
      mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')]
  have hdet1 : (1 + N).det = 1 := by
    have hmul : P.det * (1 + N).det = P.det * 1 := by
      rw [hpencil, ← det_mul, ← hfactor, hdet, mul_one]
    exact mul_left_cancel₀ hP.det_pos.ne' hmul
  have hprod : ∏ i : n, (1 + hN.isHermitian.eigenvalues i) = 1 := by
    have hp : (1 : Matrix n n 𝕜) + N = 1 - (-1 : 𝕜) • N := by simp
    have h1N : (1 + N).det = RCLike.ofReal (∏ i : n, (1 + hN.isHermitian.eigenvalues i)) := by
      rw [hp, hN.isHermitian.det_one_sub_smul, RCLike.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    rw [h1N, ← RCLike.ofReal_one (K := 𝕜)] at hdet1
    exact RCLike.ofReal_injective hdet1
  have heig0 : ∀ i : n, hN.isHermitian.eigenvalues i = 0 := fun i ↦ by
    by_contra hne
    have hpos : 0 < hN.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (hN.eigenvalues_nonneg i) (Ne.symm hne)
    have hge : ∀ j ∈ (Finset.univ : Finset n), (1 : ℝ) ≤ 1 + hN.isHermitian.eigenvalues j :=
      fun j _ ↦ le_add_of_nonneg_right (hN.eigenvalues_nonneg j)
    have h1 : 1 ≤ ∏ j ∈ Finset.univ.erase i, (1 + hN.isHermitian.eigenvalues j) :=
      Finset.prod_induction (fun j ↦ 1 + hN.isHermitian.eigenvalues j) (fun x : ℝ ↦ 1 ≤ x)
        (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        (fun j _ ↦ hge j (Finset.mem_univ j))
    have hprod_gt : (1 : ℝ) <
        ∏ j ∈ (Finset.univ : Finset n), (1 + hN.isHermitian.eigenvalues j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      nlinarith
    linarith
  have hN0 : N = 0 := by
    have hspec := hN.isHermitian.spectral_theorem
    have hdiag : diagonal (RCLike.ofReal ∘ hN.isHermitian.eigenvalues) = (0 : Matrix n n 𝕜) := by
      ext i j; by_cases hij : i = j <;> simp [hij, heig0]
    rw [hdiag, map_zero] at hspec
    exact hspec
  have hsqrt0 : CFC.sqrt E = 0 := by
    ext i j
    have hcol : (CFC.sqrt E) *ᵥ Pi.single j (1 : 𝕜) = 0 := by
      have hquad : star ((CFC.sqrt E) *ᵥ Pi.single j (1 : 𝕜)) ⬝ᵥ
          P⁻¹ *ᵥ ((CFC.sqrt E) *ᵥ Pi.single j (1 : 𝕜)) = 0 := by
        calc star ((CFC.sqrt E) *ᵥ Pi.single j (1 : 𝕜)) ⬝ᵥ
              P⁻¹ *ᵥ ((CFC.sqrt E) *ᵥ Pi.single j (1 : 𝕜))
            = (star (Pi.single j (1 : 𝕜)) ᵥ* (CFC.sqrt E)ᴴ) ⬝ᵥ
                P⁻¹ *ᵥ ((CFC.sqrt E) *ᵥ Pi.single j (1 : 𝕜)) := by rw [star_mulVec]
          _ = (star (Pi.single j (1 : 𝕜)) ᵥ* ((CFC.sqrt E)ᴴ * P⁻¹)) ⬝ᵥ
                ((CFC.sqrt E) *ᵥ Pi.single j (1 : 𝕜)) := by
              rw [dotProduct_mulVec, vecMul_vecMul]
          _ = star (Pi.single j (1 : 𝕜)) ⬝ᵥ
                (((CFC.sqrt E)ᴴ * P⁻¹) *ᵥ ((CFC.sqrt E) *ᵥ Pi.single j (1 : 𝕜))) := by
              rw [← dotProduct_mulVec]
          _ = star (Pi.single j (1 : 𝕜)) ⬝ᵥ N *ᵥ Pi.single j (1 : 𝕜) := by
              rw [mulVec_mulVec, hroot.eq]
          _ = 0 := by rw [hN0, zero_mulVec, dotProduct_zero]
      by_contra hv
      exact ((posDef_iff_dotProduct_mulVec.mp hP.inv).2 hv).ne' hquad
    simpa [mulVec_single] using congrFun hcol i
  have hEeq := CFC.sqrt_mul_sqrt_self E hE.nonneg
  rw [hsqrt0, Matrix.zero_mul] at hEeq
  exact hEeq.symm

/-- **Equality characterization for determinant superadditivity in dimension $\ge 2$**
(`\label{lemma_5}`, Seber 2007, 10.59(c)): for any `[RCLike 𝕜]` (in particular `ℝ` or `ℂ`),
`[Nontrivial n]`, and positive-semidefinite Hermitian matrices
$A, B : \mathrm{Matrix}\,n\,n\,\mathbb{k}$,
$$\det(A + B) = \det(A) + \det(B) \iff \det(A + B) = 0 \lor A = 0 \lor B = 0.$$ -/
theorem det_add_eq_add_det_iff_of_posSemidef [Nontrivial n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A + B).det = A.det + B.det ↔ (A + B).det = 0 ∨ A = 0 ∨ B = 0 := by
  constructor
  · intro heq
    by_cases hAB0 : (A + B).det = 0
    · exact Or.inl hAB0
    · right
      by_cases hdetA : A.det = 0
      · left
        have hdetB : B.det ≠ 0 := by
          intro h0
          apply hAB0
          rw [heq, hdetA, h0, add_zero]
        have hB_pd : B.PosDef := hB.posDef_iff_det_ne_zero.mpr hdetB
        have hBA : (B + A).det = B.det := by rw [add_comm, heq, hdetA, zero_add]
        exact posSemidef_eq_zero_of_det_add_eq hB_pd hA hBA
      · right
        have hA_pd : A.PosDef := hA.posDef_iff_det_ne_zero.mpr hdetA
        let N : Matrix n n 𝕜 := CFC.sqrt B * A⁻¹ * CFC.sqrt B
        have hroot : (CFC.sqrt B).IsHermitian :=
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
        have hN : N.PosSemidef := by
          simpa only [N, hroot.eq] using hA.inv.mul_mul_conjTranspose_same (CFC.sqrt B)
        have hpencil : (1 + N).det = (1 + A⁻¹ * B).det := by
          simpa [N] using hB.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul A⁻¹ (-1)
        have hfactor : A + B = A * (1 + A⁻¹ * B) := by
          simp [mul_add, ← Matrix.mul_assoc,
            mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA)]
        have hAN : A.det * N.det = B.det := by
          have hBsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
          calc
            A.det * N.det = A.det * ((CFC.sqrt B).det * (A⁻¹).det * (CFC.sqrt B).det) := by
              simp [N, det_mul]
            _ = (A.det * A.det⁻¹) * ((CFC.sqrt B).det * (CFC.sqrt B).det) := by
              rw [det_nonsing_inv, Ring.inverse_eq_inv']
              ring
            _ = B.det := by
              rw [mul_inv_cancel₀ hdetA, one_mul, ← det_mul, hBsq]
        have h1N_eq : (1 + N).det = 1 + N.det := by
          have hmul : A.det * (1 + N).det = A.det * (1 + N.det) := by
            rw [hpencil, ← det_mul, ← hfactor, heq, mul_add, mul_one, hAN]
          exact mul_left_cancel₀ hdetA hmul
        have h1N : (1 + N).det = RCLike.ofReal (∏ i : n, (1 + hN.isHermitian.eigenvalues i)) := by
          have hp : (1 : Matrix n n 𝕜) + N = 1 - (-1 : 𝕜) • N := by simp
          rw [hp, hN.isHermitian.det_one_sub_smul, RCLike.ofReal_prod]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp
        have hNdet : N.det = RCLike.ofReal (∏ i : n, hN.isHermitian.eigenvalues i) := by
          rw [hN.isHermitian.det_eq_prod_eigenvalues, RCLike.ofReal_prod]
        have h1N_real : ∏ i : n, (1 + hN.isHermitian.eigenvalues i) =
            1 + ∏ i : n, hN.isHermitian.eigenvalues i := by
          apply RCLike.ofReal_injective (K := 𝕜)
          rw [RCLike.ofReal_add, RCLike.ofReal_one, ← h1N, ← hNdet, h1N_eq]
        have hcard : 2 ≤ (Finset.univ : Finset n).card := by
          rw [Finset.card_univ]
          exact Nat.succ_le_of_lt Fintype.one_lt_card
        have hstrong := one_add_sum_add_prod_le_prod_one_add hcard
          (fun i _ ↦ hN.eigenvalues_nonneg i)
        rw [h1N_real] at hstrong
        have hsum_nonneg : 0 ≤ ∑ i : n, hN.isHermitian.eigenvalues i :=
          Finset.sum_nonneg fun i _ ↦ hN.eigenvalues_nonneg i
        have hsum_zero : ∑ i : n, hN.isHermitian.eigenvalues i = 0 := by linarith
        have hprod_zero : N.det = 0 := by
          obtain ⟨i₀⟩ := (inferInstance : Nonempty n)
          have hi₀ : hN.isHermitian.eigenvalues i₀ = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hN.eigenvalues_nonneg i)).mp
              hsum_zero i₀ (Finset.mem_univ i₀)
          rw [hNdet, Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, RCLike.ofReal_zero]
        have hBdet0 : B.det = 0 := by rw [← hAN, hprod_zero, mul_zero]
        have hAB_eq_A : (A + B).det = A.det := by rw [heq, hBdet0, add_zero]
        exact posSemidef_eq_zero_of_det_add_eq hA_pd hB hAB_eq_A
  · rintro (hAB0 | rfl | rfl)
    · have hA0 : A.det = 0 :=
        le_antisymm (by simpa only [hAB0] using hA.det_le_det_add hB) hA.det_nonneg
      have hB0 : B.det = 0 :=
        le_antisymm (by simpa only [add_comm B A, hAB0] using hB.det_le_det_add hA) hB.det_nonneg
      rw [hAB0, hA0, hB0, add_zero]
    · simp
    · simp

/-- Boundary witness in dimension $n = 1$ (`Fin 1`) for Lemma 5 (`\label{lemma_5}`): for
$1 \times 1$ positive-definite Hermitian matrices $A = 1$ and $B = 1$,
$\det(A + B) = \det(A) + \det(B) = 2$ holds with equality even though $\det(A + B) \ne 0$,
$A \ne 0$, and $B \ne 0$. -/
theorem exists_posDef_fin_one_det_add_eq_add_det :
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ,
      A.PosDef ∧ B.PosDef ∧ (A + B).det = A.det + B.det ∧
        (A + B).det ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 := by
  refine ⟨1, 1, PosDef.one, PosDef.one, ?_, ?_, one_ne_zero, one_ne_zero⟩
  · simp [det_unique]
  · simp [det_unique]

end Lemma5

end Papers.arxiv_2409_03541
