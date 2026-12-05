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
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2411_02895.BorderedLU
public import Papers.arxiv_2411_02895.BorderedLUAlgorithm
public import Papers.arxiv_2411_02895.PencilDefs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Regularization of Rectangular Matrix Pencils (Section 5)

Formalizes Section 5 (`\label{sec:rec}`, lines 1909--1943) of Meerbergen & Wang
(`arXiv:2411.02895`) for tall/square rectangular pencils $A - \lambda B$ with
$A, B \in \mathbb{K}^{n \times m}$ and $m \le n$ (in particular $m < n$):

1. **Full-rank rectangular pencils ($k = m \le n$)**:
   Given an LU factorization $P (A - \sigma B) Q = L \begin{bmatrix} U_{11} \\ 0 \end{bmatrix}$
   (either from an external sparse solver or constructively from `borderedLUFactor` when
   $(A - \sigma B).\mathrm{rank} = m$), partitioning $P$ into top $m$ rows $P_1 = G_\perp^*$ and
   bottom $n - m$ rows $P_2$ and setting $G = \alpha P_2^*$ yields the square regular augmented
   pencil $[A, G] - \lambda [B, 0]$ and the square regular projected
   pencil $G_\perp^* (A - \lambda B)$ satisfying $G_\perp^* (A - \sigma B) Q = L_{11} U_{11}$
   (repaired width $n - m$; see Erratum 4).
2. **Rank-deficient rectangular pencils ($k \le m \le n$, e.g. $k < m < n$)**:
   Running `m` steps of Algorithm 1 (`borderedLUFactor`) produces $V \in \mathbb{K}^{m \times r}$
   with $r = m - k$ and row permutation $P \in M_{(n+r)\times(n+r)}$ preserving bottom rows;
   partitioning $P$ at row $m$ gives $W \in \mathbb{K}^{n \times (n - k)}$ of full rank $n - k$
   such that $\begin{bmatrix} A & W \\ V^* & 0 \end{bmatrix} - \lambda \begin{bmatrix} B & 0 \\
   0 & 0 \end{bmatrix}$ is square regular of order $n + m - k$ with explicit LU factorization.

## Main declarations

* `rectRowSplitEquiv`, `rectTopRows`, `rectBotRows`, `rectFullRankBorderG`,
  `rectFullRankComplement`, `rectFullRankAugA`, `rectFullRankAugB`: row splitting, full-rank
  complement/border matrices, and reindexed square augmented pencil matrices.
* `rectFullRank_augmented_fac`, `rectFullRank_evalPencil_det`,
  `rectFullRank_regular_and_spectrum`: full-rank Section 5 theory from a general LU factorization.
* `rectFullRank_borderedLUFactor`: constructive Algorithm 1 full-rank realization when
  `(evalPencil A B σ).rank = m`.
* `rectBotExtendEquiv`, `rectDeficientAugA`, `rectDeficientAugB`,
  `rectDeficient_borderedLUFactor`, `rectDeficient_borderedLUFactor_isRegularPencil`: general
  rank-deficient (`k ≤ m ≤ n`) Algorithm 1 rectangular bordered LU factorization and regularity
  theorem.

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 5
  (`\label{sec:rec}`, lines 1909--1943).

## Formalization Notes

* Erratum 4 (`README.md#formalization-notes`): line 1925 prints $G = P_m^* [0; \alpha I_k]$ for
  $m < n$, $k = m$;
  the identity block must have size $n - m$ rather than $k$ so $[A, G]$ is square $n \times n$
  and $G$ matches rows $m + 1 \dots n$ of $P_m$. See `ExamplesAndErrata.lean` for a compiling
  counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix

section RowSplitHelpers

/-- Canonical order-preserving equivalence `Fin m ⊕ Fin (n - m) ≃ Fin n` for `m ≤ n`. -/
def rectRowSplitEquiv {n m : ℕ} (hm : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))

@[simp]
theorem rectRowSplitEquiv_inl {n m : ℕ} (hm : m ≤ n) (i : Fin m) :
    (rectRowSplitEquiv hm (Sum.inl i)).val = i.val :=
  rfl

@[simp]
theorem rectRowSplitEquiv_inr {n m : ℕ} (hm : m ≤ n) (j : Fin (n - m)) :
    (rectRowSplitEquiv hm (Sum.inr j)).val = m + j.val :=
  rfl

private lemma rectRowSplitEquiv_inl_lt_inr {n m : ℕ} (hm : m ≤ n) (i : Fin m)
    (j : Fin (n - m)) : rectRowSplitEquiv hm (Sum.inl i) < rectRowSplitEquiv hm (Sum.inr j) :=
  Fin.lt_def.mpr (by simp; omega)

private lemma rectRowSplitEquiv_inl_mono {n m : ℕ} (hm : m ≤ n) {i₁ i₂ : Fin m}
    (h : i₁ < i₂) : rectRowSplitEquiv hm (Sum.inl i₁) < rectRowSplitEquiv hm (Sum.inl i₂) :=
  Fin.lt_def.mpr h

private lemma rectRowSplitEquiv_inr_mono {n m : ℕ} (hm : m ≤ n) {j₁ j₂ : Fin (n - m)}
    (h : j₁ < j₂) : rectRowSplitEquiv hm (Sum.inr j₁) < rectRowSplitEquiv hm (Sum.inr j₂) :=
  Fin.lt_def.mpr (by simp; omega)

/-- Top `m` rows of an `n × n` matrix `P` selected via `rectRowSplitEquiv hm`. -/
def rectTopRows {n m : ℕ} {𝕜 : Type*} (hm : m ≤ n) (P : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin m) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ P (rectRowSplitEquiv hm (Sum.inl i)) j

/-- Bottom `n - m` rows of an `n × n` matrix `P` selected via `rectRowSplitEquiv hm`. -/
def rectBotRows {n m : ℕ} {𝕜 : Type*} (hm : m ≤ n) (P : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin (n - m)) (Fin n) 𝕜 :=
  Matrix.of fun i j ↦ P (rectRowSplitEquiv hm (Sum.inr i)) j

/-- Border matrix `G = α • P₂ᴴ = Pᴴ * [0; α I_{n-m}]` (`n × (n - m)`) for full-rank rectangular
pencils (`m ≤ n`, repairing line 1925's `α I_k`). -/
def rectFullRankBorderG {n m : ℕ} {𝕜 : Type*} [Ring 𝕜] [Star 𝕜] (hm : m ≤ n)
    (P : Matrix (Fin n) (Fin n) 𝕜) (α : 𝕜) : Matrix (Fin n) (Fin (n - m)) 𝕜 :=
  α • (rectBotRows hm P)ᴴ

/-- Projection complement `G_perp = P₁ᴴ` (`n × m`) whose adjoint `G_perpᴴ = P₁` selects the top
`m` permuted rows (`\eqref{eq:PGEP}` in Section 5). -/
def rectFullRankComplement {n m : ℕ} {𝕜 : Type*} [Star 𝕜] (hm : m ≤ n)
    (P : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin m) 𝕜 :=
  (rectTopRows hm P)ᴴ

/-- Square `n × n` augmented matrix `[A, G]` reindexed via `rectRowSplitEquiv hm`. -/
def rectFullRankAugA {n m : ℕ} {𝕜 : Type*} (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin m) 𝕜) (G : Matrix (Fin n) (Fin (n - m)) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  (fromCols A G).reindex (.refl (Fin n)) (rectRowSplitEquiv hm)

/-- Square `n × n` augmented `$B$`-matrix `[B, 0]` reindexed via `rectRowSplitEquiv hm`. -/
def rectFullRankAugB {n m : ℕ} {𝕜 : Type*} [Zero 𝕜] (hm : m ≤ n)
    (B : Matrix (Fin n) (Fin m) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  (fromCols B (0 : Matrix (Fin n) (Fin (n - m)) 𝕜)).reindex (.refl (Fin n))
    (rectRowSplitEquiv hm)

@[simp]
theorem evalPencil_rectFullRankAug {n m : ℕ} {𝕜 : Type*} [Ring 𝕜] (hm : m ≤ n)
    (A B : Matrix (Fin n) (Fin m) 𝕜) (G : Matrix (Fin n) (Fin (n - m)) 𝕜) (lam : 𝕜) :
    evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam =
      (fromCols (evalPencil A B lam) G).reindex (.refl (Fin n)) (rectRowSplitEquiv hm) := by
  ext i j
  simp only [rectFullRankAugA, rectFullRankAugB, evalPencil_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
  cases h : (rectRowSplitEquiv hm).symm j <;> simp [fromCols_apply_inl, fromCols_apply_inr]

private lemma matrix_reindex_mul {m₁ m₂ m₃ m₁' m₂' m₃' 𝕜 : Type*}
    [Fintype m₂] [Fintype m₂'] [Semiring 𝕜]
    (X : Matrix m₁ m₂ 𝕜) (Y : Matrix m₂ m₃ 𝕜)
    (em₁ : m₁ ≃ m₁') (em₂ : m₂ ≃ m₂') (em₃ : m₃ ≃ m₃') :
    X.reindex em₁ em₂ * Y.reindex em₂ em₃ = (X * Y).reindex em₁ em₃ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv em₂.symm _ _ fun _ ↦ rfl

private lemma reindex_perm_eq_fromRows {n m : ℕ} {𝕜 : Type*} (hm : m ≤ n)
    (P : Matrix (Fin n) (Fin n) 𝕜) :
    P.reindex (rectRowSplitEquiv hm).symm (.refl (Fin n)) =
      fromRows (rectTopRows hm P) (rectBotRows hm P) := by
  ext x j
  rcases x with i | i <;> simp [rectTopRows, rectBotRows, Matrix.reindex_apply]

private lemma reindex_lower_blocks {n m : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (hm : m ≤ n)
    {L : Matrix (Fin n) (Fin n) 𝕜} (hL : L.IsUnitLowerTriangular) :
    (L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm).toBlocks₁₂ = 0 ∧
      (L.reindex (rectRowSplitEquiv hm).symm
        (rectRowSplitEquiv hm).symm).toBlocks₁₁.IsUnitLowerTriangular ∧
      (L.reindex (rectRowSplitEquiv hm).symm
        (rectRowSplitEquiv hm).symm).toBlocks₂₂.IsUnitLowerTriangular ∧
      L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm =
        fromBlocks
          (L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm).toBlocks₁₁ 0
          (L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm).toBlocks₂₁
          (L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm).toBlocks₂₂ := by
  set Lre := L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm
  have h12 : Lre.toBlocks₁₂ = 0 := by
    ext i j
    simp only [Lre, Matrix.toBlocks₁₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.zero_apply]
    exact hL.apply_of_lt (rectRowSplitEquiv_inl_lt_inr hm i j)
  have h11 : Lre.toBlocks₁₁.IsUnitLowerTriangular := by
    refine (Matrix.isUnitLowerTriangular_def _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp only [Lre, Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      exact hL.apply_of_lt (rectRowSplitEquiv_inl_mono hm hij')
    · simp only [Lre, Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      exact hL.apply_diag _
  have h22 : Lre.toBlocks₂₂.IsUnitLowerTriangular := by
    refine (Matrix.isUnitLowerTriangular_def _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp only [Lre, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      exact hL.apply_of_lt (rectRowSplitEquiv_inr_mono hm hij')
    · simp only [Lre, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      exact hL.apply_diag _
  have heq : Lre = fromBlocks Lre.toBlocks₁₁ 0 Lre.toBlocks₂₁ Lre.toBlocks₂₂ := by
    rw [← h12, Matrix.fromBlocks_toBlocks]
  exact ⟨h12, h11, h22, heq⟩

end RowSplitHelpers

section RectangularFullRank

private lemma rectTopRows_mul_self_conjTranspose {n m : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] (hm : m ≤ n) {P : Matrix (Fin n) (Fin n) 𝕜} (hPP : P * Pᴴ = 1) :
    let P₁ := rectTopRows hm P
    let P₂ := rectBotRows hm P
    P₁ * P₁ᴴ = 1 ∧ P₁ * P₂ᴴ = 0 ∧ P₂ * P₁ᴴ = 0 ∧ P₂ * P₂ᴴ = 1 := by
  intro P₁ P₂
  have hPre : P.reindex (rectRowSplitEquiv hm).symm (.refl (Fin n)) *
      (P.reindex (rectRowSplitEquiv hm).symm (.refl (Fin n)))ᴴ = 1 := by
    rw [Matrix.conjTranspose_reindex, matrix_reindex_mul, hPP]
    ext x y; rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.one_apply]
  rw [reindex_perm_eq_fromRows, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols] at hPre
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    simpa [P₁, Matrix.toBlocks₁₁, Matrix.one_apply] using
      congrFun (congrFun (congrArg Matrix.toBlocks₁₁ hPre) i) j
  · ext i j
    simpa [P₁, P₂, Matrix.toBlocks₁₂] using
      congrFun (congrFun (congrArg Matrix.toBlocks₁₂ hPre) i) j
  · ext i j
    simpa [P₁, P₂, Matrix.toBlocks₂₁] using
      congrFun (congrFun (congrArg Matrix.toBlocks₂₁ hPre) i) j
  · ext i j
    simpa [P₂, Matrix.toBlocks₂₂, Matrix.one_apply] using
      congrFun (congrFun (congrArg Matrix.toBlocks₂₂ hPre) i) j

private lemma rect_fromRows_eq_mul {n m : ℕ} {𝕜 : Type*} [CommRing 𝕜] (hm : m ≤ n)
    {P L : Matrix (Fin n) (Fin n) 𝕜} {Q U₁₁ : Matrix (Fin m) (Fin m) 𝕜}
    {M : Matrix (Fin n) (Fin m) 𝕜}
    (hLU : P * M * Q =
      L * (fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
        (rectRowSplitEquiv hm) (.refl (Fin m))) :
    P.reindex (rectRowSplitEquiv hm).symm (.refl (Fin n)) * M * Q =
      L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm *
        fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜) := by
  have h1 : (P * M * Q).reindex (rectRowSplitEquiv hm).symm (.refl (Fin m)) =
      P.reindex (rectRowSplitEquiv hm).symm (.refl (Fin n)) * M * Q := by
    rw [Matrix.mul_assoc,
      ← matrix_reindex_mul P (M * Q) (rectRowSplitEquiv hm).symm (.refl _) (.refl _),
      Matrix.reindex_refl_refl, Matrix.mul_assoc]
  have h2 : (L * (fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
        (rectRowSplitEquiv hm) (.refl (Fin m))).reindex
        (rectRowSplitEquiv hm).symm (.refl (Fin m)) =
      L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm *
        fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜) := by
    have hsub := matrix_reindex_mul L
      ((fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
        (rectRowSplitEquiv hm) (.refl (Fin m)))
      (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm (.refl (Fin m))
    have hre_id : ((fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
        (rectRowSplitEquiv hm) (.refl (Fin m))).reindex
        (rectRowSplitEquiv hm).symm (.refl (Fin m)) =
        fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜) := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hre_id] at hsub
    exact hsub.symm
  have heq := congrArg (fun X ↦ X.reindex (rectRowSplitEquiv hm).symm (.refl (Fin m))) hLU
  rwa [h1, h2] at heq

private lemma isUnit_of_mul_conjTranspose_eq_one {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {P : Matrix (Fin n) (Fin n) 𝕜} (hPP : P * Pᴴ = 1) : IsUnit P :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_of_dvd_one ⟨Pᴴ.det, by rw [← Matrix.det_mul, hPP, Matrix.det_one]⟩)

private lemma isUnit_permMatrix' {α : Type*} [Fintype α] [DecidableEq α] {𝕜 : Type*}
    [CommRing 𝕜] (σ : Equiv.Perm α) : IsUnit (σ.permMatrix 𝕜) :=
  ⟨⟨σ.permMatrix 𝕜, σ⁻¹.permMatrix 𝕜,
    by simp [← Matrix.permMatrix_mul, Matrix.permMatrix_one],
    by simp [← Matrix.permMatrix_mul, Matrix.permMatrix_one]⟩, rfl⟩

private lemma isUnit_reindex_iff {α β 𝕜 : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [CommRing 𝕜] (e : α ≃ β) (M : Matrix α α 𝕜) :
    IsUnit (M.reindex e e) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self, ← Matrix.isUnit_iff_isUnit_det]

/-- **Section 5 full-rank augmented & projected factorizations** (`\label{sec:rec}`,
lines 1915--1936): from $P (A - \sigma B) Q = L [U_{11}; 0]$ with $P P^* = I_n$, $L$ unit lower
triangular, $U_{11}$ and $Q$ invertible, choosing $G = \alpha P_2^*$ (`n × (n - m)`) and
$G_\perp = P_1^*$ (`n × m`) yields:
1. $G_\perp^* G_\perp = I_m$, $G_\perp^* G = 0$, and $G$ has full column rank $n - m$.
2. The augmented matrix $[A - \sigma B, G]$ factors as
   $P_{\mathrm{re}} [A - \sigma B, G] \mathrm{diag}(Q, I_{n-m}) =
    \begin{bmatrix} L_{11} U_{11} & 0 \\ L_{21} U_{11} & \alpha I_{n-m} \end{bmatrix}
    = \begin{bmatrix} L_{11} & 0 \\ L_{21} & I_{n-m} \end{bmatrix}
      \begin{bmatrix} U_{11} & 0 \\ 0 & \alpha I_{n-m} \end{bmatrix}$, hence is invertible.
3. The projected matrix $G_\perp^* (A - \sigma B) Q = L_{11} U_{11}$ is a square LU factorization
   of the $m \times m$ projected problem (`PGEP`), hence $G_\perp^* (A - \sigma B)$ is
   invertible. -/
theorem rectFullRank_augmented_fac {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (σ α : 𝕜) (hα : α ≠ 0)
    (P L : Matrix (Fin n) (Fin n) 𝕜) (Q U₁₁ : Matrix (Fin m) (Fin m) 𝕜)
    (hPP : P * Pᴴ = 1) (hQ : IsUnit Q) (hL : L.IsUnitLowerTriangular) (hU : IsUnit U₁₁)
    (hLU : P * evalPencil A B σ * Q =
      L * (fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
        (rectRowSplitEquiv hm) (.refl (Fin m))) :
    let G := rectFullRankBorderG hm P α
    let G_perp := rectFullRankComplement hm P
    let Pre := P.reindex (rectRowSplitEquiv hm).symm (.refl (Fin n))
    let Lre := L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm
    let L₁₁ := Lre.toBlocks₁₁
    let L₂₁ := Lre.toBlocks₂₁
    let L₂₂ := Lre.toBlocks₂₂
    G_perpᴴ * G_perp = 1 ∧
      G_perpᴴ * G = 0 ∧
      G.rank = n - m ∧
      Pre * fromCols (evalPencil A B σ) G *
          fromBlocks Q 0 0 (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜) =
        fromBlocks (L₁₁ * U₁₁) 0 (L₂₁ * U₁₁)
          (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) ∧
      Pre * fromCols (evalPencil A B σ) G *
          fromBlocks Q 0 0 (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜) =
        fromBlocks L₁₁ 0 L₂₁ (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜) *
          fromBlocks U₁₁ 0 0 (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) ∧
      IsUnit (evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) σ) ∧
      L₁₁.IsUnitLowerTriangular ∧
      G_perpᴴ * evalPencil A B σ * Q = L₁₁ * U₁₁ ∧
      IsUnit (G_perpᴴ * evalPencil A B σ) ∧
      (L₂₂ = 1 → Pre * fromCols (evalPencil A B σ) G * fromBlocks Q 0 0
          (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜) =
        Lre * fromBlocks U₁₁ 0 0 (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜))) := by
  dsimp only
  set G := rectFullRankBorderG hm P α
  set G_perp := rectFullRankComplement hm P
  set Pre := P.reindex (rectRowSplitEquiv hm).symm (.refl (Fin n))
  set Lre := L.reindex (rectRowSplitEquiv hm).symm (rectRowSplitEquiv hm).symm
  set L₁₁ := Lre.toBlocks₁₁
  set L₂₁ := Lre.toBlocks₂₁
  set L₂₂ := Lre.toBlocks₂₂
  obtain ⟨hP11, hP12, _, hP22⟩ := rectTopRows_mul_self_conjTranspose hm hPP
  obtain ⟨_, hL11_tri, _, hLeq⟩ := reindex_lower_blocks hm hL
  have hGp_eq : G_perpᴴ = rectTopRows hm P := by
    simp [G_perp, rectFullRankComplement, Matrix.conjTranspose_conjTranspose]
  have hGp_orth : G_perpᴴ * G_perp = 1 := by
    simpa [hGp_eq, G_perp, rectFullRankComplement] using hP11
  have hGp_G : G_perpᴴ * G = 0 := by
    simp [hGp_eq, G, rectFullRankBorderG, Matrix.mul_smul, hP12]
  have hG_rank : G.rank = n - m := by
    have hP2_rank : (rectBotRows hm P)ᴴ.rank = n - m := by
      refine le_antisymm ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)) ?_
      calc n - m = (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜).rank := by
            simp
        _ = (rectBotRows hm P * (rectBotRows hm P)ᴴ).rank := by rw [hP22]
        _ ≤ (rectBotRows hm P)ᴴ.rank := Matrix.rank_mul_le_right _ _
    have hmul : G = (rectBotRows hm P)ᴴ * (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
      simp [G, rectFullRankBorderG, Matrix.mul_smul, Matrix.mul_one]
    have hdet : IsUnit (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)).det := by
      rw [Matrix.det_smul, Matrix.det_one, mul_one]
      exact (pow_ne_zero _ hα).isUnit
    rw [hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet, hP2_rank]
  have hAQ := rect_fromRows_eq_mul hm hLU
  have hPre_eq : Pre = fromRows (rectTopRows hm P) (rectBotRows hm P) :=
    reindex_perm_eq_fromRows hm P
  have hPG : Pre * G = fromRows 0 (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
    rw [hPre_eq]
    ext x j
    rcases x with i | i
    · have hij := congrFun (congrFun hP12 i) j
      calc (fromRows (rectTopRows hm P) (rectBotRows hm P) * G) (Sum.inl i) j
          = α * (rectTopRows hm P * (rectBotRows hm P)ᴴ) i j := by
            simp [G, rectFullRankBorderG, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
        _ = 0 := by rw [hij]; simp
    · have hij := congrFun (congrFun hP22 i) j
      calc (fromRows (rectTopRows hm P) (rectBotRows hm P) * G) (Sum.inr i) j
          = α * (rectBotRows hm P * (rectBotRows hm P)ᴴ) i j := by
            simp [G, rectFullRankBorderG, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
        _ = (fromRows (0 : Matrix (Fin m) (Fin (n - m)) 𝕜)
              (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜))) (Sum.inr i) j := by
            rw [hij]; simp [Matrix.one_apply]
  have hLmul : Lre * fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜) =
      fromRows (L₁₁ * U₁₁) (L₂₁ * U₁₁) := by
    rw [show Lre = fromBlocks L₁₁ 0 L₂₁ L₂₂ from hLeq]
    simp [fromBlocks_mul_fromRows]
  have hAQ' : Pre * evalPencil A B σ * Q = fromRows (L₁₁ * U₁₁) (L₂₁ * U₁₁) := by
    change Pre * evalPencil A B σ * Q = Lre * fromRows U₁₁ 0 at hAQ
    rw [hLmul] at hAQ
    exact hAQ
  have hTop_AQ : G_perpᴴ * evalPencil A B σ * Q = L₁₁ * U₁₁ := by
    rw [hGp_eq]
    ext i j
    have hij := congrFun (congrFun hAQ' (Sum.inl i)) j
    rw [hPre_eq] at hij
    simpa [Matrix.mul_apply, fromRows_apply_inl] using hij
  have hAug_fac : Pre * fromCols (evalPencil A B σ) G *
      fromBlocks Q 0 0 (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜) =
      fromBlocks (L₁₁ * U₁₁) 0 (L₂₁ * U₁₁) (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
    rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    rw [hAQ', hPG, Matrix.fromCols_fromRows_eq_fromBlocks]
  have hAug_LU : Pre * fromCols (evalPencil A B σ) G *
      fromBlocks Q 0 0 (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜) =
      fromBlocks L₁₁ 0 L₂₁ (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜) *
        fromBlocks U₁₁ 0 0 (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
    rw [hAug_fac, Matrix.fromBlocks_multiply]
    simp
  have hL22_fac : L₂₂ = 1 → Pre * fromCols (evalPencil A B σ) G *
      fromBlocks Q 0 0 (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜) =
      Lre * fromBlocks U₁₁ 0 0 (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := fun h1 ↦ by
    rw [hAug_LU, show Lre = fromBlocks L₁₁ 0 L₂₁ L₂₂ from hLeq, h1]
  have hL11_unit : IsUnit L₁₁ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_of_isUnitLowerTriangular hL11_tri]; exact isUnit_one)
  have hLU11_unit : IsUnit (L₁₁ * U₁₁) := hL11_unit.mul hU
  have hα_unit : IsUnit (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ hα).isUnit
  have hRHS_unit : IsUnit (fromBlocks (L₁₁ * U₁₁) 0 (L₂₁ * U₁₁)
      (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜))) :=
    Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hLU11_unit, hα_unit⟩
  have hAug_unit : IsUnit (evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) σ) := by
    let e := rectRowSplitEquiv hm
    let M := evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) σ
    let Qre := (fromBlocks Q 0 0 (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)).reindex e e
    have hM : M = (fromCols (evalPencil A B σ) G).reindex (.refl (Fin n)) e :=
      evalPencil_rectFullRankAug hm A B G σ
    have hre : (P * M * Qre).reindex e.symm e.symm =
        Pre * fromCols (evalPencil A B σ) G * fromBlocks Q 0 0 1 := by
      have hPM : (P * M).reindex e.symm e.symm = Pre * fromCols (evalPencil A B σ) G := by
        calc (P * M).reindex e.symm e.symm
            = Pre * M.reindex (.refl (Fin n)) e.symm :=
              (matrix_reindex_mul P M e.symm (.refl (Fin n)) e.symm).symm
          _ = Pre * fromCols (evalPencil A B σ) G := by
              rw [hM]; dsimp only [e]; simp [Matrix.reindex_apply]
      calc (P * M * Qre).reindex e.symm e.symm
          = (P * M).reindex e.symm e.symm * Qre.reindex e.symm e.symm :=
            (matrix_reindex_mul (P * M) Qre e.symm e.symm e.symm).symm
        _ = Pre * fromCols (evalPencil A B σ) G * fromBlocks Q 0 0 1 := by
            rw [hPM]; simp [Qre, Matrix.reindex_apply]
    have hPMQ_unit : IsUnit (P * M * Qre) := by
      rw [← isUnit_reindex_iff e.symm (P * M * Qre), hre, hAug_fac]
      exact hRHS_unit
    have hP_unit : IsUnit P := isUnit_of_mul_conjTranspose_eq_one hPP
    have hQre_unit : IsUnit Qre := (isUnit_reindex_iff e _).mpr
      (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hQ, isUnit_one⟩)
    obtain ⟨uP, huP⟩ := hP_unit
    obtain ⟨uQ, huQ⟩ := hQre_unit
    have hmid := ((Units.isUnit uP⁻¹).mul hPMQ_unit).mul (Units.isUnit uQ⁻¹)
    change IsUnit M
    simpa [← huP, ← huQ, mul_assoc] using hmid
  have hProj_unit : IsUnit (G_perpᴴ * evalPencil A B σ) := by
    obtain ⟨uQ, huQ⟩ := hQ
    have h1 := hLU11_unit.mul (Units.isUnit uQ⁻¹)
    rwa [← hTop_AQ, ← huQ, mul_assoc, Units.mul_inv, mul_one] at h1
  exact ⟨hGp_orth, hGp_G, hG_rank, hAug_fac, hAug_LU, hAug_unit, hL11_tri,
    hTop_AQ, hProj_unit, hL22_fac⟩

/-- Exact determinant relation between the full-rank rectangular augmented pencil `[A - λ B, G]`
and the projected pencil `G_perpᴴ (A - λ B)`: `P.det * det [A - λ B, G] = α^(n-m) * det PGEP`. -/
theorem rectFullRank_evalPencil_det {n m : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (α : 𝕜) (P : Matrix (Fin n) (Fin n) 𝕜)
    (hPP : P * Pᴴ = 1) (lam : 𝕜) :
    let G := rectFullRankBorderG hm P α
    let G_perp := rectFullRankComplement hm P
    P.det * (evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam).det =
      (evalPencil (G_perpᴴ * A) (G_perpᴴ * B) lam).det * α ^ (n - m) := by
  dsimp only
  set G := rectFullRankBorderG hm P α
  set G_perp := rectFullRankComplement hm P
  let e := rectRowSplitEquiv hm
  obtain ⟨_, hP12, _, hP22⟩ := rectTopRows_mul_self_conjTranspose hm hPP
  have hGp_eq : G_perpᴴ = rectTopRows hm P := by
    simp [G_perp, rectFullRankComplement, Matrix.conjTranspose_conjTranspose]
  have hPre_eq : P.reindex e.symm (.refl (Fin n)) =
      fromRows (rectTopRows hm P) (rectBotRows hm P) := reindex_perm_eq_fromRows hm P
  have hPG : P.reindex e.symm (.refl (Fin n)) * G =
      fromRows 0 (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
    rw [hPre_eq]
    ext x j
    rcases x with i | i
    · have hij := congrFun (congrFun hP12 i) j
      calc (fromRows (rectTopRows hm P) (rectBotRows hm P) * G) (Sum.inl i) j
          = α * (rectTopRows hm P * (rectBotRows hm P)ᴴ) i j := by
            simp [G, rectFullRankBorderG, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
        _ = 0 := by rw [hij]; simp
    · have hij := congrFun (congrFun hP22 i) j
      calc (fromRows (rectTopRows hm P) (rectBotRows hm P) * G) (Sum.inr i) j
          = α * (rectBotRows hm P * (rectBotRows hm P)ᴴ) i j := by
            simp [G, rectFullRankBorderG, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
        _ = (fromRows (0 : Matrix (Fin m) (Fin (n - m)) 𝕜)
              (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜))) (Sum.inr i) j := by
            rw [hij]; simp [Matrix.one_apply]
  have hre : (P * evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam).reindex
        e.symm e.symm =
      fromBlocks (evalPencil (G_perpᴴ * A) (G_perpᴴ * B) lam) 0
        (rectBotRows hm P * evalPencil A B lam)
        (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
    calc (P * evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam).reindex
          e.symm e.symm
        = P.reindex e.symm (.refl (Fin n)) *
            (evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam).reindex
              (.refl (Fin n)) e.symm :=
          (matrix_reindex_mul P _ e.symm (.refl (Fin n)) e.symm).symm
      _ = P.reindex e.symm (.refl (Fin n)) * fromCols (evalPencil A B lam) G := by
          rw [evalPencil_rectFullRankAug]
          dsimp only [e]
          simp [Matrix.reindex_apply]
      _ = fromCols (P.reindex e.symm (.refl (Fin n)) * evalPencil A B lam)
            (P.reindex e.symm (.refl (Fin n)) * G) := Matrix.mul_fromCols _ _ _
      _ = fromBlocks (G_perpᴴ * evalPencil A B lam) 0
            (rectBotRows hm P * evalPencil A B lam)
            (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
          rw [hPG]
          conv_lhs => rw [hPre_eq, fromRows_mul]
          rw [hGp_eq, Matrix.fromCols_fromRows_eq_fromBlocks]
      _ = fromBlocks (evalPencil (G_perpᴴ * A) (G_perpᴴ * B) lam) 0
            (rectBotRows hm P * evalPencil A B lam)
            (α • (1 : Matrix (Fin (n - m)) (Fin (n - m)) 𝕜)) := by
          simp only [evalPencil_def, Matrix.mul_sub, Matrix.mul_smul]
  calc P.det * (evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam).det
      = (P * evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam).det :=
        (Matrix.det_mul _ _).symm
    _ = ((P * evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam).reindex
          e.symm e.symm).det := (Matrix.det_reindex_self e.symm _).symm
    _ = (evalPencil (G_perpᴴ * A) (G_perpᴴ * B) lam).det * α ^ (n - m) := by
        rw [hre, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one,
          Fintype.card_fin]

/-- **Section 5 full-rank regularity & eigenvalue correspondence** (lines 1923--1936):
over an infinite field, both `[A - λ B, G]` and `G_perpᴴ (A - λ B)`
are regular square pencils with identical finite regular eigenvalues; every finite regular
eigenvalue of `A - λ B` is an eigenvalue of both, and right eigenvectors `(x, 0)` with zero
tail are precisely right eigenvectors of `A - λ B`. -/
theorem rectFullRank_regular_and_spectrum {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (σ α : 𝕜) (hα : α ≠ 0)
    (P L : Matrix (Fin n) (Fin n) 𝕜) (Q U₁₁ : Matrix (Fin m) (Fin m) 𝕜)
    (hPP : P * Pᴴ = 1) (hQ : IsUnit Q) (hL : L.IsUnitLowerTriangular) (hU : IsUnit U₁₁)
    (hLU : P * evalPencil A B σ * Q =
      L * (fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
        (rectRowSplitEquiv hm) (.refl (Fin m))) :
    let G := rectFullRankBorderG hm P α
    let G_perp := rectFullRankComplement hm P
    IsRegularPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) ∧
      IsRegularPencil (G_perpᴴ * A) (G_perpᴴ * B) ∧
      normalRank A B = m ∧
      (∀ lam : 𝕜, IsFiniteRegularEigenvalue (rectFullRankAugA hm A G)
          (rectFullRankAugB hm B) lam ↔
        IsFiniteRegularEigenvalue (G_perpᴴ * A) (G_perpᴴ * B) lam) ∧
      (∀ lam : 𝕜, IsFiniteRegularEigenvalue A B lam →
        IsFiniteRegularEigenvalue (G_perpᴴ * A) (G_perpᴴ * B) lam) ∧
      (∀ (lam : 𝕜) (x : Fin m → 𝕜),
        IsRightEigenvector (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam
            ((Sum.elim x 0) ∘ (rectRowSplitEquiv hm).symm) ↔
          IsRightEigenvector A B lam x) := by
  dsimp only
  set G := rectFullRankBorderG hm P α
  set G_perp := rectFullRankComplement hm P
  obtain ⟨_, _, _, _, _, hAug_unit, _, _, hProj_unit, _⟩ :=
    rectFullRank_augmented_fac hm A B σ α hα P L Q U₁₁ hPP hQ hL hU hLU
  have hProj_unit' : IsUnit (evalPencil (G_perpᴴ * A) (G_perpᴴ * B) σ) := by
    simpa only [evalPencil_def, Matrix.mul_sub, Matrix.mul_smul] using hProj_unit
  have hreg_aug : IsRegularPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) :=
    (isRegularPencil_iff_exists_isUnit _ _).mpr ⟨σ, hAug_unit⟩
  have hreg_proj : IsRegularPencil (G_perpᴴ * A) (G_perpᴴ * B) :=
    (isRegularPencil_iff_exists_isUnit _ _).mpr ⟨σ, hProj_unit'⟩
  have hσ_rank : (evalPencil A B σ).rank = m := by
    refine le_antisymm ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin m)) ?_
    calc m = (G_perpᴴ * evalPencil A B σ).rank := by
          have hd := ((Matrix.isUnit_iff_isUnit_det _).mp hProj_unit).ne_zero
          simpa using (Matrix.rank_of_det_ne_zero hd).symm
      _ ≤ (evalPencil A B σ).rank := Matrix.rank_mul_le_right _ _
  have hnrank : normalRank A B = m :=
    le_antisymm ((normalRank_le_card_cols A B).trans_eq (Fintype.card_fin m))
      (calc m = (evalPencil A B σ).rank := hσ_rank.symm
        _ ≤ normalRank A B := rank_evalPencil_le_normalRank A B σ)
  have hPdet0 : P.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mul_conjTranspose_eq_one hPP)).ne_zero
  have heig_iff : ∀ lam : 𝕜,
      IsFiniteRegularEigenvalue (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam ↔
        IsFiniteRegularEigenvalue (G_perpᴴ * A) (G_perpᴴ * B) lam := by
    intro lam
    rw [isFiniteRegularEigenvalue_iff_det_eq_zero hreg_aug,
      isFiniteRegularEigenvalue_iff_det_eq_zero hreg_proj]
    have hdet := rectFullRank_evalPencil_det hm A B α P hPP lam
    dsimp only at hdet
    have hα0 : α ^ (n - m) ≠ 0 := pow_ne_zero _ hα
    constructor
    · intro ha
      rw [ha, mul_zero] at hdet
      exact (mul_eq_zero.mp hdet.symm).resolve_right hα0
    · intro hp
      rw [hp, zero_mul] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left hPdet0
  have heig_imp : ∀ lam : 𝕜, IsFiniteRegularEigenvalue A B lam →
      IsFiniteRegularEigenvalue (G_perpᴴ * A) (G_perpᴴ * B) lam := by
    intro lam hlam
    rw [isFiniteRegularEigenvalue_iff, hnrank] at hlam
    have hlt : (evalPencil A B lam).rank < Fintype.card (Fin m) := by simpa using hlam
    have hker_ne : LinearMap.ker (evalPencil A B lam).mulVecLin ≠ ⊥ := by
      have hdim := (evalPencil A B lam).mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hdim
      intro hbot
      rw [hbot, finrank_bot, add_zero] at hdim
      omega
    obtain ⟨x, hx_mem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hMx : evalPencil A B lam *ᵥ x = 0 := LinearMap.mem_ker.mp hx_mem
    rw [isFiniteRegularEigenvalue_iff_exists_rightEigenvector hreg_proj]
    refine ⟨x, hx0, ?_⟩
    calc evalPencil (G_perpᴴ * A) (G_perpᴴ * B) lam *ᵥ x
        = (G_perpᴴ * evalPencil A B lam) *ᵥ x := by
          simp only [evalPencil_def, Matrix.mul_sub, Matrix.mul_smul]
      _ = G_perpᴴ *ᵥ (evalPencil A B lam *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hMx, Matrix.mulVec_zero]
  have hzero_tail : ∀ (lam : 𝕜) (x : Fin m → 𝕜),
      IsRightEigenvector (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam
          ((Sum.elim x 0) ∘ (rectRowSplitEquiv hm).symm) ↔
        IsRightEigenvector A B lam x := by
    intro lam x
    let e := rectRowSplitEquiv hm
    have hne : (Sum.elim x (0 : Fin (n - m) → 𝕜)) ∘ e.symm ≠ 0 ↔ x ≠ 0 := by
      constructor
      · intro h hx
        apply h; ext i
        cases hi : e.symm i with
        | inl a => simp [Function.comp_apply, hx]
        | inr b => simp [Function.comp_apply, hi]
      · intro hx h
        apply hx; ext a
        have ha := congr_fun h (e (Sum.inl a))
        simpa [Function.comp_apply] using ha
    have hmul : evalPencil (rectFullRankAugA hm A G) (rectFullRankAugB hm B) lam *ᵥ
          ((Sum.elim x 0) ∘ e.symm) = evalPencil A B lam *ᵥ x := by
      rw [evalPencil_rectFullRankAug]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.coe_refl, id_eq, Function.comp_apply]
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
      dsimp only [e]
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, fromCols_apply_inl,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, evalPencil_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hne.mp h1, hmul ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hne.mpr h1, hmul.symm ▸ h2⟩⟩
  exact ⟨hreg_aug, hreg_proj, hnrank, heig_iff, heig_imp, hzero_tail⟩

/-- **Constructive Algorithm 1 full-rank realization (Section 5)**: when `(evalPencil A B σ).rank`
equals `m` (`m ≤ n`, `α ≠ 0`), running `m` steps of `borderedLUFactor` produces `s.r = 0`, unitary
`P`, unit lower triangular `L`, permutation `Q`, and invertible upper triangular `U₁₁`
satisfying all hypotheses of `rectFullRank_augmented_fac` and
`rectFullRank_regular_and_spectrum`. -/
theorem rectFullRank_borderedLUFactor {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    [StarRing 𝕜] (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (σ α : 𝕜) (hα : α ≠ 0)
    (hrank : (evalPencil A B σ).rank = m) :
    let s := borderedLUFactor hm (evalPencil A B σ) α
    s.r = 0 ∧
      ∃ (P L : Matrix (Fin n) (Fin n) 𝕜) (Q U₁₁ : Matrix (Fin m) (Fin m) 𝕜),
        P * Pᴴ = 1 ∧ IsUnit Q ∧ L.IsUnitLowerTriangular ∧ IsUnit U₁₁ ∧
          P * evalPencil A B σ * Q =
            L * (fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
              (rectRowSplitEquiv hm) (.refl (Fin m)) := by
  dsimp only
  set s := borderedLUFactor hm (evalPencil A B σ) α
  obtain ⟨_, hfac, _, hL_unit, _, hU_sub, _, _, hU₁₁_unit, _, hr2⟩ :=
    borderedLUFactor_correct hm (evalPencil A B σ) hα
  have hr0 : s.r = 0 := by rw [hr2, hrank, Nat.sub_self]
  refine ⟨hr0, ?_⟩
  let _ : IsEmpty (Fin s.r) := by rw [hr0]; exact Fin.isEmpty
  let eEmpty : Fin n ⊕ Fin s.r ≃ Fin n := Equiv.sumEmpty (Fin n) (Fin s.r)
  let P : Matrix (Fin n) (Fin n) 𝕜 := (s.σP.permMatrix 𝕜).reindex eEmpty eEmpty
  let L : Matrix (Fin n) (Fin n) 𝕜 := s.L.reindex eEmpty eEmpty
  let Q : Matrix (Fin m) (Fin m) 𝕜 := s.σQ.permMatrix 𝕜
  let U₁₁ : Matrix (Fin m) (Fin m) 𝕜 :=
    Matrix.of fun i j ↦ s.U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j
  have hPP : P * Pᴴ = 1 := by
    have hP0 : s.σP.permMatrix 𝕜 * (s.σP.permMatrix 𝕜)ᴴ = 1 := by
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
    rw [Matrix.conjTranspose_reindex, matrix_reindex_mul, hP0]
    ext i j; simp [Matrix.one_apply]
  have hQ : IsUnit Q := isUnit_permMatrix' s.σQ
  have hL : L.IsUnitLowerTriangular := by
    refine (Matrix.isUnitLowerTriangular_def _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij' : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin s.r) <
          finSumFinEquiv (Sum.inl j : Fin n ⊕ Fin s.r) :=
        Fin.lt_def.mpr (OrderDual.toDual_lt_toDual.mp hij)
      have h0 := hL_unit.apply_of_lt hij'
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at h0
      exact h0
    · have h0 := hL_unit.apply_diag (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin s.r))
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h0
      exact h0
  have hAV_re : (fromRows (evalPencil A B σ) s.Vᴴ).reindex eEmpty (.refl (Fin m)) =
      evalPencil A B σ := by
    ext i j; simp [eEmpty, Matrix.reindex_apply]
  have hU_re : s.U.reindex eEmpty (.refl (Fin m)) =
      (fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
        (rectRowSplitEquiv hm) (.refl (Fin m)) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
      id_eq, eEmpty, Equiv.sumEmpty_symm_apply]
    cases hx : (rectRowSplitEquiv hm).symm i with
    | inl a =>
      have ha : (⟨a.val, lt_of_lt_of_le a.isLt hm⟩ : Fin n) = i := by
        apply Fin.ext
        have := congrArg (fun z ↦ (rectRowSplitEquiv hm z).val) hx
        simpa using this.symm
      simp [U₁₁, fromRows_apply_inl, ha]
    | inr b =>
      have hi : m ≤ i.val := by
        have := congrArg (fun z ↦ (rectRowSplitEquiv hm z).val) hx
        simp at this
        omega
      simp only [fromRows_apply_inr, Matrix.zero_apply]
      have hfin : (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin s.r)).val = i.val := by simp
      exact hU_sub (Sum.inl i) j (by rw [hfin]; omega)
  have hLU : P * evalPencil A B σ * Q =
      L * (fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
        (rectRowSplitEquiv hm) (.refl (Fin m)) := by
    have hLmul : ∀ (X : Matrix (Fin n ⊕ Fin s.r) (Fin m) 𝕜),
        (X.reindex eEmpty (.refl (Fin m))) * Q = (X * Q).reindex eEmpty (.refl (Fin m)) := by
      intro X; ext i j; simp [Matrix.mul_apply, Matrix.reindex_apply]
    calc P * evalPencil A B σ * Q
        = P * (fromRows (evalPencil A B σ) s.Vᴴ).reindex eEmpty (.refl (Fin m)) * Q := by
          rw [hAV_re]
      _ = ((s.σP.permMatrix 𝕜 * fromRows (evalPencil A B σ) s.Vᴴ).reindex eEmpty (.refl (Fin m))) *
            Q := by
          rw [matrix_reindex_mul]
      _ = (s.σP.permMatrix 𝕜 * fromRows (evalPencil A B σ) s.Vᴴ * s.σQ.permMatrix 𝕜).reindex
            eEmpty (.refl (Fin m)) := hLmul _
      _ = (s.L * s.U).reindex eEmpty (.refl (Fin m)) := by rw [hfac]
      _ = L * s.U.reindex eEmpty (.refl (Fin m)) := (matrix_reindex_mul _ _ eEmpty eEmpty _).symm
      _ = L * (fromRows U₁₁ (0 : Matrix (Fin (n - m)) (Fin m) 𝕜)).reindex
            (rectRowSplitEquiv hm) (.refl (Fin m)) := by rw [hU_re]
  exact ⟨P, L, Q, U₁₁, hPP, hQ, hL, hU₁₁_unit, hLU⟩

end RectangularFullRank

section RectangularRankDeficient

/-- Reordering `Fin m ⊕ Fin ((n - m) + r) ≃ Fin n ⊕ Fin r` mapping `Fin m` to the first `m`
rows of `Fin n` and `Fin ((n - m) + r)` to the remaining `(n - m) + r` augmented rows (`m ≤ n`). -/
def rectBotExtendEquiv {n m r : ℕ} (hm : m ≤ n) :
    Fin m ⊕ Fin ((n - m) + r) ≃ Fin n ⊕ Fin r :=
  ((Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv.symm).trans
      (Equiv.sumAssoc (Fin m) (Fin (n - m)) (Fin r)).symm).trans
    (Equiv.sumCongr (rectRowSplitEquiv hm) (Equiv.refl (Fin r)))

private lemma rectBotExtendEquiv_inl {n m r : ℕ} (hm : m ≤ n) (i : Fin m) :
    rectBotExtendEquiv (r := r) hm (Sum.inl i) = Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ :=
  rfl

private lemma finSumFinEquiv_rectBotExtendEquiv_val {n m r : ℕ} (hm : m ≤ n)
    (x : Fin m ⊕ Fin ((n - m) + r)) :
    (finSumFinEquiv (rectBotExtendEquiv hm x)).val =
      match x with
      | Sum.inl i => i.val
      | Sum.inr t => m + t.val := by
  rcases x with i | t
  · simp [rectBotExtendEquiv_inl]
  · change (finSumFinEquiv (Equiv.sumCongr (rectRowSplitEquiv hm) (Equiv.refl (Fin r))
        ((Equiv.sumAssoc (Fin m) (Fin (n - m)) (Fin r)).symm
          (Sum.inr (finSumFinEquiv.symm t))))).val = m + t.val
    rcases h : finSumFinEquiv.symm t with a | b
    · have ha : a.val = t.val := by
        have := congrArg (fun z ↦ (finSumFinEquiv z).val) h
        simpa using this.symm
      simp [ha]
    · have hb : (n - m) + b.val = t.val := by
        have := congrArg (fun z ↦ (finSumFinEquiv z).val) h
        simpa using this.symm
      simp only [Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.coe_refl, id_eq, finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega

/-- Square `(n + r) × (n + r)` augmented matrix for rank-deficient rectangular pencils (`m ≤ n`):
`[A, W; Vᴴ, 0]` reindexed to `Fin n ⊕ Fin r` columns via `rectBotExtendEquiv hm`. -/
def rectDeficientAugA {n m r : ℕ} {𝕜 : Type*} [Zero 𝕜] [Star 𝕜] (hm : m ≤ n)
    (A : Matrix (Fin n) (Fin m) 𝕜) (W : Matrix (Fin n) (Fin ((n - m) + r)) 𝕜)
    (V : Matrix (Fin m) (Fin r) 𝕜) : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) 𝕜 :=
  (fromBlocks A W Vᴴ 0).reindex (.refl (Fin n ⊕ Fin r)) (rectBotExtendEquiv hm)

/-- Square `(n + r) × (n + r)` augmented `$B$`-matrix for rank-deficient rectangular pencils
(`m ≤ n`): `[B, 0; 0, 0]` reindexed to `Fin n ⊕ Fin r` columns via `rectBotExtendEquiv hm`. -/
def rectDeficientAugB {n m r : ℕ} {𝕜 : Type*} [Zero 𝕜] (hm : m ≤ n)
    (B : Matrix (Fin n) (Fin m) 𝕜) : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) 𝕜 :=
  (fromBlocks B (0 : Matrix (Fin n) (Fin ((n - m) + r)) 𝕜) 0 0).reindex
    (.refl (Fin n ⊕ Fin r)) (rectBotExtendEquiv hm)

@[simp]
theorem evalPencil_rectDeficientAug {n m r : ℕ} {𝕜 : Type*} [Ring 𝕜] [Star 𝕜] (hm : m ≤ n)
    (A B : Matrix (Fin n) (Fin m) 𝕜) (W : Matrix (Fin n) (Fin ((n - m) + r)) 𝕜)
    (V : Matrix (Fin m) (Fin r) 𝕜) (lam : 𝕜) :
    evalPencil (rectDeficientAugA hm A W V) (rectDeficientAugB hm B) lam =
      (fromBlocks (evalPencil A B lam) W Vᴴ 0).reindex
        (.refl (Fin n ⊕ Fin r)) (rectBotExtendEquiv hm) := by
  ext i j
  simp only [rectDeficientAugA, rectDeficientAugB, evalPencil_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
  rcases i with i | i <;> rcases (rectBotExtendEquiv hm).symm j with a | b <;> simp

private lemma rectDeficient_perm_block {n m r : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (σP : Equiv.Perm (Fin n ⊕ Fin r)) (hperm : BorderedPermInvariant m σP) :
    let eR := rectBotExtendEquiv (r := r) hm
    let P_rec := (σP.permMatrix 𝕜).reindex eR.symm (.refl (Fin n ⊕ Fin r))
    P_rec * P_recᴴ = 1 ∧ P_rec.toBlocks₂₂ = 0 := by
  intro eR P_rec
  have hP_mul : P_rec * P_recᴴ = 1 := by
    have hP0 : σP.permMatrix 𝕜 * (σP.permMatrix 𝕜)ᴴ = 1 := by
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
    rw [Matrix.conjTranspose_reindex, matrix_reindex_mul, hP0]
    ext x y; rcases x with i | i <;> rcases y with j | j <;> simp [Matrix.one_apply]
  have hP₂₂ : P_rec.toBlocks₂₂ = 0 := by
    ext t b
    simp only [P_rec, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.refl_symm, Equiv.coe_refl, id_eq, Matrix.zero_apply]
    have hm_le : m ≤ (finSumFinEquiv (eR (Sum.inr t))).val := by
      rw [finSumFinEquiv_rectBotExtendEquiv_val]
      exact Nat.le_add_right m t.val
    have himg : ∃ a' : Fin n, σP (eR (Sum.inr t)) = Sum.inl a' := by
      cases hy : eR (Sum.inr t) with
      | inl a =>
        have ha : m ≤ a.val := by simpa [hy] using hm_le
        exact hperm.1 a ha
      | inr b' => exact hperm.2 b'
    obtain ⟨a', ha'⟩ := himg
    change (σP.permMatrix 𝕜) (eR (Sum.inr t)) (Sum.inr b) = 0
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, ha']
  exact ⟨hP_mul, hP₂₂⟩

private lemma rectDeficient_LU_blocks {n m r : ℕ} {𝕜 : Type*} [Field 𝕜]
    (hm : m ≤ n) (L : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) 𝕜)
    (U : Matrix (Fin n ⊕ Fin r) (Fin m) 𝕜)
    (hL_unit : (L.reindex finSumFinEquiv finSumFinEquiv).IsUnitLowerTriangular)
    (hL_tail : ∀ x y : Fin n ⊕ Fin r, m ≤ (finSumFinEquiv y).val →
      L x y = if x = y then 1 else 0)
    (hU_sub : ∀ (x : Fin n ⊕ Fin r) (j : Fin m), j.val < (finSumFinEquiv x).val → U x j = 0) :
    let eR := rectBotExtendEquiv (r := r) hm
    let L_rec := L.reindex eR.symm eR.symm
    let L₁₁ := L_rec.toBlocks₁₁
    let L₂₁ := L_rec.toBlocks₂₁
    let U₁₁ : Matrix (Fin m) (Fin m) 𝕜 :=
      Matrix.of fun i j ↦ U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j
    L₁₁.IsUnitLowerTriangular ∧
      L_rec = fromBlocks L₁₁ 0 L₂₁ 1 ∧
      U.reindex eR.symm (.refl (Fin m)) = fromRows U₁₁ 0 := by
  intro eR L_rec L₁₁ L₂₁ U₁₁
  have hL₁₁_tri : L₁₁.IsUnitLowerTriangular := by
    refine (Matrix.isUnitLowerTriangular_def _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hij' : finSumFinEquiv (eR (Sum.inl i)) < finSumFinEquiv (eR (Sum.inl j)) := by
        rw [Fin.lt_def, finSumFinEquiv_rectBotExtendEquiv_val,
          finSumFinEquiv_rectBotExtendEquiv_val]
        exact OrderDual.toDual_lt_toDual.mp hij
      have h0 := hL_unit.apply_of_lt hij'
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at h0
      exact h0
    · have h0 := hL_unit.apply_diag (finSumFinEquiv (eR (Sum.inl i)))
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] at h0
      exact h0
  have hL_eq : L_rec = fromBlocks L₁₁ 0 L₂₁ 1 := by
    rw [← Matrix.fromBlocks_toBlocks L_rec]
    congr 1
    · ext i t
      have hlt : finSumFinEquiv (eR (Sum.inl i)) < finSumFinEquiv (eR (Sum.inr t)) := by
        rw [Fin.lt_def, finSumFinEquiv_rectBotExtendEquiv_val,
          finSumFinEquiv_rectBotExtendEquiv_val]
        exact lt_of_lt_of_le i.isLt (Nat.le_add_right m t.val)
      have h0 := hL_unit.apply_of_lt hlt
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply] at h0
      exact h0
    · ext t₁ t₂
      have hm_le : m ≤ (finSumFinEquiv (eR (Sum.inr t₂))).val := by
        rw [finSumFinEquiv_rectBotExtendEquiv_val]
        exact Nat.le_add_right m t₂.val
      have heq := hL_tail (eR (Sum.inr t₁)) (eR (Sum.inr t₂)) hm_le
      simpa [L_rec, Matrix.toBlocks₂₂, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply, eR.apply_eq_iff_eq] using heq
  have hU_eq : U.reindex eR.symm (.refl (Fin m)) = fromRows U₁₁ 0 := by
    ext x j
    rcases x with i | t
    · simp only [U₁₁, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.refl_symm, Equiv.coe_refl, id_eq, fromRows_apply_inl, Matrix.of_apply]
      rw [show eR (Sum.inl i) = Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ from
        rectBotExtendEquiv_inl hm i]
    · have hm_le : m ≤ (finSumFinEquiv (eR (Sum.inr t))).val := by
        rw [finSumFinEquiv_rectBotExtendEquiv_val]
        exact Nat.le_add_right m t.val
      simpa [Matrix.reindex_apply, fromRows_apply_inr] using
        hU_sub (eR (Sum.inr t)) j (lt_of_lt_of_le j.isLt hm_le)
  exact ⟨hL₁₁_tri, hL_eq, hU_eq⟩

private lemma rectDeficient_PnLU {r₁ r₂ c₁ c₂ c' 𝕜 : Type*}
    [Fintype r₁] [Fintype r₂] [Fintype c₁] [Fintype c₂] [Fintype c']
    [DecidableEq r₁] [DecidableEq r₂] [CommRing 𝕜] [StarRing 𝕜]
    {P : Matrix (r₁ ⊕ r₂) (c₁ ⊕ c₂) 𝕜} {Qtilde : Matrix c' c' 𝕜}
    {A : Matrix c₁ c' 𝕜} {V : Matrix c' c₂ 𝕜}
    {L₁₁ : Matrix r₁ r₁ 𝕜} {L₂₁ : Matrix r₂ r₁ 𝕜} {U₁₁ : Matrix r₁ c' 𝕜}
    (hP : P * Pᴴ = 1) (hP₂₂ : P.toBlocks₂₂ = 0) (α : 𝕜)
    (hleft : P * fromRows A Vᴴ * Qtilde =
      fromBlocks L₁₁ 0 L₂₁ (1 : Matrix r₂ r₂ 𝕜) * fromRows U₁₁ (0 : Matrix r₂ c' 𝕜)) :
    let L := fromBlocks L₁₁ 0 L₂₁ (1 : Matrix r₂ r₂ 𝕜)
    let W := α • P.toBlocks₂₁ᴴ
    let Q := fromBlocks Qtilde 0 0 (1 : Matrix r₂ r₂ 𝕜)
    let U := fromBlocks U₁₁ (0 : Matrix r₁ r₂ 𝕜) (0 : Matrix r₂ c' 𝕜) (α • (1 : Matrix r₂ r₂ 𝕜))
    P * fromBlocks A W Vᴴ 0 * Q = L * U := by
  intro L W Q U
  have hL0 : L * fromRows (0 : Matrix r₁ r₂ 𝕜) (α • (1 : Matrix r₂ r₂ 𝕜)) =
      fromRows (0 : Matrix r₁ r₂ 𝕜) (α • (1 : Matrix r₂ r₂ 𝕜)) := by
    dsimp only [L]
    rw [fromBlocks_mul_fromRows]
    simp
  have hPeq : P = fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ (0 : Matrix r₂ c₂ 𝕜) := by
    rw [← hP₂₂, Matrix.fromBlocks_toBlocks]
  have hW0 : fromRows W (0 : Matrix c₂ r₂ 𝕜) =
      Pᴴ * (L * fromRows (0 : Matrix r₁ r₂ 𝕜) (α • (1 : Matrix r₂ r₂ 𝕜))) := by
    rw [hL0]
    conv_rhs => rw [hPeq, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_mul_fromRows]
    simp only [Matrix.mul_zero, zero_add]
    ext x j
    rcases x with a | b <;> simp [W, Matrix.mul_smul]
  have hW_col : P * fromRows W (0 : Matrix c₂ r₂ 𝕜) =
      L * fromRows (0 : Matrix r₁ r₂ 𝕜) (α • (1 : Matrix r₂ r₂ 𝕜)) := by
    calc P * fromRows W (0 : Matrix c₂ r₂ 𝕜)
        = P * (Pᴴ * (L * fromRows 0 (α • (1 : Matrix r₂ r₂ 𝕜)))) := by rw [hW0]
      _ = (P * Pᴴ) * (L * fromRows 0 (α • (1 : Matrix r₂ r₂ 𝕜))) := by
          simp only [Matrix.mul_assoc]
      _ = L * fromRows 0 (α • (1 : Matrix r₂ r₂ 𝕜)) := by rw [hP, Matrix.one_mul]
  calc P * fromBlocks A W Vᴴ 0 * Q
      = P * fromCols (fromRows A Vᴴ) (fromRows W 0) * fromBlocks Qtilde 0 0 1 := by
        rw [Matrix.fromCols_fromRows_eq_fromBlocks]
    _ = fromCols (P * fromRows A Vᴴ * Qtilde) (P * fromRows W 0) := by
        rw [Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]
        simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one]
    _ = fromCols (L * fromRows U₁₁ 0) (L * fromRows 0 (α • (1 : Matrix r₂ r₂ 𝕜))) := by
        rw [hleft, hW_col]
    _ = L * fromCols (fromRows U₁₁ 0) (fromRows 0 (α • (1 : Matrix r₂ r₂ 𝕜))) := by
        rw [Matrix.mul_fromCols]
    _ = L * U := by rw [Matrix.fromCols_fromRows_eq_fromBlocks]

private lemma rectDeficient_W_full_rank {r₁ r₂ c₁ c₂ 𝕜 : Type*}
    [Fintype r₂] [Fintype c₁] [Fintype c₂]
    [DecidableEq r₁] [DecidableEq r₂] [Field 𝕜] [StarRing 𝕜]
    {P : Matrix (r₁ ⊕ r₂) (c₁ ⊕ c₂) 𝕜} (hP : P * Pᴴ = 1) (hP₂₂ : P.toBlocks₂₂ = 0)
    {α : 𝕜} (hα : α ≠ 0) :
    (α • P.toBlocks₂₁ᴴ).rank = Fintype.card r₂ := by
  have h22 : P.toBlocks₂₁ * P.toBlocks₂₁ᴴ = 1 := by
    have hb := congrArg Matrix.toBlocks₂₂ hP
    rw [← Matrix.fromBlocks_toBlocks P, fromBlocks_conjTranspose, fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₂₂, hP₂₂, Matrix.zero_mul, add_zero,
      ← Matrix.fromBlocks_one (l := r₁) (m := r₂) (α := 𝕜), Matrix.toBlocks_fromBlocks₂₂] at hb
    exact hb
  have hcard_le : Fintype.card r₂ ≤ P.toBlocks₂₁ᴴ.rank := by
    calc Fintype.card r₂
        = (1 : Matrix r₂ r₂ 𝕜).rank := Matrix.rank_one.symm
      _ = (P.toBlocks₂₁ * P.toBlocks₂₁ᴴ).rank := by rw [h22]
      _ ≤ P.toBlocks₂₁ᴴ.rank := Matrix.rank_mul_le_right _ _
  have hrank : P.toBlocks₂₁ᴴ.rank = Fintype.card r₂ :=
    le_antisymm (Matrix.rank_le_card_width _) hcard_le
  have hmul : α • P.toBlocks₂₁ᴴ = P.toBlocks₂₁ᴴ * (α • (1 : Matrix r₂ r₂ 𝕜)) := by
    simp [Matrix.mul_smul, Matrix.mul_one]
  have hdet : IsUnit (α • (1 : Matrix r₂ r₂ 𝕜)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ hα).isUnit
  rw [hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet, hrank]

private lemma rectDeficient_aug_isUnit {n m r : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (σ α : 𝕜) (hα : α ≠ 0)
    (σP : Equiv.Perm (Fin n ⊕ Fin r)) (σQ : Equiv.Perm (Fin m))
    (V : Matrix (Fin m) (Fin r) 𝕜) (W : Matrix (Fin n) (Fin ((n - m) + r)) 𝕜)
    (L₁₁ : Matrix (Fin m) (Fin m) 𝕜) (L₂₁ : Matrix (Fin ((n - m) + r)) (Fin m) 𝕜)
    (U₁₁ : Matrix (Fin m) (Fin m) 𝕜)
    (hL₁₁_tri : L₁₁.IsUnitLowerTriangular) (hU₁₁_unit : IsUnit U₁₁)
    (hPnLU : (σP.permMatrix 𝕜).reindex (rectBotExtendEquiv (r := r) hm).symm
          (.refl (Fin n ⊕ Fin r)) *
        fromBlocks (evalPencil A B σ) W Vᴴ 0 * fromBlocks (σQ.permMatrix 𝕜) 0 0 1 =
      fromBlocks L₁₁ 0 L₂₁ 1 * fromBlocks U₁₁ 0 0 (α • 1)) :
    IsUnit (evalPencil (rectDeficientAugA hm A W V) (rectDeficientAugB hm B) σ) := by
  let eR := rectBotExtendEquiv (r := r) hm
  let P_rec := (σP.permMatrix 𝕜).reindex eR.symm (.refl (Fin n ⊕ Fin r))
  let Qtilde := σQ.permMatrix 𝕜
  let M := evalPencil (rectDeficientAugA hm A W V) (rectDeficientAugB hm B) σ
  let Qblk : Matrix (Fin m ⊕ Fin ((n - m) + r)) (Fin m ⊕ Fin ((n - m) + r)) 𝕜 :=
    fromBlocks Qtilde 0 0 (1 : Matrix (Fin ((n - m) + r)) (Fin ((n - m) + r)) 𝕜)
  let Qre : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) 𝕜 := Qblk.reindex eR eR
  have hM : M = (fromBlocks (evalPencil A B σ) W Vᴴ 0).reindex (.refl _) eR :=
    evalPencil_rectDeficientAug hm A B W V σ
  have hPM : ((σP.permMatrix 𝕜) * M).reindex eR.symm eR.symm =
      P_rec * fromBlocks (evalPencil A B σ) W Vᴴ 0 := by
    calc ((σP.permMatrix 𝕜) * M).reindex eR.symm eR.symm
        = P_rec * M.reindex (.refl _) eR.symm :=
          (matrix_reindex_mul _ M eR.symm (.refl _) eR.symm).symm
      _ = P_rec * fromBlocks (evalPencil A B σ) W Vᴴ 0 := by
          rw [hM]; dsimp only [eR]; simp [Matrix.reindex_apply]
  have hre : ((σP.permMatrix 𝕜) * M * Qre).reindex eR.symm eR.symm =
      P_rec * fromBlocks (evalPencil A B σ) W Vᴴ 0 * Qblk := by
    calc ((σP.permMatrix 𝕜) * M * Qre).reindex eR.symm eR.symm
        = ((σP.permMatrix 𝕜) * M).reindex eR.symm eR.symm * Qre.reindex eR.symm eR.symm :=
          (matrix_reindex_mul _ Qre eR.symm eR.symm eR.symm).symm
      _ = P_rec * fromBlocks (evalPencil A B σ) W Vᴴ 0 * Qblk := by
          rw [hPM]; simp [Qre, Matrix.reindex_apply]
  have hL_det1 : L₁₁.det = 1 := Matrix.det_of_isUnitLowerTriangular hL₁₁_tri
  have hL₁₁_unit : IsUnit L₁₁ :=
    (Matrix.isUnit_iff_isUnit_det L₁₁).mpr (by rw [hL_det1]; exact isUnit_one)
  have hL_blk : IsUnit
      (fromBlocks L₁₁ 0 L₂₁ (1 : Matrix (Fin ((n - m) + r)) (Fin ((n - m) + r)) 𝕜)) :=
    Matrix.isUnit_fromBlocks_zero₁₂.mpr ⟨hL₁₁_unit, isUnit_one⟩
  have hα_unit : IsUnit (α • (1 : Matrix (Fin ((n - m) + r)) (Fin ((n - m) + r)) 𝕜)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ hα).isUnit
  have hU_blk : IsUnit
      (fromBlocks U₁₁ 0 0 (α • (1 : Matrix (Fin ((n - m) + r)) (Fin ((n - m) + r)) 𝕜))) :=
    Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hU₁₁_unit, hα_unit⟩
  have hPMQ_unit : IsUnit (σP.permMatrix 𝕜 * M * Qre) := by
    rw [← isUnit_reindex_iff eR.symm _, hre]
    change IsUnit (P_rec * fromBlocks (evalPencil A B σ) W Vᴴ 0 * Qblk)
    rw [hPnLU]
    exact hL_blk.mul hU_blk
  have hQre_unit : IsUnit Qre := (isUnit_reindex_iff eR Qblk).mpr
    (Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨isUnit_permMatrix' (𝕜 := 𝕜) σQ, isUnit_one⟩)
  obtain ⟨uP, huP⟩ := isUnit_permMatrix' (𝕜 := 𝕜) σP
  obtain ⟨uQ, huQ⟩ := hQre_unit
  change IsUnit M
  have hmid := ((Units.isUnit uP⁻¹).mul hPMQ_unit).mul (Units.isUnit uQ⁻¹)
  rw [← huP, ← huQ] at hmid
  simpa [mul_assoc] using hmid

private lemma rectDeficient_V_rank {n m r : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (σ : 𝕜)
    (W : Matrix (Fin n) (Fin ((n - m) + r)) 𝕜) (V : Matrix (Fin m) (Fin r) 𝕜)
    (hAug_unit : IsUnit (evalPencil (rectDeficientAugA hm A W V) (rectDeficientAugB hm B) σ)) :
    V.rank = r := by
  let eR := rectBotExtendEquiv (r := r) hm
  have hle : Vᴴ.rank ≤ r :=
    (Matrix.rank_le_card_height Vᴴ).trans_eq (Fintype.card_fin r)
  let J : Matrix (Fin r) (Fin n ⊕ Fin r) 𝕜 := fromCols 0 (1 : Matrix (Fin r) (Fin r) 𝕜)
  have hJ_rank : J.rank = r := by
    refine le_antisymm ((Matrix.rank_le_card_height J).trans_eq (Fintype.card_fin r)) ?_
    calc r = (1 : Matrix (Fin r) (Fin r) 𝕜).rank := by simp
      _ = (J * fromRows (0 : Matrix (Fin n) (Fin r) 𝕜) 1).rank := by
          rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
      _ ≤ J.rank := Matrix.rank_mul_le_left _ _
  let M := evalPencil (rectDeficientAugA hm A W V) (rectDeficientAugB hm B) σ
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hAug_unit
  have hJM_rank : (J * M).rank = r := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det M J hdetM, hJ_rank]
  have hJM_eq : J * M =
      Vᴴ * (fromCols (1 : Matrix (Fin m) (Fin m) 𝕜)
        (0 : Matrix (Fin m) (Fin ((n - m) + r)) 𝕜)).reindex (.refl _) eR := by
    have hM : M = (fromBlocks (evalPencil A B σ) W Vᴴ 0).reindex (.refl _) eR :=
      evalPencil_rectDeficientAug hm A B W V σ
    ext b j
    have hJM_bj : (J * M) b j =
        ∑ a₂ : Fin r, (if b = a₂ then (1 : 𝕜) else 0) *
          (fromBlocks (evalPencil A B σ) W Vᴴ 0) (Sum.inr a₂) (eR.symm j) := by
      simp [J, hM, Matrix.mul_apply, Matrix.one_apply]
    have hRHS_bj : (Vᴴ * (fromCols (1 : Matrix (Fin m) (Fin m) 𝕜)
          (0 : Matrix (Fin m) (Fin ((n - m) + r)) 𝕜)).reindex (.refl _) eR) b j =
        ∑ c : Fin m, Vᴴ b c *
          (fromCols (1 : Matrix (Fin m) (Fin m) 𝕜) 0) c (eR.symm j) := by
      simp [Matrix.mul_apply]
    rw [hJM_bj, hRHS_bj]
    cases hj : eR.symm j with
    | inl i =>
      simp only [fromBlocks_apply₂₁, fromCols_apply_inl, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, mul_ite, mul_one, mul_zero]
      simp
    | inr t => simp
  have hge : r ≤ Vᴴ.rank := by
    calc r = (J * M).rank := hJM_rank.symm
      _ ≤ Vᴴ.rank := by rw [hJM_eq]; exact Matrix.rank_mul_le_left _ _
  rw [← Matrix.rank_conjTranspose_of_field]
  exact le_antisymm hle hge

private theorem rectDeficient_of_spec {n m r : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (σ α : 𝕜) (hα : α ≠ 0)
    (σP : Equiv.Perm (Fin n ⊕ Fin r)) (σQ : Equiv.Perm (Fin m))
    (V : Matrix (Fin m) (Fin r) 𝕜) (L : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) 𝕜)
    (U : Matrix (Fin n ⊕ Fin r) (Fin m) 𝕜)
    (hfac : σP.permMatrix 𝕜 * fromRows (evalPencil A B σ) Vᴴ * σQ.permMatrix 𝕜 = L * U)
    (hperm : BorderedPermInvariant m σP)
    (hL_unit : (L.reindex finSumFinEquiv finSumFinEquiv).IsUnitLowerTriangular)
    (hL_tail : ∀ x y : Fin n ⊕ Fin r, m ≤ (finSumFinEquiv y).val →
      L x y = if x = y then 1 else 0)
    (hU_sub : ∀ (x : Fin n ⊕ Fin r) (j : Fin m), j.val < (finSumFinEquiv x).val → U x j = 0)
    (hU₁₁_tri : (Matrix.of fun i j : Fin m ↦
      U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j).IsUpperTriangular)
    (hU₁₁_unit : IsUnit (Matrix.of fun i j : Fin m ↦
      U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j))
    (hrank2 : r = m - (evalPencil A B σ).rank) :
    let eR := rectBotExtendEquiv (r := r) hm
    let P_rec := (σP.permMatrix 𝕜).reindex eR.symm (.refl (Fin n ⊕ Fin r))
    let Qtilde := σQ.permMatrix 𝕜
    let L_rec := L.reindex eR.symm eR.symm
    let L₁₁ := L_rec.toBlocks₁₁
    let L₂₁ := L_rec.toBlocks₂₁
    let U₁₁ : Matrix (Fin m) (Fin m) 𝕜 :=
      Matrix.of fun i j ↦ U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j
    let W := α • P_rec.toBlocks₂₁ᴴ
    let k := (evalPencil A B σ).rank
    r = m - k ∧
      (n - m) + r = n - k ∧
      P_rec.toBlocks₂₂ = 0 ∧
      L₁₁.IsUnitLowerTriangular ∧
      U₁₁.IsUpperTriangular ∧
      IsUnit U₁₁ ∧
      L_rec = fromBlocks L₁₁ 0 L₂₁ 1 ∧
      P_rec * fromBlocks (evalPencil A B σ) W Vᴴ 0 * fromBlocks Qtilde 0 0 1 =
        fromBlocks L₁₁ 0 L₂₁ 1 * fromBlocks U₁₁ 0 0 (α • 1) ∧
      W.rank = n - k ∧
      V.rank = m - k ∧
      IsUnit (evalPencil (rectDeficientAugA hm A W V) (rectDeficientAugB hm B) σ) := by
  intro eR P_rec Qtilde L_rec L₁₁ L₂₁ U₁₁ W k
  have hdim_k : (n - m) + r = n - k := by
    have hk_le : k ≤ m := (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin m)
    rw [hrank2]; omega
  obtain ⟨hP_mul, hP₂₂⟩ := rectDeficient_perm_block (𝕜 := 𝕜) hm σP hperm
  obtain ⟨hL₁₁_tri, hL_eq, hU_eq⟩ := rectDeficient_LU_blocks hm L U hL_unit hL_tail hU_sub
  have hleft : P_rec * fromRows (evalPencil A B σ) Vᴴ * Qtilde =
      fromBlocks L₁₁ 0 L₂₁ (1 : Matrix (Fin ((n - m) + r)) (Fin ((n - m) + r)) 𝕜) *
        fromRows U₁₁ 0 := by
    have hRmul : ∀ (X : Matrix (Fin n ⊕ Fin r) (Fin m) 𝕜),
        (X.reindex eR.symm (.refl (Fin m))) * Qtilde = (X * Qtilde).reindex eR.symm (.refl _) := by
      intro X; ext i j; simp [Matrix.mul_apply, Matrix.reindex_apply]
    calc P_rec * fromRows (evalPencil A B σ) Vᴴ * Qtilde
        = (P_rec * (fromRows (evalPencil A B σ) Vᴴ).reindex (.refl _) (.refl _)) * Qtilde := by
          rw [Matrix.reindex_refl_refl]
      _ = ((σP.permMatrix 𝕜 * fromRows (evalPencil A B σ) Vᴴ).reindex eR.symm (.refl (Fin m))) *
            Qtilde := by
          rw [matrix_reindex_mul (σP.permMatrix 𝕜) (fromRows (evalPencil A B σ) Vᴴ) eR.symm
            (.refl _) (.refl _)]
      _ = (σP.permMatrix 𝕜 * fromRows (evalPencil A B σ) Vᴴ * Qtilde).reindex
            eR.symm (.refl (Fin m)) := hRmul _
      _ = (L * U).reindex eR.symm (.refl (Fin m)) := by rw [hfac]
      _ = L_rec * U.reindex eR.symm (.refl (Fin m)) :=
          (matrix_reindex_mul L U eR.symm eR.symm (.refl (Fin m))).symm
      _ = fromBlocks L₁₁ 0 L₂₁ 1 * fromRows U₁₁ 0 := by rw [← hL_eq, hU_eq]
  have hPnLU := rectDeficient_PnLU hP_mul hP₂₂ α hleft
  have hW_rank : W.rank = n - k := by
    have hrW := rectDeficient_W_full_rank hP_mul hP₂₂ hα
    rw [Fintype.card_fin] at hrW
    rw [hrW, hdim_k]
  have hAug_unit :=
    rectDeficient_aug_isUnit hm A B σ α hα σP σQ V W L₁₁ L₂₁ U₁₁ hL₁₁_tri hU₁₁_unit hPnLU
  have hV_rank : V.rank = m - k := by
    rw [rectDeficient_V_rank hm A B σ W V hAug_unit, hrank2]
  exact ⟨hrank2, hdim_k, hP₂₂, hL₁₁_tri, hU₁₁_tri, hU₁₁_unit, hL_eq, hPnLU, hW_rank, hV_rank,
    hAug_unit⟩

/-- **Section 5 rank-deficient rectangular bordered LU & regularity theorem** (`\label{sec:rec}`,
lines 1940--1943): for any $A, B \in \mathbb{K}^{n \times m}$ with $m \le n$, shift $\sigma$,
and nonzero $\alpha \in \mathbb{K}$, running `m` steps of Algorithm 1 (`borderedLUFactor`) on
$A - \sigma B$ yields `s.r = m - k` ($k = (A - \sigma B).\mathrm{rank}$), border
$V \in \mathbb{K}^{m \times (m - k)}$ of full rank $m - k$, and border
$W \in \mathbb{K}^{n \times (n - k)}$ (`W = α • P_rec.toBlocks₂₁ᴴ`) of full rank $n - k$ such
that the square augmented pencil $\begin{bmatrix} A & W \\ V^* & 0 \end{bmatrix} - \lambda
\begin{bmatrix} B & 0 \\ 0 & 0 \end{bmatrix}$ of order $n + m - k$ admits an explicit LU
factorization and is invertible at $\sigma$ (hence `IsRegularPencil` over any infinite field). -/
theorem rectDeficient_borderedLUFactor {n m : ℕ} {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]
    [StarRing 𝕜] (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (σ α : 𝕜) (hα : α ≠ 0) :
    let s := borderedLUFactor hm (evalPencil A B σ) α
    let eR := rectBotExtendEquiv (r := s.r) hm
    let P_rec := (s.σP.permMatrix 𝕜).reindex eR.symm (.refl (Fin n ⊕ Fin s.r))
    let Qtilde := s.σQ.permMatrix 𝕜
    let L_rec := s.L.reindex eR.symm eR.symm
    let L₁₁ := L_rec.toBlocks₁₁
    let L₂₁ := L_rec.toBlocks₂₁
    let U₁₁ : Matrix (Fin m) (Fin m) 𝕜 :=
      Matrix.of fun i j ↦ s.U (Sum.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) j
    let W := α • P_rec.toBlocks₂₁ᴴ
    let k := (evalPencil A B σ).rank
    s.r = m - k ∧
      (n - m) + s.r = n - k ∧
      P_rec.toBlocks₂₂ = 0 ∧
      L₁₁.IsUnitLowerTriangular ∧
      U₁₁.IsUpperTriangular ∧
      IsUnit U₁₁ ∧
      L_rec = fromBlocks L₁₁ 0 L₂₁ 1 ∧
      P_rec * fromBlocks (evalPencil A B σ) W s.Vᴴ 0 * fromBlocks Qtilde 0 0 1 =
        fromBlocks L₁₁ 0 L₂₁ 1 * fromBlocks U₁₁ 0 0 (α • 1) ∧
      W.rank = n - k ∧
      s.V.rank = m - k ∧
      IsUnit (evalPencil (rectDeficientAugA hm A W s.V) (rectDeficientAugB hm B) σ) := by
  dsimp only
  set s := borderedLUFactor hm (evalPencil A B σ) α
  obtain ⟨_, hfac, _, hL_unit, hL_tail, hU_sub, _, hU₁₁_tri, hU₁₁_unit, _, hrank2⟩ :=
    borderedLUFactor_correct hm (evalPencil A B σ) hα
  exact rectDeficient_of_spec hm A B σ α hα s.σP s.σQ s.V s.L s.U hfac
    (borderedLUFactor_permInvariant hm (evalPencil A B σ) hα) hL_unit hL_tail hU_sub
    hU₁₁_tri hU₁₁_unit hrank2

/-- Over an infinite field, the rank-deficient rectangular augmented pencil from Algorithm 1 is
regular (`IsRegularPencil`). -/
theorem rectDeficient_borderedLUFactor_isRegularPencil {n m : ℕ} {𝕜 : Type*}
    [Field 𝕜] [Infinite 𝕜] [DecidableEq 𝕜] [StarRing 𝕜]
    (hm : m ≤ n) (A B : Matrix (Fin n) (Fin m) 𝕜) (σ α : 𝕜) (hα : α ≠ 0) :
    let s := borderedLUFactor hm (evalPencil A B σ) α
    let eR := rectBotExtendEquiv (r := s.r) hm
    let P_rec := (s.σP.permMatrix 𝕜).reindex eR.symm (.refl (Fin n ⊕ Fin s.r))
    let W := α • P_rec.toBlocks₂₁ᴴ
    IsRegularPencil (rectDeficientAugA hm A W s.V) (rectDeficientAugB hm B) := by
  have h := (rectDeficient_borderedLUFactor hm A B σ α hα).2.2.2.2.2.2.2.2.2.2
  exact (isRegularPencil_iff_exists_isUnit _ _).mpr ⟨σ, h⟩

end RectangularRankDeficient

end Papers.arxiv_2411_02895
