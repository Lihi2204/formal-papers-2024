module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh Kumar, P. R. Mishra, Susanta
   Samanta, Atul Gaur, "A Systematic Construction Approach for All $4\times 4$ Involutory MDS
   Matrices", arXiv:2404.08250, https://arxiv.org/abs/2404.08250, DOI:
   https://doi.org/10.1007/s12190-024-02142-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2404_08250.Preliminaries

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Even-Order Involutory MDS Matrix Characterizations (`arXiv:2404.08250`, Section 3 & Theorem 6)

This module formalizes Section 3 ("Construction of Involutory MDS Matrices") and Theorem 6 of
Yogesh Kumar, P. R. Mishra, Susanta Samanta, and Atul Gaur, *A Systematic Construction Approach
for All $4 \times 4$ Involutory MDS Matrices* (`arXiv:2404.08250`).

## Main definitions

* `Papers.arxiv_2404_08250.involutoryEquivSquareZero`: the bijection $M \mapsto M + I$ between
  involutory matrices and square-zero ("nilpotent of index 2") matrices in characteristic 2
  (`main.tex:149-151`).
* `Papers.arxiv_2404_08250.involutoryBlockForm`: the even-order involutory form
  $\begin{pmatrix} PC & PCP \\ C & CP \end{pmatrix} + I_{2n}$ (`main.tex:205-213`).
* `Papers.arxiv_2404_08250.yang2021Form` and `Papers.arxiv_2404_08250.samanta2023Form`: the
  even-order literature forms of [Yang2021] and [Samanta2023] (`main.tex:338-390`).

## Main results

* `Papers.arxiv_2404_08250.proposition_1`: Proposition 1 (`\label{prp:1}`, `main.tex:153-174`).
* `Papers.arxiv_2404_08250.theorem_2`: Theorem 2 (`\label{thm:2}`, `main.tex:182-199`).
* `Papers.arxiv_2404_08250.theorem_3`: Theorem 3 (`\label{thm:3}`, `main.tex:203-334`).
* `Papers.arxiv_2404_08250.yang2021Form_eq_involutoryBlockForm` and
  `Papers.arxiv_2404_08250.samanta2023Form_eq_involutoryBlockForm`: Section 3.1 equivalences
  (`main.tex:338-390`).
* `Papers.arxiv_2404_08250.theorem_6`: Theorem 6 (`\label{thm:6}`, `main.tex:958-1111`),
  row- and column-sum-`1` equivalence between `involutoryBlockForm P C` and `P`.
-/

public section

namespace Papers.arxiv_2404_08250

open scoped Matrix

/-! ### Bijection between involutory and square-zero matrices in characteristic 2 -/

section CharTwoBasic

private lemma add_self_matrix {ι R : Type*} [Ring R] [CharP R 2] (A : Matrix ι ι R) :
    A + A = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (A i j)

private lemma add_eq_zero_matrix {ι R : Type*} [Ring R] [CharP R 2] {A B : Matrix ι ι R} :
    A + B = 0 ↔ A = B := by
  constructor
  · intro h
    ext i j
    exact CharTwo.add_eq_zero.mp (congrFun (congrFun h i) j)
  · rintro rfl
    exact add_self_matrix A

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R] [CharP R 2]

/-- In characteristic 2, `(M + 1) ^ 2 = M ^ 2 + 1` for every square matrix `M`. -/
theorem add_one_sq_eq (M : Matrix ι ι R) : (M + 1) ^ 2 = M ^ 2 + 1 := by
  rw [sq, sq, mul_add, add_mul, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    add_assoc, ← add_assoc M M 1, add_self_matrix M, zero_add]

/-- In characteristic 2, `M + 1` is square-zero if and only if `M` is involutory. -/
theorem add_one_sq_eq_zero_iff (M : Matrix ι ι R) :
    (M + 1) ^ 2 = 0 ↔ IsInvolutory M := by
  rw [add_one_sq_eq, add_eq_zero_matrix, isInvolutory_iff]

/-- The bijection `M ↦ M + 1` between involutory matrices and square-zero ("nilpotent of index 2")
matrices over a ring of characteristic 2 (`main.tex:149-151`). -/
def involutoryEquivSquareZero :
    {M : Matrix ι ι R // IsInvolutory M} ≃ {N : Matrix ι ι R // N ^ 2 = 0} where
  toFun M := ⟨M.1 + 1, (add_one_sq_eq_zero_iff M.1).mpr M.2⟩
  invFun N := ⟨N.1 + 1, by
    rw [isInvolutory_iff, add_one_sq_eq, N.2, zero_add]⟩
  left_inv M := Subtype.ext <| by
    dsimp only
    rw [add_assoc, add_self_matrix (1 : Matrix ι ι R), add_zero]
  right_inv N := Subtype.ext <| by
    dsimp only
    rw [add_assoc, add_self_matrix (1 : Matrix ι ι R), add_zero]

end CharTwoBasic

/-! ### Proposition 1 and Theorem 2 (Rank characterizations) -/

section RankCharacterizations

variable {F : Type*} [Field F] [CharP F 2]

/-- General rank bound: for any square involutory matrix `M` over a field of characteristic 2,
`2 * (M + 1).rank ≤ Fintype.card ι`. -/
theorem two_mul_rank_add_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι F} (hM : IsInvolutory M) :
    2 * (M + 1).rank ≤ Fintype.card ι := by
  have hsq : (M + 1) * (M + 1) = 0 := by
    rw [← sq]
    exact (add_one_sq_eq_zero_iff M).mpr hM
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hsq
  omega

/-- **Proposition 1** (`\label{prp:1}`, `main.tex:153-174`):
let `M` be an `n × n` involutory matrix of even order over a field of characteristic 2. Then
`(M + 1) ^ 2 = 0` (square-zero, termed "nilpotent of index 2" in the paper; note `M + 1 ≠ 0`
whenever `M ≠ 1`) and `(M + 1).rank ≤ n / 2`. -/
theorem proposition_1 {n : ℕ} (hn : Even n) {M : Matrix (Fin n) (Fin n) F}
    (hM : IsInvolutory M) :
    (M + 1) ^ 2 = 0 ∧ IsNilpotent (M + 1) ∧ (M + 1).rank ≤ n / 2 := by
  have hsq : (M + 1) ^ 2 = 0 := (add_one_sq_eq_zero_iff M).mpr hM
  have hle : 2 * (M + 1).rank ≤ n := by
    simpa using two_mul_rank_add_one_le hM
  obtain ⟨k, rfl⟩ := hn
  exact ⟨hsq, ⟨2, hsq⟩, by omega⟩

/-- Specialization of Proposition 1 to explicit even order `2 * n`. -/
theorem proposition_1_two_mul {n : ℕ} {M : Matrix (Fin (2 * n)) (Fin (2 * n)) F}
    (hM : IsInvolutory M) :
    (M + 1) ^ 2 = 0 ∧ IsNilpotent (M + 1) ∧ (M + 1).rank ≤ n := by
  have h := proposition_1 ⟨n, two_mul n⟩ hM
  have h2 := h.2.2
  have hdiv : 2 * n / 2 = n := Nat.mul_div_right n (by norm_num)
  rw [hdiv] at h2
  exact ⟨h.1, h.2.1, h2⟩

omit [CharP F 2] in
/-- If the bottom-left `n × n` block of `N` is nonsingular, then `n ≤ N.rank`. -/
theorem le_rank_of_isUnit_toBlock₂₁ {n : ℕ} {N : Matrix (Fin (2 * n)) (Fin (2 * n)) F}
    (hC : IsUnit (toBlock₂₁ N)) :
    n ≤ N.rank := by
  have hsub : toBlock₂₁ N =
      N.submatrix (fun i : Fin n ↦ finTwoEquiv n (Sum.inr i))
        (fun j : Fin n ↦ finTwoEquiv n (Sum.inl j)) := by
    ext i j
    exact toBlock₂₁_apply N i j
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ = (toBlock₂₁ N).rank := (Matrix.rank_of_isUnit (toBlock₂₁ N) hC).symm
    _ ≤ N.rank := by
      rw [hsub]
      exact Matrix.rank_submatrix_le N _ _

/-- For any involutory matrix `M ∈ L_{2n}` over a field of characteristic 2, `(M + 1).rank = n`. -/
theorem rank_add_one_eq_of_inBlockNonsing {n : ℕ}
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) F}
    (hInv : IsInvolutory M) (hL : InBlockNonsing M) :
    (M + 1).rank = n := by
  have hle : (M + 1).rank ≤ n := (proposition_1_two_mul hInv).2.2
  have hge : n ≤ (M + 1).rank := by
    apply le_rank_of_isUnit_toBlock₂₁
    rw [toBlock₂₁_add, toBlock₂₁_one, add_zero]
    exact hL.isUnit₂₁
  exact le_antisymm hle hge

/-- **Theorem 2** (`\label{thm:2}`, `main.tex:182-199`):
if `M` is an involutory MDS matrix of order `2 * n` over a field of characteristic 2 (in
particular `M ∈ L_{2n}`), then `(M + 1).rank = n`. -/
theorem theorem_2 {n : ℕ} {M : Matrix (Fin (2 * n)) (Fin (2 * n)) F}
    (hInv : IsInvolutory M) (hMDS : IsMDSMatrix M) :
    (M + 1).rank = n :=
  rank_add_one_eq_of_inBlockNonsing hInv hMDS.inBlockNonsing

end RankCharacterizations

/-! ### Theorem 3: Even-order involutory block form -/

section InvolutoryBlockForm

/-- The even-order involutory block form (`\label{Eqn_IMDS_even}`, `main.tex:205-213`):
`blockMatrix (P * C) (P * C * P) C (C * P) + 1`. -/
def involutoryBlockForm {n : ℕ} {R : Type*} [Semiring R]
    (P C : Matrix (Fin n) (Fin n) R) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  blockMatrix (P * C) (P * C * P) C (C * P) + 1

/-- Block expansion of `involutoryBlockForm P C`. -/
theorem involutoryBlockForm_eq_blockMatrix {n : ℕ} {R : Type*} [Semiring R]
    (P C : Matrix (Fin n) (Fin n) R) :
    involutoryBlockForm P C = blockMatrix (P * C + 1) (P * C * P) C (C * P + 1) := by
  rw [involutoryBlockForm, ← blockMatrix_one, blockMatrix_add, add_zero, add_zero]

@[simp]
theorem toBlock₁₁_involutoryBlockForm {n : ℕ} {R : Type*} [Semiring R]
    (P C : Matrix (Fin n) (Fin n) R) :
    toBlock₁₁ (involutoryBlockForm P C) = P * C + 1 := by
  rw [involutoryBlockForm_eq_blockMatrix, toBlock₁₁_blockMatrix]

@[simp]
theorem toBlock₁₂_involutoryBlockForm {n : ℕ} {R : Type*} [Semiring R]
    (P C : Matrix (Fin n) (Fin n) R) :
    toBlock₁₂ (involutoryBlockForm P C) = P * C * P := by
  rw [involutoryBlockForm_eq_blockMatrix, toBlock₁₂_blockMatrix]

@[simp]
theorem toBlock₂₁_involutoryBlockForm {n : ℕ} {R : Type*} [Semiring R]
    (P C : Matrix (Fin n) (Fin n) R) :
    toBlock₂₁ (involutoryBlockForm P C) = C := by
  rw [involutoryBlockForm_eq_blockMatrix, toBlock₂₁_blockMatrix]

@[simp]
theorem toBlock₂₂_involutoryBlockForm {n : ℕ} {R : Type*} [Semiring R]
    (P C : Matrix (Fin n) (Fin n) R) :
    toBlock₂₂ (involutoryBlockForm P C) = C * P + 1 := by
  rw [involutoryBlockForm_eq_blockMatrix, toBlock₂₂_blockMatrix]

/-- Every matrix `involutoryBlockForm P C` over a ring of characteristic 2 is involutory. -/
theorem isInvolutory_involutoryBlockForm {n : ℕ} {R : Type*} [Ring R] [CharP R 2]
    (P C : Matrix (Fin n) (Fin n) R) :
    IsInvolutory (involutoryBlockForm P C) := by
  rw [← add_one_sq_eq_zero_iff, involutoryBlockForm, add_assoc,
    add_self_matrix (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R), add_zero, sq, blockMatrix_mul]
  have h11 : P * C * (P * C) + P * C * P * C = 0 := by
    rw [← Matrix.mul_assoc (P * C) P C, add_self_matrix]
  have h12 : P * C * (P * C * P) + P * C * P * (C * P) = 0 := by
    simp only [Matrix.mul_assoc]
    exact add_self_matrix _
  have h21 : C * (P * C) + C * P * C = 0 := by
    rw [Matrix.mul_assoc C P C, add_self_matrix]
  have h22 : C * (P * C * P) + C * P * (C * P) = 0 := by
    simp only [Matrix.mul_assoc]
    exact add_self_matrix _
  rw [h11, h12, h21, h22, blockMatrix_zero]

/-- Uniqueness of `(P, C)` in `involutoryBlockForm P C` when `C` is nonsingular. -/
theorem involutoryBlockForm_eq_iff {n : ℕ} {R : Type*} [CommRing R]
    {P₁ C₁ P₂ C₂ : Matrix (Fin n) (Fin n) R} (hC₁ : IsUnit C₁) :
    involutoryBlockForm P₁ C₁ = involutoryBlockForm P₂ C₂ ↔ P₁ = P₂ ∧ C₁ = C₂ := by
  constructor
  · intro h
    have hC : C₁ = C₂ := by
      simpa using congrArg toBlock₂₁ h
    subst hC
    have hCP : C₁ * P₁ + 1 = C₁ * P₂ + 1 := by
      simpa using congrArg toBlock₂₂ h
    have hCP' : C₁ * P₁ = C₁ * P₂ := add_right_cancel hCP
    have hP : P₁ = P₂ := by
      have hmul := congrArg (fun X ↦ C₁⁻¹ * X) hCP'
      have hinv : C₁⁻¹ * C₁ = 1 :=
        Matrix.nonsing_inv_mul C₁ ((Matrix.isUnit_iff_isUnit_det C₁).mp hC₁)
      rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
        at hmul
      exact hmul
    exact ⟨hP, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma eq_zero_of_rank_fromBlocks_zero_right {n : ℕ} {F : Type*} [Field F]
    {X C : Matrix (Fin n) (Fin n) F} (hC : IsUnit C)
    (hrank : (Matrix.fromBlocks 0 X C 0).rank ≤ n) :
    X = 0 := by
  by_contra hX
  have hex : ∃ i₀ j₀ : Fin n, X i₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hX (Matrix.ext hall)
  obtain ⟨i₀, j₀, hXij⟩ := hex
  set A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := Matrix.fromBlocks 0 X C 0
  let f : Fin n ⊕ Unit → Fin n ⊕ Fin n := Sum.elim Sum.inl (fun _ ↦ Sum.inr j₀)
  let v : Fin n ⊕ Unit → (Fin n ⊕ Fin n → F) := fun k ↦ A.col (f k)
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h_inl : ∀ i : Fin n, g (Sum.inr ()) * X i j₀ = 0 := by
      intro i
      have hi := congrFun hg (Sum.inl i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton] at hi
      have hleft : ∑ x : Fin n, g (Sum.inl x) * v (Sum.inl x) (Sum.inl i) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [v, f, A, Matrix.col_apply]
      rw [hleft, zero_add] at hi
      simpa [v, f, A, Matrix.col_apply] using hi
    have hgr : g (Sum.inr ()) = 0 :=
      (mul_eq_zero.mp (h_inl i₀)).resolve_right hXij
    have h_inr : C *ᵥ (fun x : Fin n ↦ g (Sum.inl x)) = 0 := by
      ext i
      have hi := congrFun hg (Sum.inr i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, hgr, zero_mul,
        add_zero] at hi
      simpa [Matrix.mulVec, dotProduct, v, f, A, Matrix.col_apply, mul_comm] using hi
    have hgl : (fun x : Fin n ↦ g (Sum.inl x)) = 0 := by
      have hinv : C⁻¹ * C = 1 :=
        Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
      calc
        (fun x : Fin n ↦ g (Sum.inl x)) = (1 : Matrix (Fin n) (Fin n) F) *ᵥ _ :=
          (Matrix.one_mulVec _).symm
        _ = (C⁻¹ * C) *ᵥ _ := by rw [hinv]
        _ = C⁻¹ *ᵥ (C *ᵥ _) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = C⁻¹ *ᵥ 0 := by rw [h_inr]
        _ = 0 := Matrix.mulVec_zero _
    rintro (x | ⟨⟩)
    · exact congrFun hgl x
    · exact hgr
  have hsub : Set.range v ⊆ Set.range A.col := by
    rintro _ ⟨k, rfl⟩
    exact ⟨f k, rfl⟩
  have hle : n + 1 ≤ A.rank := by
    calc
      n + 1 = Fintype.card (Fin n ⊕ Unit) := by simp
      _ = Module.finrank F (Submodule.span F (Set.range v)) := (finrank_span_eq_card hv).symm
      _ ≤ Module.finrank F (Submodule.span F (Set.range A.col)) :=
        Submodule.finrank_mono (Submodule.span_mono hsub)
      _ = A.rank := (Matrix.rank_eq_finrank_span_cols A).symm
  omega

/-- **Theorem 3** (`\label{thm:3}`, `main.tex:203-334`):
let `M ∈ L_{2n}` over a field of characteristic 2. Then `M` is involutory if and only if
`M = involutoryBlockForm P C` for some `n × n` nonsingular matrices `P` and `C`. -/
theorem theorem_3 {n : ℕ} {F : Type*} [Field F] [CharP F 2]
    {M : Matrix (Fin (2 * n)) (Fin (2 * n)) F} (hL : InBlockNonsing M) :
    IsInvolutory M ↔
      ∃ P C : Matrix (Fin n) (Fin n) F, IsUnit P ∧ IsUnit C ∧ M = involutoryBlockForm P C := by
  constructor
  · intro hInv
    set N : Matrix (Fin (2 * n)) (Fin (2 * n)) F := M + 1
    set A := toBlock₁₁ N
    set B := toBlock₁₂ N
    set C := toBlock₂₁ N
    set D := toBlock₂₂ N
    have hN_blocks : N = blockMatrix A B C D := (blockMatrix_toBlocks N).symm
    have hB_eq : B = toBlock₁₂ M := by
      change toBlock₁₂ (M + 1) = toBlock₁₂ M
      rw [toBlock₁₂_add, toBlock₁₂_one, add_zero]
    have hC_eq : C = toBlock₂₁ M := by
      change toBlock₂₁ (M + 1) = toBlock₂₁ M
      rw [toBlock₂₁_add, toBlock₂₁_one, add_zero]
    have hB_unit : IsUnit B := hB_eq ▸ hL.isUnit₁₂
    have hC_unit : IsUnit C := hC_eq ▸ hL.isUnit₂₁
    have hC_det : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_unit
    have hCCinv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_det
    have hCinvC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_det
    set P : Matrix (Fin n) (Fin n) F := A * C⁻¹
    set Q : Matrix (Fin n) (Fin n) F := C⁻¹ * D
    have hPC : P * C = A := by rw [Matrix.mul_assoc, hCinvC, Matrix.mul_one]
    have hCQ : C * Q = D := by rw [← Matrix.mul_assoc, hCCinv, Matrix.one_mul]
    let L : Matrix (Fin (2 * n)) (Fin (2 * n)) F := blockMatrix 1 P 0 1
    let R : Matrix (Fin (2 * n)) (Fin (2 * n)) F := blockMatrix 1 Q 0 1
    have hLL : L * L = 1 := by
      simp only [L, blockMatrix_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, add_self_matrix, blockMatrix_one]
    have hRR : R * R = 1 := by
      simp only [R, blockMatrix_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
        Matrix.zero_mul, add_zero, zero_add, add_self_matrix, blockMatrix_one]
    have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp ⟨⟨L, L, hLL, hLL⟩, rfl⟩
    have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp ⟨⟨R, R, hRR, hRR⟩, rfl⟩
    have hLNR : L * N * R = blockMatrix 0 (B + P * C * Q) C 0 := by
      rw [hN_blocks]
      simp only [L, R, blockMatrix_mul, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, zero_add, add_zero]
      rw [hPC, add_self_matrix, Matrix.zero_mul, zero_add, ← hCQ, ← Matrix.mul_assoc P C Q, hPC,
        add_self_matrix]
    have hN_rank : N.rank = n := rank_add_one_eq_of_inBlockNonsing hInv hL
    have hLNR_rank : (L * N * R).rank = n := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det R (L * N) hR_det,
        Matrix.rank_mul_eq_right_of_isUnit_det L N hL_det, hN_rank]
    have hfrom_rank : (Matrix.fromBlocks 0 (B + P * C * Q) C 0).rank ≤ n := by
      have hre : (blockMatrix 0 (B + P * C * Q) C 0).rank =
          (Matrix.fromBlocks 0 (B + P * C * Q) C 0).rank := by
        rw [blockMatrix_eq_reindex_fromBlocks]
        exact Matrix.rank_reindex (finTwoEquiv n) (finTwoEquiv n) _
      rw [← hre, ← hLNR, hLNR_rank]
    have hB_zero : B + P * C * Q = 0 :=
      eq_zero_of_rank_fromBlocks_zero_right hC_unit hfrom_rank
    have hB_eq_PCQ : B = P * C * Q := add_eq_zero_matrix.mp hB_zero
    have hP_unit : IsUnit P := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro hdetP
      have hdetB : B.det = 0 := by
        rw [hB_eq_PCQ, Matrix.det_mul, Matrix.det_mul, hdetP, zero_mul, zero_mul]
      exact ((Matrix.isUnit_iff_isUnit_det B).mp hB_unit).ne_zero hdetB
    have hN_form : N = blockMatrix (P * C) (P * C * Q) C (C * Q) := by
      rw [hN_blocks, hB_eq_PCQ, ← hPC, ← hCQ]
    have hN_sq : N * N = 0 := by
      rw [← sq]
      exact (add_one_sq_eq_zero_iff M).mpr hInv
    have htop : P * C * (P * C) + P * C * Q * C = 0 := by
      have h11 := congrArg toBlock₁₁ hN_sq
      rw [hN_form, blockMatrix_mul, toBlock₁₁_blockMatrix, ← blockMatrix_zero,
        toBlock₁₁_blockMatrix] at h11
      exact h11
    have hPQ : P = Q := by
      have hfact : P * C * (P + Q) * C = 0 := by
        calc
          P * C * (P + Q) * C = P * C * (P * C) + P * C * Q * C := by
            simp only [mul_add, add_mul, Matrix.mul_assoc]
          _ = 0 := htop
      have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
      have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
      have hsum : P + Q = 0 := by
        calc
          P + Q = (C⁻¹ * P⁻¹) * (P * C * (P + Q) * C) * C⁻¹ := by
            simp only [Matrix.mul_assoc]
            rw [hCCinv, Matrix.mul_one, ← Matrix.mul_assoc P⁻¹ P, hPinvP, Matrix.one_mul,
              ← Matrix.mul_assoc C⁻¹ C, hCinvC, Matrix.one_mul]
          _ = (C⁻¹ * P⁻¹) * 0 * C⁻¹ := by rw [hfact]
          _ = 0 := by simp
      exact add_eq_zero_matrix.mp hsum
    refine ⟨P, C, hP_unit, hC_unit, ?_⟩
    rw [involutoryBlockForm]
    calc
      M = (M + 1) + 1 := by
        rw [add_assoc, add_self_matrix (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) F), add_zero]
      _ = N + 1 := rfl
      _ = blockMatrix (P * C) (P * C * P) C (C * P) + 1 := by rw [hN_form, ← hPQ]
  · rintro ⟨P, C, _, _, rfl⟩
    exact isInvolutory_involutoryBlockForm P C

end InvolutoryBlockForm

/-! ### Section 3.1: Relation to literature matrix forms -/

section LiteratureForms

variable {n : ℕ} {F : Type*} [Field F] [CharP F 2]

/-- Matrix form of Yang et al. [Yang2021] (`main.tex:343-348`). -/
noncomputable def yang2021Form (A₁ A₂ : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  blockMatrix A₁ A₂ (A₂⁻¹ * (1 + A₁ ^ 2)) (A₂⁻¹ * A₁ * A₂)

/-- Equivalence between the [Yang2021] matrix form and `involutoryBlockForm P C` with
`P = (1 + A₁)⁻¹ * A₂` and `C = A₂⁻¹ * (1 + A₁ ^ 2)` (`main.tex:351-364`). -/
theorem yang2021Form_eq_involutoryBlockForm {A₁ A₂ : Matrix (Fin n) (Fin n) F}
    (hA₂ : IsUnit A₂) (h1A₁sq : IsUnit (1 + A₁ ^ 2)) :
    let P := (1 + A₁)⁻¹ * A₂
    let C := A₂⁻¹ * (1 + A₁ ^ 2)
    IsUnit P ∧ IsUnit C ∧ yang2021Form A₁ A₂ = involutoryBlockForm P C := by
  have hsq : (1 + A₁) ^ 2 = 1 + A₁ ^ 2 := by
    rw [add_comm 1 A₁, add_one_sq_eq A₁, add_comm]
  have h1A₁ : IsUnit (1 + A₁) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hdet : (1 + A₁ ^ 2).det = 0 := by
      rw [← hsq, sq, Matrix.det_mul, h0, zero_mul]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h1A₁sq).ne_zero hdet
  have hA₂_det : IsUnit A₂.det := (Matrix.isUnit_iff_isUnit_det A₂).mp hA₂
  have h1A₁_det : IsUnit (1 + A₁).det := (Matrix.isUnit_iff_isUnit_det _).mp h1A₁
  have hA₂inv : A₂ * A₂⁻¹ = 1 := Matrix.mul_nonsing_inv A₂ hA₂_det
  have hA₂inv' : A₂⁻¹ * A₂ = 1 := Matrix.nonsing_inv_mul A₂ hA₂_det
  have h1inv : (1 + A₁)⁻¹ * (1 + A₁) = 1 := Matrix.nonsing_inv_mul (1 + A₁) h1A₁_det
  have h1inv' : (1 + A₁) * (1 + A₁)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + A₁) h1A₁_det
  have hA₂inv_unit : IsUnit A₂⁻¹ :=
    ⟨⟨A₂⁻¹, A₂, hA₂inv', hA₂inv⟩, rfl⟩
  have h1inv_unit : IsUnit (1 + A₁)⁻¹ :=
    ⟨⟨(1 + A₁)⁻¹, 1 + A₁, h1inv, h1inv'⟩, rfl⟩
  dsimp only
  refine ⟨h1inv_unit.mul hA₂, hA₂inv_unit.mul h1A₁sq, ?_⟩
  rw [yang2021Form, involutoryBlockForm_eq_blockMatrix, blockMatrix_inj]
  have hPC : (1 + A₁)⁻¹ * A₂ * (A₂⁻¹ * (1 + A₁ ^ 2)) = 1 + A₁ := by
    calc
      (1 + A₁)⁻¹ * A₂ * (A₂⁻¹ * (1 + A₁ ^ 2))
          = (1 + A₁)⁻¹ * (A₂ * A₂⁻¹) * ((1 + A₁) * (1 + A₁)) := by
            rw [← hsq, sq]
            simp only [Matrix.mul_assoc]
      _ = ((1 + A₁)⁻¹ * (1 + A₁)) * (1 + A₁) := by
            rw [hA₂inv, Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 + A₁ := by rw [h1inv, Matrix.one_mul]
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [hPC, add_comm 1 A₁, add_assoc, add_self_matrix (1 : Matrix (Fin n) (Fin n) F), add_zero]
  · rw [hPC, ← Matrix.mul_assoc, h1inv', Matrix.one_mul]
  · calc
      A₂⁻¹ * A₁ * A₂ = A₂⁻¹ * (1 + A₁ + 1) * A₂ := by
        rw [add_comm 1 A₁, add_assoc, add_self_matrix (1 : Matrix (Fin n) (Fin n) F), add_zero]
      _ = A₂⁻¹ * (1 + A₁) * A₂ + A₂⁻¹ * A₂ := by
        simp only [mul_add, add_mul, Matrix.mul_one]
      _ = A₂⁻¹ * ((1 + A₁) * (1 + A₁)) * ((1 + A₁)⁻¹ * A₂) + 1 := by
        rw [hA₂inv']
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (1 + A₁) (1 + A₁)⁻¹, h1inv', Matrix.one_mul]
      _ = A₂⁻¹ * (1 + A₁ ^ 2) * ((1 + A₁)⁻¹ * A₂) + 1 := by
        rw [← sq, hsq]

/-- Matrix form of Samanta et al. [Samanta2023] (`main.tex:370-375`). -/
noncomputable def samanta2023Form (A₁ A₃ : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  blockMatrix A₁ ((1 + A₁ ^ 2) * A₃⁻¹) A₃ (A₃ * A₁ * A₃⁻¹)

/-- Equivalence between the [Samanta2023] matrix form and `involutoryBlockForm P C` with
`P = (1 + A₁) * A₃⁻¹` and `C = A₃` (`main.tex:377-390`). -/
theorem samanta2023Form_eq_involutoryBlockForm {A₁ A₃ : Matrix (Fin n) (Fin n) F}
    (hA₃ : IsUnit A₃) (h1A₁sq : IsUnit (1 + A₁ ^ 2)) :
    let P := (1 + A₁) * A₃⁻¹
    let C := A₃
    IsUnit P ∧ IsUnit C ∧ samanta2023Form A₁ A₃ = involutoryBlockForm P C := by
  have hsq : (1 + A₁) ^ 2 = 1 + A₁ ^ 2 := by
    rw [add_comm 1 A₁, add_one_sq_eq A₁, add_comm]
  have h1A₁ : IsUnit (1 + A₁) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    have hdet : (1 + A₁ ^ 2).det = 0 := by
      rw [← hsq, sq, Matrix.det_mul, h0, zero_mul]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp h1A₁sq).ne_zero hdet
  have hA₃_det : IsUnit A₃.det := (Matrix.isUnit_iff_isUnit_det A₃).mp hA₃
  have hA₃inv : A₃ * A₃⁻¹ = 1 := Matrix.mul_nonsing_inv A₃ hA₃_det
  have hA₃inv' : A₃⁻¹ * A₃ = 1 := Matrix.nonsing_inv_mul A₃ hA₃_det
  have hA₃inv_unit : IsUnit A₃⁻¹ := ⟨⟨A₃⁻¹, A₃, hA₃inv', hA₃inv⟩, rfl⟩
  dsimp only
  refine ⟨h1A₁.mul hA₃inv_unit, hA₃, ?_⟩
  rw [samanta2023Form, involutoryBlockForm_eq_blockMatrix, blockMatrix_inj]
  have hPC : (1 + A₁) * A₃⁻¹ * A₃ = 1 + A₁ := by
    rw [Matrix.mul_assoc, hA₃inv', Matrix.mul_one]
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [hPC, add_comm 1 A₁, add_assoc, add_self_matrix (1 : Matrix (Fin n) (Fin n) F), add_zero]
  · rw [hPC, ← Matrix.mul_assoc, ← sq, hsq]
  · calc
      A₃ * A₁ * A₃⁻¹ = A₃ * (1 + A₁ + 1) * A₃⁻¹ := by
        rw [add_comm 1 A₁, add_assoc, add_self_matrix (1 : Matrix (Fin n) (Fin n) F), add_zero]
      _ = A₃ * ((1 + A₁) * A₃⁻¹) + A₃ * A₃⁻¹ := by
        simp only [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = A₃ * ((1 + A₁) * A₃⁻¹) + 1 := by rw [hA₃inv]

end LiteratureForms

/-! ### Theorem 6: Constant row and column sums equal to 1 -/

section RowColSums

private lemma rowSum_eq_mulVec_one {ι F : Type*} [Fintype ι] [Field F] (A : Matrix ι ι F) :
    (∀ i, ∑ j, A i j = 1) ↔ A *ᵥ (fun _ ↦ (1 : F)) = fun _ ↦ 1 := by
  simp [funext_iff, Matrix.mulVec, dotProduct]

private lemma colSum_eq_vecMul_one {ι F : Type*} [Fintype ι] [Field F] (A : Matrix ι ι F) :
    (∀ j, ∑ i, A i j = 1) ↔ (fun _ ↦ (1 : F)) ᵥ* A = fun _ ↦ 1 := by
  simp [funext_iff, Matrix.vecMul, dotProduct]

variable {n : ℕ} {F : Type*} [Field F] [CharP F 2]

/-- Row-sum half of Theorem 6: for `C` nonsingular, every row sum of
`involutoryBlockForm P C` equals `1` if and only if every row sum of `P` equals `1`. -/
theorem rowSum_involutoryBlockForm_eq_one_iff {P C : Matrix (Fin n) (Fin n) F} (hC : IsUnit C) :
    (∀ i, ∑ j, involutoryBlockForm P C i j = 1) ↔ (∀ i, ∑ j, P i j = 1) := by
  let J : Fin n → F := fun _ ↦ 1
  have h1 : (fun _ : Fin (2 * n) ↦ (1 : F)) = Sum.elim J J ∘ (finTwoEquiv n).symm := by
    ext i
    simp only [Function.comp_apply]
    cases (finTwoEquiv n).symm i <;> rfl
  have hmul :
      involutoryBlockForm P C *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) ↔
        blockMatrix (P * C) (P * C * P) C (C * P) *ᵥ (fun _ ↦ 1) = 0 := by
    rw [involutoryBlockForm, Matrix.add_mulVec, Matrix.one_mulVec]
    constructor
    · intro h
      ext i
      have hi : (blockMatrix (P * C) (P * C * P) C (C * P) *ᵥ (fun _ ↦ 1)) i + 1 = 1 :=
        congrFun h i
      have h0 : (blockMatrix (P * C) (P * C * P) C (C * P) *ᵥ (fun _ ↦ 1)) i + 1 + 1 = 0 := by
        rw [hi, CharTwo.add_self_eq_zero]
      rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h0
    · intro h
      rw [h, zero_add]
  have hblock_zero :
      blockMatrix (P * C) (P * C * P) C (C * P) *ᵥ (fun _ ↦ 1) = 0 ↔
        (P * C + P * C * P) *ᵥ J = 0 ∧ (C + C * P) *ᵥ J = 0 := by
    rw [h1, blockMatrix_mulVec]
    have hcomp_zero :
        ∀ v : Fin n ⊕ Fin n → F, v ∘ (finTwoEquiv n).symm = 0 ↔ v = 0 := fun v ↦
      ⟨fun hv ↦ funext fun x ↦ by simpa using congrFun hv (finTwoEquiv n x),
        fun hv ↦ by rw [hv]; rfl⟩
    rw [hcomp_zero]
    simp only [funext_iff, Pi.zero_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Matrix.add_mulVec]
  rw [rowSum_eq_mulVec_one, hmul, hblock_zero, rowSum_eq_mulVec_one]
  have hCinvC : C⁻¹ * C = 1 :=
    Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
  constructor
  · rintro ⟨_, h2⟩
    have hfact : (C * (1 + P)) *ᵥ J = 0 := by
      simpa [mul_add, Matrix.mul_one] using h2
    have h1P : (1 + P) *ᵥ J = 0 := by
      calc
        (1 + P) *ᵥ J = (C⁻¹ * C) *ᵥ ((1 + P) *ᵥ J) := by rw [hCinvC, Matrix.one_mulVec]
        _ = C⁻¹ *ᵥ ((C * (1 + P)) *ᵥ J) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hfact, Matrix.mulVec_zero]
    ext i
    have hi := congrFun h1P i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at hi
    exact (CharTwo.add_eq_zero.mp hi).symm
  · intro hPJ
    have h1P : (1 + P) *ᵥ J = 0 := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, hPJ]
      ext i
      exact CharTwo.add_self_eq_zero (J i)
    refine ⟨?_, ?_⟩
    · calc
        (P * C + P * C * P) *ᵥ J = (P * C * (1 + P)) *ᵥ J := by
          rw [mul_add, Matrix.mul_one]
        _ = (P * C) *ᵥ ((1 + P) *ᵥ J) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h1P, Matrix.mulVec_zero]
    · calc
        (C + C * P) *ᵥ J = (C * (1 + P)) *ᵥ J := by
          rw [mul_add, Matrix.mul_one]
        _ = C *ᵥ ((1 + P) *ᵥ J) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h1P, Matrix.mulVec_zero]

/-- Column-sum half of Theorem 6: for `C` nonsingular, every column sum of
`involutoryBlockForm P C` equals `1` if and only if every column sum of `P` equals `1`. -/
theorem colSum_involutoryBlockForm_eq_one_iff {P C : Matrix (Fin n) (Fin n) F} (hC : IsUnit C) :
    (∀ j, ∑ i, involutoryBlockForm P C i j = 1) ↔ (∀ j, ∑ i, P i j = 1) := by
  let J : Fin n → F := fun _ ↦ 1
  have h1 : (fun _ : Fin (2 * n) ↦ (1 : F)) = Sum.elim J J ∘ (finTwoEquiv n).symm := by
    ext i
    simp only [Function.comp_apply]
    cases (finTwoEquiv n).symm i <;> rfl
  have hmul :
      (fun _ ↦ 1) ᵥ* involutoryBlockForm P C = (fun _ ↦ 1) ↔
        (fun _ ↦ 1) ᵥ* blockMatrix (P * C) (P * C * P) C (C * P) = 0 := by
    rw [involutoryBlockForm, Matrix.vecMul_add, Matrix.vecMul_one]
    constructor
    · intro h
      ext j
      have hj : ((fun _ ↦ 1) ᵥ* blockMatrix (P * C) (P * C * P) C (C * P)) j + 1 = 1 :=
        congrFun h j
      have h0 : ((fun _ ↦ 1) ᵥ* blockMatrix (P * C) (P * C * P) C (C * P)) j + 1 + 1 = 0 := by
        rw [hj, CharTwo.add_self_eq_zero]
      rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h0
    · intro h
      rw [h, zero_add]
  have hblock_zero :
      (fun _ ↦ 1) ᵥ* blockMatrix (P * C) (P * C * P) C (C * P) = 0 ↔
        J ᵥ* (P * C + C) = 0 ∧ J ᵥ* (P * C * P + C * P) = 0 := by
    rw [h1, vecMul_blockMatrix]
    have hcomp_zero :
        ∀ v : Fin n ⊕ Fin n → F, v ∘ (finTwoEquiv n).symm = 0 ↔ v = 0 := fun v ↦
      ⟨fun hv ↦ funext fun x ↦ by simpa using congrFun hv (finTwoEquiv n x),
        fun hv ↦ by rw [hv]; rfl⟩
    rw [hcomp_zero]
    simp only [funext_iff, Pi.zero_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Matrix.vecMul_add]
  rw [colSum_eq_vecMul_one, hmul, hblock_zero, colSum_eq_vecMul_one]
  have hCCinv : C * C⁻¹ = 1 :=
    Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)
  constructor
  · rintro ⟨h1', _⟩
    have hfact : J ᵥ* ((P + 1) * C) = 0 := by
      simpa [add_mul, Matrix.one_mul] using h1'
    have hP1 : J ᵥ* (P + 1) = 0 := by
      calc
        J ᵥ* (P + 1) = (J ᵥ* (P + 1)) ᵥ* (C * C⁻¹) := by rw [hCCinv, Matrix.vecMul_one]
        _ = (J ᵥ* ((P + 1) * C)) ᵥ* C⁻¹ := by
          rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
        _ = 0 := by rw [hfact, Matrix.zero_vecMul]
    ext j
    have hj := congrFun hP1 j
    rw [Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply, Pi.zero_apply] at hj
    exact CharTwo.add_eq_zero.mp hj
  · intro hJP
    have hP1 : J ᵥ* (P + 1) = 0 := by
      rw [Matrix.vecMul_add, Matrix.vecMul_one, hJP]
      ext j
      exact CharTwo.add_self_eq_zero (J j)
    refine ⟨?_, ?_⟩
    · calc
        J ᵥ* (P * C + C) = J ᵥ* ((P + 1) * C) := by rw [add_mul, Matrix.one_mul]
        _ = (J ᵥ* (P + 1)) ᵥ* C := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hP1, Matrix.zero_vecMul]
    · calc
        J ᵥ* (P * C * P + C * P) = J ᵥ* ((P + 1) * (C * P)) := by
          simp only [add_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = (J ᵥ* (P + 1)) ᵥ* (C * P) := (Matrix.vecMul_vecMul _ _ _).symm
        _ = 0 := by rw [hP1, Matrix.zero_vecMul]

/-- **Theorem 6** (`\label{thm:6}`, `main.tex:958-1111`):
for an involutory matrix `M = involutoryBlockForm P C` with `C` nonsingular (in particular for
any `M ∈ L_{2n}`), every row sum and every column sum of `M` equals `1` if and only if every row
sum and every column sum of `P` equals `1`. -/
theorem theorem_6 {P C : Matrix (Fin n) (Fin n) F} (hC : IsUnit C) :
    ((∀ i, ∑ j, involutoryBlockForm P C i j = 1) ∧
      (∀ j, ∑ i, involutoryBlockForm P C i j = 1)) ↔
      ((∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)) :=
  and_congr (rowSum_involutoryBlockForm_eq_one_iff hC)
    (colSum_involutoryBlockForm_eq_one_iff hC)

end RowColSums

end Papers.arxiv_2404_08250
