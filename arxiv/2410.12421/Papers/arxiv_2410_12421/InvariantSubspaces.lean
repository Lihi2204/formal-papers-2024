module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12421.Defs
public import Papers.arxiv_2410_12421.SymplecticLanczos

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Invariant Subspaces of the Skew-Symmetric Part (`§3.1–§3.2`)

Formalization of Sections `§3.1` and `§3.2` of Mataigne and Gallivan (`arXiv:2410.12421v1`), proved
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* `§3.1` Skew-symmetric tridiagonalization via real Householder similarity, even-odd reduction,
  and bidiagonal SVD (`eq:tridiagonalization`, `eq:skew_schur1`, `eq:skew_schur2`).
* `§3.2` Real-eigenspace / skew-nullspace equivalence (`lem:nullspace`), block decoupling of
  `Qhatᵀ * Q` (`eq:structure_M`), and complex invariant-subspace identification
  (`lem:eigenspace_identified`).

## Main declarations

* `Papers.arxiv_2410_12421.exists_mem_orthogonalGroup_conj_isTridiagonal_of_skewSymm`,
  `Papers.arxiv_2410_12421.exists_skew_schur_via_tridiagonal_and_bidiagonal`,
  `Papers.arxiv_2410_12421.transpose_mul_mem_invarianceGroup_skewPart_of_rsd`.
* `Papers.arxiv_2410_12421.skewPart_mul_eq_zero_of_mul_diagonal`,
  `Papers.arxiv_2410_12421.exists_mem_orthogonalGroup_mul_diagonal_of_skewPart_mul_eq_zero`,
  `Papers.arxiv_2410_12421.block_structure_of_skewPart_mul_eq`,
  `Papers.arxiv_2410_12421.exists_mem_orthogonalGroup_mul_of_skewPart_mul_subset`,
  `Papers.arxiv_2410_12421.exists_mem_orthogonalGroup_mul_of_skewPart_mul_const_symplectic`.

## Source correspondence

- `ELA9957.tex`, Sections `§3.1–§3.2` (`arXiv:2410.12421v1`):
  - `\label{eq:tridiagonalization}`, `\label{eq:skew_schur1}`:
    `exists_mem_orthogonalGroup_conj_isTridiagonal_of_skewSymm`,
    `exists_skew_schur_via_tridiagonal_and_bidiagonal`.
  - `\label{eq:skew_schur2}`: `transpose_mul_mem_invarianceGroup_skewPart_of_rsd`.
  - `\label{lem:nullspace}`: `skewPart_mul_eq_zero_of_mul_diagonal`,
    `exists_mem_orthogonalGroup_mul_diagonal_of_skewPart_mul_eq_zero`.
  - `\label{eq:structure_M}`: `block_structure_of_skewPart_mul_eq`.
  - `\label{lem:eigenspace_identified}`:
    `exists_mem_orthogonalGroup_mul_of_skewPart_mul_subset`,
    `exists_mem_orthogonalGroup_mul_of_skewPart_mul_const_symplectic`.

## Formalization Notes

- Equation `\label{eq:structure_M}` (`ELA9957.tex`, line 427) prints `R_b` in the `(3, 3)` block of
  `R` where `R_d` is intended (consistent with the accompanying text `[R_a, R_b; R_c, R_d] ∈ O(2p)`
  at line 430); `block_structure_of_skewPart_mul_eq` uses the intended `Rd` block.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix
open scoped Matrix

/-! ### Private Algebraic and Orthogonal Helpers -/

private lemma mul_transpose_of_mem_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Q * Qᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp hQ

private lemma transpose_mul_of_mem_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ * Q = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp hQ

private lemma transpose_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ ∈ orthogonalGroup n ℝ :=
  (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact transpose_mul_of_mem_orthogonal hQ

private lemma isStarNormal_real_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} :
    IsStarNormal A ↔ Aᵀ * A = A * Aᵀ :=
  ⟨fun h ↦ by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h.star_comm_self,
   fun h ↦ ⟨by simpa [Commute, SemiconjBy, star_eq_conjTranspose] using h⟩⟩

private lemma skewPart_conj_left {n m : Type*} [Fintype m] (Q : Matrix n m ℝ)
    (M : Matrix m m ℝ) : skewPart (Q * M * Qᵀ) = Q * skewPart M * Qᵀ := by
  ext i j
  simp only [skewPart_apply, Matrix.mul_apply, transpose_apply]
  have h1 : (∑ x, (∑ x_1, Q i x_1 * M x_1 x) * Q j x) =
      ∑ x, ∑ x_1, Q i x_1 * M x_1 x * Q j x :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_mul ..
  have h2 : (∑ x, (∑ x_1, Q j x_1 * M x_1 x) * Q i x) =
      ∑ x, ∑ x_1, Q i x_1 * M x x_1 * Q j x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
  have h3 : (∑ x, (∑ x_1, Q i x_1 * ((2 : ℝ)⁻¹ * (M x_1 x - M x x_1))) * Q j x) =
      (2 : ℝ)⁻¹ * (∑ x, ∑ x_1, (Q i x_1 * M x_1 x * Q j x - Q i x_1 * M x x_1 * Q j x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
  rw [h1, h2, h3]
  have h4 : (∑ x, ∑ x_1, Q i x_1 * M x_1 x * Q j x) -
      ∑ x, ∑ x_1, Q i x_1 * M x x_1 * Q j x =
      ∑ x, ∑ x_1, (Q i x_1 * M x_1 x * Q j x - Q i x_1 * M x x_1 * Q j x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  rw [h4]

private lemma skewPart_submatrix {m n : Type*} (M : Matrix m m ℝ) (e : n → m) :
    skewPart (M.submatrix e e) = (skewPart M).submatrix e e := by
  ext i j; simp [skewPart_apply]

private lemma reindex_mem_orthogonalGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {Q : Matrix m m ℝ}
    (hQ : Q ∈ orthogonalGroup m ℝ) :
    Q.submatrix e.symm e.symm ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff] at hQ ⊢
  rw [transpose_submatrix, submatrix_mul_equiv Q Qᵀ e.symm e.symm e.symm, hQ, submatrix_one_equiv]

private lemma fromBlocks_zero_zero_mem_orthogonal {m k : Type*} [Fintype m] [DecidableEq m]
    [Fintype k] [DecidableEq k] {U : Matrix m m ℝ} {V : Matrix k k ℝ}
    (hU : U ∈ orthogonalGroup m ℝ) (hV : V ∈ orthogonalGroup k ℝ) :
    fromBlocks U 0 0 V ∈ orthogonalGroup (m ⊕ k) ℝ := by
  rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
  simp [mul_transpose_of_mem_orthogonal hU, mul_transpose_of_mem_orthogonal hV, fromBlocks_one]

private lemma antitone_pos_iff_lt_card {k : ℕ} {f : Fin k → ℝ} (hf : Antitone f) :
    let p := (Finset.univ.filter fun j : Fin k ↦ 0 < f j).card
    ∀ j : Fin k, 0 < f j ↔ (j : ℕ) < p := by
  intro p j
  let S := Finset.univ.filter fun i : Fin k ↦ 0 < f i
  have hdn : ∀ {a b : Fin k}, b ∈ S → a ≤ b → a ∈ S := fun {a b} hb hab ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact lt_of_lt_of_le hb (hf hab)
  have hlt : S = Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < p := by
    have hsub : ∀ i ∈ S, (i : ℕ) < p := fun i hi ↦ by
      have hle : (Finset.univ.filter fun a : Fin k ↦ a ≤ i) ⊆ S := fun a ha ↦
        hdn hi (Finset.mem_filter.mp ha).2
      have hcard := Finset.card_le_card hle
      have hcard_eq : (Finset.univ.filter fun a : Fin k ↦ a ≤ i).card = (i : ℕ) + 1 := by
        have hbij : (Finset.univ.filter fun a : Fin k ↦ a ≤ i) =
            Finset.Iic i := by ext a; simp
        rw [hbij, Fin.card_Iic]
      change (Finset.univ.filter fun a : Fin k ↦ a ≤ i).card ≤ p at hcard
      omega
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub i hi⟩) ?_
    have hcard_p : (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < p).card ≤ p := by
      have hp_le : p ≤ k := by
        simpa [p] using Finset.card_le_univ S
      have hsub_le : (Finset.univ.filter fun i : Fin k ↦ (i : ℕ) < p) =
          Finset.univ.image (fun x : Fin p ↦ ⟨x.1, lt_of_lt_of_le x.2 hp_le⟩) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
      rw [hsub_le]
      exact (Finset.card_image_le).trans (by simp)
    simpa [p] using hcard_p
  have hj := Finset.ext_iff.mp hlt j
  simpa [S] using hj

/-! ### 1. Skew-Symmetric Tridiagonalization and Bidiagonal SVD (`§3.1`) -/

section SkewSymmetricEVP

/-- **Householder skew-symmetric tridiagonalization**: for any real skew-symmetric matrix
`Ω : Matrix (Fin n) (Fin n) ℝ` (`Ωᵀ = -Ω`), unitary upper-Hessenberg reduction over `ℝ` yields
`Qtilde ∈ O(n)` such that `T := Qtildeᵀ * Ω * Qtilde` is skew-symmetric and tridiagonal, with
`Ω = Qtilde * T * Qtildeᵀ`. -/
theorem exists_mem_orthogonalGroup_conj_isTridiagonal_of_skewSymm {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ωᵀ = -Ω) :
    ∃ Qtilde ∈ orthogonalGroup (Fin n) ℝ,
      let T := Qtildeᵀ * Ω * Qtilde
      Tᵀ = -T ∧ T.IsTridiagonal ∧ Ω = Qtilde * T * Qtildeᵀ := by
  obtain ⟨Qtilde, hQ_unit, hhess⟩ := Matrix.exists_unitary_conj_isUpperHessenberg Ω
  have hQ_orth : Qtilde ∈ orthogonalGroup (Fin n) ℝ := hQ_unit
  have hQ_conj : Qtildeᴴ = Qtildeᵀ := conjTranspose_eq_transpose_of_trivial Qtilde
  rw [hQ_conj] at hhess
  let T : Matrix (Fin n) (Fin n) ℝ := Qtildeᵀ * Ω * Qtilde
  have hT_skew : Tᵀ = -T := by
    simp only [T, transpose_mul, transpose_transpose, hΩ, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hT_tri : T.IsTridiagonal := by
    rw [Matrix.isTridiagonal_iff]
    intro i j hij
    rcases hij with hij | hji
    · have hji_zero : T j i = 0 := (Matrix.isUpperHessenberg_fin_iff.mp hhess) j i hij
      have hskew_ji := congrFun (congrFun hT_skew j) i
      simp only [transpose_apply, Matrix.neg_apply] at hskew_ji
      linarith
    · exact (Matrix.isUpperHessenberg_fin_iff.mp hhess) i j hji
  have hΩ_eq : Ω = Qtilde * T * Qtildeᵀ := by
    have hQQT := mul_transpose_of_mem_orthogonal hQ_orth
    calc Ω = (Qtilde * Qtildeᵀ) * Ω * (Qtilde * Qtildeᵀ) := by
          rw [hQQT, Matrix.one_mul, Matrix.mul_one]
      _ = Qtilde * T * Qtildeᵀ := by simp only [T, Matrix.mul_assoc]
  exact ⟨Qtilde, hQ_orth, hT_skew, hT_tri, hΩ_eq⟩

private def bidiagSplitEquiv (n p : ℕ) (hp : p ≤ n / 2) :
    Fin p ⊕ Fin (n - 2 * p) ⊕ Fin p ≃ Fin ((n + 1) / 2) ⊕ Fin (n / 2) where
  toFun := Sum.elim (fun j ↦ Sum.inl ⟨j.1, by omega⟩)
    (Sum.elim (fun k ↦
        if hk : k.1 < (n + 1) / 2 - p then Sum.inl ⟨p + k.1, by omega⟩
        else Sum.inr ⟨p + (k.1 - ((n + 1) / 2 - p)), by omega⟩)
      (fun j ↦ Sum.inr ⟨j.1, by omega⟩))
  invFun := Sum.elim
    (fun a ↦ if ha : a.1 < p then Sum.inl ⟨a.1, ha⟩
      else Sum.inr (Sum.inl ⟨a.1 - p, by omega⟩))
    (fun b ↦ if hb : b.1 < p then Sum.inr (Sum.inr ⟨b.1, hb⟩)
      else Sum.inr (Sum.inl ⟨((n + 1) / 2 - p) + (b.1 - p), by omega⟩))
  left_inv x := by
    rcases x with j | k | j
    · simp [j.2]
    · dsimp
      split_ifs with hk
      · dsimp
        split_ifs with h1
        · omega
        · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
      · dsimp
        split_ifs with h2
        · omega
        · simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff]; omega
    · simp [j.2]
  right_inv x := by
    rcases x with a | b
    · dsimp
      split_ifs with ha
      · simp
      · dsimp
        split_ifs with h1
        · simp only [Sum.inl.injEq, Fin.ext_iff]; omega
        · omega
    · dsimp
      split_ifs with hb
      · simp
      · dsimp
        split_ifs with h1
        · omega
        · simp only [Sum.inr.injEq, Fin.ext_iff]; omega

/-- **Skew-symmetric RSD via Householder tridiagonalization, even-odd permutation, and
bidiagonal SVD (`eq:tridiagonalization`, `eq:skew_schur1`)**: any skew-symmetric matrix `Ω` admits
Householder tridiagonal reduction `T = Qtildeᵀ * Ω * Qtilde`, even-odd bidiagonal reduction
`Btilde` (`evenOddPerm`), full bidiagonal SVD `Btilde = U * Σ_rect * Vᵀ`, and orthogonal `Qhat`
reducing `Ω` to `realNormalSchurBlock 0 σ 0` with positive antitone `σ`. -/
theorem exists_skew_schur_via_tridiagonal_and_bidiagonal {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ωᵀ = -Ω) :
    ∃ (p r : ℕ) (hpr : 2 * p + r = n) (e : Fin p ⊕ Fin r ⊕ Fin p ≃ Fin n)
      (Qtilde Qhat : Matrix (Fin n) (Fin n) ℝ)
      (Btilde : Matrix (Fin (n / 2)) (Fin ((n + 1) / 2)) ℝ)
      (U : Matrix (Fin (n / 2)) (Fin (n / 2)) ℝ)
      (V : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ)
      (σ : Fin p → ℝ) (s : Fin (n / 2) → ℝ),
      Qtilde ∈ orthogonalGroup (Fin n) ℝ ∧
      (Qtildeᵀ * Ω * Qtilde)ᵀ = -(Qtildeᵀ * Ω * Qtilde) ∧
      (Qtildeᵀ * Ω * Qtilde).IsTridiagonal ∧
      Btilde.IsUpperBidiagonal ∧
      (evenOddPerm n)ᵀ * (Qtildeᵀ * Ω * Qtilde) * evenOddPerm n =
        fromBlocks 0 (-Btildeᵀ) Btilde 0 ∧
      U ∈ orthogonalGroup (Fin (n / 2)) ℝ ∧
      V ∈ orthogonalGroup (Fin ((n + 1) / 2)) ℝ ∧
      (∀ i, 0 ≤ s i) ∧ Antitone s ∧
      Btilde = U * Matrix.of (fun i j ↦ if i.1 = j.1 then s i else 0) * Vᵀ ∧
      Qhat ∈ orthogonalGroup (Fin n) ℝ ∧
      (∀ j : Fin p, 0 < σ j) ∧
      Antitone σ ∧
      (∀ j : Fin p, σ j = s ⟨j.1, by omega⟩) ∧
      Ω = Qhat * (realNormalSchurBlock 0 σ 0).submatrix e.symm e.symm * Qhatᵀ := by
  obtain ⟨Qtilde, hQtilde, hT_skew, hT_tri, hΩ_T⟩ :=
    exists_mem_orthogonalGroup_conj_isTridiagonal_of_skewSymm hΩ
  let T := Qtildeᵀ * Ω * Qtilde
  obtain ⟨Btilde, hBtilde_bi, hT_eo⟩ := evenOddPerm_conj_skewTridiagonal hT_skew hT_tri
  obtain ⟨D, hD_U, hD_V, hD_nonneg, hD_anti, hBtilde_eq⟩ := Matrix.exists_fullSVD Btilde
  have hmin : min (n / 2) ((n + 1) / 2) = n / 2 := Nat.min_eq_left (by omega)
  let s : Fin (n / 2) → ℝ := fun i ↦ D.s ⟨i.1, by omega⟩
  have hs_nonneg : ∀ i, 0 ≤ s i := fun i ↦ hD_nonneg _
  have hs_anti : Antitone s := fun i j hij ↦ hD_anti hij
  let p : ℕ := (Finset.univ.filter fun j : Fin (n / 2) ↦ 0 < s j).card
  have hp_le : p ≤ n / 2 := by
    simpa [p] using Finset.card_le_univ (Finset.univ.filter fun j : Fin (n / 2) ↦ 0 < s j)
  let r : ℕ := n - 2 * p
  have hpr : 2 * p + r = n := by omega
  have hpos_iff := antitone_pos_iff_lt_card hs_anti
  let e_split := bidiagSplitEquiv n p hp_le
  let e : Fin p ⊕ Fin r ⊕ Fin p ≃ Fin n := e_split.trans (evenOddEquiv n)
  let σ : Fin p → ℝ := fun j ↦ s ⟨j.1, lt_of_lt_of_le j.2 hp_le⟩
  have hσ_pos : ∀ j : Fin p, 0 < σ j := fun j ↦ (hpos_iff ⟨j.1, lt_of_lt_of_le j.2 hp_le⟩).mpr j.2
  have hσ_anti : Antitone σ := fun i j hij ↦ hs_anti hij
  let P_split : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin p ⊕ Fin r ⊕ Fin p) ℝ :=
    Matrix.of fun a b ↦ if a = e_split b then 1 else 0
  let P_eo := evenOddPerm n
  let UV : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks D.V 0 0 D.U
  let Qhat_perm : Matrix (Fin n) (Fin p ⊕ Fin r ⊕ Fin p) ℝ := Qtilde * P_eo * UV * P_split
  let Qhat : Matrix (Fin n) (Fin n) ℝ := Qhat_perm.submatrix id e.symm
  have hP_split_orth1 : P_splitᵀ * P_split = 1 := by
    ext b₁ b₂
    simp only [P_split, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e_split b₁)]
    · by_cases h : b₁ = b₂
      · subst h; simp
      · have hne : e_split b₁ ≠ e_split b₂ := fun eq ↦ h (e_split.injective eq)
        simp [h, hne]
    · intro a _ ha; simp [ha]
    · simp
  have hUV_orth : UV ∈ orthogonalGroup (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ :=
    fromBlocks_zero_zero_mem_orthogonal hD_V hD_U
  have hQhat_perm_orth : Qhat_permᵀ * Qhat_perm = 1 := by
    have h1 : (Qtilde * P_eo)ᵀ * (Qtilde * P_eo) = 1 := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qtildeᵀ Qtilde,
        transpose_mul_of_mem_orthogonal hQtilde, Matrix.one_mul,
        transpose_evenOddPerm_mul_self]
    have h2 : (Qtilde * P_eo * UV)ᵀ * (Qtilde * P_eo * UV) = 1 := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Qtilde * P_eo)ᵀ, h1,
        Matrix.one_mul, transpose_mul_of_mem_orthogonal hUV_orth]
    calc Qhat_permᵀ * Qhat_perm
        = P_splitᵀ * ((Qtilde * P_eo * UV)ᵀ * (Qtilde * P_eo * UV)) * P_split := by
          simp only [Qhat_perm, transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, hP_split_orth1]
  have hQhat_orth : Qhat ∈ orthogonalGroup (Fin n) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    have hij := congrFun (congrFun hQhat_perm_orth (e.symm i)) (e.symm j)
    simpa only [Qhat, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
      ← e.symm.sum_comp, Matrix.one_apply, Equiv.apply_eq_iff_eq] using hij
  have hSig_eq : D.sigmaMatrix = Matrix.of (fun (i : Fin (n / 2)) (j : Fin ((n + 1) / 2)) ↦
      if i.1 = j.1 then s i else 0) := by
    ext i j
    simp only [FullSVD.sigmaMatrix_apply, Matrix.of_apply, s]
    split_ifs <;> rfl
  have hsplit_conj :
      P_split * realNormalSchurBlock 0 σ 0 * P_splitᵀ =
        fromBlocks 0 (-D.sigmaMatrixᵀ) D.sigmaMatrix 0 := by
    have hL : P_split * realNormalSchurBlock 0 σ 0 * P_splitᵀ =
        (realNormalSchurBlock 0 σ 0).submatrix e_split.symm e_split.symm := by
      ext a b
      simp only [P_split, Matrix.mul_apply, transpose_apply, Matrix.of_apply, submatrix_apply]
      rw [Finset.sum_eq_single (e_split.symm b)]
      · rw [Finset.sum_eq_single (e_split.symm a)]
        · simp
        · intro x _ hx
          have hne : a ≠ e_split x := fun eq ↦ hx (e_split.symm_apply_eq.mpr eq).symm
          simp [hne]
        · simp
      · intro y _ hy
        have hne : b ≠ e_split y := fun eq ↦ hy (e_split.symm_apply_eq.mpr eq).symm
        simp [hne]
      · simp
    have hs_zero : ∀ k : Fin (n / 2), ¬ (k.1 < p) → s k = 0 := fun k hk ↦ by
      by_contra hne
      exact hk ((hpos_iff k).mp (lt_of_le_of_ne (hs_nonneg k) (Ne.symm hne)))
    have ha_inv_inl : ∀ a : Fin ((n + 1) / 2), e_split.symm (Sum.inl a) =
        if ha : a.1 < p then Sum.inl ⟨a.1, ha⟩
        else Sum.inr (Sum.inl ⟨a.1 - p, by omega⟩) := fun _ ↦ rfl
    have hb_inv_inr : ∀ b : Fin (n / 2), e_split.symm (Sum.inr b) =
        if hb : b.1 < p then Sum.inr (Sum.inr ⟨b.1, hb⟩)
        else Sum.inr (Sum.inl ⟨((n + 1) / 2 - p) + (b.1 - p), by omega⟩) := fun _ ↦ rfl
    rw [hL]
    ext (a | a) (b | b)
    · rw [submatrix_apply, ha_inv_inl a, ha_inv_inl b, fromBlocks_apply₁₁, Matrix.zero_apply]
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p <;>
        simp [ha, hb]
    · rw [submatrix_apply, ha_inv_inl a, hb_inv_inr b, fromBlocks_apply₁₂, Matrix.neg_apply,
        transpose_apply, hSig_eq, Matrix.of_apply]
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [ha, hb, ↓reduceDIte, realNormalSchurBlock_inl_inr_inr, diagonal_apply]
        by_cases hba : b.1 = a.1
        · have hab : (⟨a.1, ha⟩ : Fin p) = ⟨b.1, hb⟩ := Fin.ext hba.symm
          simp [hba, hab, σ, s]
        · have hab : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ := fun eq ↦ hba (congrArg Fin.val eq).symm
          simp [hba, hab]
      · simp only [ha, hb, ↓reduceDIte, realNormalSchurBlock_inl_inr_inl]
        by_cases hba : b.1 = a.1
        · simp [hba, hs_zero b hb]
        · simp [hba]
      · simp only [ha, hb, ↓reduceDIte, realNormalSchurBlock_inr_inl_inr_inr]
        by_cases hba : b.1 = a.1
        · exfalso; omega
        · simp [hba]
      · simp only [ha, hb, ↓reduceDIte, realNormalSchurBlock_inr_inl_inr_inl, diagonal_apply]
        by_cases hba : b.1 = a.1
        · simp [hba, hs_zero b hb]
        · simp [hba]
    · rw [submatrix_apply, hb_inv_inr a, ha_inv_inl b, fromBlocks_apply₂₁, hSig_eq,
        Matrix.of_apply]
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p
      · simp only [ha, hb, ↓reduceDIte, realNormalSchurBlock_inr_inr_inl, diagonal_apply]
        by_cases hab : a.1 = b.1
        · simp [hab, σ, s]
        · have hfn : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ := fun eq ↦ hab (congrArg Fin.val eq)
          simp [hab, hfn]
      · simp only [ha, hb, ↓reduceDIte, realNormalSchurBlock_inr_inr_inr_inl]
        by_cases hab : a.1 = b.1
        · exfalso; omega
        · simp [hab]
      · simp only [ha, hb, ↓reduceDIte, realNormalSchurBlock_inr_inl_inl]
        by_cases hab : a.1 = b.1
        · exfalso; omega
        · simp [hab]
      · simp only [ha, hb, ↓reduceDIte, realNormalSchurBlock_inr_inl_inr_inl, diagonal_apply]
        by_cases hab : a.1 = b.1
        · simp [hab, hs_zero a ha]
        · simp [hab]
    · rw [submatrix_apply, hb_inv_inr a, hb_inv_inr b, fromBlocks_apply₂₂, Matrix.zero_apply]
      by_cases ha : a.1 < p <;> by_cases hb : b.1 < p <;>
        simp [ha, hb]
  have hUV_conj : UV * fromBlocks 0 (-D.sigmaMatrixᵀ) D.sigmaMatrix 0 * UVᵀ =
      fromBlocks 0 (-Btildeᵀ) Btilde 0 := by
    have hB : D.U * D.sigmaMatrix * D.Vᵀ = Btilde := by
      simpa [FullSVD.eval_def] using hBtilde_eq.symm
    have hBt : D.V * D.sigmaMatrixᵀ * D.Uᵀ = Btildeᵀ := by
      rw [← hB, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    simp only [UV, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_zero, hB, hBt]
  have hΩ_final : Ω = Qhat * (realNormalSchurBlock 0 σ 0).submatrix e.symm e.symm * Qhatᵀ := by
    have hQhat_eq : Qhat * (realNormalSchurBlock 0 σ 0).submatrix e.symm e.symm * Qhatᵀ =
        Qhat_perm * realNormalSchurBlock 0 σ 0 * Qhat_permᵀ := by
      ext i j
      simp only [Qhat, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← e.sum_comp]
      simp
    have hT_from_eo : P_eo * fromBlocks 0 (-Btildeᵀ) Btilde 0 * P_eoᵀ = T := by
      rw [← hT_eo]
      calc P_eo * (P_eoᵀ * T * P_eo) * P_eoᵀ
          = (P_eo * P_eoᵀ) * T * (P_eo * P_eoᵀ) := by simp only [Matrix.mul_assoc]
        _ = T := by rw [evenOddPerm_mul_transpose, Matrix.one_mul, Matrix.mul_one]
    rw [hQhat_eq]
    calc Ω = Qtilde * T * Qtildeᵀ := hΩ_T
      _ = Qtilde * (P_eo * fromBlocks 0 (-Btildeᵀ) Btilde 0 * P_eoᵀ) * Qtildeᵀ := by
          rw [hT_from_eo]
      _ = Qtilde * P_eo * (UV * fromBlocks 0 (-D.sigmaMatrixᵀ) D.sigmaMatrix 0 * UVᵀ) *
            P_eoᵀ * Qtildeᵀ := by
          rw [hUV_conj]
          simp only [Matrix.mul_assoc]
      _ = Qtilde * P_eo * (UV * (P_split * realNormalSchurBlock 0 σ 0 * P_splitᵀ) * UVᵀ) *
            P_eoᵀ * Qtildeᵀ := by
          rw [hsplit_conj]
      _ = Qhat_perm * realNormalSchurBlock 0 σ 0 * Qhat_permᵀ := by
          simp only [Qhat_perm, transpose_mul, Matrix.mul_assoc]
  exact ⟨p, r, hpr, e, Qtilde, Qhat, Btilde, D.U, D.V, σ, s, hQtilde, hT_skew, hT_tri,
    hBtilde_bi, hT_eo, hD_U, hD_V, hs_nonneg, hs_anti, hSig_eq ▸ hBtilde_eq, hQhat_orth,
    hσ_pos, hσ_anti, fun _ ↦ rfl, hΩ_final⟩

/-- **Skew-part invariance group relation (`eq:skew_schur2`)**: if `A = Q * S * Qᵀ` and
`skewPart A = Qhat * skewPart S * Qhatᵀ` with `Q, Qhat ∈ O(n)`, then
`Qhatᵀ * Q ∈ ig(skewPart S)`, and `Qhat` gives an RSD of `A` iff `Qhatᵀ * Q ∈ ig(S)`. -/
theorem transpose_mul_mem_invarianceGroup_skewPart_of_rsd {n : Type*} [Fintype n] [DecidableEq n]
    {A Q Qhat S : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (hQhat : Qhat ∈ orthogonalGroup n ℝ) (hA : A = Q * S * Qᵀ)
    (hΩ : skewPart A = Qhat * skewPart S * Qhatᵀ) :
    Qhatᵀ * Q ∈ invarianceGroup (skewPart S) ∧
      (Qhat * S * Qhatᵀ = A ↔ Qhatᵀ * Q ∈ invarianceGroup S) := by
  have hmem : Qhatᵀ * Q ∈ orthogonalGroup n ℝ :=
    mul_mem (transpose_mem_orthogonalGroup hQhat) hQ
  have hskewA : skewPart A = Q * skewPart S * Qᵀ := by
    rw [hA, skewPart_conj_left]
  refine ⟨mem_invarianceGroup_iff.mpr ⟨hmem, ?_⟩, ?_⟩
  · have heq := hskewA.symm.trans hΩ
    rw [transpose_mul]
    calc (Qhatᵀ * Q) * skewPart S * (Qᵀ * (Qhatᵀ)ᵀ)
        = Qhatᵀ * (Q * skewPart S * Qᵀ) * Qhat := by
          rw [transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = Qhatᵀ * (Qhat * skewPart S * Qhatᵀ) * Qhat := by rw [heq]
      _ = (Qhatᵀ * Qhat) * skewPart S * (Qhatᵀ * Qhat) := by simp only [Matrix.mul_assoc]
      _ = skewPart S := by
          rw [transpose_mul_of_mem_orthogonal hQhat, Matrix.one_mul, Matrix.mul_one]
  · rw [mem_invarianceGroup_iff]
    refine ⟨fun h ↦ ⟨hmem, ?_⟩, fun ⟨_, hinv⟩ ↦ ?_⟩
    · rw [transpose_mul, transpose_transpose]
      calc (Qhatᵀ * Q) * S * (Qᵀ * Qhat) = Qhatᵀ * (Q * S * Qᵀ) * Qhat := by
            simp only [Matrix.mul_assoc]
        _ = Qhatᵀ * (Qhat * S * Qhatᵀ) * Qhat := by rw [← hA, ← h]
        _ = S := by
            simp only [← Matrix.mul_assoc, transpose_mul_of_mem_orthogonal hQhat, Matrix.one_mul]
            rw [Matrix.mul_assoc, transpose_mul_of_mem_orthogonal hQhat, Matrix.mul_one]
    · rw [transpose_mul, transpose_transpose] at hinv
      calc Qhat * S * Qhatᵀ = Qhat * (Qhatᵀ * Q * S * (Qᵀ * Qhat)) * Qhatᵀ := by rw [hinv]
        _ = (Qhat * Qhatᵀ) * (Q * S * Qᵀ) * (Qhat * Qhatᵀ) := by simp only [Matrix.mul_assoc]
        _ = A := by
            rw [mul_transpose_of_mem_orthogonal hQhat, Matrix.one_mul, Matrix.mul_one, ← hA]

end SkewSymmetricEVP

/-! ### 2. Preparatory Lemmas (`lem:nullspace`, `eq:structure_M`, `lem:eigenspace_identified`) -/

section PreparatoryLemmas

private lemma skewPart_mulVec_eq_zero_of_isStarNormal {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : IsStarNormal A) {μ : ℝ} {v : n → ℝ} (hv : A *ᵥ v = μ • v) :
    skewPart A *ᵥ v = 0 := by
  classical
  let M : Matrix n n ℝ := A - μ • 1
  have hA_comm : Aᵀ * A = A * Aᵀ := isStarNormal_real_iff.mp hA
  have hM_comm : Mᵀ * M = M * Mᵀ := by
    simp only [M, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hA_comm]
    abel
  have hMv : M *ᵥ v = 0 := by simp [M, sub_mulVec, smul_mulVec, one_mulVec, hv]
  have hadj : ∀ x y : n → ℝ, (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := fun x y ↦ by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have hnorm_sq : (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    calc (Mᵀ *ᵥ v) ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) := hadj v (Mᵀ *ᵥ v)
      _ = v ⬝ᵥ ((M * Mᵀ) *ᵥ v) := by rw [mulVec_mulVec]
      _ = v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) := by rw [← hM_comm, ← mulVec_mulVec]
      _ = (Mᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ v := dotProduct_comm _ _
      _ = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := hadj (M *ᵥ v) v
  rw [hMv, dotProduct_zero, dotProduct_self_eq_zero] at hnorm_sq
  have hATv : Aᵀ *ᵥ v = μ • v :=
    sub_eq_zero.mp (by simpa [M, sub_mulVec, smul_mulVec, one_mulVec] using hnorm_sq)
  ext i
  have h1 := congrFun hv i
  have h2 := congrFun hATv i
  simp only [mulVec, dotProduct, skewPart_apply]
  calc ∑ j, (2 : ℝ)⁻¹ * (A i j - A j i) * v j
      = (2 : ℝ)⁻¹ * (∑ j, A i j * v j - ∑ j, A j i * v j) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (2 : ℝ)⁻¹ * ((A *ᵥ v) i - (Aᵀ *ᵥ v) i) := by
        simp [mulVec, dotProduct, transpose_apply]
    _ = 0 := by rw [h1, h2, sub_self, mul_zero]

/-- **Lemma `lem:nullspace` `(⟹)`**: for any normal matrix `A`, if `V ∈ St(n, r)` satisfies
`A * V = V * diagonal μ`, then `skewPart A * V = 0`. -/
theorem skewPart_mul_eq_zero_of_mul_diagonal {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq ι]
    {A : Matrix n n ℝ} (hA : IsStarNormal A) {V : Matrix n ι ℝ} {μ : ι → ℝ}
    (_hV : Vᵀ * V = 1) (hAV : A * V = V * diagonal μ) :
    skewPart A * V = 0 := by
  ext i j
  have hcol : A *ᵥ (fun r ↦ V r j) = μ j • (fun r ↦ V r j) := by
    ext r
    have hr := congrFun (congrFun hAV r) j
    rw [Matrix.mul_diagonal] at hr
    simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hr
  have hsk := congrFun (skewPart_mulVec_eq_zero_of_isStarNormal hA hcol) i
  simpa [mulVec, dotProduct, Matrix.mul_apply] using hsk

/-- **Lemma `lem:nullspace` `(⟸)`**: for a normal matrix `A` with real Schur decomposition
`(p, r, e, Q, lam, θ, μ)` (`0 < lam j`, `θ j ∈ (0, π)`), if `V : Matrix n (Fin r) ℝ` satisfies
`Vᵀ * V = 1` and `skewPart A * V = 0`, then there exists `Rbreve ∈ O(r)` such that
`A * (V * Rbreve) = (V * Rbreve) * diagonal μ`. -/
theorem exists_mem_orthogonalGroup_mul_diagonal_of_skewPart_mul_eq_zero
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    {Q : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ)
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    {V : Matrix n (Fin r) ℝ} (hV : Vᵀ * V = 1) (hskew : skewPart A * V = 0) :
    ∃ Rbreve ∈ orthogonalGroup (Fin r) ℝ,
      A * (V * Rbreve) = (V * Rbreve) * diagonal μ := by
  let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
  let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
  have hb_ne : ∀ j : Fin p, b j ≠ 0 := fun j ↦
    mul_ne_zero (hlam j).ne' (Real.sin_pos_of_mem_Ioo (hθ j)).ne'
  have hQQT := mul_transpose_of_mem_orthogonal hQ
  have hQTQ := transpose_mul_of_mem_orthogonal hQ
  have hskewA : skewPart A =
      Q * (realNormalSchurBlock (0 : Fin p → ℝ) b (0 : Fin r → ℝ)).submatrix e.symm e.symm *
        Qᵀ := by
    rw [hA, skewPart_conj_left, skewPart_submatrix, realNormalSchurBlock_skewPart]
  let M : Matrix (Fin p ⊕ Fin r ⊕ Fin p) (Fin r) ℝ := (Qᵀ * V).submatrix e id
  have hBM : realNormalSchurBlock (0 : Fin p → ℝ) b (0 : Fin r → ℝ) * M = 0 := by
    have h1 : Qᵀ * (skewPart A * V) = 0 := by rw [hskew, Matrix.mul_zero]
    rw [hskewA] at h1
    have h2 : (realNormalSchurBlock (0 : Fin p → ℝ) b (0 : Fin r → ℝ)).submatrix e.symm e.symm *
        (Qᵀ * V) = 0 := by
      simpa [← Matrix.mul_assoc, hQTQ] using h1
    ext x k
    have hx := congrFun (congrFun h2 (e x)) k
    simpa only [M, Matrix.mul_apply, submatrix_apply, id_eq, Equiv.symm_apply_apply,
      ← e.sum_comp, Matrix.zero_apply] using hx
  have hM_inl : ∀ j k, M (Sum.inl j) k = 0 := fun j k ↦ by
    have h := congrFun (congrFun hBM (Sum.inr (Sum.inr j))) k
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [realNormalSchurBlock_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inr, diagonal_apply, Pi.zero_apply, ite_self, zero_mul,
      Finset.sum_const_zero, add_zero, Matrix.zero_apply] at h
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)] at h
    simp only [↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_left (hb_ne j)
  have hM_inr : ∀ j k, M (Sum.inr (Sum.inr j)) k = 0 := fun j k ↦ by
    have h := congrFun (congrFun hBM (Sum.inl j)) k
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [realNormalSchurBlock_inl_inl, realNormalSchurBlock_inl_inr_inl,
      realNormalSchurBlock_inl_inr_inr, diagonal_apply, Pi.zero_apply, ite_self, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.zero_apply, neg_mul] at h
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)] at h
    simp only [↓reduceIte] at h
    exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left (hb_ne j)
  let R0 : Matrix (Fin r) (Fin r) ℝ := fun k l ↦ M (Sum.inr (Sum.inl k)) l
  have hMTM : Mᵀ * M = 1 := by
    have hVeq : Vᵀ * (Q * Qᵀ) * V = 1 := by simpa [hQQT] using hV
    have hMQ : (Qᵀ * V)ᵀ * (Qᵀ * V) = 1 := by
      calc (Qᵀ * V)ᵀ * (Qᵀ * V) = Vᵀ * (Q * Qᵀ) * V := by
            rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = 1 := hVeq
    ext k l
    have hMQkl := congrFun (congrFun hMQ k) l
    rw [Matrix.mul_apply]
    simp only [transpose_apply]
    change ∑ x, (Qᵀ * V) (e x) k * (Qᵀ * V) (e x) l = (1 : Matrix (Fin r) (Fin r) ℝ) k l
    rw [e.sum_comp (fun y ↦ (Qᵀ * V) y k * (Qᵀ * V) y l)]
    simpa only [Matrix.mul_apply, transpose_apply] using hMQkl
  have hR0_orth : R0 ∈ orthogonalGroup (Fin r) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext k l
    have h1 := congrFun (congrFun hMTM k) l
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
    simp only [transpose_apply, hM_inl, hM_inr, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add] at h1
    change ∑ a₁, R0 a₁ k * R0 a₁ l = (1 : Matrix (Fin r) (Fin r) ℝ) k l at h1
    simpa only [Matrix.mul_apply, transpose_apply] using h1
  let Rbreve : Matrix (Fin r) (Fin r) ℝ := R0ᵀ
  have hRbreve_orth : Rbreve ∈ orthogonalGroup (Fin r) ℝ :=
    transpose_mem_orthogonalGroup hR0_orth
  have hR0_Rbreve : R0 * Rbreve = 1 := mul_transpose_of_mem_orthogonal hR0_orth
  have hVR : V * Rbreve = Matrix.of fun i l ↦ Q i (e (Sum.inr (Sum.inl l))) := by
    have hQ_inv : Q * (Qᵀ * (V * Rbreve)) = V * Rbreve := by
      simp only [← Matrix.mul_assoc, hQQT, Matrix.one_mul]
    have hQTVR : (Qᵀ * (V * Rbreve)).submatrix e id =
        Matrix.of fun x l ↦ match x with
          | Sum.inr (Sum.inl k) => if k = l then 1 else 0
          | _ => 0 := by
      ext x l
      have hmul : ((Qᵀ * (V * Rbreve)).submatrix e id) x l = (M * Rbreve) x l := by
        simp only [M, submatrix_apply, id_eq, ← Matrix.mul_assoc, Matrix.mul_apply]
      rw [hmul]
      rcases x with j | k | j <;> simp only [Matrix.mul_apply, Matrix.of_apply]
      · simp [hM_inl]
      · have h0 := congrFun (congrFun hR0_Rbreve k) l
        rw [Matrix.mul_apply, Matrix.one_apply] at h0
        exact h0
      · simp [hM_inr]
    rw [← hQ_inv]
    ext i l
    have hsum : (Q * (Qᵀ * (V * Rbreve))) i l =
        ∑ x : Fin p ⊕ Fin r ⊕ Fin p, Q i (e x) * (Qᵀ * (V * Rbreve)) (e x) l := by
      rw [Matrix.mul_apply, ← e.sum_comp]
    rw [hsum]
    simp_rw [show ∀ x, (Qᵀ * (V * Rbreve)) (e x) l =
        ((Qᵀ * (V * Rbreve)).submatrix e id) x l from fun _ ↦ rfl, hQTVR]
    simp [Fintype.sum_sum_type]
  refine ⟨Rbreve, hRbreve_orth, ?_⟩
  rw [hVR]
  ext i l
  have hleft : (A * Matrix.of fun r_1 l_1 ↦ Q r_1 (e (Sum.inr (Sum.inl l_1)))) i l =
      Q i (e (Sum.inr (Sum.inl l))) * μ l := by
    rw [hA, Matrix.mul_assoc _ Qᵀ, Matrix.mul_apply]
    have hmid : ∀ x : n, (Qᵀ * Matrix.of fun s l' ↦ Q s (e (Sum.inr (Sum.inl l')))) x l =
        if x = e (Sum.inr (Sum.inl l)) then 1 else 0 := fun x ↦ by
      have hq := congrFun (congrFun hQTQ x) (e (Sum.inr (Sum.inl l)))
      simpa [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using hq
    simp_rw [hmid]
    rw [Finset.sum_eq_single (e (Sum.inr (Sum.inl l))) (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp only [↓reduceIte, mul_one, Matrix.mul_apply, ← e.sum_comp]
    simp [Fintype.sum_sum_type, diagonal_apply]
  rw [hleft, mul_diagonal]
  rfl

/-- **Block decoupling `eq:structure_M`**: if `Q` is an RSD of `A` and `Qhat ∈ O(n)` satisfies
`skewPart A * Qhat = Qhat * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm` (`b j = lam j *
sin (θ j)`), then `(Qhatᵀ * Q).submatrix e e` decouples between the complex (`Sum.inl`,
`Sum.inr (Sum.inr)`) and real (`Sum.inr (Sum.inl)`) blocks. -/
theorem block_structure_of_skewPart_mul_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    {Q Qhat : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (hQhat : Qhat ∈ orthogonalGroup n ℝ)
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hQhat_skew : skewPart A * Qhat = Qhat *
      (realNormalSchurBlock 0 (fun j ↦ lam j * Real.sin (θ j)) 0).submatrix e.symm e.symm) :
    let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
    let R : Matrix (Fin p ⊕ Fin r ⊕ Fin p) (Fin p ⊕ Fin r ⊕ Fin p) ℝ := (Qhatᵀ * Q).submatrix e e
    let Ra : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ R (Sum.inl i) (Sum.inl j)
    let Rb : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ R (Sum.inl i) (Sum.inr (Sum.inr j))
    let Rc : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ R (Sum.inr (Sum.inr i)) (Sum.inl j)
    let Rd : Matrix (Fin p) (Fin p) ℝ := fun i j ↦ R (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j))
    let Rbreve : Matrix (Fin r) (Fin r) ℝ := fun k l ↦ R (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inl l))
    R ∈ orthogonalGroup (Fin p ⊕ Fin r ⊕ Fin p) ℝ ∧
    R ∈ invarianceGroup (realNormalSchurBlock 0 b 0) ∧
    (∀ i k, R (Sum.inl i) (Sum.inr (Sum.inl k)) = 0) ∧
    (∀ i k, R (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl k)) = 0) ∧
    (∀ k j, R (Sum.inr (Sum.inl k)) (Sum.inl j) = 0) ∧
    (∀ k j, R (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)) = 0) ∧
    fromBlocks Ra Rb Rc Rd ∈ orthogonalGroup (Fin p ⊕ Fin p) ℝ ∧
    Rbreve ∈ orthogonalGroup (Fin r) ℝ := by
  intro b R Ra Rb Rc Rd Rbreve
  have hb_ne : ∀ j : Fin p, b j ≠ 0 := fun j ↦
    mul_ne_zero (hlam j).ne' (Real.sin_pos_of_mem_Ioo (hθ j)).ne'
  have hQhatTQ_orth : Qhatᵀ * Q ∈ orthogonalGroup n ℝ :=
    mul_mem (transpose_mem_orthogonalGroup hQhat) hQ
  have hR_orth : R ∈ orthogonalGroup (Fin p ⊕ Fin r ⊕ Fin p) ℝ := by
    simpa [R] using reindex_mem_orthogonalGroup e.symm hQhatTQ_orth
  have hskewA : skewPart A = Q * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, skewPart_conj_left, skewPart_submatrix, realNormalSchurBlock_skewPart]
  have hcomm_n : (Qhatᵀ * Q) * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm =
      (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * (Qhatᵀ * Q) := by
    have h1 : skewPart A * Qhat = Qhat * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm :=
      hQhat_skew
    rw [hskewA] at h1
    have h2 : Q * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * (Qᵀ * Qhat) =
        Qhat * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm := by
      simpa [Matrix.mul_assoc] using h1
    have h5 : (Qhatᵀ * Q) * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm *
        (Qᵀ * Qhat) = (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm := by
      calc (Qhatᵀ * Q) * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * (Qᵀ * Qhat)
          = Qhatᵀ * (Q * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm *
              (Qᵀ * Qhat)) := by simp only [Matrix.mul_assoc]
        _ = Qhatᵀ * (Qhat * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm) := by
            rw [h2]
        _ = (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm := by
            rw [← Matrix.mul_assoc, transpose_mul_of_mem_orthogonal hQhat, Matrix.one_mul]
    have hQhatTQ_inv : (Qᵀ * Qhat) * (Qhatᵀ * Q) = 1 := by
      calc (Qᵀ * Qhat) * (Qhatᵀ * Q)
          = Qᵀ * (Qhat * Qhatᵀ) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * Q := by rw [mul_transpose_of_mem_orthogonal hQhat, Matrix.mul_one]
        _ = 1 := transpose_mul_of_mem_orthogonal hQ
    calc (Qhatᵀ * Q) * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm
        = ((Qhatᵀ * Q) * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm) *
            ((Qᵀ * Qhat) * (Qhatᵀ * Q)) := by rw [hQhatTQ_inv, Matrix.mul_one]
      _ = ((Qhatᵀ * Q) * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm *
            (Qᵀ * Qhat)) * (Qhatᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * (Qhatᵀ * Q) := by rw [h5]
  have hcomm_blk : R * realNormalSchurBlock 0 b 0 = realNormalSchurBlock 0 b 0 * R := by
    have hsub := congrArg (fun M : Matrix n n ℝ ↦ M.submatrix e e) hcomm_n
    have hL : ((Qhatᵀ * Q) * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm).submatrix e e =
        R * realNormalSchurBlock 0 b 0 := by
      ext i j
      simp only [submatrix_apply, Matrix.mul_apply, ← e.sum_comp, Equiv.symm_apply_apply, R]
    have hR : ((realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * (Qhatᵀ * Q)).submatrix e e =
        realNormalSchurBlock 0 b 0 * R := by
      ext i j
      simp only [submatrix_apply, Matrix.mul_apply, ← e.sum_comp, Equiv.symm_apply_apply, R]
    rw [← hL, ← hR, hsub]
  have hR_inv : R ∈ invarianceGroup (realNormalSchurBlock 0 b 0) :=
    mem_invarianceGroup_iff_commute.mpr ⟨hR_orth, hcomm_blk⟩
  have h1 : ∀ i k, R (Sum.inl i) (Sum.inr (Sum.inl k)) = 0 := fun i k ↦ by
    have h := congrFun (congrFun hcomm_blk (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inl k))
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [realNormalSchurBlock_inl_inr_inl, realNormalSchurBlock_inr_inl_inr_inl,
      realNormalSchurBlock_inr_inr_inl, realNormalSchurBlock_inr_inr_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inr, diagonal_apply, Pi.zero_apply,
      ite_self, mul_zero, Finset.sum_const_zero, add_zero, zero_mul] at h
    rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm]) (by simp)] at h
    simp only [↓reduceIte] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hb_ne i)
  have h2 : ∀ i k, R (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl k)) = 0 := fun i k ↦ by
    have h := congrFun (congrFun hcomm_blk (Sum.inl i)) (Sum.inr (Sum.inl k))
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [realNormalSchurBlock_inl_inl, realNormalSchurBlock_inl_inr_inl,
      realNormalSchurBlock_inl_inr_inr, realNormalSchurBlock_inr_inl_inr_inl,
      realNormalSchurBlock_inr_inr_inr_inl, diagonal_apply, Pi.zero_apply,
      ite_self, mul_zero, Finset.sum_const_zero, zero_mul, zero_add, add_zero, neg_mul] at h
    rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm]) (by simp)] at h
    simp only [↓reduceIte] at h
    exact (mul_eq_zero.mp (neg_eq_zero.mp h.symm)).resolve_left (hb_ne i)
  have h3 : ∀ k j, R (Sum.inr (Sum.inl k)) (Sum.inl j) = 0 := fun k j ↦ by
    have h := congrFun (congrFun hcomm_blk (Sum.inr (Sum.inl k))) (Sum.inr (Sum.inr j))
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [realNormalSchurBlock_inl_inr_inr, realNormalSchurBlock_inr_inl_inl,
      realNormalSchurBlock_inr_inl_inr_inl, realNormalSchurBlock_inr_inl_inr_inr,
      realNormalSchurBlock_inr_inr_inr_inr, diagonal_apply, Pi.zero_apply,
      ite_self, mul_zero, Finset.sum_const_zero, zero_mul, add_zero, mul_neg] at h
    rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (by simp)] at h
    simp only [↓reduceIte] at h
    exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_right (hb_ne j)
  have h4 : ∀ k j, R (Sum.inr (Sum.inl k)) (Sum.inr (Sum.inr j)) = 0 := fun k j ↦ by
    have h := congrFun (congrFun hcomm_blk (Sum.inr (Sum.inl k))) (Sum.inl j)
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [realNormalSchurBlock_inl_inl, realNormalSchurBlock_inr_inl_inl,
      realNormalSchurBlock_inr_inl_inr_inl, realNormalSchurBlock_inr_inl_inr_inr,
      realNormalSchurBlock_inr_inr_inl, diagonal_apply, Pi.zero_apply,
      ite_self, mul_zero, Finset.sum_const_zero, zero_mul, zero_add, add_zero] at h
    rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (by simp)] at h
    simp only [↓reduceIte] at h
    exact (mul_eq_zero.mp h).resolve_right (hb_ne j)
  have hRTR := transpose_mul_of_mem_orthogonal hR_orth
  have hRc_orth : fromBlocks Ra Rb Rc Rd ∈ orthogonalGroup (Fin p ⊕ Fin p) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext (i | i) (j | j)
    · have hc := congrFun (congrFun hRTR (Sum.inl i)) (Sum.inl j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, h3, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, Sum.inl.injEq] at hc
      change ∑ a₁, Ra a₁ i * Ra a₁ j + ∑ a₂, Rc a₂ i * Rc a₂ j =
        if i = j then 1 else 0 at hc
      simpa only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₂₁, Matrix.one_apply, Sum.inl.injEq] using hc
    · have hc := congrFun (congrFun hRTR (Sum.inl i)) (Sum.inr (Sum.inr j))
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, h3, h4, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, reduceCtorEq, ↓reduceIte] at hc
      change ∑ a₁, Ra a₁ i * Rb a₁ j + ∑ a₂, Rc a₂ i * Rd a₂ j = 0 at hc
      simpa only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply,
        reduceCtorEq, ↓reduceIte] using hc
    · have hc := congrFun (congrFun hRTR (Sum.inr (Sum.inr i))) (Sum.inl j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, h3, h4, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, reduceCtorEq, ↓reduceIte] at hc
      change ∑ a₁, Rb a₁ i * Ra a₁ j + ∑ a₂, Rd a₂ i * Rc a₂ j = 0 at hc
      simpa only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply,
        reduceCtorEq, ↓reduceIte] using hc
    · have hc := congrFun (congrFun hRTR (Sum.inr (Sum.inr i))) (Sum.inr (Sum.inr j))
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, h4, zero_mul,
        Finset.sum_const_zero, zero_add, Matrix.one_apply, Sum.inr.injEq] at hc
      change ∑ a₁, Rb a₁ i * Rb a₁ j + ∑ a₂, Rd a₂ i * Rd a₂ j =
        if i = j then 1 else 0 at hc
      simpa only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, fromBlocks_apply₁₂,
        fromBlocks_apply₂₂, Matrix.one_apply, Sum.inr.injEq] using hc
  have hRb_orth : Rbreve ∈ orthogonalGroup (Fin r) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext k l
    have hc := congrFun (congrFun hRTR (Sum.inr (Sum.inl k))) (Sum.inr (Sum.inl l))
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, transpose_apply, h1, h2, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Matrix.one_apply, Sum.inr.injEq,
      Sum.inl.injEq] at hc
    change ∑ a₁, Rbreve a₁ k * Rbreve a₁ l = if k = l then 1 else 0 at hc
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using hc
  exact ⟨hR_orth, hR_inv, h1, h2, h3, h4, hRc_orth, hRb_orth⟩

private def subsetPermEquiv {p r m k : ℕ} (ep : Fin m ⊕ Fin k ≃ Fin p) :
    (Fin m ⊕ Fin m) ⊕ Fin r ⊕ (Fin k ⊕ Fin k) ≃ Fin p ⊕ Fin r ⊕ Fin p where
  toFun := Sum.elim
    (Sum.elim (fun j ↦ Sum.inl (ep (Sum.inl j))) (fun j ↦ Sum.inr (Sum.inr (ep (Sum.inl j)))))
    (Sum.elim (Sum.inr ∘ Sum.inl)
      (Sum.elim (fun i ↦ Sum.inl (ep (Sum.inr i))) (fun i ↦ Sum.inr (Sum.inr (ep (Sum.inr i))))))
  invFun := Sum.elim
    (fun j ↦ match ep.symm j with
      | Sum.inl jm => Sum.inl (Sum.inl jm)
      | Sum.inr ik => Sum.inr (Sum.inr (Sum.inl ik)))
    (Sum.elim (Sum.inr ∘ Sum.inl)
      (fun j ↦ match ep.symm j with
        | Sum.inl jm => Sum.inl (Sum.inr jm)
        | Sum.inr ik => Sum.inr (Sum.inr (Sum.inr ik))))
  left_inv x := by
    rcases x with (jm | jm) | lr | (ik | ik) <;> simp
  right_inv x := by
    rcases x with j | lr | j
    · dsimp
      cases h : ep.symm j with
      | inl jm => simpa using (ep.symm_apply_eq.mp h).symm
      | inr ik => simpa using (ep.symm_apply_eq.mp h).symm
    · rfl
    · dsimp
      cases h : ep.symm j with
      | inl jm => simpa using (ep.symm_apply_eq.mp h).symm
      | inr ik => simpa using (ep.symm_apply_eq.mp h).symm

/-- **Generalized `lem:eigenspace_identified`**: for any partition `ep : Fin m ⊕ Fin k ≃ Fin p`
whose left imaginary parts `bJ j = lam (ep (Sum.inl j)) * sin (θ (ep (Sum.inl j)))` are disjoint
from the right imaginary parts `bI i = lam (ep (Sum.inr i)) * sin (θ (ep (Sum.inr i)))`, every
`V ∈ St(n, 2m)` satisfying `skewPart A * V = V * skewDiagBlock bJ` admits `R ∈ O(2m)` with
`A * (V * R) = (V * R) * fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ)`. -/
theorem exists_mem_orthogonalGroup_mul_of_skewPart_mul_subset
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r m k : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    (ep : Fin m ⊕ Fin k ≃ Fin p)
    {Q : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ)
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hsep : ∀ (j : Fin m) (i : Fin k),
      lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))) ≠
        lam (ep (Sum.inr i)) * Real.sin (θ (ep (Sum.inr i))))
    {V : Matrix n (Fin m ⊕ Fin m) ℝ} (hV : Vᵀ * V = 1)
    (hskew : skewPart A * V =
      V * skewDiagBlock (fun j ↦ lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))))) :
    let aJ : Fin m → ℝ := fun j ↦ lam (ep (Sum.inl j)) * Real.cos (θ (ep (Sum.inl j)))
    let bJ : Fin m → ℝ := fun j ↦ lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j)))
    ∃ R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ,
      A * (V * R) = (V * R) *
        fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ) := by
  intro aJ bJ
  let a : Fin p → ℝ := fun j ↦ lam j * Real.cos (θ j)
  let b : Fin p → ℝ := fun j ↦ lam j * Real.sin (θ j)
  let bI : Fin k → ℝ := fun i ↦ b (ep (Sum.inr i))
  have hb_pos : ∀ j : Fin p, 0 < b j := fun j ↦
    mul_pos (hlam j) (Real.sin_pos_of_mem_Ioo (hθ j))
  have hbJ_pos : ∀ j : Fin m, 0 < bJ j := fun j ↦ hb_pos (ep (Sum.inl j))
  have hbI_pos : ∀ i : Fin k, 0 < bI i := fun i ↦ hb_pos (ep (Sum.inr i))
  have hQQT := mul_transpose_of_mem_orthogonal hQ
  have hQTQ := transpose_mul_of_mem_orthogonal hQ
  have hskewA : skewPart A = Q * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * Qᵀ := by
    rw [hA, skewPart_conj_left, skewPart_submatrix, realNormalSchurBlock_skewPart]
  let e_perm := subsetPermEquiv (r := r) ep
  let M : Matrix ((Fin m ⊕ Fin m) ⊕ Fin r ⊕ (Fin k ⊕ Fin k)) (Fin m ⊕ Fin m) ℝ :=
    (Qᵀ * V).submatrix (e_perm.trans e) id
  have hcomm_M : (realNormalSchurBlock 0 b 0).submatrix e_perm e_perm * M =
      M * skewDiagBlock bJ := by
    have h1 : (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * (Qᵀ * V) =
        (Qᵀ * V) * skewDiagBlock bJ := by
      have hL : Qᵀ * (skewPart A * V) = Qᵀ * (V * skewDiagBlock bJ) := congrArg (Qᵀ * ·) hskew
      rw [hskewA] at hL
      have hL' : (Qᵀ * Q) * (realNormalSchurBlock 0 b 0).submatrix e.symm e.symm * (Qᵀ * V) =
          (Qᵀ * V) * skewDiagBlock bJ := by
        simpa only [Matrix.mul_assoc] using hL
      rwa [hQTQ, Matrix.one_mul] at hL'
    ext x c
    have hx := congrFun (congrFun h1 (e (e_perm x))) c
    simpa only [M, Matrix.mul_apply, submatrix_apply, id_eq, Equiv.trans_apply,
      Equiv.symm_apply_apply, ← e.sum_comp, ← e_perm.sum_comp] using hx
  let X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := fun x c ↦ M (Sum.inl x) c
  let Y : Matrix (Fin r) (Fin m ⊕ Fin m) ℝ := fun l c ↦ M (Sum.inr (Sum.inl l)) c
  let Z : Matrix (Fin k ⊕ Fin k) (Fin m ⊕ Fin m) ℝ := fun y c ↦ M (Sum.inr (Sum.inr y)) c
  have hsub_mid : ∀ (l : Fin r) (y : (Fin m ⊕ Fin m) ⊕ Fin r ⊕ (Fin k ⊕ Fin k)),
      (realNormalSchurBlock 0 b 0) (e_perm (Sum.inr (Sum.inl l))) (e_perm y) = 0 := fun l y ↦ by
    rcases y with (j | j) | l' | (i | i) <;> simp [e_perm, subsetPermEquiv]
  have hsub_inr : ∀ (y₁ : Fin k ⊕ Fin k) (y₂ : (Fin m ⊕ Fin m) ⊕ Fin r ⊕ (Fin k ⊕ Fin k)),
      (realNormalSchurBlock 0 b 0) (e_perm (Sum.inr (Sum.inr y₁))) (e_perm y₂) =
        match y₂ with
        | Sum.inr (Sum.inr y') => skewDiagBlock bI y₁ y'
        | _ => 0 := fun y₁ y₂ ↦ by
    rcases y₁ with i | i <;> rcases y₂ with (j | j) | l | (i' | i') <;>
      simp [e_perm, subsetPermEquiv, diagonal_apply, bI, ep.injective.eq_iff]
  have hY_zero : Y = 0 := by
    have hYM : Y * skewDiagBlock bJ = 0 := by
      ext l c
      have h := congrFun (congrFun hcomm_M (Sum.inr (Sum.inl l))) c
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
      simp only [submatrix_apply] at h
      simp_rw [hsub_mid] at h
      simp only [zero_mul, Finset.sum_const_zero, zero_add] at h
      change 0 = ∑ j, Y l j * skewDiagBlock bJ j c at h
      exact h.symm
    ext l (j | j)
    · have h := congrFun (congrFun hYM l) (Sum.inr j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, skewDiagBlock_inl_inr,
        skewDiagBlock_inr_inr, mul_zero, Finset.sum_const_zero, add_zero, Matrix.zero_apply,
        diagonal_apply, mul_neg] at h
      rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (by simp)] at h
      simp only [↓reduceIte] at h
      exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_right (hbJ_pos j).ne'
    · have h := congrFun (congrFun hYM l) (Sum.inl j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, skewDiagBlock_inl_inl,
        skewDiagBlock_inr_inl, mul_zero, Finset.sum_const_zero, zero_add, Matrix.zero_apply,
        diagonal_apply] at h
      rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (by simp)] at h
      simp only [↓reduceIte] at h
      exact (mul_eq_zero.mp h).resolve_right (hbJ_pos j).ne'
  have hZ_comm : skewDiagBlock bI * Z = Z * skewDiagBlock bJ := by
    ext y c
    have h := congrFun (congrFun hcomm_M (Sum.inr (Sum.inr y))) c
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    simp only [submatrix_apply] at h
    simp_rw [hsub_inr] at h
    simp only [zero_mul, Finset.sum_const_zero, zero_add] at h
    rw [Fintype.sum_sum_type] at h
    simp only [zero_mul, Finset.sum_const_zero, zero_add] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact h
  have hZ_zero : Z = 0 := by
    let Z₁₁ : Matrix (Fin k) (Fin m) ℝ := fun i j ↦ Z (Sum.inl i) (Sum.inl j)
    let Z₁₂ : Matrix (Fin k) (Fin m) ℝ := fun i j ↦ Z (Sum.inl i) (Sum.inr j)
    let Z₂₁ : Matrix (Fin k) (Fin m) ℝ := fun i j ↦ Z (Sum.inr i) (Sum.inl j)
    let Z₂₂ : Matrix (Fin k) (Fin m) ℝ := fun i j ↦ Z (Sum.inr i) (Sum.inr j)
    have hZ_eq : ∀ i j,
        (bI i * Z₂₁ i j = -(Z₁₂ i j * bJ j) ∧ bI i * Z₁₂ i j = -(Z₂₁ i j * bJ j)) ∧
        (bI i * Z₂₂ i j = Z₁₁ i j * bJ j ∧ bI i * Z₁₁ i j = Z₂₂ i j * bJ j) := fun i j ↦ by
      have h11 := congrFun (congrFun hZ_comm (Sum.inl i)) (Sum.inl j)
      have h12 := congrFun (congrFun hZ_comm (Sum.inl i)) (Sum.inr j)
      have h21 := congrFun (congrFun hZ_comm (Sum.inr i)) (Sum.inl j)
      have h22 := congrFun (congrFun hZ_comm (Sum.inr i)) (Sum.inr j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, skewDiagBlock_inl_inl,
        skewDiagBlock_inl_inr, skewDiagBlock_inr_inl, skewDiagBlock_inr_inr, diagonal_apply,
        zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, neg_mul, mul_neg]
          at h11 h12 h21 h22
      rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm]) (by simp),
          Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (by simp)] at h11 h12 h21 h22
      simp only [↓reduceIte] at h11 h12 h21 h22
      dsimp [Z₁₁, Z₁₂, Z₂₁, Z₂₂]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsq_ne : ∀ i j, bI i ^ 2 - bJ j ^ 2 ≠ 0 := fun i j ↦ by
      have h1 : bI i - bJ j ≠ 0 := sub_ne_zero.mpr (hsep j i).symm
      have h2 : bI i + bJ j ≠ 0 := ne_of_gt (add_pos (hbI_pos i) (hbJ_pos j))
      rw [sq_sub_sq]
      exact mul_ne_zero h2 h1
    ext (i | i) (j | j)
    · rcases (hZ_eq i j).2 with ⟨hA', hB'⟩
      have h0 : (bI i ^ 2 - bJ j ^ 2) * Z (Sum.inl i) (Sum.inl j) = 0 := by
        change (bI i ^ 2 - bJ j ^ 2) * Z₁₁ i j = 0
        have h' : bI i * (bI i * Z₁₁ i j) - (Z₁₁ i j * bJ j) * bJ j = 0 := by
          rw [hB', ← hA']; ring
        linarith
      exact (mul_eq_zero.mp h0).resolve_left (hsq_ne i j)
    · rcases (hZ_eq i j).1 with ⟨hA', hB'⟩
      have h0 : (bI i ^ 2 - bJ j ^ 2) * Z (Sum.inl i) (Sum.inr j) = 0 := by
        change (bI i ^ 2 - bJ j ^ 2) * Z₁₂ i j = 0
        have hA'' : Z₁₂ i j * bJ j = -(bI i * Z₂₁ i j) := by linarith
        have h' : bI i * (bI i * Z₁₂ i j) - (Z₁₂ i j * bJ j) * bJ j = 0 := by
          rw [hB', hA'']; ring
        linarith
      exact (mul_eq_zero.mp h0).resolve_left (hsq_ne i j)
    · rcases (hZ_eq i j).1 with ⟨hA', hB'⟩
      have h0 : (bI i ^ 2 - bJ j ^ 2) * Z (Sum.inr i) (Sum.inl j) = 0 := by
        change (bI i ^ 2 - bJ j ^ 2) * Z₂₁ i j = 0
        have hB'' : Z₂₁ i j * bJ j = -(bI i * Z₁₂ i j) := by linarith
        have h' : bI i * (bI i * Z₂₁ i j) - (Z₂₁ i j * bJ j) * bJ j = 0 := by
          rw [hA', hB'']; ring
        linarith
      exact (mul_eq_zero.mp h0).resolve_left (hsq_ne i j)
    · rcases (hZ_eq i j).2 with ⟨hA', hB'⟩
      have h0 : (bI i ^ 2 - bJ j ^ 2) * Z (Sum.inr i) (Sum.inr j) = 0 := by
        change (bI i ^ 2 - bJ j ^ 2) * Z₂₂ i j = 0
        have h' : bI i * (bI i * Z₂₂ i j) - (Z₂₂ i j * bJ j) * bJ j = 0 := by
          rw [hA', ← hB']; ring
        linarith
      exact (mul_eq_zero.mp h0).resolve_left (hsq_ne i j)
  have hMTM : Mᵀ * M = 1 := by
    ext c₁ c₂
    have hVeq : Vᵀ * (Q * Qᵀ) * V = 1 := by simpa [hQQT] using hV
    have hMQ : (Qᵀ * V)ᵀ * (Qᵀ * V) = 1 := by
      calc (Qᵀ * V)ᵀ * (Qᵀ * V) = Vᵀ * (Q * Qᵀ) * V := by
            rw [transpose_mul, transpose_transpose]; simp only [Matrix.mul_assoc]
        _ = 1 := hVeq
    have hMQ2 := congrFun (congrFun hMQ c₁) c₂
    change (∑ x, M x c₁ * M x c₂) = (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) c₁ c₂
    have hsum : (∑ x, M x c₁ * M x c₂) = ∑ s : n, (Qᵀ * V) s c₁ * (Qᵀ * V) s c₂ := by
      rw [← (e_perm.trans e).sum_comp (fun s ↦ (Qᵀ * V) s c₁ * (Qᵀ * V) s c₂)]
      rfl
    rw [hsum]
    simpa only [Matrix.mul_apply, transpose_apply] using hMQ2
  have hX_orth : X ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext c₁ c₂
    have h1 := congrFun (congrFun hMTM c₁) c₂
    have hY0 : ∀ l c, M (Sum.inr (Sum.inl l)) c = 0 := fun l c ↦ congrFun (congrFun hY_zero l) c
    have hZ0 : ∀ y c, M (Sum.inr (Sum.inr y)) c = 0 := fun y c ↦ congrFun (congrFun hZ_zero y) c
    change (∑ x : Fin m ⊕ Fin m, M (Sum.inl x) c₁ * M (Sum.inl x) c₂) =
      (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ) c₁ c₂
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_sum_type, hY0, hZ0, zero_mul,
      Finset.sum_const_zero, add_zero] at h1
    rw [Fintype.sum_sum_type]
    exact h1
  let R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Xᵀ
  have hR_orth : R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ := transpose_mem_orthogonalGroup hX_orth
  have hXR : X * R = 1 := mul_transpose_of_mem_orthogonal hX_orth
  have hM_mul_R : (Qᵀ * (V * R)).submatrix (e_perm.trans e) id =
      Matrix.of fun y c ↦ match y with
        | Sum.inl x => if x = c then 1 else 0
        | _ => 0 := by
    ext y c
    have hmul : ((Qᵀ * (V * R)).submatrix (e_perm.trans e) id) y c = (M * R) y c := by
      simp only [M, ← Matrix.mul_assoc, submatrix_apply, id_eq, Matrix.mul_apply]
    rw [hmul]
    rcases y with x | l | z <;> simp only [Matrix.mul_apply, Matrix.of_apply]
    · exact congrFun (congrFun hXR x) c
    · have hY0 : ∀ d, M (Sum.inr (Sum.inl l)) d = 0 := fun d ↦ congrFun (congrFun hY_zero l) d
      simp [hY0]
    · have hZ0 : ∀ d, M (Sum.inr (Sum.inr z)) d = 0 := fun d ↦ congrFun (congrFun hZ_zero z) d
      simp [hZ0]
  let S_J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    fromBlocks (diagonal aJ) (-diagonal bJ) (diagonal bJ) (diagonal aJ)
  refine ⟨R, hR_orth, ?_⟩
  have hQ_inv : A * (V * R) = Q * ((Qᵀ * A * Q) * (Qᵀ * (V * R))) := by
    have h1 : Q * Qᵀ = 1 := hQQT
    calc A * (V * R) = (Q * Qᵀ) * A * ((Q * Qᵀ) * (V * R)) := by rw [h1]; simp
      _ = Q * ((Qᵀ * A * Q) * (Qᵀ * (V * R))) := by simp only [Matrix.mul_assoc]
  have hQ_rhs : (V * R) * S_J = Q * ((Qᵀ * (V * R)) * S_J) := by
    calc (V * R) * S_J = ((Q * Qᵀ) * (V * R)) * S_J := by rw [hQQT, Matrix.one_mul]
      _ = Q * ((Qᵀ * (V * R)) * S_J) := by simp only [Matrix.mul_assoc]
  rw [hQ_inv, hQ_rhs]
  congr 1
  have hQTAQ : Qᵀ * A * Q = (realNormalSchurBlock a b μ).submatrix e.symm e.symm := by
    rw [hA]
    calc Qᵀ * (Q * (realNormalSchurBlock a b μ).submatrix e.symm e.symm * Qᵀ) * Q
        = (Qᵀ * Q) * (realNormalSchurBlock a b μ).submatrix e.symm e.symm * (Qᵀ * Q) := by
          simp only [Matrix.mul_assoc]
      _ = (realNormalSchurBlock a b μ).submatrix e.symm e.symm := by
          rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
  rw [hQTAQ]
  ext x c
  rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, ← e_perm.sum_comp]
  have hx_eq : x = e (e_perm ((e_perm.trans e).symm x)) := by simp
  have hMcol : ∀ y c', (Qᵀ * (V * R)) (e (e_perm y)) c' =
      match y with
      | Sum.inl x' => if x' = c' then 1 else 0
      | _ => 0 := fun y c' ↦ by
    have h := congrFun (congrFun hM_mul_R y) c'
    simpa only [submatrix_apply, id_eq, Equiv.trans_apply, Matrix.of_apply] using h
  simp_rw [hMcol]
  have hlhs_sum : (∑ y : (Fin m ⊕ Fin m) ⊕ Fin r ⊕ (Fin k ⊕ Fin k),
      (realNormalSchurBlock a b μ).submatrix e.symm e.symm x (e (e_perm y)) *
        match y with | Sum.inl x' => if x' = c then 1 else 0 | _ => 0) =
      (realNormalSchurBlock a b μ).submatrix e.symm e.symm x (e (e_perm (Sum.inl c))) := by
    rw [Fintype.sum_sum_type]
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single c (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  rw [hlhs_sum]
  have hrhs_sum : (∑ c' : Fin m ⊕ Fin m, (Qᵀ * (V * R)) x c' * S_J c' c) =
      match (e_perm.trans e).symm x with
      | Sum.inl x' => S_J x' c
      | _ => 0 := by
    have hrow : ∀ c', (Qᵀ * (V * R)) x c' =
        match (e_perm.trans e).symm x with
        | Sum.inl x' => if x' = c' then 1 else 0
        | _ => 0 := fun c' ↦ by
      simpa [submatrix_apply] using
        congrFun (congrFun hM_mul_R ((e_perm.trans e).symm x)) c'
    simp_rw [hrow]
    cases (e_perm.trans e).symm x with
    | inl x' =>
      rw [Finset.sum_eq_single x' (fun c' _ hc' ↦ by simp [hc'.symm]) (by simp)]
      simp
    | inr _ => simp
  rw [hrhs_sum]
  conv_lhs => rw [hx_eq]
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rcases (e_perm.trans e).symm x with x' | l | i'
  · rcases x' with j₁ | j₁ <;> rcases c with j₂ | j₂
    · simp [S_J, e_perm, subsetPermEquiv, diagonal_apply, a, aJ, ep.injective.eq_iff]
    · simp [S_J, e_perm, subsetPermEquiv, diagonal_apply, b, bJ, ep.injective.eq_iff]
      split_ifs <;> ring
    · simp [S_J, e_perm, subsetPermEquiv, diagonal_apply, b, bJ, ep.injective.eq_iff]
    · simp [S_J, e_perm, subsetPermEquiv, diagonal_apply, a, aJ, ep.injective.eq_iff]
  · rcases c with j₂ | j₂ <;> simp [e_perm, subsetPermEquiv]
  · rcases i' with i₁ | i₁ <;> rcases c with j₂ | j₂ <;>
      simp [e_perm, subsetPermEquiv, ep.injective.eq_iff]

/-- **Lemma `lem:eigenspace_identified` (constant `σ > 0`)**: specializing
`exists_mem_orthogonalGroup_mul_of_skewPart_mul_subset` to `m` eigenvalues with imaginary part
`σ > 0` (`ep : Fin m ⊕ Fin k ≃ Fin p`), any `V ∈ St(n, 2m)` with `skewPart A * V =
V * (σ • fromBlocks 0 (-1) 1 0)` admits `R ∈ O(2m)` putting `A * (V * R)` in real Schur block
form `[D_m, -σ I_m; σ I_m, D_m]`, where `D_m = diagonal d` and `d j ± i * σ` are eigenvalues
of `A`. -/
theorem exists_mem_orthogonalGroup_mul_of_skewPart_mul_const_symplectic
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {p r m k : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    (ep : Fin m ⊕ Fin k ≃ Fin p)
    {Q : Matrix n n ℝ} {lam θ : Fin p → ℝ} {μ : Fin r → ℝ} {σ : ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ)
    (hlam : ∀ j : Fin p, 0 < lam j) (hθ : ∀ j : Fin p, θ j ∈ Set.Ioo 0 Real.pi)
    (hA : A = Q *
      (realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm * Qᵀ)
    (hJ : ∀ j : Fin m, lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))) = σ)
    (hI : ∀ i : Fin k, lam (ep (Sum.inr i)) * Real.sin (θ (ep (Sum.inr i))) ≠ σ)
    {V : Matrix n (Fin m ⊕ Fin m) ℝ} (hV : Vᵀ * V = 1)
    (hskew : skewPart A * V = V * (σ • fromBlocks 0 (-1) 1 0)) :
    let d : Fin m → ℝ := fun j ↦ lam (ep (Sum.inl j)) * Real.cos (θ (ep (Sum.inl j)))
    (∀ j : Fin m,
      ((d j : ℂ) + (σ : ℂ) * Complex.I) ∈ (A.map Complex.ofReal).charpoly.roots ∧
      ((d j : ℂ) - (σ : ℂ) * Complex.I) ∈ (A.map Complex.ofReal).charpoly.roots) ∧
    ∃ R ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ,
      A * (V * R) = (V * R) * fromBlocks (diagonal d) (-(σ • 1)) (σ • 1) (diagonal d) := by
  intro d
  have hdiag_σ : diagonal (fun _ : Fin m ↦ σ) = σ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hskew' : skewPart A * V =
      V * skewDiagBlock (fun j ↦ lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j)))) := by
    simpa [skewDiagBlock_def, hJ, hdiag_σ, fromBlocks_smul, smul_neg, smul_zero] using hskew
  have hsep : ∀ (j : Fin m) (i : Fin k),
      lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j))) ≠
        lam (ep (Sum.inr i)) * Real.sin (θ (ep (Sum.inr i))) := fun j i ↦ by
    rw [hJ j]; exact (hI i).symm
  obtain ⟨R, hR, hAVR⟩ :=
    exists_mem_orthogonalGroup_mul_of_skewPart_mul_subset e ep hQ hlam hθ hA hsep hV hskew'
  have hfun_σ : (fun j : Fin m ↦ lam (ep (Sum.inl j)) * Real.sin (θ (ep (Sum.inl j)))) =
      fun _ ↦ σ := funext hJ
  rw [hfun_σ, hdiag_σ] at hAVR
  refine ⟨fun j ↦ ?_, R, hR, hAVR⟩
  have hAC : (A.map Complex.ofReal).charpoly =
      ((realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
        (fun j ↦ lam j * Real.sin (θ j)) μ).map Complex.ofReal).charpoly := by
    have hQC : Q.map Complex.ofReal ∈ unitaryGroup n ℂ := by
      rw [mem_unitaryGroup_iff]
      have hQQT := mul_transpose_of_mem_orthogonal hQ
      ext i j
      have hij := congrFun (congrFun hQQT i) j
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at hij
      have hijc : ((∑ k : n, Q i k * Q j k : ℝ) : ℂ) =
          if i = j then (1 : ℂ) else 0 := by
        rw [hij]; split_ifs <;> simp
      simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, RCLike.star_def,
        Complex.conj_ofReal, Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul] using hijc
    have hAC_conj : A.map Complex.ofReal =
        Q.map Complex.ofReal *
          ((realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
            (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm).map Complex.ofReal *
          (Q.map Complex.ofReal)ᴴ := by
      rw [hA]
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, conjTranspose_apply, transpose_apply,
        RCLike.star_def, Complex.conj_ofReal]
      push_cast
      rfl
    have hQ_star : (Q.map Complex.ofReal)ᴴ * Q.map Complex.ofReal = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQC
    calc (A.map Complex.ofReal).charpoly
        = (Q.map Complex.ofReal *
            (((realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
              (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm).map
              Complex.ofReal * (Q.map Complex.ofReal)ᴴ)).charpoly := by
          rw [hAC_conj, Matrix.mul_assoc]
      _ = (((realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
            (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm).map
            Complex.ofReal * (Q.map Complex.ofReal)ᴴ * Q.map Complex.ofReal).charpoly := by
          rw [Matrix.charpoly_mul_comm]
      _ = (((realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
            (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm).map
            Complex.ofReal).charpoly := by
          rw [Matrix.mul_assoc, hQ_star, Matrix.mul_one]
      _ = ((realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
            (fun j ↦ lam j * Real.sin (θ j)) μ).map Complex.ofReal).charpoly := by
          have hsub : ((realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
              (fun j ↦ lam j * Real.sin (θ j)) μ).submatrix e.symm e.symm).map Complex.ofReal =
              (reindex e e (((realNormalSchurBlock (fun j ↦ lam j * Real.cos (θ j))
                (fun j ↦ lam j * Real.sin (θ j)) μ).map Complex.ofReal))) := rfl
          rw [hsub, Matrix.charpoly_reindex]
  rw [hAC, realNormalSchurBlock_map_ofReal_roots_eq]
  simp only [Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
  exact ⟨Or.inl (Or.inr ⟨ep (Sum.inl j), by simp [d, hJ j]⟩),
    Or.inr ⟨ep (Sum.inl j), by simp [d, hJ j]⟩⟩

end PreparatoryLemmas

end Papers.arxiv_2410_12421
