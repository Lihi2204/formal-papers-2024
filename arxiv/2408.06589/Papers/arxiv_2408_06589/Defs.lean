module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Nasybullov, I. Novikov, "Classification
   of $\lambda$-homomorphic braces on $\mathbb{Z}^2$", arXiv:2408.06589,
   https://arxiv.org/abs/2408.06589v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_06589/README.md.
-/

public import PaperLib.Algebra.SkewBrace.Holomorph
public import PaperLib.Algebra.SkewBrace.LambdaHomomorphic
public import PaperLib.LinearAlgebra.GeneralLinearGroup.IntegralRankTwo
public import PaperLib.LinearAlgebra.GeneralLinearGroup.RankTwoCentralizer
public import Mathlib.Algebra.Group.Ext

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Table 1 Predicates, and Matrix Equations for $\lambda$-Homomorphic Braces
# on $\mathbb{Z}^2$

This module sets up the core definitions and preliminaries for T. Nasybullov and I. Novikov,
"Classification of $\lambda$-homomorphic braces on $\mathbb{Z}^2$" (`arXiv:2408.06589v1`):

- Entrywise matrix congruence modulo $k \in \mathbb{Z}$ (`IsCongruentMod`).
- All twelve classification families in Table 1 (`Table1Case1_1` through `Table1Case4_2` and their
  disjunction `SatisfiesTable1`) and their coordinate-swap symmetry under conjugating by the
  transposition matrix $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$.
- The canonical action of $\mathrm{GL}_2(\mathbb{Z})$ on $\mathbb{Z} \times \mathbb{Z}$, the
  group isomorphism $\mathrm{Aut}(\mathbb{Z} \times \mathbb{Z}) \simeq^* \mathrm{GL}_2(\mathbb{Z})$,
  and the generating-set characterization on the standard basis $\{(1,0), (0,1)\}$ (`conclemma`).

## Main declarations

- `Papers.arxiv_2408_06589.IsCongruentMod`: congruence modulo $k$ on $2 \times 2$ integer
  matrices.
- `Papers.arxiv_2408_06589.Table1Case1_1` .. `Papers.arxiv_2408_06589.Table1Case4_2`,
  `Papers.arxiv_2408_06589.SatisfiesTable1`: all twelve conditions of Table 1.
- `Papers.arxiv_2408_06589.SatisfiesBraceMatrixEqs`: commutativity $\varphi\psi = \psi\varphi$
  together with the four matrix power relations.
- `Papers.arxiv_2408_06589.addAutZ2MulEquivGL2`, `Papers.arxiv_2408_06589.z2ActionHom`,
  `Papers.arxiv_2408_06589.lemma6_generator_conditions_iff`: equivalence between the
  generating-set conditions on $\mathbb{Z}^2$ and `SatisfiesBraceMatrixEqs`.

## Source correspondence (`main.tex`, `arXiv:2408.06589v1`)

- Section 1 (`Table 1`): `IsCongruentMod`, `Table1Case1_1` .. `Table1Case4_2`, `SatisfiesTable1`.
- Section 2: imported from
  `PaperLib.Algebra.SkewBrace.Holomorph` and
  `PaperLib.Algebra.SkewBrace.LambdaHomomorphic`.
- Section 3: `SatisfiesBraceMatrixEqs`,
  `addAutZ2MulEquivGL2`, `z2ActionHom`, `lemma6_generator_conditions_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_06589

section MatrixCongruence

/-- Entrywise congruence modulo `k : ℤ` on `2 × 2` integer matrices:
`IsCongruentMod k A B` means `∃ C : Matrix (Fin 2) (Fin 2) ℤ, A = B + k • C`. -/
def IsCongruentMod (k : ℤ) (A B : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ C : Matrix (Fin 2) (Fin 2) ℤ, A = B + k • C

/-- Definitional unfolding of `IsCongruentMod`. -/
theorem isCongruentMod_def (k : ℤ) (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    IsCongruentMod k A B = ∃ C : Matrix (Fin 2) (Fin 2) ℤ, A = B + k • C := rfl

/-- Entrywise divisibility characterization of `IsCongruentMod`. -/
@[simp, grind =] theorem isCongruentMod_iff_entries (k : ℤ) (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    IsCongruentMod k A B ↔
      k ∣ A 0 0 - B 0 0 ∧ k ∣ A 0 1 - B 0 1 ∧ k ∣ A 1 0 - B 1 0 ∧ k ∣ A 1 1 - B 1 1 := by
  constructor
  · rintro ⟨C, rfl⟩
    refine ⟨⟨C 0 0, by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩,
      ⟨C 0 1, by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩,
      ⟨C 1 0, by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩,
      ⟨C 1 1, by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring⟩⟩
  · rintro ⟨⟨c00, h00⟩, ⟨c01, h01⟩, ⟨c10, h10⟩, ⟨c11, h11⟩⟩
    refine ⟨!![c00, c01; c10, c11], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- Reflexivity of `IsCongruentMod`. -/
theorem IsCongruentMod.refl (k : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) : IsCongruentMod k A A :=
  ⟨0, by simp⟩

/-- Symmetry of `IsCongruentMod`. -/
theorem IsCongruentMod.symm {k : ℤ} {A B : Matrix (Fin 2) (Fin 2) ℤ} (h : IsCongruentMod k A B) :
    IsCongruentMod k B A := by
  rcases h with ⟨C, rfl⟩
  exact ⟨-C, by simp [smul_neg]⟩

/-- Transitivity of `IsCongruentMod`. -/
theorem IsCongruentMod.trans {k : ℤ} {A B C : Matrix (Fin 2) (Fin 2) ℤ}
    (h1 : IsCongruentMod k A B) (h2 : IsCongruentMod k B C) : IsCongruentMod k A C := by
  rcases h1 with ⟨X, rfl⟩
  rcases h2 with ⟨Y, rfl⟩
  exact ⟨Y + X, by simp [smul_add, add_assoc]⟩

end MatrixCongruence

section Table1

/-- Table 1, Case 1.1: `det φ = 1`, `det ψ = 1`, `φ ∈ {1, -1}`, `ψ ∈ {1, -1}`. -/
def Table1Case1_1 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = 1 ∧ ψ.val.det = 1 ∧ (φ = 1 ∨ φ = -1) ∧ (ψ = 1 ∨ ψ = -1)

/-- Table 1, Case 1.2: `det φ = 1`, `det ψ = 1`, and `φ, ψ` belong to the three-parameter
unipotent family indexed by `p, q, m : ℤ` with `Int.gcd p q = 1`. -/
def Table1Case1_2 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = 1 ∧ ψ.val.det = 1 ∧
    ∃ p q m : ℤ, Int.gcd p q = 1 ∧
      φ.val = !![1 + m * p ^ 2 * q, m * p * q ^ 2; -m * p ^ 3, 1 - m * p ^ 2 * q] ∧
      ψ.val = !![1 + m * p * q ^ 2, m * q ^ 3; -m * p ^ 2 * q, 1 - m * p * q ^ 2]

/-- Table 1, Case 1.3: `det φ = 1`, `det ψ = 1`, `φ = 1`, `ψ ≡₃ !![1, *; 0, 1]`, and
`ψ.val.trace = -1`. -/
def Table1Case1_3 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = 1 ∧ ψ.val.det = 1 ∧ φ = 1 ∧
    (∃ u : ℤ, IsCongruentMod 3 ψ.val !![1, u; 0, 1]) ∧ ψ.val.trace = -1

/-- Table 1, Case 1.4: `det φ = 1`, `det ψ = 1`, `φ ≡₃ !![1, 0; *, 1]`, `φ.val.trace = -1`,
and `ψ = 1`. -/
def Table1Case1_4 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = 1 ∧ ψ.val.det = 1 ∧
    (∃ u : ℤ, IsCongruentMod 3 φ.val !![1, 0; u, 1]) ∧ φ.val.trace = -1 ∧ ψ = 1

/-- Table 1, Case 1.5: `det φ = 1`, `det ψ = 1`, `φ ≡₃ !![0, 2; 1, 2]` or `!![2, 1; 2, 0]` or `1`,
`φ.val.trace = -1`, and `ψ = φ`. -/
def Table1Case1_5 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = 1 ∧ ψ.val.det = 1 ∧
    (IsCongruentMod 3 φ.val !![0, 2; 1, 2] ∨
     IsCongruentMod 3 φ.val !![2, 1; 2, 0] ∨
     IsCongruentMod 3 φ.val 1) ∧
    φ.val.trace = -1 ∧ ψ = φ

/-- Table 1, Case 1.6: `det φ = 1`, `det ψ = 1`, `φ ≡₃ !![0, 1; 2, 2]` or `!![2, 2; 1, 0]` or `1`,
`φ.val.trace = -1`, and `ψ = φ⁻¹`. -/
def Table1Case1_6 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = 1 ∧ ψ.val.det = 1 ∧
    (IsCongruentMod 3 φ.val !![0, 1; 2, 2] ∨
     IsCongruentMod 3 φ.val !![2, 2; 1, 0] ∨
     IsCongruentMod 3 φ.val 1) ∧
    φ.val.trace = -1 ∧ ψ = φ⁻¹

/-- Table 1, Case 2.1: `det φ = 1`, `det ψ = -1`, `φ = 1`, `ψ ≡₂ !![1, *; 0, 1]`, and
`ψ.val.trace = 0`. -/
def Table1Case2_1 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = 1 ∧ ψ.val.det = -1 ∧ φ = 1 ∧
    (∃ u : ℤ, IsCongruentMod 2 ψ.val !![1, u; 0, 1]) ∧ ψ.val.trace = 0

/-- Table 1, Case 2.2: `det φ = 1`, `det ψ = -1`, `φ = -1`, `ψ ≡₂ 1`, and `ψ.val.trace = 0`. -/
def Table1Case2_2 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = 1 ∧ ψ.val.det = -1 ∧ φ = -1 ∧
    IsCongruentMod 2 ψ.val 1 ∧ ψ.val.trace = 0

/-- Table 1, Case 3.1: `det φ = -1`, `det ψ = 1`, `φ ≡₂ !![1, 0; *, 1]`, `φ.val.trace = 0`,
and `ψ = 1`. -/
def Table1Case3_1 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = -1 ∧ ψ.val.det = 1 ∧
    (∃ u : ℤ, IsCongruentMod 2 φ.val !![1, 0; u, 1]) ∧ φ.val.trace = 0 ∧ ψ = 1

/-- Table 1, Case 3.2: `det φ = -1`, `det ψ = 1`, `φ ≡₂ 1`, `φ.val.trace = 0`, and `ψ = -1`. -/
def Table1Case3_2 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = -1 ∧ ψ.val.det = 1 ∧
    IsCongruentMod 2 φ.val 1 ∧ φ.val.trace = 0 ∧ ψ = -1

/-- Table 1, Case 4.1: `det φ = -1`, `det ψ = -1`, `φ ≡₂ 1` or `!![0, 1; 1, 0]`, `φ.val.trace = 0`,
and `ψ = φ`. -/
def Table1Case4_1 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = -1 ∧ ψ.val.det = -1 ∧
    (IsCongruentMod 2 φ.val 1 ∨ IsCongruentMod 2 φ.val !![0, 1; 1, 0]) ∧
    φ.val.trace = 0 ∧ ψ = φ

/-- Table 1, Case 4.2: `det φ = -1`, `det ψ = -1`, `φ ≡₂ 1`, `φ.val.trace = 0`, and `ψ = -φ`. -/
def Table1Case4_2 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ.val.det = -1 ∧ ψ.val.det = -1 ∧
    IsCongruentMod 2 φ.val 1 ∧ φ.val.trace = 0 ∧ ψ = -φ

/-- Disjunction of all twelve conditions listed in Table 1 for `(φ, ψ)`. -/
def SatisfiesTable1 (φ ψ : GL (Fin 2) ℤ) : Prop :=
  Table1Case1_1 φ ψ ∨ Table1Case1_2 φ ψ ∨ Table1Case1_3 φ ψ ∨
  Table1Case1_4 φ ψ ∨ Table1Case1_5 φ ψ ∨ Table1Case1_6 φ ψ ∨
  Table1Case2_1 φ ψ ∨ Table1Case2_2 φ ψ ∨ Table1Case3_1 φ ψ ∨
  Table1Case3_2 φ ψ ∨ Table1Case4_1 φ ψ ∨ Table1Case4_2 φ ψ

/-- Coordinate-swap involution `!![0, 1; 1, 0]` in `GL (Fin 2) ℤ`. -/
def swapMatGL : GL (Fin 2) ℤ :=
  Matrix.GeneralLinearGroup.mkOfDetEqNegOne !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])

@[simp] theorem val_swapMatGL : swapMatGL.val = !![0, 1; 1, 0] := rfl

@[simp] theorem swapMatGL_mul_self : swapMatGL * swapMatGL = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swapMatGL, Matrix.mul_apply]

@[simp] theorem inv_swapMatGL : swapMatGL⁻¹ = swapMatGL :=
  inv_eq_of_mul_eq_one_right swapMatGL_mul_self

/-- Conjugating a matrix in `GL (Fin 2) ℤ` by `swapMatGL` swaps its diagonal and off-diagonal
entries. -/
theorem conj_swapMatGL_val (g : GL (Fin 2) ℤ) :
    (swapMatGL * g * swapMatGL).val = !![g 1 1, g 1 0; g 0 1, g 0 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapMatGL, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

private lemma conj_swapMatGL_det (g : GL (Fin 2) ℤ) :
    (swapMatGL * g * swapMatGL).val.det = g.val.det := by
  rw [conj_swapMatGL_val, Matrix.det_fin_two, Matrix.det_fin_two]; simp; ring

private lemma conj_swapMatGL_trace (g : GL (Fin 2) ℤ) :
    (swapMatGL * g * swapMatGL).val.trace = g.val.trace := by
  rw [conj_swapMatGL_val, Matrix.trace_fin_two, Matrix.trace_fin_two]; simp; ring

private lemma val_inv_of_det_eq_one {g : GL (Fin 2) ℤ} (hdet : g.val.det = 1) :
    g⁻¹.val = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by
  have hinv : g.val * g⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc g⁻¹.val = 1 * g⁻¹.val := (one_mul _).symm
    _ = (!![g 1 1, -g 0 1; -g 1 0, g 0 0] * g.val) * g⁻¹.val := by
      congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at hdet ⊢ <;> linarith
    _ = !![g 1 1, -g 0 1; -g 1 0, g 0 0] := by rw [mul_assoc, hinv, mul_one]

private lemma conj_swapMatGL_inv_val_of_det_eq_one {g : GL (Fin 2) ℤ} (hdet : g.val.det = 1) :
    (swapMatGL * g⁻¹ * swapMatGL).val = !![g 0 0, -g 1 0; -g 0 1, g 1 1] := by
  rw [conj_swapMatGL_val, val_inv_of_det_eq_one hdet]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Coordinate-swap symmetry of `SatisfiesTable1`: if `(φ, ψ)` satisfies Table 1, then
`(swapMatGL * ψ * swapMatGL, swapMatGL * φ * swapMatGL)` also satisfies Table 1. -/
theorem SatisfiesTable1.swap_conj {φ ψ : GL (Fin 2) ℤ} (h : SatisfiesTable1 φ ψ) :
    SatisfiesTable1 (swapMatGL * ψ * swapMatGL) (swapMatGL * φ * swapMatGL) := by
  rcases h with h11 | h12 | h13 | h14 | h15 | h16 | h21 | h22 | h31 | h32 | h41 | h42
  · refine Or.inl ⟨by rw [conj_swapMatGL_det]; exact h11.2.1,
      by rw [conj_swapMatGL_det]; exact h11.1, ?_, ?_⟩
    · rcases h11.2.2.2 with rfl | rfl
      · left; simp
      · right; simp [mul_neg, neg_mul]
    · rcases h11.2.2.1 with rfl | rfl
      · left; simp
      · right; simp [mul_neg, neg_mul]
  · rcases h12 with ⟨hd1, hd2, p, q, m, hgcd, hφ, hψ⟩
    refine Or.inr <| Or.inl ⟨by rw [conj_swapMatGL_det]; exact hd2,
      by rw [conj_swapMatGL_det]; exact hd1, q, p, -m, by rwa [Int.gcd_comm], ?_, ?_⟩
    · rw [conj_swapMatGL_val, hψ]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · rw [conj_swapMatGL_val, hφ]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  · rcases h13 with ⟨hd1, hd2, rfl, ⟨u, hu⟩, htr⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨by rw [conj_swapMatGL_det]; exact hd2,
      by rw [conj_swapMatGL_det]; exact hd1, ⟨u, ?_⟩,
      by rw [conj_swapMatGL_trace]; exact htr, by simp⟩
    rw [conj_swapMatGL_val]
    simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hu ⊢
    exact ⟨hu.2.2.2, hu.2.2.1, hu.2.1, hu.1⟩
  · rcases h14 with ⟨hd1, hd2, ⟨u, hu⟩, htr, rfl⟩
    refine Or.inr <| Or.inr <| Or.inl ⟨by rw [conj_swapMatGL_det]; exact hd2,
      by rw [conj_swapMatGL_det]; exact hd1, by simp, ⟨u, ?_⟩,
      by rw [conj_swapMatGL_trace]; exact htr⟩
    rw [conj_swapMatGL_val]
    simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hu ⊢
    exact ⟨hu.2.2.2, hu.2.2.1, hu.2.1, hu.1⟩
  · rcases h15 with ⟨hd1, hd2, hmod, htr, rfl⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨by rw [conj_swapMatGL_det]; exact hd2, by rw [conj_swapMatGL_det]; exact hd1, ?_,
        by rw [conj_swapMatGL_trace]; exact htr, rfl⟩
    rw [conj_swapMatGL_val]
    rcases hmod with hm | hm | hm
    · right; left; simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hm ⊢
      exact ⟨hm.2.2.2, hm.2.2.1, hm.2.1, hm.1⟩
    · left; simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hm ⊢
      exact ⟨hm.2.2.2, hm.2.2.1, hm.2.1, hm.1⟩
    · right; right; simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hm ⊢
      exact ⟨hm.2.2.2, hm.2.2.1, hm.2.1, hm.1⟩
  · rcases h16 with ⟨hd1, hd2, hmod, htr, rfl⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
      ⟨by rw [conj_swapMatGL_det]; exact hd2, by rw [conj_swapMatGL_det]; exact hd1, ?_, ?_,
        by simp [mul_assoc]⟩
    · rw [conj_swapMatGL_inv_val_of_det_eq_one hd1]
      rcases hmod with hm | hm | hm
      · left
        simp only [isCongruentMod_iff_entries, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, sub_zero, Matrix.cons_val_one] at hm ⊢
        rcases hm with ⟨⟨c00, h00⟩, ⟨c01, h01⟩, ⟨c10, h10⟩, ⟨c11, h11⟩⟩
        exact ⟨⟨c00, by linarith⟩, ⟨-c10 - 1, by linarith⟩, ⟨-c01 - 1, by linarith⟩,
          ⟨c11, by linarith⟩⟩
      · right; left
        simp only [isCongruentMod_iff_entries, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, sub_zero] at hm ⊢
        rcases hm with ⟨⟨c00, h00⟩, ⟨c01, h01⟩, ⟨c10, h10⟩, ⟨c11, h11⟩⟩
        exact ⟨⟨c00, by linarith⟩, ⟨-c10 - 1, by linarith⟩, ⟨-c01 - 1, by linarith⟩,
          ⟨c11, by linarith⟩⟩
      · right; right
        simp only [isCongruentMod_iff_entries, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply_eq, Matrix.cons_val_one,
          ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, sub_zero, dvd_neg,
          one_ne_zero] at hm ⊢
        rcases hm with ⟨⟨c00, h00⟩, ⟨c01, h01⟩, ⟨c10, h10⟩, ⟨c11, h11⟩⟩
        exact ⟨⟨c00, by linarith⟩, ⟨c10, by linarith⟩, ⟨c01, by linarith⟩, ⟨c11, by linarith⟩⟩
    · rw [conj_swapMatGL_inv_val_of_det_eq_one hd1, Matrix.trace_fin_two]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.reduceNeg]
      rw [Matrix.trace_fin_two] at htr
      exact htr
  · rcases h21 with ⟨hd1, hd2, rfl, ⟨u, hu⟩, htr⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨by rw [conj_swapMatGL_det]; exact hd2,
        by rw [conj_swapMatGL_det]; exact hd1, ⟨u, ?_⟩,
        by rw [conj_swapMatGL_trace]; exact htr, by simp⟩
    rw [conj_swapMatGL_val]
    simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hu ⊢
    exact ⟨hu.2.2.2, hu.2.2.1, hu.2.1, hu.1⟩
  · rcases h22 with ⟨hd1, hd2, rfl, hu, htr⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨by rw [conj_swapMatGL_det]; exact hd2,
        by rw [conj_swapMatGL_det]; exact hd1, ?_,
        by rw [conj_swapMatGL_trace]; exact htr, by simp [mul_neg, neg_mul]⟩
    rw [conj_swapMatGL_val]
    simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hu ⊢
    exact ⟨hu.2.2.2, hu.2.2.1, hu.2.1, hu.1⟩
  · rcases h31 with ⟨hd1, hd2, ⟨u, hu⟩, htr, rfl⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨by rw [conj_swapMatGL_det]; exact hd2,
        by rw [conj_swapMatGL_det]; exact hd1, by simp, ⟨u, ?_⟩,
        by rw [conj_swapMatGL_trace]; exact htr⟩
    rw [conj_swapMatGL_val]
    simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hu ⊢
    exact ⟨hu.2.2.2, hu.2.2.1, hu.2.1, hu.1⟩
  · rcases h32 with ⟨hd1, hd2, hu, htr, rfl⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨by rw [conj_swapMatGL_det]; exact hd2,
        by rw [conj_swapMatGL_det]; exact hd1, by simp [mul_neg, neg_mul], ?_,
        by rw [conj_swapMatGL_trace]; exact htr⟩
    rw [conj_swapMatGL_val]
    simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hu ⊢
    exact ⟨hu.2.2.2, hu.2.2.1, hu.2.1, hu.1⟩
  · rcases h41 with ⟨hd1, hd2, hmod, htr, rfl⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl ⟨by rw [conj_swapMatGL_det]; exact hd2,
        by rw [conj_swapMatGL_det]; exact hd1, ?_,
        by rw [conj_swapMatGL_trace]; exact htr, rfl⟩
    rw [conj_swapMatGL_val]
    rcases hmod with hm | hm
    · left; simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hm ⊢
      exact ⟨hm.2.2.2, hm.2.2.1, hm.2.1, hm.1⟩
    · right; simp only [isCongruentMod_iff_entries, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hm ⊢
      exact ⟨hm.2.2.2, hm.2.2.1, hm.2.1, hm.1⟩
  · rcases h42 with ⟨hd1, hd2, hmod, htr, rfl⟩
    refine Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr ⟨by rw [conj_swapMatGL_det]; exact hd2,
        by rw [conj_swapMatGL_det]; exact hd1, ?_, ?_, by simp [mul_neg, neg_mul]⟩
    · rw [conj_swapMatGL_val]
      simp only [isCongruentMod_iff_entries, Fin.isValue, Units.val_neg, Matrix.neg_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Matrix.one_apply_eq, Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true,
        Matrix.one_apply_ne, sub_zero, dvd_neg, one_ne_zero] at hmod ⊢
      rcases hmod with ⟨⟨c00, h00⟩, ⟨c01, h01⟩, ⟨c10, h10⟩, ⟨c11, h11⟩⟩
      exact ⟨⟨-c11 - 1, by linarith⟩, ⟨c10, by linarith⟩, ⟨c01, by linarith⟩,
        ⟨-c00 - 1, by linarith⟩⟩
    · rw [conj_swapMatGL_trace, Units.val_neg, Matrix.trace_neg, htr, neg_zero]

end Table1

section MatrixEquationsAndBasis

/-- The four matrix power relations together with `φ * ψ = ψ * φ` characterizing when `(φ, ψ)`
defines a $\lambda$-homomorphic brace on `ℤ × ℤ`. -/
def SatisfiesBraceMatrixEqs (φ ψ : GL (Fin 2) ℤ) : Prop :=
  φ * ψ = ψ * φ ∧
  φ ^ (φ 0 0 - 1) * ψ ^ (φ 1 0) = 1 ∧
  φ ^ (φ 0 1) * ψ ^ (φ 1 1 - 1) = 1 ∧
  φ ^ (ψ 0 0 - 1) * ψ ^ (ψ 1 0) = 1 ∧
  φ ^ (ψ 0 1) * ψ ^ (ψ 1 1 - 1) = 1

/-- Coordinate-swap symmetry of `SatisfiesBraceMatrixEqs`: if `(φ, ψ)` satisfies the four
matrix power relations, then `(swapMatGL * ψ * swapMatGL, swapMatGL * φ * swapMatGL)` does too. -/
theorem SatisfiesBraceMatrixEqs.swap_conj {φ ψ : GL (Fin 2) ℤ} (h : SatisfiesBraceMatrixEqs φ ψ) :
    SatisfiesBraceMatrixEqs (swapMatGL * ψ * swapMatGL) (swapMatGL * φ * swapMatGL) := by
  rcases h with ⟨hcomm, h1, h2, h3, h4⟩
  have hconj_mul : ∀ a b : GL (Fin 2) ℤ,
      (swapMatGL * a * swapMatGL) * (swapMatGL * b * swapMatGL) =
        swapMatGL * (a * b) * swapMatGL := by
    intro a b
    calc (swapMatGL * a * swapMatGL) * (swapMatGL * b * swapMatGL)
        = swapMatGL * a * (swapMatGL * swapMatGL) * b * swapMatGL := by simp only [mul_assoc]
      _ = swapMatGL * (a * b) * swapMatGL := by
        rw [swapMatGL_mul_self, mul_one]; simp only [mul_assoc]
  have hconj_zpow : ∀ (g : GL (Fin 2) ℤ) (k : ℤ),
      (swapMatGL * g * swapMatGL) ^ k = swapMatGL * g ^ k * swapMatGL := by
    intro g k
    have hc : SemiconjBy swapMatGL g (swapMatGL * g * swapMatGL) := by
      unfold SemiconjBy
      calc swapMatGL * g = (swapMatGL * g) * 1 := (mul_one _).symm
        _ = (swapMatGL * g) * (swapMatGL * swapMatGL) := by rw [swapMatGL_mul_self]
        _ = (swapMatGL * g * swapMatGL) * swapMatGL := by simp only [mul_assoc]
    calc (swapMatGL * g * swapMatGL) ^ k
        = (swapMatGL * g * swapMatGL) ^ k * (swapMatGL * swapMatGL) := by
          rw [swapMatGL_mul_self, mul_one]
      _ = ((swapMatGL * g * swapMatGL) ^ k * swapMatGL) * swapMatGL := (mul_assoc _ _ _).symm
      _ = (swapMatGL * g ^ k) * swapMatGL := by rw [← (hc.zpow_right k).eq]
  have hψ00 : (swapMatGL * ψ * swapMatGL) 0 0 = ψ 1 1 := by rw [conj_swapMatGL_val]; simp
  have hψ01 : (swapMatGL * ψ * swapMatGL) 0 1 = ψ 1 0 := by rw [conj_swapMatGL_val]; simp
  have hψ10 : (swapMatGL * ψ * swapMatGL) 1 0 = ψ 0 1 := by rw [conj_swapMatGL_val]; simp
  have hψ11 : (swapMatGL * ψ * swapMatGL) 1 1 = ψ 0 0 := by rw [conj_swapMatGL_val]; simp
  have hφ00 : (swapMatGL * φ * swapMatGL) 0 0 = φ 1 1 := by rw [conj_swapMatGL_val]; simp
  have hφ01 : (swapMatGL * φ * swapMatGL) 0 1 = φ 1 0 := by rw [conj_swapMatGL_val]; simp
  have hφ10 : (swapMatGL * φ * swapMatGL) 1 0 = φ 0 1 := by rw [conj_swapMatGL_val]; simp
  have hφ11 : (swapMatGL * φ * swapMatGL) 1 1 = φ 0 0 := by rw [conj_swapMatGL_val]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc swapMatGL * ψ * swapMatGL * (swapMatGL * φ * swapMatGL)
        = swapMatGL * (ψ * φ) * swapMatGL := hconj_mul ψ φ
      _ = swapMatGL * (φ * ψ) * swapMatGL := by rw [hcomm]
      _ = swapMatGL * φ * swapMatGL * (swapMatGL * ψ * swapMatGL) := (hconj_mul φ ψ).symm
  · rw [hψ00, hψ10, hconj_zpow, hconj_zpow]
    calc swapMatGL * ψ ^ (ψ 1 1 - 1) * swapMatGL * (swapMatGL * φ ^ (ψ 0 1) * swapMatGL)
        = swapMatGL * (ψ ^ (ψ 1 1 - 1) * φ ^ (ψ 0 1)) * swapMatGL := hconj_mul _ _
      _ = swapMatGL * (φ ^ (ψ 0 1) * ψ ^ (ψ 1 1 - 1)) * swapMatGL := by
        rw [(Commute.zpow_zpow hcomm.symm (ψ 1 1 - 1) (ψ 0 1)).eq]
      _ = 1 := by rw [h4]; simp
  · rw [hψ01, hψ11, hconj_zpow, hconj_zpow]
    calc swapMatGL * ψ ^ (ψ 1 0) * swapMatGL * (swapMatGL * φ ^ (ψ 0 0 - 1) * swapMatGL)
        = swapMatGL * (ψ ^ (ψ 1 0) * φ ^ (ψ 0 0 - 1)) * swapMatGL := hconj_mul _ _
      _ = swapMatGL * (φ ^ (ψ 0 0 - 1) * ψ ^ (ψ 1 0)) * swapMatGL := by
        rw [(Commute.zpow_zpow hcomm.symm (ψ 1 0) (ψ 0 0 - 1)).eq]
      _ = 1 := by rw [h3]; simp
  · rw [hφ00, hφ10, hconj_zpow, hconj_zpow]
    calc swapMatGL * ψ ^ (φ 1 1 - 1) * swapMatGL * (swapMatGL * φ ^ (φ 0 1) * swapMatGL)
        = swapMatGL * (ψ ^ (φ 1 1 - 1) * φ ^ (φ 0 1)) * swapMatGL := hconj_mul _ _
      _ = swapMatGL * (φ ^ (φ 0 1) * ψ ^ (φ 1 1 - 1)) * swapMatGL := by
        rw [(Commute.zpow_zpow hcomm.symm (φ 1 1 - 1) (φ 0 1)).eq]
      _ = 1 := by rw [h2]; simp
  · rw [hφ01, hφ11, hconj_zpow, hconj_zpow]
    calc swapMatGL * ψ ^ (φ 1 0) * swapMatGL * (swapMatGL * φ ^ (φ 0 0 - 1) * swapMatGL)
        = swapMatGL * (ψ ^ (φ 1 0) * φ ^ (φ 0 0 - 1)) * swapMatGL := hconj_mul _ _
      _ = swapMatGL * (φ ^ (φ 0 0 - 1) * ψ ^ (φ 1 0)) * swapMatGL := by
        rw [(Commute.zpow_zpow hcomm.symm (φ 1 0) (φ 0 0 - 1)).eq]
      _ = 1 := by rw [h1]; simp

/-- First standard basis generator `(1, 0)` of `ℤ × ℤ`. -/
def basisX : ℤ × ℤ := (1, 0)

/-- Second standard basis generator `(0, 1)` of `ℤ × ℤ`. -/
def basisY : ℤ × ℤ := (0, 1)

/-- Definitional equality for `basisX`. -/
theorem basisX_def : basisX = (1, 0) := rfl

/-- Definitional equality for `basisY`. -/
theorem basisY_def : basisY = (0, 1) := rfl
@[simp] theorem basisX_fst : basisX.1 = 1 := rfl
@[simp] theorem basisX_snd : basisX.2 = 0 := rfl
@[simp] theorem basisY_fst : basisY.1 = 0 := rfl
@[simp] theorem basisY_snd : basisY.2 = 1 := rfl

/-- The standard basis `{basisX, basisY}` generates `ℤ × ℤ` additively. -/
theorem addSubgroupClosure_basis_eq_top :
    AddSubgroup.closure ({basisX, basisY} : Set (ℤ × ℤ)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨a, b⟩ _
  have hx : basisX ∈ AddSubgroup.closure ({basisX, basisY} : Set (ℤ × ℤ)) :=
    AddSubgroup.subset_closure (by simp)
  have hy : basisY ∈ AddSubgroup.closure ({basisX, basisY} : Set (ℤ × ℤ)) :=
    AddSubgroup.subset_closure (by simp)
  have hab : a • basisX + b • basisY = (a, b) := by
    simp [basisX, basisY]
  rw [← hab]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hx a) (AddSubgroup.zsmul_mem _ hy b)

/-- Matrix-vector action of `GL (Fin 2) ℤ` on `ℤ × ℤ`. -/
def actZ2 (g : GL (Fin 2) ℤ) (v : ℤ × ℤ) : ℤ × ℤ :=
  (g 0 0 * v.1 + g 0 1 * v.2, g 1 0 * v.1 + g 1 1 * v.2)

@[simp] theorem actZ2_one (v : ℤ × ℤ) : actZ2 1 v = v := by
  ext <;> simp [actZ2]

@[simp] theorem actZ2_mul (g h : GL (Fin 2) ℤ) (v : ℤ × ℤ) :
    actZ2 (g * h) v = actZ2 g (actZ2 h v) := by
  ext <;> simp [actZ2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp] theorem actZ2_add (g : GL (Fin 2) ℤ) (u v : ℤ × ℤ) :
    actZ2 g (u + v) = actZ2 g u + actZ2 g v := by
  ext <;> simp [actZ2] <;> ring

@[simp] theorem actZ2_basisX (g : GL (Fin 2) ℤ) : actZ2 g basisX = (g 0 0, g 1 0) := by
  simp [actZ2, basisX]

@[simp] theorem actZ2_basisY (g : GL (Fin 2) ℤ) : actZ2 g basisY = (g 0 1, g 1 1) := by
  simp [actZ2, basisY]

private lemma addAut_z2_expand (f : AddAut (ℤ × ℤ)) (v : ℤ × ℤ) :
    f v = (v.1 * (f basisX).1 + v.2 * (f basisY).1,
           v.1 * (f basisX).2 + v.2 * (f basisY).2) := by
  have hv : v = v.1 • basisX + v.2 • basisY := by simp [basisX, basisY]
  conv_lhs => rw [hv]
  rw [map_add, map_zsmul, map_zsmul]
  ext <;> simp

/-- Additive automorphism of `ℤ × ℤ` induced by `g : GL (Fin 2) ℤ`. -/
def gl2ToAddAutZ2 (g : GL (Fin 2) ℤ) : AddAut (ℤ × ℤ) where
  toFun := actZ2 g
  invFun := actZ2 g⁻¹
  left_inv v := by rw [← actZ2_mul, inv_mul_cancel, actZ2_one]
  right_inv v := by rw [← actZ2_mul, mul_inv_cancel, actZ2_one]
  map_add' := actZ2_add g

/-- Inverse map sending `α : AddAut (ℤ × ℤ)` to its matrix in `GL (Fin 2) ℤ` with respect to
`{basisX, basisY}`. -/
def addAutZ2ToGL2 (α : AddAut (ℤ × ℤ)) : GL (Fin 2) ℤ where
  val := !![(α basisX).1, (α basisY).1; (α basisX).2, (α basisY).2]
  inv := !![(α.symm basisX).1, (α.symm basisY).1; (α.symm basisX).2, (α.symm basisY).2]
  val_inv := by
    have hx := α.apply_symm_apply basisX
    have hy := α.apply_symm_apply basisY
    rw [addAut_z2_expand α (α.symm basisX)] at hx
    rw [addAut_z2_expand α (α.symm basisY)] at hy
    have hx1 := congrArg Prod.fst hx
    have hx2 := congrArg Prod.snd hx
    have hy1 := congrArg Prod.fst hy
    have hy2 := congrArg Prod.snd hy
    simp only [basisX, basisY] at hx1 hx2 hy1 hy2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, Int.zsmul_eq_mul,
        Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.add_cons,
        Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_eq,
        Matrix.one_apply_ne, basisX, basisY] <;>
      first | linear_combination hx1 | linear_combination hy1 |
              linear_combination hx2 | linear_combination hy2
  inv_val := by
    have hx := α.symm_apply_apply basisX
    have hy := α.symm_apply_apply basisY
    rw [addAut_z2_expand α.symm (α basisX)] at hx
    rw [addAut_z2_expand α.symm (α basisY)] at hy
    have hx1 := congrArg Prod.fst hx
    have hx2 := congrArg Prod.snd hx
    have hy1 := congrArg Prod.fst hy
    have hy2 := congrArg Prod.snd hy
    simp only [basisX, basisY] at hx1 hx2 hy1 hy2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, Int.zsmul_eq_mul,
        Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.add_cons,
        Matrix.empty_add_empty, Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_eq,
        Matrix.one_apply_ne, basisX, basisY] <;>
      first | linear_combination hx1 | linear_combination hy1 |
              linear_combination hx2 | linear_combination hy2

/-- Canonical group isomorphism `Multiplicative (AddAut (ℤ × ℤ)) ≃* GL (Fin 2) ℤ` in the
standard basis. -/
def addAutZ2MulEquivGL2 : Multiplicative (AddAut (ℤ × ℤ)) ≃* GL (Fin 2) ℤ where
  toFun α := addAutZ2ToGL2 α.toAdd
  invFun g := Multiplicative.ofAdd (gl2ToAddAutZ2 g)
  left_inv α := by
    apply Multiplicative.toAdd.injective
    ext v : 1
    rw [addAut_z2_expand α.toAdd v]
    simp only [toAdd_ofAdd, gl2ToAddAutZ2, addAutZ2ToGL2, actZ2, AddEquiv.coe_mk, Equiv.coe_fn_mk,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    ext <;> simp <;> ring
  right_inv g := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gl2ToAddAutZ2, addAutZ2ToGL2, actZ2, basisX, basisY]
  map_mul' α β := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, addAutZ2ToGL2, Units.val_mul,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, toAdd_mul,
        AddAut.add_apply, addAut_z2_expand α.toAdd (β.toAdd basisX),
        addAut_z2_expand α.toAdd (β.toAdd basisY)] <;> ring

@[simp] theorem addAutZ2MulEquivGL2_symm_apply (g : GL (Fin 2) ℤ) (v : ℤ × ℤ) :
    (addAutZ2MulEquivGL2.symm g).toAdd v = actZ2 g v := rfl

@[simp] theorem addAutZ2MulEquivGL2_apply_basisX (α : Multiplicative (AddAut (ℤ × ℤ))) :
    ((addAutZ2MulEquivGL2 α) 0 0, (addAutZ2MulEquivGL2 α) 1 0) = α.toAdd basisX := by
  ext <;> rfl

@[simp] theorem addAutZ2MulEquivGL2_apply_basisY (α : Multiplicative (AddAut (ℤ × ℤ))) :
    ((addAutZ2MulEquivGL2 α) 0 1, (addAutZ2MulEquivGL2 α) 1 1) = α.toAdd basisY := by
  ext <;> rfl

/-- Additive action homomorphism `Multiplicative (ℤ × ℤ) →* Multiplicative (AddAut (ℤ × ℤ))`
sending `(a₁, a₂)` to `addAutZ2MulEquivGL2.symm (φ ^ a₁ * ψ ^ a₂)` when `φ * ψ = ψ * φ`. -/
def z2ActionHom (φ ψ : GL (Fin 2) ℤ) (hcomm : φ * ψ = ψ * φ) :
    Multiplicative (ℤ × ℤ) →* Multiplicative (AddAut (ℤ × ℤ)) where
  toFun a := addAutZ2MulEquivGL2.symm (φ ^ a.toAdd.1 * ψ ^ a.toAdd.2)
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    rw [← map_mul]
    refine congrArg addAutZ2MulEquivGL2.symm ?_
    calc φ ^ a.toAdd.1 * φ ^ b.toAdd.1 * (ψ ^ a.toAdd.2 * ψ ^ b.toAdd.2)
        = φ ^ a.toAdd.1 * (φ ^ b.toAdd.1 * ψ ^ a.toAdd.2) * ψ ^ b.toAdd.2 := by group
      _ = φ ^ a.toAdd.1 * (ψ ^ a.toAdd.2 * φ ^ b.toAdd.1) * ψ ^ b.toAdd.2 := by
        rw [(Commute.zpow_zpow hcomm b.toAdd.1 a.toAdd.2).eq]
      _ = (φ ^ a.toAdd.1 * ψ ^ a.toAdd.2) * (φ ^ b.toAdd.1 * ψ ^ b.toAdd.2) := by group

@[simp] theorem z2ActionHom_apply (φ ψ : GL (Fin 2) ℤ) (hcomm : φ * ψ = ψ * φ) (a : ℤ × ℤ) :
    z2ActionHom φ ψ hcomm (Multiplicative.ofAdd a) =
      addAutZ2MulEquivGL2.symm (φ ^ a.1 * ψ ^ a.2) := rfl

/-- **Generating-set matrix characterization**: for `φ, ψ : GL (Fin 2) ℤ`, the generating-set
conditions on `{basisX, basisY}` hold iff `SatisfiesBraceMatrixEqs φ ψ`. -/
theorem lemma6_generator_conditions_iff (φ ψ : GL (Fin 2) ℤ) :
    (∃ lam : Multiplicative (ℤ × ℤ) →* Multiplicative (AddAut (ℤ × ℤ)),
        lam (Multiplicative.ofAdd basisX) = addAutZ2MulEquivGL2.symm φ ∧
        lam (Multiplicative.ofAdd basisY) = addAutZ2MulEquivGL2.symm ψ ∧
        ∀ u ∈ ({basisX, basisY} : Set (ℤ × ℤ)), ∀ v ∈ ({basisX, basisY} : Set (ℤ × ℤ)),
          Multiplicative.ofAdd (-u + (lam (Multiplicative.ofAdd v)).toAdd u) ∈ lam.ker) ↔
      SatisfiesBraceMatrixEqs φ ψ := by
  constructor
  · rintro ⟨lam, hx, hy, hker⟩
    have hcomm : φ * ψ = ψ * φ := by
      apply addAutZ2MulEquivGL2.symm.injective
      rw [map_mul, ← hx, ← hy, ← map_mul, ← ofAdd_add, add_comm basisX basisY, ofAdd_add, map_mul,
        hx, hy, ← map_mul]
    have hker_eq : ∀ a : ℤ × ℤ,
        Multiplicative.ofAdd a ∈ lam.ker ↔ φ ^ a.1 * ψ ^ a.2 = 1 := by
      intro a
      have ha : a = a.1 • basisX + a.2 • basisY := by simp [basisX, basisY]
      have hlam_a : lam (Multiplicative.ofAdd a) =
          addAutZ2MulEquivGL2.symm (φ ^ a.1 * ψ ^ a.2) := by
        conv_lhs => rw [ha]
        rw [ofAdd_add, map_mul, ofAdd_zsmul, map_zpow, ofAdd_zsmul, map_zpow,
          hx, hy, map_mul, map_zpow, map_zpow]
      rw [MonoidHom.mem_ker, hlam_a]
      exact ⟨fun h ↦ addAutZ2MulEquivGL2.symm.injective (h.trans (map_one _).symm),
        fun h ↦ h ▸ map_one _⟩
    have hxx := (hker_eq (-basisX + (lam (Multiplicative.ofAdd basisX)).toAdd basisX)).mp
      (hker basisX (by simp) basisX (by simp))
    have hyx := (hker_eq (-basisY + (lam (Multiplicative.ofAdd basisX)).toAdd basisY)).mp
      (hker basisY (by simp) basisX (by simp))
    have hxy := (hker_eq (-basisX + (lam (Multiplicative.ofAdd basisY)).toAdd basisX)).mp
      (hker basisX (by simp) basisY (by simp))
    have hyy := (hker_eq (-basisY + (lam (Multiplicative.ofAdd basisY)).toAdd basisY)).mp
      (hker basisY (by simp) basisY (by simp))
    rw [hx, addAutZ2MulEquivGL2_symm_apply, actZ2_basisX] at hxx
    rw [hx, addAutZ2MulEquivGL2_symm_apply, actZ2_basisY] at hyx
    rw [hy, addAutZ2MulEquivGL2_symm_apply, actZ2_basisX] at hxy
    rw [hy, addAutZ2MulEquivGL2_symm_apply, actZ2_basisY] at hyy
    simp only [basisX, basisY, Prod.neg_mk, Prod.mk_add_mk, neg_zero, zero_add] at hxx hyx hxy hyy
    refine ⟨hcomm, ?_, ?_, ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_comm] using hxx
    · simpa [sub_eq_add_neg, add_comm] using hyx
    · simpa [sub_eq_add_neg, add_comm] using hxy
    · simpa [sub_eq_add_neg, add_comm] using hyy
  · rintro ⟨hcomm, h1, h2, h3, h4⟩
    refine ⟨z2ActionHom φ ψ hcomm, ?_, ?_, ?_⟩
    · simp [basisX]
    · simp [basisY]
    · intro u hu v hv
      rw [MonoidHom.mem_ker, z2ActionHom_apply]
      suffices hpow : φ ^ (-u + (z2ActionHom φ ψ hcomm (Multiplicative.ofAdd v)).toAdd u).1 *
          ψ ^ (-u + (z2ActionHom φ ψ hcomm (Multiplicative.ofAdd v)).toAdd u).2 = 1 by
        rw [hpow, map_one]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · simp only [z2ActionHom_apply, addAutZ2MulEquivGL2_symm_apply, actZ2, basisX,
          Prod.neg_mk, neg_zero]
        simpa [sub_eq_add_neg, add_comm] using h1
      · simp only [z2ActionHom_apply, addAutZ2MulEquivGL2_symm_apply, actZ2, basisX,
          basisY, Prod.neg_mk, neg_zero]
        simpa [sub_eq_add_neg, add_comm] using h3
      · simp only [z2ActionHom_apply, addAutZ2MulEquivGL2_symm_apply, actZ2, basisX,
          basisY, Prod.neg_mk, neg_zero]
        simpa [sub_eq_add_neg, add_comm] using h2
      · simp only [z2ActionHom_apply, addAutZ2MulEquivGL2_symm_apply, actZ2, basisY,
          Prod.neg_mk, neg_zero]
        simpa [sub_eq_add_neg, add_comm] using h4

end MatrixEquationsAndBasis

end Papers.arxiv_2408_06589
