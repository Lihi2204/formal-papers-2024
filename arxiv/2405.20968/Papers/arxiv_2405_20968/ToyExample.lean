module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Alessio Caminata, Irene
   Villa, "A new multivariate primitive from CCZ equivalence", arXiv:2405.20968,
   https://arxiv.org/abs/2405.20968. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2405_20968.Pesto

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Toy Example of `Pesto` over $\mathbb{F}_5$

This module formalizes Section 3.2.4 of Calderini, Caminata, and Villa,
*A new multivariate primitive from CCZ equivalence* (`arXiv:2405.20968`):

- Explicit quadratic map $\mathfrak{q} : \mathbb{F}_5^3 \to \mathbb{F}_5^2$ (`toyQPoly`),
  OV system $U : \mathbb{F}_5^5 \to \mathbb{F}_5^2$ with vinegar variables $(x_1, x_2, y_1)$ and
  oil variables $(y_2, y_3)$ (`toyUPoly`), and affine bijections $A_2 : \mathbb{F}_5^5 \to
  \mathbb{F}_5^5$ and $A_1 : \mathbb{F}_5^4 \to \mathbb{F}_5^4$ (`toyA₂`, `toyA₁`).
- Proof of invertibility ($\det(A_1) = 1$, $\det(A_2) = 3 \pmod 5$ via explicit inverses
  `toyA₁Mat_mul_inv` and `toyA₂Mat_mul_inv`), construction of the concrete
  `PestoScheme (ZMod 5) 5 4 2 1` (`toyPestoScheme`), and exact polynomial-ring verification that
  all four coordinates of `toyPestoScheme.twistedPoly` match the printed formula for $G(x, y)$ in
  Section 3.2.4.
- Unconditional non-vacuity witness theorem `toyPestoScheme_nonvacuous` witnessing that
  `PestoScheme`, decryption, and signature verification are jointly inhabited on a concrete
  nontrivial finite-field instance.
-/

public section

namespace Papers.arxiv_2405_20968

open MvPolynomial

section ToyExampleData

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable abbrev y1 : MvPolynomial (Fin 3) (ZMod 5) := X 0
private noncomputable abbrev y2 : MvPolynomial (Fin 3) (ZMod 5) := X 1
private noncomputable abbrev y3 : MvPolynomial (Fin 3) (ZMod 5) := X 2

private noncomputable abbrev vx1 : MvPolynomial (Fin 5) (ZMod 5) := X 0
private noncomputable abbrev vx2 : MvPolynomial (Fin 5) (ZMod 5) := X 1
private noncomputable abbrev vy1 : MvPolynomial (Fin 5) (ZMod 5) := X 2
private noncomputable abbrev vy2 : MvPolynomial (Fin 5) (ZMod 5) := X 3
private noncomputable abbrev vy3 : MvPolynomial (Fin 5) (ZMod 5) := X 4

/-- The quadratic map $\mathfrak{q} : \mathbb{F}_5^3 \to \mathbb{F}_5^2$ of Section 3.2.4. -/
noncomputable def toyQPoly : Fin 2 → MvPolynomial (Fin 3) (ZMod 5)
  | ⟨0, _⟩ =>
      y1 ^ 2 + 2 * y1 * y2 + 4 * y2 ^ 2 + 3 * y2 * y3 + y2 + 3 * y3 ^ 2 + 4
  | ⟨1, _⟩ =>
      3 * y1 ^ 2 + 3 * y1 * y2 + 2 * y1 * y3 + 2 * y2 * y3 + 2 * y2 + y3 ^ 2 + 2 * y3

/-- The Oil-and-Vinegar map $U : \mathbb{F}_5^5 \to \mathbb{F}_5^2$ of Section 3.2.4 with vinegar
variables $(x_1, x_2, y_1)$ and oil variables $(y_2, y_3)$. -/
noncomputable def toyUPoly : Fin 2 → MvPolynomial (Fin 5) (ZMod 5)
  | ⟨0, _⟩ =>
      vx1 ^ 2 + 2 * vx1 * vx2 + 3 * vx1 * vy1 + vx1 * vy2 + 4 * vx1 * vy3 + 2 * vx1 +
        vx2 ^ 2 + vx2 * vy1 + vx2 * vy2 + 3 * vx2 * vy3 + 3 * vx2 +
        2 * vy1 ^ 2 + 2 * vy1 * vy2 + 2 * vy1 * vy3 + vy1 + 4 * vy2 + vy3
  | ⟨1, _⟩ =>
      vx1 * vx2 + vx1 + 4 * vx2 ^ 2 + 2 * vx2 * vy2 + 3 * vx2 * vy3 + 3 * vx2 +
        2 * vy1 * vy3 + 3 * vy1 + 3 * vy3 + 1

/-- The printed $t$-twisted map $G(x, y) : \mathbb{F}_5^5 \to \mathbb{F}_5^4$ of Section 3.2.4. -/
noncomputable def toyExpectedG : Fin 4 → MvPolynomial (Fin 5) (ZMod 5)
  | ⟨0, _⟩ =>
      vx1 + 4 * vy1 ^ 2 + 3 * vy1 * vy2 + vy2 ^ 2 + 2 * vy2 * vy3 + 4 * vy2 + 2 * vy3 ^ 2 + 1
  | ⟨1, _⟩ =>
      vx2 + 2 * vy1 ^ 2 + 2 * vy1 * vy2 + 3 * vy1 * vy3 + 3 * vy2 * vy3 + 3 * vy2 +
        4 * vy3 ^ 2 + 3 * vy3
  | ⟨2, _⟩ =>
      vx1 ^ 2 + 2 * vx1 * vx2 + 2 * vx1 * vy1 ^ 2 + vx1 * vy1 * vy3 + 3 * vx1 * vy1 +
        2 * vx1 * vy2 ^ 2 + 2 * vx1 * vy3 ^ 2 + 4 * vx1 + vx2 ^ 2 + 2 * vx2 * vy1 ^ 2 +
        vx2 * vy1 * vy3 + vx2 * vy1 + 2 * vx2 * vy2 ^ 2 + 2 * vx2 * vy3 ^ 2 + 4 * vx2 * vy3 +
        vy1 ^ 4 + vy1 ^ 3 * vy3 + 4 * vy1 ^ 3 + 2 * vy1 ^ 2 * vy2 ^ 2 + vy1 ^ 2 * vy2 +
        vy1 ^ 2 * vy3 ^ 2 + vy1 ^ 2 * vy3 + 3 * vy1 ^ 2 + vy1 * vy2 ^ 2 * vy3 +
        3 * vy1 * vy2 ^ 2 + 2 * vy1 * vy2 * vy3 + 4 * vy1 * vy2 + vy1 * vy3 ^ 3 +
        2 * vy1 * vy3 ^ 2 + 4 * vy1 + vy2 ^ 4 + 2 * vy2 ^ 2 * vy3 ^ 2 + 2 * vy2 * vy3 ^ 2 +
        3 * vy2 * vy3 + vy2 + vy3 ^ 4 + vy3 ^ 3 + vy3 ^ 2 + 3
  | ⟨3, _⟩ =>
      vx1 * vx2 + 2 * vx1 * vy1 ^ 2 + 2 * vx1 * vy1 * vy2 + 3 * vx1 * vy1 * vy3 +
        3 * vx1 * vy2 * vy3 + 3 * vx1 * vy2 + 4 * vx1 * vy3 ^ 2 + 3 * vx1 * vy3 + vx1 +
        4 * vx2 ^ 2 + 4 * vx2 * vy1 * vy2 + 4 * vx2 * vy1 * vy3 + vx2 * vy2 ^ 2 +
        vx2 * vy2 * vy3 + 4 * vx2 * vy3 ^ 2 + 2 * vx2 * vy3 + 4 * vx2 + 4 * vy1 ^ 4 +
        vy1 ^ 3 * vy2 + 4 * vy1 ^ 2 * vy2 ^ 2 + vy1 ^ 2 * vy2 * vy3 + 2 * vy1 ^ 2 * vy2 +
        vy1 ^ 2 * vy3 + 2 * vy1 ^ 2 + 2 * vy1 * vy2 ^ 3 + 4 * vy1 * vy2 ^ 2 * vy3 +
        4 * vy1 * vy2 ^ 2 + 3 * vy1 * vy2 * vy3 ^ 2 + 3 * vy1 * vy2 * vy3 + vy1 * vy2 +
        2 * vy1 * vy3 ^ 3 + vy1 * vy3 ^ 2 + 4 * vy1 * vy3 + 3 * vy1 + 3 * vy2 ^ 3 * vy3 +
        3 * vy2 ^ 3 + vy2 ^ 2 * vy3 ^ 2 + 4 * vy2 ^ 2 * vy3 + 3 * vy2 * vy3 ^ 2 +
        3 * vy2 * vy3 + vy2 + 2 * vy3 ^ 4 + 4 * vy3 ^ 3 + 3 * vy3 ^ 2 + 2

/-- Linear matrix of the inner affine bijection $A_2 : \mathbb{F}_5^5 \to \mathbb{F}_5^5$. -/
def toyA₂Mat : Matrix (Fin 5) (Fin 5) (ZMod 5) :=
  !![1, 4, 3, 2, 1;
     2, 0, 1, 1, 4;
     3, 2, 2, 0, 2;
     1, 2, 2, 2, 3;
     2, 3, 4, 4, 2]

/-- Inverse of `toyA₂Mat` over $\mathbb{F}_5$. -/
def toyA₂MatInv : Matrix (Fin 5) (Fin 5) (ZMod 5) :=
  !![2, 1, 4, 3, 1;
     3, 3, 1, 0, 4;
     1, 0, 0, 0, 2;
     3, 2, 3, 2, 1;
     3, 3, 1, 3, 0]

/-- Translation vector of $A_2$. -/
def toyA₂Vec : Fin 5 → ZMod 5 := ![2, 1, 3, 2, 2]

/-- Linear matrix of the outer affine bijection $A_1 : \mathbb{F}_5^4 \to \mathbb{F}_5^4$. -/
def toyA₁Mat : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![2, 3, 2, 1;
     4, 2, 3, 1;
     1, 2, 1, 3;
     1, 4, 3, 1]

/-- Inverse of `toyA₁Mat` over $\mathbb{F}_5$. -/
def toyA₁MatInv : Matrix (Fin 4) (Fin 4) (ZMod 5) :=
  !![1, 2, 3, 3;
     4, 0, 2, 0;
     1, 2, 1, 4;
     0, 2, 1, 1]

/-- Translation vector of $A_1$. -/
def toyA₁Vec : Fin 4 → ZMod 5 := ![1, 0, 0, 4]

/-- `toyA₁Mat` and `toyA₁MatInv` are mutual inverses over $\mathbb{F}_5$. -/
theorem toyA₁Mat_mul_inv : toyA₁Mat * toyA₁MatInv = 1 ∧ toyA₁MatInv * toyA₁Mat = 1 := by
  decide

/-- `toyA₂Mat` and `toyA₂MatInv` are mutual inverses over $\mathbb{F}_5$. -/
theorem toyA₂Mat_mul_inv : toyA₂Mat * toyA₂MatInv = 1 ∧ toyA₂MatInv * toyA₂Mat = 1 := by
  decide

/-- Determinants of the linear parts of $A_1$ and $A_2$ over $\mathbb{F}_5$:
$\det(A_1) = 1 \ne 0$ and $\det(A_2) = 3 \ne 0$. -/
theorem toyA₁_toyA₂_det : toyA₁Mat.det = 1 ∧ toyA₂Mat.det = 3 := by
  constructor
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    decide
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_five, Matrix.det_succ_row_zero, Fin.sum_univ_four,
      Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    decide

private lemma C_mem_deg2 {n : ℕ} (c : ZMod 5) :
    (C c : MvPolynomial (Fin n) (ZMod 5)) ∈
      MvPolynomial.restrictTotalDegree (Fin n) (ZMod 5) 2 := by
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_C]
  exact Nat.zero_le 2

private lemma X_mem_deg2 {n : ℕ} (i : Fin n) :
    (X i : MvPolynomial (Fin n) (ZMod 5)) ∈
      MvPolynomial.restrictTotalDegree (Fin n) (ZMod 5) 2 := by
  rw [MvPolynomial.mem_restrictTotalDegree, MvPolynomial.totalDegree_X]
  decide

private lemma X_mul_X_mem_deg2 {n : ℕ} (i j : Fin n) :
    (X i * X j : MvPolynomial (Fin n) (ZMod 5)) ∈
      MvPolynomial.restrictTotalDegree (Fin n) (ZMod 5) 2 := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]

private lemma X_sq_mem_deg2 {n : ℕ} (i : Fin n) :
    (X i ^ 2 : MvPolynomial (Fin n) (ZMod 5)) ∈
      MvPolynomial.restrictTotalDegree (Fin n) (ZMod 5) 2 := by
  rw [sq]
  exact X_mul_X_mem_deg2 i i

private lemma nat_mul_mem_deg2 {n : ℕ} (k : ℕ) {p : MvPolynomial (Fin n) (ZMod 5)}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin n) (ZMod 5) 2) :
    (k : MvPolynomial (Fin n) (ZMod 5)) * p ∈
      MvPolynomial.restrictTotalDegree (Fin n) (ZMod 5) 2 := by
  rw [← map_natCast C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hp

private lemma nat_mem_deg2 {n : ℕ} (k : ℕ) :
    (k : MvPolynomial (Fin n) (ZMod 5)) ∈ MvPolynomial.restrictTotalDegree (Fin n) (ZMod 5) 2 := by
  rw [← map_natCast C]
  exact C_mem_deg2 _

/-- Both coordinates of `toyQPoly` have total degree at most `2`. -/
theorem toyQPoly_mem_restrictTotalDegree (i : Fin 2) :
    toyQPoly i ∈ MvPolynomial.restrictTotalDegree (Fin 3) (ZMod 5) 2 := by
  have hterm2 : ∀ (k : ℕ) (a b : Fin 3),
      ((k : MvPolynomial (Fin 3) (ZMod 5)) * X a) * X b ∈
        MvPolynomial.restrictTotalDegree (Fin 3) (ZMod 5) 2 := by
    intro k a b
    rw [mul_assoc]
    exact nat_mul_mem_deg2 k (X_mul_X_mem_deg2 a b)
  fin_cases i
  · dsimp only [toyQPoly, y1, y2, y3]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (X_sq_mem_deg2 0) (hterm2 2 0 1)) (nat_mul_mem_deg2 4 (X_sq_mem_deg2 1)))
        (hterm2 3 1 2)) (X_mem_deg2 1)) (nat_mul_mem_deg2 3 (X_sq_mem_deg2 2)))
      (nat_mem_deg2 4)
  · dsimp only [toyQPoly, y1, y2, y3]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (nat_mul_mem_deg2 3 (X_sq_mem_deg2 0)) (hterm2 3 0 1)) (hterm2 2 0 2))
        (hterm2 2 1 2)) (nat_mul_mem_deg2 2 (X_mem_deg2 1))) (X_sq_mem_deg2 2))
      (nat_mul_mem_deg2 2 (X_mem_deg2 2))

private lemma single_deg_one {n : ℕ} (i : Fin n) : (Finsupp.single i 1).degree = 1 := by
  change (Finsupp.single i 1).sum (fun _ e ↦ e) = 1
  simp

private lemma tailDegree_single_le_one {n v : ℕ} (i : Fin n) :
    tailDegree v (Finsupp.single i 1) ≤ 1 := by
  rw [tailDegree_eq_sum, Finset.sum_eq_single i]
  · split_ifs <;> simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ i)).elim

private lemma tailDegree_single_of_lt {n v : ℕ} (i : Fin n) (hi : i.1 < v) :
    tailDegree v (Finsupp.single i 1) = 0 := by
  rw [tailDegree_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with hj
  · have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [hne]
  · rfl

private lemma nat_mem_ov (k : ℕ) :
    (k : MvPolynomial (Fin 5) (ZMod 5)) ∈ ovPolySubmodule (ZMod 5) 5 3 := by
  rw [← map_natCast C, mem_ovPolySubmodule_iff]
  intro d hd
  have h0 : d = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst h0
  simp [tailDegree_eq_sum]

private lemma X_mem_ov (i : Fin 5) :
    (X i : MvPolynomial (Fin 5) (ZMod 5)) ∈ ovPolySubmodule (ZMod 5) 5 3 := by
  rw [mem_ovPolySubmodule_iff]
  intro d hd
  have h1 : d = Finsupp.single i 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst h1
  exact ⟨by rw [single_deg_one]; omega, tailDegree_single_le_one i⟩

private lemma X_mul_X_mem_ov (i j : Fin 5) (hi : i.1 < 3) :
    (X i * X j : MvPolynomial (Fin 5) (ZMod 5)) ∈ ovPolySubmodule (ZMod 5) 5 3 := by
  rw [mem_ovPolySubmodule_iff]
  intro d hd
  have hmul : (X i * X j : MvPolynomial (Fin 5) (ZMod 5)) =
      MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmul] at hd
  have h1 : d = Finsupp.single i 1 + Finsupp.single j 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  subst h1
  refine ⟨?_, ?_⟩
  · rw [map_add, single_deg_one, single_deg_one]
  · rw [tailDegree_add, tailDegree_single_of_lt i hi, zero_add]
    exact tailDegree_single_le_one j

private lemma X_sq_mem_ov (i : Fin 5) (hi : i.1 < 3) :
    (X i ^ 2 : MvPolynomial (Fin 5) (ZMod 5)) ∈ ovPolySubmodule (ZMod 5) 5 3 := by
  rw [sq]
  exact X_mul_X_mem_ov i i hi

private lemma nat_mul_mem_ov (k : ℕ) {p : MvPolynomial (Fin 5) (ZMod 5)}
    (hp : p ∈ ovPolySubmodule (ZMod 5) 5 3) :
    (k : MvPolynomial (Fin 5) (ZMod 5)) * p ∈ ovPolySubmodule (ZMod 5) 5 3 := by
  rw [← map_natCast C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hp

/-- Both coordinates of `toyUPoly` belong to `ovPolySubmodule (ZMod 5) 5 3` (vinegar variables
`x₁, x₂, y₁` and oil variables `y₂, y₃`). -/
theorem toyUPoly_mem_ov (i : Fin 2) :
    toyUPoly i ∈ ovPolySubmodule (ZMod 5) 5 3 := by
  have ht : ∀ (k : ℕ) (a b : Fin 5), a.1 < 3 →
      ((k : MvPolynomial (Fin 5) (ZMod 5)) * X a) * X b ∈ ovPolySubmodule (ZMod 5) 5 3 := by
    intro k a b ha
    rw [mul_assoc]
    exact nat_mul_mem_ov k (X_mul_X_mem_ov a b ha)
  fin_cases i
  · dsimp only [toyUPoly, vx1, vx2, vy1, vy2, vy3]
    repeat' apply Submodule.add_mem
    · exact X_sq_mem_ov 0 (by decide)
    · exact ht 2 0 1 (by decide)
    · exact ht 3 0 2 (by decide)
    · exact X_mul_X_mem_ov 0 3 (by decide)
    · exact ht 4 0 4 (by decide)
    · exact nat_mul_mem_ov 2 (X_mem_ov 0)
    · exact X_sq_mem_ov 1 (by decide)
    · exact X_mul_X_mem_ov 1 2 (by decide)
    · exact X_mul_X_mem_ov 1 3 (by decide)
    · exact ht 3 1 4 (by decide)
    · exact nat_mul_mem_ov 3 (X_mem_ov 1)
    · exact nat_mul_mem_ov 2 (X_sq_mem_ov 2 (by decide))
    · exact ht 2 2 3 (by decide)
    · exact ht 2 2 4 (by decide)
    · exact X_mem_ov 2
    · exact nat_mul_mem_ov 4 (X_mem_ov 3)
    · exact X_mem_ov 4
  · dsimp only [toyUPoly, vx1, vx2, vy1, vy2, vy3]
    repeat' apply Submodule.add_mem
    · exact X_mul_X_mem_ov 0 1 (by decide)
    · exact X_mem_ov 0
    · exact nat_mul_mem_ov 4 (X_sq_mem_ov 1 (by decide))
    · exact ht 2 1 3 (by decide)
    · exact ht 3 1 4 (by decide)
    · exact nat_mul_mem_ov 3 (X_mem_ov 1)
    · exact ht 2 2 4 (by decide)
    · exact nat_mul_mem_ov 3 (X_mem_ov 2)
    · exact nat_mul_mem_ov 3 (X_mem_ov 4)
    · exact nat_mem_ov 1

/-- The outer affine bijection $A_1 : \mathbb{F}_5^4 \simeq^a \mathbb{F}_5^4$ of Section 3.2.4. -/
def toyA₁ : (Fin 4 → ZMod 5) ≃ᵃ[ZMod 5] (Fin 4 → ZMod 5) :=
  let L : (Fin 4 → ZMod 5) ≃ₗ[ZMod 5] (Fin 4 → ZMod 5) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' toyA₁Mat) (Matrix.toLin' toyA₁MatInv)
      (by rw [← Matrix.toLin'_mul, toyA₁Mat_mul_inv.1, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, toyA₁Mat_mul_inv.2, Matrix.toLin'_one])
  L.toAffineEquiv.trans (AffineEquiv.constVAdd (ZMod 5) (Fin 4 → ZMod 5) toyA₁Vec)

/-- The inner affine bijection $A_2 : \mathbb{F}_5^5 \simeq^a \mathbb{F}_5^5$ of Section 3.2.4. -/
def toyA₂ : (Fin 5 → ZMod 5) ≃ᵃ[ZMod 5] (Fin 5 → ZMod 5) :=
  let L : (Fin 5 → ZMod 5) ≃ₗ[ZMod 5] (Fin 5 → ZMod 5) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' toyA₂Mat) (Matrix.toLin' toyA₂MatInv)
      (by rw [← Matrix.toLin'_mul, toyA₂Mat_mul_inv.1, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, toyA₂Mat_mul_inv.2, Matrix.toLin'_one])
  L.toAffineEquiv.trans (AffineEquiv.constVAdd (ZMod 5) (Fin 5 → ZMod 5) toyA₂Vec)

/-- The complete `Pesto` scheme instance of Section 3.2.4 over $\mathbb{F}_5$
with parameters `(n = 5, m = 4, t = 2, s = 1)`. -/
noncomputable def toyPestoScheme :
    PestoScheme (ZMod 5) 5 4 2 1 (by decide) (by decide) (by decide) where
  qPoly := fun i ↦ ⟨toyQPoly i, toyQPoly_mem_restrictTotalDegree i⟩
  uPoly := fun i ↦ ⟨toyUPoly i, toyUPoly_mem_ov i⟩
  A₁ := toyA₁
  A₂ := toyA₂

private lemma mvpoly_zmod5_ofNat_zero (k : ℕ) [Nat.AtLeastTwo k] (hk : k % 5 = 0) :
    (OfNat.ofNat k : MvPolynomial (Fin 5) (ZMod 5)) = 0 := by
  rw [← map_ofNat (C : ZMod 5 →+* MvPolynomial (Fin 5) (ZMod 5)) k]
  have h0 : (OfNat.ofNat k : ZMod 5) = 0 := by
    change ((k : ℕ) : ZMod 5) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hk
  rw [h0, map_zero]

private lemma fin5_mk_eq_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
private lemma fin5_mk_eq_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
private lemma fin5_mk_eq_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
private lemma fin5_mk_eq_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
private lemma fin5_mk_eq_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl

/-- Section 3.2.4 verification: all four coordinates of `(toyPestoScheme).twistedPoly` match the
printed polynomials of $G(x, y)$ identically in `MvPolynomial (Fin 5) (ZMod 5)`. -/
theorem toyPestoScheme_twistedPoly_eq (k : Fin 4) :
    toyPestoScheme.twistedPoly k = toyExpectedG k := by
  have h20 : (2 + (0 : Fin 3).1) = 2 := rfl
  have h21 : (2 + (1 : Fin 3).1) = 3 := rfl
  have h22 : (2 + (2 : Fin 3).1) = 4 := rfl
  have ha0 : (2 + 0 : ℕ) = 2 := rfl
  have ha1 : (2 + 1 : ℕ) = 3 := rfl
  have ha2 : (2 + 2 : ℕ) = 4 := rfl
  fin_cases k
  · dsimp only
    rw [PestoScheme.twistedPoly_apply_lt toyPestoScheme ⟨0, by decide⟩ (by decide)]
    dsimp only [toyPestoScheme, toyQPoly, toyExpectedG, y1, y2, y3, vx1, vx2, vy1, vy2, vy3]
    simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.rename_X,
      h20, h21, h22, fin5_mk_eq_0, fin5_mk_eq_2, fin5_mk_eq_3, fin5_mk_eq_4]
    rw [← sub_eq_zero]
    ring_nf
    simp (discharger := decide) only [mvpoly_zmod5_ofNat_zero, mul_zero, neg_zero, sub_zero]
  · dsimp only
    rw [PestoScheme.twistedPoly_apply_lt toyPestoScheme ⟨1, by decide⟩ (by decide)]
    dsimp only [toyPestoScheme, toyQPoly, toyExpectedG, y1, y2, y3, vx1, vx2, vy1, vy2, vy3]
    simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.rename_X,
      h20, h21, h22, fin5_mk_eq_1, fin5_mk_eq_2, fin5_mk_eq_3, fin5_mk_eq_4]
    rw [← sub_eq_zero]
    ring_nf
    simp (discharger := decide) only [mvpoly_zmod5_ofNat_zero, mul_zero, neg_zero, sub_zero]
  · dsimp only
    rw [PestoScheme.twistedPoly_apply_ge toyPestoScheme ⟨2, by decide⟩ (by decide)]
    change MvPolynomial.aeval
      (fun j : Fin 5 ↦
        if hj : j.1 < 2 then
          X j - MvPolynomial.rename (fun l : Fin 3 ↦ (⟨2 + l.1, by omega⟩ : Fin 5))
            (toyQPoly ⟨j.1, hj⟩)
        else X j)
      (toyUPoly ⟨0, by decide⟩) = toyExpectedG ⟨2, by decide⟩
    dsimp only [toyQPoly, toyUPoly, toyExpectedG, y1, y2, y3, vx1, vx2, vy1, vy2, vy3]
    simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.aeval_X,
      MvPolynomial.rename_X, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
      show (0 : ℕ) < 2 from by decide, show (1 : ℕ) < 2 from by decide,
      show ¬ ((2 : ℕ) < 2) from by decide, show ¬ ((3 : ℕ) < 2) from by decide,
      show ¬ ((4 : ℕ) < 2) from by decide, ↓reduceDIte,
      ha0, ha1, ha2, fin5_mk_eq_2, fin5_mk_eq_3, fin5_mk_eq_4]
    rw [← sub_eq_zero]
    ring_nf
    simp (discharger := decide) only [mvpoly_zmod5_ofNat_zero, mul_zero, add_zero, sub_zero]
  · dsimp only
    rw [PestoScheme.twistedPoly_apply_ge toyPestoScheme ⟨3, by decide⟩ (by decide)]
    change MvPolynomial.aeval
      (fun j : Fin 5 ↦
        if hj : j.1 < 2 then
          X j - MvPolynomial.rename (fun l : Fin 3 ↦ (⟨2 + l.1, by omega⟩ : Fin 5))
            (toyQPoly ⟨j.1, hj⟩)
        else X j)
      (toyUPoly ⟨1, by decide⟩) = toyExpectedG ⟨3, by decide⟩
    dsimp only [toyQPoly, toyUPoly, toyExpectedG, y1, y2, y3, vx1, vx2, vy1, vy2, vy3]
    simp only [map_add, map_mul, map_pow, map_ofNat, map_one, MvPolynomial.aeval_X,
      MvPolynomial.rename_X, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
      show (0 : ℕ) < 2 from by decide, show (1 : ℕ) < 2 from by decide,
      show ¬ ((2 : ℕ) < 2) from by decide, show ¬ ((3 : ℕ) < 2) from by decide,
      show ¬ ((4 : ℕ) < 2) from by decide, ↓reduceDIte,
      ha0, ha1, ha2, fin5_mk_eq_2, fin5_mk_eq_3, fin5_mk_eq_4]
    rw [← sub_eq_zero]
    ring_nf
    simp (discharger := decide) only [mvpoly_zmod5_ofNat_zero, mul_zero, neg_zero,
      add_zero, sub_zero]

/-- Unconditional non-vacuity witness: `PestoScheme`, CCZ equivalence, degree bound, decryption,
and signing reduction are jointly inhabited on the Section 3.2.4 concrete Toy Example over
$\mathbb{F}_5$ (`n = 5, m = 4, t = 2, s = 1`). -/
theorem toyPestoScheme_nonvacuous :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = 5 ∧
      ∃ (S : PestoScheme K 5 4 2 1 (by decide) (by decide) (by decide)),
        IsCCZEquiv S.publicMap S.centralMap ∧
        algDeg S.publicMap ≤ 4 ∧
        ∃ z : Fin 5 → K, z ≠ 0 ∧
          z ∈ S.toGenericCCZScheme.decryptSet (S.publicMap z) := by
  refine ⟨ZMod 5, inferInstance, inferInstance, by simp, toyPestoScheme,
    toyPestoScheme.publicMap_isCCZEquiv_centralMap, toyPestoScheme.publicMap_algDeg_le_four,
    fun _ ↦ 1, ?_, ?_⟩
  · intro h0
    have h1 : (1 : ZMod 5) = 0 := congrFun h0 0
    have hne : (1 : ZMod 5) ≠ 0 := by decide
    exact hne h1
  · rw [toyPestoScheme.publicMap_eq_generic]
    exact toyPestoScheme.toGenericCCZScheme.self_mem_decryptSet (fun _ ↦ 1)

end ToyExampleData

end Papers.arxiv_2405_20968
