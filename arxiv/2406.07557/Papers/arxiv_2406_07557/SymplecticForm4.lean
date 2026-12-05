module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.07557/README.md.
-/

public import Papers.arxiv_2406_07557.BlockBridges4
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# Symplectic Cosquare and Invariant Symplectic-Plane Reduction in Dimension 4

This module develops the nondegenerate alternating bilinear form `sympForm` and the cosquare
operator `sympCosquare H` associated with a $4 \times 4$ complex matrix whose skew-symmetric part
has been normalized to $\mathrm{diag}(J_2, J_2)$, and proves that any invariant nondegenerate
symplectic plane reduces the matrix to a $2 \oplus 2$ block form in `Heisenberg5Model`.

## Main declarations

* `Papers.«arxiv-2406.07557».sympForm`: standard nondegenerate alternating form on $\mathbb{C}^4$.
* `Papers.«arxiv-2406.07557».sympCosquare`: cosquare operator $J^{-1} H$ for symmetric $H$.
* `Papers.«arxiv-2406.07557».exists_model_of_invariant_symp_plane`: reduction of a matrix with an
  invariant nondegenerate symplectic plane to `Heisenberg5Model`.

## Source correspondence

* `main.tex`, lines 263–391 (decomposable rank-$4$ skew-part
  representatives $\mathfrak{H}_{12}$, $\mathfrak{H}_{13}^{\lambda;\mu}$, and
  $\mathfrak{H}_{14}^\lambda$).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Low-Level Congruence Helpers -/

section Helpers

/-- Construct an invertible matrix in `GL_n(K)` from an explicit `P.det ≠ 0` proof. -/
noncomputable def glOfDetNeZero {K : Type*} [Field K] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) K) (hdet : P.det ≠ 0) : GL (Fin n) K :=
  Matrix.nonsingInvUnit P (isUnit_iff_ne_zero.mpr hdet)

/-- Congruence witness `Matrix.IsCongruent M N` from an explicit matrix `P` with `P.det ≠ 0` and
`P * M * Pᵀ = N`. -/
lemma isCongruent_of_det_ne_zero {K : Type*} [Field K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (P : Matrix (Fin n) (Fin n) K)
    (hdet : P.det ≠ 0) (heq : P * M * Pᵀ = N) :
    Matrix.IsCongruent M N :=
  ⟨glOfDetNeZero P hdet, heq⟩

/-- Transitivity of matrix congruence over a commutative ring. -/
lemma isCongruent_trans {K : Type*} [CommRing K] {n : ℕ}
    {M N L : Matrix (Fin n) (Fin n) K}
    (h1 : Matrix.IsCongruent M N) (h2 : Matrix.IsCongruent N L) :
    Matrix.IsCongruent M L := by
  rcases h1 with ⟨P, rfl⟩
  rcases h2 with ⟨Q, rfl⟩
  refine ⟨Q * P, ?_⟩
  change (Q.val * P.val) * M * (Q.val * P.val)ᵀ = Q.val * (P.val * M * P.valᵀ) * Q.valᵀ
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Direct $4 \times 4$ matrix congruence criterion from explicit determinant and entrywise
equalities. -/
lemma congruence4_of_fun {M N : Matrix (Fin 4) (Fin 4) ℂ}
    (P : Matrix (Fin 4) (Fin 4) ℂ)
    (hdet :
      P 0 0 * (P 1 1 * P 2 2 * P 3 3 - P 1 1 * P 2 3 * P 3 2 - P 1 2 * P 2 1 * P 3 3 +
        P 1 2 * P 2 3 * P 3 1 + P 1 3 * P 2 1 * P 3 2 - P 1 3 * P 2 2 * P 3 1) -
      P 0 1 * (P 1 0 * P 2 2 * P 3 3 - P 1 0 * P 2 3 * P 3 2 - P 1 2 * P 2 0 * P 3 3 +
        P 1 2 * P 2 3 * P 3 0 + P 1 3 * P 2 0 * P 3 2 - P 1 3 * P 2 2 * P 3 0) +
      P 0 2 * (P 1 0 * P 2 1 * P 3 3 - P 1 0 * P 2 3 * P 3 1 - P 1 1 * P 2 0 * P 3 3 +
        P 1 1 * P 2 3 * P 3 0 + P 1 3 * P 2 0 * P 3 1 - P 1 3 * P 2 1 * P 3 0) -
      P 0 3 * (P 1 0 * P 2 1 * P 3 2 - P 1 0 * P 2 2 * P 3 1 - P 1 1 * P 2 0 * P 3 2 +
        P 1 1 * P 2 2 * P 3 0 + P 1 2 * P 2 0 * P 3 1 - P 1 2 * P 2 1 * P 3 0) ≠ 0)
    (heq : ∀ i j : Fin 4,
      (P i 0 * M 0 0 + P i 1 * M 1 0 + P i 2 * M 2 0 + P i 3 * M 3 0) * P j 0 +
      (P i 0 * M 0 1 + P i 1 * M 1 1 + P i 2 * M 2 1 + P i 3 * M 3 1) * P j 1 +
      (P i 0 * M 0 2 + P i 1 * M 1 2 + P i 2 * M 2 2 + P i 3 * M 3 2) * P j 2 +
      (P i 0 * M 0 3 + P i 1 * M 1 3 + P i 2 * M 2 3 + P i 3 * M 3 3) * P j 3 = N i j) :
    Matrix.IsCongruent M N := by
  refine isCongruent_of_det_ne_zero P ?_ ?_
  · rw [det_fin_four]; exact hdet
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    exact heq i j

/-- Explicit $4 \times 4$ complex matrix constructor from row-major entries. -/
def rowMat4 (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => r00 | 0, 1 => r01 | 0, 2 => r02 | 0, 3 => r03
    | 1, 0 => r10 | 1, 1 => r11 | 1, 2 => r12 | 1, 3 => r13
    | 2, 0 => r20 | 2, 1 => r21 | 2, 2 => r22 | 2, 3 => r23
    | 3, 0 => r30 | 3, 1 => r31 | 3, 2 => r32 | 3, 3 => r33

/-- Entry evaluation lemma for `rowMat4`. -/
@[simp] lemma rowMat4_apply
    (r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 : ℂ) (i j : Fin 4) :
    rowMat4 r00 r01 r02 r03 r10 r11 r12 r13 r20 r21 r22 r23 r30 r31 r32 r33 i j =
      match i, j with
      | 0, 0 => r00 | 0, 1 => r01 | 0, 2 => r02 | 0, 3 => r03
      | 1, 0 => r10 | 1, 1 => r11 | 1, 2 => r12 | 1, 3 => r13
      | 2, 0 => r20 | 2, 1 => r21 | 2, 2 => r22 | 2, 3 => r23
      | 3, 0 => r30 | 3, 1 => r31 | 3, 2 => r32 | 3, 3 => r33 := rfl

/-- Existence of a complex square root for every $z \in \mathbb{C}$. -/
lemma exists_sqrt_complex (z : ℂ) : ∃ s : ℂ, s ^ 2 = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
  exact ⟨s, hs⟩

end Helpers

/-! ### Symplectic Form, Cosquare, and Invariant Symplectic Planes -/

section SymplecticPlane

/-- Standard nondegenerate alternating bilinear form
$\omega(u, v) = 2(u_0 v_1 - u_1 v_0 + u_2 v_3 - u_3 v_2)$ on $\mathbb{C}^4$. -/
def sympForm (u v : Fin 4 → ℂ) : ℂ :=
  2 * (u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2)

/-- Defining formula for `sympForm`. -/
lemma sympForm_def (u v : Fin 4 → ℂ) :
    sympForm u v = 2 * (u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2) := rfl

/-- Skew-symmetry $\omega(u, v) = -\omega(v, u)$ of `sympForm`. -/
lemma sympForm_skew (u v : Fin 4 → ℂ) : sympForm u v = -sympForm v u := by
  dsimp [sympForm]; ring

/-- Alternating property $\omega(u, u) = 0$ of `sympForm`. -/
lemma sympForm_self (u : Fin 4 → ℂ) : sympForm u u = 0 := by
  dsimp [sympForm]; ring

/-- Additivity of `sympForm` in its first argument. -/
lemma sympForm_add_left (u₁ u₂ v : Fin 4 → ℂ) :
    sympForm (u₁ + u₂) v = sympForm u₁ v + sympForm u₂ v := by
  dsimp [sympForm, Pi.add_apply]; ring

/-- Additivity of `sympForm` in its second argument. -/
lemma sympForm_add_right (u v₁ v₂ : Fin 4 → ℂ) :
    sympForm u (v₁ + v₂) = sympForm u v₁ + sympForm u v₂ := by
  dsimp [sympForm, Pi.add_apply]; ring

/-- Scalar homogeneity of `sympForm` in its first argument. -/
lemma sympForm_smul_left (c : ℂ) (u v : Fin 4 → ℂ) :
    sympForm (c • u) v = c * sympForm u v := by
  dsimp [sympForm, Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `sympForm` in its second argument. -/
lemma sympForm_smul_right (c : ℂ) (u v : Fin 4 → ℂ) :
    sympForm u (c • v) = c * sympForm u v := by
  dsimp [sympForm, Pi.smul_apply, smul_eq_mul]; ring

/-- Negation compatibility of `sympForm` in its first argument. -/
lemma sympForm_neg_left (u v : Fin 4 → ℂ) :
    sympForm (-u) v = -sympForm u v := by
  dsimp [sympForm, Pi.neg_apply]; ring

/-- Negation compatibility of `sympForm` in its second argument. -/
lemma sympForm_neg_right (u v : Fin 4 → ℂ) :
    sympForm u (-v) = -sympForm u v := by
  dsimp [sympForm, Pi.neg_apply]; ring

/-- Left-zero vanishing of `sympForm`. -/
lemma sympForm_zero_left (v : Fin 4 → ℂ) :
    sympForm 0 v = 0 := by
  dsimp [sympForm, Pi.zero_apply]; ring

/-- Right-zero vanishing of `sympForm`. -/
lemma sympForm_zero_right (u : Fin 4 → ℂ) :
    sympForm u 0 = 0 := by
  dsimp [sympForm, Pi.zero_apply]; ring

/-- Nondegeneracy of `sympForm`: every nonzero vector $u \in \mathbb{C}^4$ admits a vector $v$
with $\omega(u, v) \ne 0$. -/
lemma exists_sympForm_ne_zero {u : Fin 4 → ℂ} (hu : u ≠ 0) :
    ∃ v : Fin 4 → ℂ, sympForm u v ≠ 0 := by
  by_cases h0 : u 0 ≠ 0
  · refine ⟨fun i ↦ if i = 1 then 1 else 0, ?_⟩
    simp [sympForm, h0]
  · push Not at h0
    by_cases h1 : u 1 ≠ 0
    · refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_⟩
      simp [sympForm, h1]
    · push Not at h1
      by_cases h2 : u 2 ≠ 0
      · refine ⟨fun i ↦ if i = 3 then 1 else 0, ?_⟩
        simp [sympForm, h2]
      · push Not at h2
        have h3 : u 3 ≠ 0 := by
          intro h3
          apply hu
          ext i; fin_cases i <;> assumption
        refine ⟨fun i ↦ if i = 2 then 1 else 0, ?_⟩
        simp [sympForm, h3]

/-- Cosquare operator $A = J^{-1} H$ attached to a symmetric $4 \times 4$ matrix $H$ relative to
the normalized symplectic form $J = \mathrm{diag}(J_2, J_2)$. -/
noncomputable def sympCosquare (H : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  rowMat4 (H 1 0 / 2) (H 1 1 / 2) (H 1 2 / 2) (H 1 3 / 2)
    (-H 0 0 / 2) (-H 0 1 / 2) (-H 0 2 / 2) (-H 0 3 / 2)
    (H 3 0 / 2) (H 3 1 / 2) (H 3 2 / 2) (H 3 3 / 2)
    (-H 2 0 / 2) (-H 2 1 / 2) (-H 2 2 / 2) (-H 2 3 / 2)

/-- Skew-adjointness $\omega(A u, v) + \omega(u, A v) = 0$ of `sympCosquare H` for symmetric $H$. -/
lemma sympForm_cosquare_skew {H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (u v : Fin 4 → ℂ) :
    sympForm ((sympCosquare H).mulVec u) v + sympForm u ((sympCosquare H).mulVec v) = 0 := by
  have h10 : H 1 0 = H 0 1 := congrFun (congrFun hsymm 0) 1
  have h20 : H 2 0 = H 0 2 := congrFun (congrFun hsymm 0) 2
  have h30 : H 3 0 = H 0 3 := congrFun (congrFun hsymm 0) 3
  have h21 : H 2 1 = H 1 2 := congrFun (congrFun hsymm 1) 2
  have h31 : H 3 1 = H 1 3 := congrFun (congrFun hsymm 1) 3
  have h32 : H 3 2 = H 2 3 := congrFun (congrFun hsymm 2) 3
  simp only [sympForm, sympCosquare, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    rowMat4_apply, h10, h20, h30, h21, h31, h32]
  ring

/-- Bilinear form identity expressing $2 u^T M v$ in terms of `sympForm` and `sympCosquare H`
whenever $2 M = H + J$. -/
lemma quad_eq_sympForm {M H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (hH : ∀ i j : Fin 4, 2 * M i j = H i j +
      (match i, j with
       | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0))
    (u v : Fin 4 → ℂ) :
    2 * (∑ i : Fin 4, ∑ j : Fin 4, u i * M i j * v j) =
      sympForm ((sympCosquare H).mulVec u) v + sympForm u v := by
  have hs10 : H 1 0 = H 0 1 := congrFun (congrFun hsymm 0) 1
  have hs20 : H 2 0 = H 0 2 := congrFun (congrFun hsymm 0) 2
  have hs30 : H 3 0 = H 0 3 := congrFun (congrFun hsymm 0) 3
  have hs21 : H 2 1 = H 1 2 := congrFun (congrFun hsymm 1) 2
  have hs31 : H 3 1 = H 1 3 := congrFun (congrFun hsymm 1) 3
  have hs32 : H 3 2 = H 2 3 := congrFun (congrFun hsymm 2) 3
  simp only [Fin.sum_univ_four]
  have h00 : 2 * M 0 0 = H 0 0 + 0 := hH 0 0
  have h01 : 2 * M 0 1 = H 0 1 + 2 := hH 0 1
  have h02 : 2 * M 0 2 = H 0 2 + 0 := hH 0 2
  have h03 : 2 * M 0 3 = H 0 3 + 0 := hH 0 3
  have h10 : 2 * M 1 0 = H 1 0 + (-2) := hH 1 0
  have h11 : 2 * M 1 1 = H 1 1 + 0 := hH 1 1
  have h12 : 2 * M 1 2 = H 1 2 + 0 := hH 1 2
  have h13 : 2 * M 1 3 = H 1 3 + 0 := hH 1 3
  have h20 : 2 * M 2 0 = H 2 0 + 0 := hH 2 0
  have h21 : 2 * M 2 1 = H 2 1 + 0 := hH 2 1
  have h22 : 2 * M 2 2 = H 2 2 + 0 := hH 2 2
  have h23 : 2 * M 2 3 = H 2 3 + 2 := hH 2 3
  have h30 : 2 * M 3 0 = H 3 0 + 0 := hH 3 0
  have h31 : 2 * M 3 1 = H 3 1 + 0 := hH 3 1
  have h32 : 2 * M 3 2 = H 3 2 + (-2) := hH 3 2
  have h33 : 2 * M 3 3 = H 3 3 + 0 := hH 3 3
  dsimp [sympForm, sympCosquare, Matrix.mulVec, dotProduct]
  simp only [Fin.sum_univ_four, hs10, hs20, hs30, hs21, hs31, hs32]
  rw [hs10] at h10
  rw [hs20] at h20
  rw [hs30] at h30
  rw [hs21] at h21
  rw [hs31] at h31
  rw [hs32] at h32
  linear_combination
    u 0 * v 0 * h00 + u 0 * v 1 * h01 + u 0 * v 2 * h02 + u 0 * v 3 * h03 +
    u 1 * v 0 * h10 + u 1 * v 1 * h11 + u 1 * v 2 * h12 + u 1 * v 3 * h13 +
    u 2 * v 0 * h20 + u 2 * v 1 * h21 + u 2 * v 2 * h22 + u 2 * v 3 * h23 +
    u 3 * v 0 * h30 + u 3 * v 1 * h31 + u 3 * v 2 * h32 + u 3 * v 3 * h33

/-- Two symplectic-orthogonal hyperbolic pairs form a basis of $\mathbb{C}^4$ (nonzero matrix
determinant). -/
lemma basis_det_ne_zero_of_symp_orth {v0 v1 w0 w1 : Fin 4 → ℂ}
    (hv : sympForm v0 v1 ≠ 0) (hw : sympForm w0 w1 ≠ 0)
    (h00 : sympForm v0 w0 = 0) (h01 : sympForm v0 w1 = 0)
    (h10 : sympForm v1 w0 = 0) (h11 : sympForm v1 w1 = 0) :
    (rowMat4 (v0 0) (v0 1) (v0 2) (v0 3)
      (v1 0) (v1 1) (v1 2) (v1 3)
      (w0 0) (w0 1) (w0 2) (w0 3)
      (w1 0) (w1 1) (w1 2) (w1 3)).det ≠ 0 := by
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![v0, v1, w0, w1]
  have hP_eq : rowMat4 (v0 0) (v0 1) (v0 2) (v0 3)
      (v1 0) (v1 1) (v1 2) (v1 3)
      (w0 0) (w0 1) (w0 2) (w0 3)
      (w1 0) (w1 1) (w1 2) (w1 3) = P := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hP_eq]
  let J : Matrix (Fin 4) (Fin 4) ℂ := rowMat4 0 2 0 0 (-2) 0 0 0 0 0 0 2 0 0 (-2) 0
  have hprod_entry (x y : Fin 4 → ℂ) :
      (∑ a : Fin 4, (∑ b : Fin 4, x b * J b a) * y a) = sympForm x y := by
    simp only [Fin.sum_univ_four, J, sympForm, rowMat4_apply]
    ring
  have hprod : P * J * Pᵀ =
      rowMat4 0 (sympForm v0 v1) 0 0 (-sympForm v0 v1) 0 0 0
        0 0 0 (sympForm w0 w1) 0 0 (-sympForm w0 w1) 0 := by
    ext i j
    have hij : (P * J * Pᵀ) i j =
        ∑ a : Fin 4, (∑ b : Fin 4, P i b * J b a) * P j a := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [hij, hprod_entry]
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact sympForm_self v0
    · rfl
    · exact h00
    · exact h01
    · exact sympForm_skew v1 v0
    · exact sympForm_self v1
    · exact h10
    · exact h11
    · rw [sympForm_skew _ _]; exact neg_eq_zero.mpr h00
    · rw [sympForm_skew _ _]; exact neg_eq_zero.mpr h10
    · exact sympForm_self w0
    · rfl
    · rw [sympForm_skew _ _]; exact neg_eq_zero.mpr h01
    · rw [sympForm_skew _ _]; exact neg_eq_zero.mpr h11
    · exact sympForm_skew w1 w0
    · exact sympForm_self w1
  have hdet_lhs : (P * J * Pᵀ).det = 16 * P.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hJ : J.det = 16 := by rw [det_fin_four]; simp only [J, rowMat4_apply]; norm_num
    rw [hJ]; ring
  have hdet_rhs :
      (rowMat4 0 (sympForm v0 v1) 0 0 (-sympForm v0 v1) 0 0 0
        0 0 0 (sympForm w0 w1) 0 0 (-sympForm w0 w1) 0).det =
      sympForm v0 v1 ^ 2 * sympForm w0 w1 ^ 2 := by
    rw [det_fin_four]; simp only [rowMat4_apply]; ring
  intro hP0
  have hEq : sympForm v0 v1 ^ 2 * sympForm w0 w1 ^ 2 = 0 := by
    rw [← hdet_rhs, ← hprod, hdet_lhs, hP0]; ring
  exact mul_ne_zero (pow_ne_zero 2 hv) (pow_ne_zero 2 hw) hEq

/-- Existence of a symplectic orthogonal complement pair `(w0, w1)` to any non-isotropic plane
`span {v0, v1}`. -/
lemma exists_symp_complement (v0 v1 : Fin 4 → ℂ) (hv : sympForm v0 v1 ≠ 0) :
    ∃ w0 w1 : Fin 4 → ℂ, sympForm w0 w1 ≠ 0 ∧
      sympForm v0 w0 = 0 ∧ sympForm v0 w1 = 0 ∧ sympForm v1 w0 = 0 ∧ sympForm v1 w1 = 0 := by
  let proj : (Fin 4 → ℂ) → (Fin 4 → ℂ) := fun u ↦
    u - (sympForm u v1 / sympForm v0 v1) • v0 - (sympForm v0 u / sympForm v0 v1) • v1
  have hproj0 : ∀ u, sympForm v0 (proj u) = 0 := by
    intro u
    dsimp [proj]
    rw [sub_eq_add_neg, sub_eq_add_neg, sympForm_add_right, sympForm_add_right,
      ← neg_smul, ← neg_smul, sympForm_smul_right, sympForm_smul_right, sympForm_self]
    field_simp [hv]; ring
  have hproj1 : ∀ u, sympForm v1 (proj u) = 0 := by
    intro u
    dsimp [proj]
    rw [sub_eq_add_neg, sub_eq_add_neg, sympForm_add_right, sympForm_add_right,
      ← neg_smul, ← neg_smul, sympForm_smul_right, sympForm_smul_right, sympForm_self,
      sympForm_skew v1 v0, sympForm_skew v1 u]
    field_simp [hv]; ring
  let e : Fin 4 → Fin 4 → ℂ := fun k i ↦ if i = k then 1 else 0
  have hex : ∃ a b : Fin 4, sympForm (proj (e a)) (proj (e b)) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hproj_lin : ∀ u : Fin 4 → ℂ, proj u = u 0 • proj (e 0) + u 1 • proj (e 1) +
        u 2 • proj (e 2) + u 3 • proj (e 3) := by
      intro u; ext i; fin_cases i <;> simp [proj, sympForm, e] <;> ring
    have horth_proj : ∀ a y : Fin 4 → ℂ, sympForm (proj a) (proj y) = 0 := by
      intro a y
      rw [hproj_lin a, hproj_lin y]
      simp only [sympForm_add_left, sympForm_add_right, sympForm_smul_left, sympForm_smul_right,
        hall]
      ring
    have horth_all : ∀ a y : Fin 4 → ℂ, sympForm (proj a) y = 0 := by
      intro a y
      have hy : y = proj y + (sympForm y v1 / sympForm v0 v1) • v0 +
          (sympForm v0 y / sympForm v0 v1) • v1 := by
        ext i
        simp only [proj, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hy, sympForm_add_right, sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
        horth_proj, sympForm_skew (proj a) v0, sympForm_skew (proj a) v1, hproj0, hproj1]
      ring
    have hproj_eq_zero : ∀ k : Fin 4, proj (e k) = 0 := by
      intro k
      by_contra hne
      obtain ⟨y, hy⟩ := exists_sympForm_ne_zero hne
      exact hy (horth_all (e k) y)
    have hc : ∀ k : Fin 4, ∃ α β : ℂ, e k = α • v0 + β • v1 := by
      intro k
      refine ⟨sympForm (e k) v1 / sympForm v0 v1, sympForm v0 (e k) / sympForm v0 v1, ?_⟩
      have hsub := sub_eq_zero.mp (hproj_eq_zero k)
      ext i
      have hi := congrFun hsub i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hi ⊢
      linear_combination hi
    obtain ⟨a0, b0, h0⟩ := hc 0; obtain ⟨a1, b1, h1⟩ := hc 1
    obtain ⟨a2, b2, h2⟩ := hc 2; obtain ⟨a3, b3, h3⟩ := hc 3
    have h0' : (1 : ℂ) = a0 * v0 0 + b0 * v1 0 ∧ 0 = a0 * v0 1 + b0 * v1 1 ∧
        0 = a0 * v0 2 + b0 * v1 2 ∧ 0 = a0 * v0 3 + b0 * v1 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> [have := congrFun h0 0; have := congrFun h0 1;
        have := congrFun h0 2; have := congrFun h0 3] <;> simpa [e] using this
    have h1' : (0 : ℂ) = a1 * v0 0 + b1 * v1 0 ∧ 1 = a1 * v0 1 + b1 * v1 1 ∧
        0 = a1 * v0 2 + b1 * v1 2 ∧ 0 = a1 * v0 3 + b1 * v1 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> [have := congrFun h1 0; have := congrFun h1 1;
        have := congrFun h1 2; have := congrFun h1 3] <;> simpa [e] using this
    have h2' : (0 : ℂ) = a2 * v0 0 + b2 * v1 0 ∧ 0 = a2 * v0 1 + b2 * v1 1 ∧
        1 = a2 * v0 2 + b2 * v1 2 ∧ 0 = a2 * v0 3 + b2 * v1 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> [have := congrFun h2 0; have := congrFun h2 1;
        have := congrFun h2 2; have := congrFun h2 3] <;> simpa [e] using this
    have h3' : (0 : ℂ) = a3 * v0 0 + b3 * v1 0 ∧ 0 = a3 * v0 1 + b3 * v1 1 ∧
        0 = a3 * v0 2 + b3 * v1 2 ∧ 1 = a3 * v0 3 + b3 * v1 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> [have := congrFun h3 0; have := congrFun h3 1;
        have := congrFun h3 2; have := congrFun h3 3] <;> simpa [e] using this
    rcases h0' with ⟨h00, h01, h02, h03⟩
    rcases h1' with ⟨h10, h11, h12, h13⟩
    rcases h2' with ⟨h20, h21, h22, h23⟩
    rcases h3' with ⟨h30, h31, h32, h33⟩
    have hdetI : (rowMat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1).det = 1 := by
      rw [det_fin_four]; simp only [rowMat4_apply]; norm_num
    have hdetC :
        (rowMat4 (a0 * v0 0 + b0 * v1 0) (a0 * v0 1 + b0 * v1 1)
          (a0 * v0 2 + b0 * v1 2) (a0 * v0 3 + b0 * v1 3)
          (a1 * v0 0 + b1 * v1 0) (a1 * v0 1 + b1 * v1 1)
          (a1 * v0 2 + b1 * v1 2) (a1 * v0 3 + b1 * v1 3)
          (a2 * v0 0 + b2 * v1 0) (a2 * v0 1 + b2 * v1 1)
          (a2 * v0 2 + b2 * v1 2) (a2 * v0 3 + b2 * v1 3)
          (a3 * v0 0 + b3 * v1 0) (a3 * v0 1 + b3 * v1 1)
          (a3 * v0 2 + b3 * v1 2) (a3 * v0 3 + b3 * v1 3)).det = 0 := by
      rw [det_fin_four]; simp only [rowMat4_apply]; ring
    rw [← h00, ← h01, ← h02, ← h03, ← h10, ← h11, ← h12, ← h13,
      ← h20, ← h21, ← h22, ← h23, ← h30, ← h31, ← h32, ← h33] at hdetC
    rw [hdetC] at hdetI
    exact one_ne_zero hdetI.symm
  obtain ⟨a, b, hab⟩ := hex
  exact ⟨proj (e a), proj (e b), hab, hproj0 (e a), hproj0 (e b), hproj1 (e a), hproj1 (e b)⟩

theorem exists_model_of_invariant_symp_plane
    {M H : Matrix (Fin 4) (Fin 4) ℂ} (hsymm : Hᵀ = H)
    (hH : ∀ i j : Fin 4, 2 * M i j = H i j +
      (match i, j with
       | 0, 1 => 2 | 1, 0 => -2 | 2, 3 => 2 | 3, 2 => -2 | _, _ => 0))
    {v0 v1 : Fin 4 → ℂ} (hv : sympForm v0 v1 ≠ 0)
    (hinv0 : ∃ c00 c01 : ℂ, (sympCosquare H).mulVec v0 = c00 • v0 + c01 • v1)
    (hinv1 : ∃ c10 c11 : ℂ, (sympCosquare H).mulVec v1 = c10 • v0 + c11 • v1) :
    ∃ m : Heisenberg5Model, Matrix.IsCongruent M m.toMatrix := by
  obtain ⟨w0, w1, hw, h00, h01, h10, h11⟩ := exists_symp_complement v0 v1 hv
  obtain ⟨c00, c01, hc0⟩ := hinv0
  obtain ⟨c10, c11, hc1⟩ := hinv1
  have hdetP_raw := basis_det_ne_zero_of_symp_orth hv hw h00 h01 h10 h11
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of ![v0, v1, w0, w1]
  have hP_eq : rowMat4 (v0 0) (v0 1) (v0 2) (v0 3)
      (v1 0) (v1 1) (v1 2) (v1 3)
      (w0 0) (w0 1) (w0 2) (w0 3)
      (w1 0) (w1 1) (w1 2) (w1 3) = P := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdetP : P.det ≠ 0 := by rwa [hP_eq] at hdetP_raw
  have hPM_entry (i j : Fin 4) :
      (P * M * Pᵀ) i j = ∑ a : Fin 4, ∑ b : Fin 4, P i a * M a b * P j b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h00_M : (∑ i : Fin 4, ∑ j : Fin 4, v0 i * M i j * w0 j) = 0 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, w0 i * M i j * v0 j) = 0 := by
    have hAv0w0 : sympForm ((sympCosquare H).mulVec v0) w0 = 0 := by
      rw [hc0, sympForm_add_left, sympForm_smul_left, sympForm_smul_left, h00, h10]; ring
    have hAw0v0 : sympForm ((sympCosquare H).mulVec w0) v0 = 0 := by
      have hsk := sympForm_cosquare_skew hsymm w0 v0
      rw [sympForm_skew w0 ((sympCosquare H).mulVec v0), hAv0w0] at hsk
      linear_combination hsk
    refine ⟨?_, ?_⟩
    · have hq := quad_eq_sympForm hsymm hH v0 w0
      rw [hAv0w0, h00] at hq
      linear_combination (1 / 2 : ℂ) * hq
    · have hq := quad_eq_sympForm hsymm hH w0 v0
      rw [hAw0v0, sympForm_skew w0 v0, h00] at hq
      linear_combination (1 / 2 : ℂ) * hq
  have h01_M : (∑ i : Fin 4, ∑ j : Fin 4, v0 i * M i j * w1 j) = 0 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, w1 i * M i j * v0 j) = 0 := by
    have hAv0w1 : sympForm ((sympCosquare H).mulVec v0) w1 = 0 := by
      rw [hc0, sympForm_add_left, sympForm_smul_left, sympForm_smul_left, h01, h11]; ring
    have hAw1v0 : sympForm ((sympCosquare H).mulVec w1) v0 = 0 := by
      have hsk := sympForm_cosquare_skew hsymm w1 v0
      rw [sympForm_skew w1 ((sympCosquare H).mulVec v0), hAv0w1] at hsk
      linear_combination hsk
    refine ⟨?_, ?_⟩
    · have hq := quad_eq_sympForm hsymm hH v0 w1
      rw [hAv0w1, h01] at hq
      linear_combination (1 / 2 : ℂ) * hq
    · have hq := quad_eq_sympForm hsymm hH w1 v0
      rw [hAw1v0, sympForm_skew w1 v0, h01] at hq
      linear_combination (1 / 2 : ℂ) * hq
  have h10_M : (∑ i : Fin 4, ∑ j : Fin 4, v1 i * M i j * w0 j) = 0 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, w0 i * M i j * v1 j) = 0 := by
    have hAv1w0 : sympForm ((sympCosquare H).mulVec v1) w0 = 0 := by
      rw [hc1, sympForm_add_left, sympForm_smul_left, sympForm_smul_left, h00, h10]; ring
    have hAw0v1 : sympForm ((sympCosquare H).mulVec w0) v1 = 0 := by
      have hsk := sympForm_cosquare_skew hsymm w0 v1
      rw [sympForm_skew w0 ((sympCosquare H).mulVec v1), hAv1w0] at hsk
      linear_combination hsk
    refine ⟨?_, ?_⟩
    · have hq := quad_eq_sympForm hsymm hH v1 w0
      rw [hAv1w0, h10] at hq
      linear_combination (1 / 2 : ℂ) * hq
    · have hq := quad_eq_sympForm hsymm hH w0 v1
      rw [hAw0v1, sympForm_skew w0 v1, h10] at hq
      linear_combination (1 / 2 : ℂ) * hq
  have h11_M : (∑ i : Fin 4, ∑ j : Fin 4, v1 i * M i j * w1 j) = 0 ∧
      (∑ i : Fin 4, ∑ j : Fin 4, w1 i * M i j * v1 j) = 0 := by
    have hAv1w1 : sympForm ((sympCosquare H).mulVec v1) w1 = 0 := by
      rw [hc1, sympForm_add_left, sympForm_smul_left, sympForm_smul_left, h01, h11]; ring
    have hAw1v1 : sympForm ((sympCosquare H).mulVec w1) v1 = 0 := by
      have hsk := sympForm_cosquare_skew hsymm w1 v1
      rw [sympForm_skew w1 ((sympCosquare H).mulVec v1), hAv1w1] at hsk
      linear_combination hsk
    refine ⟨?_, ?_⟩
    · have hq := quad_eq_sympForm hsymm hH v1 w1
      rw [hAv1w1, h11] at hq
      linear_combination (1 / 2 : ℂ) * hq
    · have hq := quad_eq_sympForm hsymm hH w1 v1
      rw [hAw1v1, sympForm_skew w1 v1, h11] at hq
      linear_combination (1 / 2 : ℂ) * hq
  let B1 : Matrix (Fin 2) (Fin 2) ℂ :=
    rowMat2 ((P * M * Pᵀ) 0 0) ((P * M * Pᵀ) 0 1) ((P * M * Pᵀ) 1 0) ((P * M * Pᵀ) 1 1)
  let B2 : Matrix (Fin 2) (Fin 2) ℂ :=
    rowMat2 ((P * M * Pᵀ) 2 2) ((P * M * Pᵀ) 2 3) ((P * M * Pᵀ) 3 2) ((P * M * Pᵀ) 3 3)
  have hblk : P * M * Pᵀ = blockDiag2_2 B1 B2 := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rw [hPM_entry]; exact h00_M.1
    · rw [hPM_entry]; exact h01_M.1
    · rfl
    · rfl
    · rw [hPM_entry]; exact h10_M.1
    · rw [hPM_entry]; exact h11_M.1
    · rw [hPM_entry]; exact h00_M.2
    · rw [hPM_entry]; exact h10_M.2
    · rfl
    · rfl
    · rw [hPM_entry]; exact h01_M.2
    · rw [hPM_entry]; exact h11_M.2
    · rfl
    · rfl
  have hB1_ne : B1 ≠ 0 := by
    intro h0
    have h01' : (P * M * Pᵀ) 0 1 = 0 := congrFun (congrFun h0 0) 1
    have h10' : (P * M * Pᵀ) 1 0 = 0 := congrFun (congrFun h0 1) 0
    rw [hPM_entry] at h01' h10'
    have hv01 : (∑ a : Fin 4, ∑ b : Fin 4, v0 a * M a b * v1 b) = 0 := by
      simpa [P] using h01'
    have hv10 : (∑ a : Fin 4, ∑ b : Fin 4, v1 a * M a b * v0 b) = 0 := by
      simpa [P] using h10'
    have hq01 := quad_eq_sympForm hsymm hH v0 v1
    have hq10 := quad_eq_sympForm hsymm hH v1 v0
    rw [hv01, mul_zero] at hq01
    rw [hv10, mul_zero] at hq10
    have hsk := sympForm_cosquare_skew hsymm v0 v1
    rw [sympForm_skew ((sympCosquare H).mulVec v1) v0, sympForm_skew v1 v0] at hq10
    apply hv
    linear_combination -(1 / 2 : ℂ) * hq01 + (1 / 2 : ℂ) * hq10 - (1 / 2 : ℂ) * hsk
  obtain ⟨c1, hc1⟩ := exists_canon2_congruent B1
  obtain ⟨c2, hc2⟩ := exists_canon2_congruent B2
  have hc1_ne : c1 ≠ .zero := by
    rintro rfl
    rcases hc1 with ⟨Q, hQ⟩
    have hQ' : Q.val * B1 * Q.valᵀ = 0 := hQ
    have hQinv : (Q⁻¹).val * Q.val = 1 := Q.inv_val
    apply hB1_ne
    calc
      B1 = ((Q⁻¹).val * Q.val) * B1 * ((Q⁻¹).val * Q.val)ᵀ := by
        rw [hQinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = (Q⁻¹).val * (Q.val * B1 * Q.valᵀ) * ((Q⁻¹).val)ᵀ := by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ']; simp
  obtain ⟨m, hm⟩ := exists_model_blockDiag2_2 c1 c2 (Or.inl hc1_ne)
  refine ⟨m, isCongruent_trans (isCongruent_of_det_ne_zero P hdetP hblk)
    (isCongruent_trans (isCongruent_blockDiag2_2 hc1 hc2) hm)⟩

end SymplecticPlane

end Papers.arxiv_2406_07557
