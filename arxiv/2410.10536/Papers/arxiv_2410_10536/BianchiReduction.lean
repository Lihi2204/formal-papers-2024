module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhikhareva Ekaterina Sergeevna,
   "Three-dimensional Lie algebras admitting regular semisimple algebraic Nijenhuis operators",
   arXiv:2410.10536, https://arxiv.org/abs/2410.10536v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10536.ThreeDimAlgebras

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normal-Form Reduction for Three-Dimensional Lie Algebras

Establishes the change-of-basis calculus on `Bianchi3 K S hS` and reduces any 3-dimensional Lie
algebra over a field `K` (with `2 ≠ 0` in the symmetric/unimodular case) to either:

1. A **diagonal unimodular** form `Bianchi3 K (Matrix.diagonal d)` when `skewVec S = 0`
   (diagonalizing the symmetric matrix `S` via `LinearMap.BilinForm.exists_orthogonal_basis`); or
2. A **`2 × 2` plane-action** form `Bianchi3 K (matPlaneAction p q r s)` when `skewVec S ≠ 0`
   (`⁅η₁, η₂⁆ = p η₂ + r η₃`, `⁅η₁, η₃⁆ = q η₂ + s η₃`, `⁅η₂, η₃⁆ = 0`).

Also provides clean conjugation/scaling/permutation equivalences used by
`Papers.arxiv_2410_10536.BianchiClassification` for both `ℝ` and `ℂ`.

## Main declarations

* `Papers.arxiv_2410_10536.matPlaneAction`,
  `Papers.arxiv_2410_10536.isJacobiMatrix_matPlaneAction`: 3D plane-action matrix family.
* `Papers.arxiv_2410_10536.exists_planeAction_of_skewVec_ne_zero`: reduction of non-unimodular
  3D Lie algebras to `matPlaneAction p q r s`.
* `Papers.arxiv_2410_10536.exists_diagonal_of_skewVec_eq_zero`: reduction of unimodular 3D Lie
  algebras to `Matrix.diagonal d`.
* `Papers.arxiv_2410_10536.planeAction_lieEquiv`,
  `Papers.arxiv_2410_10536.diagonal_scale_lieEquiv`,
  `Papers.arxiv_2410_10536.diagonal_cycle_lieEquiv`,
  `Papers.arxiv_2410_10536.diagonal_swap01_lieEquiv`: coordinate normal-form equivalences.

## Source correspondence

* Section 2 (`\label{sec2}`, `main.tex:150-168`, `main.tex:211-227`): structural reduction
  underlying the real and complex Bianchi classifications.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_10536

open Matrix
open scoped Matrix

section BianchiReduction

variable {K : Type*} [Field K]

/-- Change-of-basis transformation law for 3D structure matrices: if `P * Q = 1` and `Q * P = 1`,
then `P *ᵥ (S *ᵥ (u ⨯₃ v)) = ((det Q) • (P * S * Pᵀ)) *ᵥ ((P *ᵥ u) ⨯₃ (P *ᵥ v))`. -/
theorem mulVec_cross_change {P Q S : Matrix (Fin 3) (Fin 3) K}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (u v : Fin 3 → K) :
    P *ᵥ (S *ᵥ (u ⨯₃ v)) =
      (Matrix.det Q • (P * S * Pᵀ)) *ᵥ ((P *ᵥ u) ⨯₃ (P *ᵥ v)) := by
  have hcross : ∀ x y : Fin 3 → K,
      (P *ᵥ x) ⨯₃ (P *ᵥ y) = Matrix.det P • (Qᵀ *ᵥ (x ⨯₃ y)) := by
    intro x y
    have hdet_eq : ∀ z : Fin 3 → K,
        ((P *ᵥ x) ⨯₃ (P *ᵥ y)) ⬝ᵥ z = (Matrix.det P • (Qᵀ *ᵥ (x ⨯₃ y))) ⬝ᵥ z := by
      intro z
      have hz : z = P *ᵥ (Q *ᵥ z) := by rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
      conv_lhs => rw [hz]
      have hlhs : ((P *ᵥ x) ⨯₃ (P *ᵥ y)) ⬝ᵥ (P *ᵥ (Q *ᵥ z)) =
          Matrix.det (Matrix.of ![x, y, Q *ᵥ z] * Pᵀ) := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, cross_apply,
          dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [hlhs, Matrix.det_mul, Matrix.det_transpose]
      have hdet3 : Matrix.det (Matrix.of ![x, y, Q *ᵥ z]) = (x ⨯₃ y) ⬝ᵥ (Q *ᵥ z) := by
        rw [Matrix.det_fin_three]
        simp only [Matrix.of_apply, cross_apply, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        ring
      rw [hdet3, smul_dotProduct, Matrix.dotProduct_mulVec, dotProduct_comm,
        ← Matrix.mulVec_transpose, smul_eq_mul, mul_comm, dotProduct_comm]
    ext i
    simpa [dotProduct, Pi.single_apply] using hdet_eq (Pi.single i 1)
  have hdetPQ : Matrix.det Q * Matrix.det P = 1 := by
    rw [← Matrix.det_mul, hQP, Matrix.det_one]
  rw [hcross u v, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, hdetPQ, one_smul]
  have hPtQt : Pᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  calc
    P *ᵥ (S *ᵥ (u ⨯₃ v)) = (P * S) *ᵥ (u ⨯₃ v) := by rw [Matrix.mulVec_mulVec]
    _ = ((P * S) * (Pᵀ * Qᵀ)) *ᵥ (u ⨯₃ v) := by rw [hPtQt, Matrix.mul_one]
    _ = (P * S * Pᵀ * Qᵀ) *ᵥ (u ⨯₃ v) := by simp only [Matrix.mul_assoc]
    _ = (P * S * Pᵀ) *ᵥ (Qᵀ *ᵥ (u ⨯₃ v)) := by rw [← Matrix.mulVec_mulVec]

/-- Change-of-basis `LieEquiv` for `Bianchi3`: given invertible `P` with inverse `Q`,
`Bianchi3 K S hS ≃ₗ⁅K⁆ Bianchi3 K ((det Q) • (P * S * Pᵀ)) hS'`. -/
def bianchi3ChangeOfBasis {S : Matrix (Fin 3) (Fin 3) K} (hS : IsJacobiMatrix S)
    (P Q : Matrix (Fin 3) (Fin 3) K) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    Σ' (hS' : IsJacobiMatrix (Matrix.det Q • (P * S * Pᵀ))),
      Bianchi3 K S hS ≃ₗ⁅K⁆ Bianchi3 K (Matrix.det Q • (P * S * Pᵀ)) hS' := by
  let S' := Matrix.det Q • (P * S * Pᵀ)
  have hbr : ∀ u v : Fin 3 → K, P *ᵥ (S *ᵥ (u ⨯₃ v)) = S' *ᵥ ((P *ᵥ u) ⨯₃ (P *ᵥ v)) :=
    mulVec_cross_change hPQ hQP
  have hS' : IsJacobiMatrix S' := by
    let e0 := P *ᵥ Pi.single (0 : Fin 3) (1 : K)
    let e1 := P *ᵥ Pi.single (1 : Fin 3) (1 : K)
    let e2 := P *ᵥ Pi.single (2 : Fin 3) (1 : K)
    have hjac := jacobi_mulVec_cross S' e0 e1 e2
    have hdet : Matrix.det (Matrix.of ![e0, e1, e2]) = Matrix.det P := by
      have hM : Matrix.of ![e0, e1, e2] = Pᵀ := by
        ext i j
        fin_cases i <;> simp [e0, e1, e2]
      rw [hM, Matrix.det_transpose]
    have hdet_ne : Matrix.det P ≠ 0 := by
      intro h0
      have h1 : Matrix.det P * Matrix.det Q = 1 := by
        rw [← Matrix.det_mul, hPQ, Matrix.det_one]
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hlhs : S' *ᵥ (e0 ⨯₃ (S' *ᵥ (e1 ⨯₃ e2))) + S' *ᵥ (e1 ⨯₃ (S' *ᵥ (e2 ⨯₃ e0))) +
        S' *ᵥ (e2 ⨯₃ (S' *ᵥ (e0 ⨯₃ e1))) = 0 := by
      have hb0 := hbr (Pi.single 1 1) (Pi.single 2 1)
      have hb1 := hbr (Pi.single 2 1) (Pi.single 0 1)
      have hb2 := hbr (Pi.single 0 1) (Pi.single 1 1)
      rw [← hb0, ← hb1, ← hb2]
      rw [← hbr (Pi.single 0 1) (S *ᵥ (Pi.single 1 1 ⨯₃ Pi.single 2 1)),
        ← hbr (Pi.single 1 1) (S *ᵥ (Pi.single 2 1 ⨯₃ Pi.single 0 1)),
        ← hbr (Pi.single 2 1) (S *ᵥ (Pi.single 0 1 ⨯₃ Pi.single 1 1)),
        ← Matrix.mulVec_add, ← Matrix.mulVec_add]
      have hjS := jacobi_mulVec_cross S (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)
      rw [isJacobiMatrix_def] at hS
      rw [hS, smul_zero] at hjS
      rw [hjS, Matrix.mulVec_zero]
    rw [hlhs, hdet] at hjac
    rw [isJacobiMatrix_def]
    exact (smul_eq_zero.mp hjac.symm).resolve_left hdet_ne
  exact ⟨hS', Bianchi3.lieEquivOfMatrix P Q hPQ hQP hbr⟩

/-- Build `Bianchi3 K S₁ hS₁ ≃ₗ⁅K⁆ Bianchi3 K S₂ hS₂` when `S₁` and `S₂` agree entrywise. -/
def bianchi3EquivOfEq {S₁ S₂ : Matrix (Fin 3) (Fin 3) K}
    (hS₁ : IsJacobiMatrix S₁) (hS₂ : IsJacobiMatrix S₂) (h : S₁ = S₂) :
    Bianchi3 K S₁ hS₁ ≃ₗ⁅K⁆ Bianchi3 K S₂ hS₂ where
  toFun x := ⟨x.val⟩
  invFun x := ⟨x.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := by
    ext i
    rw [Bianchi3.val_bracket, Bianchi3.val_bracket]
    exact congrFun (congrArg (fun M ↦ M *ᵥ (x.val ⨯₃ y.val)) h) i

/-- A `Bianchi3` Lie algebra with a `2 × 2` action matrix `A = !![p, q; r, s]` on the abelian
plane `span {η₂, η₃}`: `⁅η₁, η₂⁆ = p η₂ + r η₃`, `⁅η₁, η₃⁆ = q η₂ + s η₃`, `⁅η₂, η₃⁆ = 0`. -/
def matPlaneAction (p q r s : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then -q
    else if i = 1 ∧ j = 2 then p
    else if i = 2 ∧ j = 1 then -s
    else if i = 2 ∧ j = 2 then r
    else 0

/-- Entry evaluation of `matPlaneAction`. -/
@[simp]
theorem matPlaneAction_apply (p q r s : K) (i j : Fin 3) :
    matPlaneAction p q r s i j =
      if i = 1 ∧ j = 1 then -q
      else if i = 1 ∧ j = 2 then p
      else if i = 2 ∧ j = 1 then -s
      else if i = 2 ∧ j = 2 then r
      else 0 := by
  rfl

/-- Every `matPlaneAction p q r s` satisfies the Jacobi identity. -/
theorem isJacobiMatrix_matPlaneAction (p q r s : K) :
    IsJacobiMatrix (matPlaneAction p q r s) := by
  rw [isJacobiMatrix_def]
  ext i
  fin_cases i <;>
    simp [skewVec_one, skewVec_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Conjugating a `2 × 2` plane action matrix by `C = !![c00, c01; c10, c11]` with inverse
`D = !![d00, d01; d10, d11]` and scaling `η₁` by `t⁻¹` (`t ≠ 0`). -/
theorem planeAction_lieEquiv {p q r s p' q' r' s' : K}
    (t : K) (ht : t ≠ 0) (c00 c01 c10 c11 d00 d01 d10 d11 : K)
    (hCD00 : c00 * d00 + c01 * d10 = 1) (hCD01 : c00 * d01 + c01 * d11 = 0)
    (hCD10 : c10 * d00 + c11 * d10 = 0) (hCD11 : c10 * d01 + c11 * d11 = 1)
    (hDC00 : d00 * c00 + d01 * c10 = 1) (hDC01 : d00 * c01 + d01 * c11 = 0)
    (hDC10 : d10 * c00 + d11 * c10 = 0) (hDC11 : d10 * c01 + d11 * c11 = 1)
    (hp' : c00 * p + c01 * r = t * (p' * c00 + q' * c10))
    (hq' : c00 * q + c01 * s = t * (p' * c01 + q' * c11))
    (hr' : c10 * p + c11 * r = t * (r' * c00 + s' * c10))
    (hs' : c10 * q + c11 * s = t * (r' * c01 + s' * c11)) :
    Nonempty (Bianchi3 K (matPlaneAction p q r s) (isJacobiMatrix_matPlaneAction p q r s) ≃ₗ⁅K⁆
      Bianchi3 K (matPlaneAction p' q' r' s') (isJacobiMatrix_matPlaneAction p' q' r' s')) := by
  let P : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of ![![t, 0, 0], ![0, c00, c01], ![0, c10, c11]]
  let Q : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of ![![t⁻¹, 0, 0], ![0, d00, d01], ![0, d10, d11]]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three, ht, hCD00, hCD01, hCD10, hCD11]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three, ht, hDC00, hDC01, hDC10, hDC11]
  refine ⟨Bianchi3.lieEquivOfMatrix P Q hPQ hQP fun u v ↦ ?_⟩
  ext i
  fin_cases i
  · simp [P, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change (P *ᵥ (matPlaneAction p q r s *ᵥ (u ⨯₃ v))) 1 =
        (matPlaneAction p' q' r' s' *ᵥ ((P *ᵥ u) ⨯₃ (P *ᵥ v))) 1
    simp only [P, matPlaneAction_apply, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_mul, add_zero,
      zero_add, mul_zero]
    linear_combination (u 0 * v 1 - u 1 * v 0) * hp' + (u 0 * v 2 - u 2 * v 0) * hq'
  · change (P *ᵥ (matPlaneAction p q r s *ᵥ (u ⨯₃ v))) 2 =
        (matPlaneAction p' q' r' s' *ᵥ ((P *ᵥ u) ⨯₃ (P *ᵥ v))) 2
    simp only [P, matPlaneAction_apply, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    simp only [Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_mul, add_zero,
      zero_add, mul_zero]
    linear_combination (u 0 * v 1 - u 1 * v 0) * hr' + (u 0 * v 2 - u 2 * v 0) * hs'

/-- Every non-unimodular 3D Lie algebra (`skewVec S ≠ 0`) reduces to a plane-action algebra
`matPlaneAction p q r s`. -/
theorem exists_planeAction_of_skewVec_ne_zero {S : Matrix (Fin 3) (Fin 3) K}
    (hS : IsJacobiMatrix S) (hsk : skewVec S ≠ 0) :
    ∃ (p q r s : K),
      Nonempty (Bianchi3 K S hS ≃ₗ⁅K⁆
        Bianchi3 K (matPlaneAction p q r s) (isJacobiMatrix_matPlaneAction p q r s)) := by
  let a := skewVec S
  have ha : ∃ k : Fin 3, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact hsk (funext h)
  obtain ⟨k, hk⟩ := ha
  have hSa : S *ᵥ a = 0 := by rwa [isJacobiMatrix_def] at hS
  have hSTa : Sᵀ *ᵥ a = 0 := by
    have hdiff : ∀ i : Fin 3, ((S - Sᵀ) *ᵥ a) i = 0 := fun i ↦ by
      fin_cases i <;>
        simp [a, skewVec_zero, skewVec_one, skewVec_two, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring
    ext i
    have h1 := hdiff i
    have h2 := congrFun hSa i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply] at h1 h2
    simp only [Pi.zero_apply]
    linear_combination -h1 + h2
  have hPQ_exists : ∃ P Q : Matrix (Fin 3) (Fin 3) K,
      P * Q = 1 ∧ Q * P = 1 ∧ (∀ j, P 0 j = a j) := by
    fin_cases k
    · have hk0 : a 0 ≠ 0 := hk
      refine ⟨Matrix.of ![a, ![0, 1, 0], ![0, 0, 1]],
        Matrix.of ![![(a 0)⁻¹, -(a 0)⁻¹ * a 1, -(a 0)⁻¹ * a 2], ![0, 1, 0], ![0, 0, 1]],
        ?_, ?_, fun j ↦ rfl⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hk0]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hk0]
    · have hk1 : a 1 ≠ 0 := hk
      refine ⟨Matrix.of ![a, ![1, 0, 0], ![0, 0, 1]],
        Matrix.of ![![0, 1, 0], ![(a 1)⁻¹, -(a 1)⁻¹ * a 0, -(a 1)⁻¹ * a 2], ![0, 0, 1]],
        ?_, ?_, fun j ↦ rfl⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hk1]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hk1]
    · have hk2 : a 2 ≠ 0 := hk
      refine ⟨Matrix.of ![a, ![1, 0, 0], ![0, 1, 0]],
        Matrix.of ![![0, 1, 0], ![0, 0, 1], ![(a 2)⁻¹, -(a 2)⁻¹ * a 0, -(a 2)⁻¹ * a 1]],
        ?_, ?_, fun j ↦ rfl⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hk2]
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, hk2]
  obtain ⟨P, Q, hPQ, hQP, hP0⟩ := hPQ_exists
  obtain ⟨hS', e⟩ := bianchi3ChangeOfBasis hS P Q hPQ hQP
  let S' := Matrix.det Q • (P * S * Pᵀ)
  have hcol0 : ∀ i : Fin 3, S' i 0 = 0 := fun i ↦ by
    have hmul : (P * S * Pᵀ) i 0 = (P *ᵥ (S *ᵥ a)) i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hP0]
      ring
    simp [S', hmul, hSa]
  have hrow0 : ∀ j : Fin 3, S' 0 j = 0 := fun j ↦ by
    have hmul : (P * S * Pᵀ) 0 j = (P *ᵥ (Sᵀ *ᵥ a)) j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, hP0]
      ring
    simp [S', hmul, hSTa]
  have hSeq : S' = matPlaneAction (S' 1 2) (-S' 1 1) (S' 2 2) (-S' 2 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hrow0, hcol0]
  refine ⟨S' 1 2, -S' 1 1, S' 2 2, -S' 2 1,
    ⟨e.trans (bianchi3EquivOfEq hS' (isJacobiMatrix_matPlaneAction _ _ _ _) hSeq)⟩⟩

/-- Symmetric `3 × 3` matrix diagonalization over any field `K` with `2 ≠ 0`:
if `skewVec S = 0`, then `S` is symmetric and `Bianchi3 K S hS` is isomorphic to a diagonal
`Bianchi3 K (Matrix.diagonal d)`. -/
theorem exists_diagonal_of_skewVec_eq_zero [Invertible (2 : K)]
    {S : Matrix (Fin 3) (Fin 3) K} (hS : IsJacobiMatrix S) (hsk : skewVec S = 0) :
    ∃ (d : Fin 3 → K) (hd : IsJacobiMatrix (Matrix.diagonal d)),
      Nonempty (Bianchi3 K S hS ≃ₗ⁅K⁆ Bianchi3 K (Matrix.diagonal d) hd) := by
  have hsymm_mat : S.IsSymm := by
    ext i j
    have h0 : S 2 1 - S 1 2 = 0 := by simpa [skewVec_zero] using congrFun hsk 0
    have h1 : S 0 2 - S 2 0 = 0 := by simpa [skewVec_one] using congrFun hsk 1
    have h2 : S 1 0 - S 0 1 = 0 := by simpa [skewVec_two] using congrFun hsk 2
    fin_cases i <;> fin_cases j
    · rfl
    · exact sub_eq_zero.mp h2
    · exact (sub_eq_zero.mp h1).symm
    · exact (sub_eq_zero.mp h2).symm
    · rfl
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
    · exact (sub_eq_zero.mp h0).symm
    · rfl
  let B : LinearMap.BilinForm K (Fin 3 → K) := Matrix.toBilin' S
  have hBsymm : LinearMap.IsSymm B := ⟨fun x y ↦ by
    change (B x) y = (B y) x
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.dotProduct_mulVec,
      dotProduct_comm, ← Matrix.mulVec_transpose, hsymm_mat.eq, Matrix.dotProduct_mulVec,
      dotProduct_comm]⟩
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hBsymm
  let v : Module.Basis (Fin 3) K (Fin 3 → K) :=
    v0.reindex (finCongr (Module.finrank_fin_fun K))
  have hv_ortho : ∀ i j : Fin 3, i ≠ j → B (v i) (v j) = 0 := by
    intro i j hij
    have hne : (finCongr (Module.finrank_fin_fun K)).symm i ≠
        (finCongr (Module.finrank_fin_fun K)).symm j := fun h ↦
      hij ((finCongr _).symm.injective h)
    simpa [v, Module.Basis.reindex_apply] using hv0 hne
  let P : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦ v i j
  have hPunit : IsUnit P := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    exact v.linearIndependent
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
  let Q : Matrix (Fin 3) (Fin 3) K := P⁻¹
  have hPQ : P * Q = 1 := Matrix.mul_nonsing_inv P hPdet
  have hQP : Q * P = 1 := Matrix.nonsing_inv_mul P hPdet
  obtain ⟨hS', e⟩ := bianchi3ChangeOfBasis hS P Q hPQ hQP
  let S' := Matrix.det Q • (P * S * Pᵀ)
  have hdiag : S' = Matrix.diagonal (fun i ↦ S' i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp only [Matrix.diagonal_apply_ne _ hij]
      have hentry : (P * S * Pᵀ) i j = B (v i) (v j) := by
        rw [Matrix.toBilin'_apply']
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, P, Matrix.of_apply]
        ring
      simp [S', hentry, hv_ortho i j hij]
  have hd : IsJacobiMatrix (Matrix.diagonal (fun i ↦ S' i i)) := hdiag ▸ hS'
  exact ⟨fun i ↦ S' i i, hd, ⟨e.trans (bianchi3EquivOfEq hS' hd hdiag)⟩⟩

/-- Every diagonal `3 × 3` matrix satisfies `IsJacobiMatrix`. -/
theorem isJacobiMatrix_diagonal (d : Fin 3 → K) :
    IsJacobiMatrix (Matrix.diagonal d) := by
  rw [isJacobiMatrix_def]
  ext i
  fin_cases i <;>
    simp [skewVec_zero, skewVec_one, skewVec_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Diagonal `Bianchi3 K (Matrix.diagonal d)` transformation under a diagonal scaling
`P = diagonal ![a, b, c]` with `a, b, c ≠ 0`. -/
theorem diagonal_scale_lieEquiv {d d' : Fin 3 → K}
    (hd : IsJacobiMatrix (Matrix.diagonal d)) (hd' : IsJacobiMatrix (Matrix.diagonal d'))
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h0 : a * d 0 = b * c * d' 0) (h1 : b * d 1 = c * a * d' 1) (h2 : c * d 2 = a * b * d' 2) :
    Nonempty (Bianchi3 K (Matrix.diagonal d) hd ≃ₗ⁅K⁆ Bianchi3 K (Matrix.diagonal d') hd') := by
  let P := Matrix.diagonal ![a, b, c]
  let Q := Matrix.diagonal ![a⁻¹, b⁻¹, c⁻¹]
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three, ha, hb, hc]
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three, ha, hb, hc]
  refine ⟨Bianchi3.lieEquivOfMatrix P Q hPQ hQP fun u v ↦ ?_⟩
  ext i
  fin_cases i
  · simp [P, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (u 1 * v 2 - u 2 * v 1) * h0
  · simp [P, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (u 2 * v 0 - u 0 * v 2) * h1
  · simp [P, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (u 0 * v 1 - u 1 * v 0) * h2

/-- Even cyclic permutation `(0, 1, 2) ↦ (1, 2, 0)` on a diagonal `Bianchi3`. -/
theorem diagonal_cycle_lieEquiv (x y z : K)
    (hd : IsJacobiMatrix (Matrix.diagonal ![x, y, z]))
    (hd' : IsJacobiMatrix (Matrix.diagonal ![y, z, x])) :
    Nonempty (Bianchi3 K (Matrix.diagonal ![x, y, z]) hd ≃ₗ⁅K⁆
      Bianchi3 K (Matrix.diagonal ![y, z, x]) hd') := by
  let P : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  let Q : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  have hPQ : P * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three]
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Bianchi3.lieEquivOfMatrix P Q hPQ hQP fun u v ↦ ?_⟩
  ext i
  fin_cases i <;>
    simp [P, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Odd transposition `(0, 1, 2) ↦ (1, 0, 2)` sends `diag(x, y, z)` to `diag(-y, -x, -z)`. -/
theorem diagonal_swap01_lieEquiv (x y z : K)
    (hd : IsJacobiMatrix (Matrix.diagonal ![x, y, z]))
    (hd' : IsJacobiMatrix (Matrix.diagonal ![-y, -x, -z])) :
    Nonempty (Bianchi3 K (Matrix.diagonal ![x, y, z]) hd ≃ₗ⁅K⁆
      Bianchi3 K (Matrix.diagonal ![-y, -x, -z]) hd') := by
  let P : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have hP2 : P * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Bianchi3.lieEquivOfMatrix P P hP2 hP2 fun u v ↦ ?_⟩
  ext i
  fin_cases i
  · simp [P, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [P, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [P, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

end BianchiReduction

end Papers.arxiv_2410_10536
