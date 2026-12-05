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

public import Papers.arxiv_2406_07557.Invariants
public import Papers.arxiv_2406_07557.Models

/-!
# Derivation Lie Algebra Dimensions of Canonical Five-Dimensional Heisenberg Models

This module verifies that for every canonical model `m : Heisenberg5Model` (`m.IsCanonical`),
the dimension of the derivation Lie algebra $\mathfrak{Der}(\mathfrak{H}(m))$ equals the
closed-form integer `m.derivationDim` from Theorem 1 of Ivan Kaygorodov and Yury Volkov,
*Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra (2023)
(`arXiv:2406.07557v1`).

## Main declarations

* `Papers.«arxiv-2406.07557».finrank_derivationLieAlgebra_eq_of_isomorphic`: isomorphic finite-
  dimensional algebras have equal derivation Lie algebra dimensions.
* `Papers.«arxiv-2406.07557».finrank_ker_matrixDerivMap_model`,
  `Papers.«arxiv-2406.07557».finrank_derivationLieAlgebra_model`: exact derivation-algebra
  dimensions for all fifteen canonical models $\mathfrak{H}_{01}$–$\mathfrak{H}_{15}$.

## Source correspondence

* `main.tex`, lines 398–480 (second column of the classification
  table in Theorem 1).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Invariance of Derivation Dimension Under Algebra Isomorphism -/

section IsoInvariance

/-- Isomorphic finite-dimensional algebras have derivation Lie algebras of equal dimension. -/
theorem finrank_derivationLieAlgebra_eq_of_isomorphic {K : Type*} [Field K] {n : ℕ}
    {c₁ c₂ : AlgStruct K n} (h : Isomorphic c₁ c₂) :
    Module.finrank K (TauCeti.derivationLieAlgebra K c₁.Alg) =
      Module.finrank K (TauCeti.derivationLieAlgebra K c₂.Alg) := by
  obtain ⟨φ⟩ := isomorphic_iff_nonempty_algEquiv.mp h
  let e : TauCeti.derivationLieAlgebra K c₁.Alg ≃ₗ[K]
      TauCeti.derivationLieAlgebra K c₂.Alg :=
    { toFun := fun D ↦
        ⟨{ toFun := fun x ↦ φ (D.1 (φ.symm x))
           map_add' := fun x y ↦ by simp
           map_smul' := fun r x ↦ by simp },
         TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ by
           have hleib := TauCeti.mem_derivationLieAlgebra.mp D.2 (φ.symm x) (φ.symm y)
           simp [hleib]⟩
      invFun := fun D ↦
        ⟨{ toFun := fun x ↦ φ.symm (D.1 (φ x))
           map_add' := fun x y ↦ by simp
           map_smul' := fun r x ↦ by simp },
         TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ by
           have hleib := TauCeti.mem_derivationLieAlgebra.mp D.2 (φ x) (φ y)
           simp [hleib]⟩
      left_inv := fun D ↦ by apply Subtype.ext; ext x; simp
      right_inv := fun D ↦ by apply Subtype.ext; ext x; simp
      map_add' := fun D₁ D₂ ↦ by apply Subtype.ext; ext x; simp
      map_smul' := fun r D ↦ by apply Subtype.ext; ext x; simp }
  exact e.finrank_eq

end IsoInvariance

/-! ### Exact Matrix-Derivation Kernel Dimensions for Models $\mathfrak{H}_{01}$–$\mathfrak{H}_{15}$
-/

section KernelDimensions

private def rowMat4K (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j ↦ match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, 3 => a13
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, 3 => a23
    | 3, 0 => a30 | 3, 1 => a31 | 3, 2 => a32 | 3, 3 => a33

@[simp] private lemma rowMat4K_apply
    (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℂ) (i j : Fin 4) :
    rowMat4K a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 i j =
      match i, j with
      | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
      | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, 3 => a13
      | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, 3 => a23
      | 3, 0 => a30 | 3, 1 => a31 | 3, 2 => a32 | 3, 3 => a33 := rfl

private lemma finrank_ker_eq_of_coords (M : Matrix (Fin 4) (Fin 4) ℂ) (d : ℕ)
    (coords : Fin d → Fin 4 × Fin 4)
    (invA : (Fin d → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (invAlpha : (Fin d → ℂ) → ℂ)
    (hmem : ∀ v, matrixDerivMap M (invA v, invAlpha v) = 0)
    (hleft : ∀ p : LinearMap.ker (matrixDerivMap M),
      p.1 = (invA (fun k ↦ p.1.1 (coords k).1 (coords k).2),
        invAlpha (fun k ↦ p.1.1 (coords k).1 (coords k).2)))
    (hright : ∀ v, (fun k ↦ invA v (coords k).1 (coords k).2) = v) :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap M)) = 4 + d := by
  let e : LinearMap.ker (matrixDerivMap M) ≃ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun p k ↦ p.1.1 (coords k).1 (coords k).2
      invFun := fun v ↦ ⟨(invA v, invAlpha v), LinearMap.mem_ker.mpr (hmem v)⟩
      left_inv := fun p ↦ Subtype.ext (hleft p).symm
      right_inv := fun v ↦ hright v
      map_add' := fun p q ↦ by ext k; simp
      map_smul' := fun r p ↦ by ext k; simp }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

private abbrev kerEntryEq {M : Matrix (Fin 4) (Fin 4) ℂ}
    (p : LinearMap.ker (matrixDerivMap M)) (i j : Fin 4) : Prop :=
  (∑ r : Fin 4, p.1.1 r i * M r j) + (∑ r : Fin 4, M i r * p.1.1 r j) - p.1.2 * M i j = 0

private lemma ker_eq_entry {M : Matrix (Fin 4) (Fin 4) ℂ}
    (p : LinearMap.ker (matrixDerivMap M)) (i j : Fin 4) : kerEntryEq p i j := by
  have h : matrixDerivMap M p.1 i j = 0 := congrFun (congrFun p.2 i) j
  simpa only [matrixDerivMap_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using h

private lemma ker_eq_rows012 {M : Matrix (Fin 4) (Fin 4) ℂ}
    (p : LinearMap.ker (matrixDerivMap M)) :
    kerEntryEq p 0 0 ∧ kerEntryEq p 0 1 ∧ kerEntryEq p 0 2 ∧ kerEntryEq p 0 3 ∧
    kerEntryEq p 1 0 ∧ kerEntryEq p 1 1 ∧ kerEntryEq p 1 2 ∧ kerEntryEq p 1 3 ∧
    kerEntryEq p 2 0 ∧ kerEntryEq p 2 1 ∧ kerEntryEq p 2 2 ∧ kerEntryEq p 2 3 :=
  ⟨ker_eq_entry p 0 0, ker_eq_entry p 0 1, ker_eq_entry p 0 2, ker_eq_entry p 0 3,
   ker_eq_entry p 1 0, ker_eq_entry p 1 1, ker_eq_entry p 1 2, ker_eq_entry p 1 3,
   ker_eq_entry p 2 0, ker_eq_entry p 2 1, ker_eq_entry p 2 2, ker_eq_entry p 2 3⟩

private lemma ker_eq_all {M : Matrix (Fin 4) (Fin 4) ℂ}
    (p : LinearMap.ker (matrixDerivMap M)) :
    kerEntryEq p 0 0 ∧ kerEntryEq p 0 1 ∧ kerEntryEq p 0 2 ∧ kerEntryEq p 0 3 ∧
    kerEntryEq p 1 0 ∧ kerEntryEq p 1 1 ∧ kerEntryEq p 1 2 ∧ kerEntryEq p 1 3 ∧
    kerEntryEq p 2 0 ∧ kerEntryEq p 2 1 ∧ kerEntryEq p 2 2 ∧ kerEntryEq p 2 3 ∧
    kerEntryEq p 3 0 ∧ kerEntryEq p 3 1 ∧ kerEntryEq p 3 2 ∧ kerEntryEq p 3 3 :=
  ⟨ker_eq_entry p 0 0, ker_eq_entry p 0 1, ker_eq_entry p 0 2, ker_eq_entry p 0 3,
   ker_eq_entry p 1 0, ker_eq_entry p 1 1, ker_eq_entry p 1 2, ker_eq_entry p 1 3,
   ker_eq_entry p 2 0, ker_eq_entry p 2 1, ker_eq_entry p 2 2, ker_eq_entry p 2 3,
   ker_eq_entry p 3 0, ker_eq_entry p 3 1, ker_eq_entry p 3 2, ker_eq_entry p 3 3⟩

private lemma finrank_ker_h01 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH01)) = 17 := by
  refine finrank_ker_eq_of_coords matH01 13
    (![((0 : Fin 4), (0 : Fin 4)), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3),
      (3, 0), (3, 1), (3, 2), (3, 3)])
    (fun v ↦ rowMat4K (v 0) 0 0 0 (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12))
    (fun v ↦ 2 * v 0)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, matH01_apply]
      ring)
    (fun p ↦ by
      have h00 := ker_eq_entry p 0 0; have h01 := ker_eq_entry p 0 1
      have h02 := ker_eq_entry p 0 2; have h03 := ker_eq_entry p 0 3
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, ↓reduceIte, matH01_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero,
        zero_add, sub_zero] at h00 h01 h02 h03
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination h01
        · linear_combination h02
        · linear_combination h03
      · simp; linear_combination -h00)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h02 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH02)) = 14 := by
  refine finrank_ker_eq_of_coords matH02 10
    (![((0 : Fin 4), (0 : Fin 4)), (0, 1), (2, 0), (2, 1), (2, 2), (2, 3),
      (3, 0), (3, 1), (3, 2), (3, 3)])
    (fun v ↦ rowMat4K (v 0) (v 1) 0 0 0 (v 0) 0 0
      (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
    (fun v ↦ 2 * v 0)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH02_apply]
      all_goals ring)
    (fun p ↦ by
      have h01 := ker_eq_entry p 0 1; have h10 := ker_eq_entry p 1 0
      have h11 := ker_eq_entry p 1 1; have h02 := ker_eq_entry p 0 2
      have h12 := ker_eq_entry p 1 2; have h03 := ker_eq_entry p 0 3
      have h13 := ker_eq_entry p 1 3
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH02_apply, mul_zero, zero_mul, mul_one,
        one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero,
        sub_neg_eq_add] at h01 h10 h11 h02 h12 h03 h13
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination h02 + h12
        · linear_combination h03 + h13
        · linear_combination (1 / 2 : ℂ) * (h01 + h10)
        · linear_combination (1 / 2 : ℂ) * (h01 - h10) + h11
        · linear_combination -h02
        · linear_combination -h03
      · simp; linear_combination h01 - h10 + h11)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h03 (lam : ℂ) :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap (matH03 lam))) =
      14 + (if lam = -1 then 2 else 0) := by
  by_cases hm1 : lam = -1
  · subst hm1
    simp only [↓reduceIte]
    refine finrank_ker_eq_of_coords (matH03 (-1)) 12
      (![((0 : Fin 4), (0 : Fin 4)), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (2, 3),
        (3, 0), (3, 1), (3, 2), (3, 3)])
      (fun v ↦ rowMat4K (v 0) (v 1) 0 0 (v 2) (v 3) 0 0
        (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
      (fun v ↦ v 0 + v 3)
      (fun v ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixDerivMap_apply, Matrix.mul_apply, matH03_apply])
      (fun p ↦ by
        have h01 := ker_eq_entry p 0 1; have h02 := ker_eq_entry p 0 2
        have h03 := ker_eq_entry p 0 3; have h12 := ker_eq_entry p 1 2
        have h13 := ker_eq_entry p 1 3
        simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte, matH03_apply, mul_zero, zero_mul, mul_one, one_mul, neg_mul,
          add_zero, zero_add, sub_zero] at h01 h02 h03 h12 h13
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
        · fin_cases i <;> fin_cases j <;> simp
          · linear_combination -h12
          · linear_combination -h13
          · linear_combination h02
          · linear_combination h03
        · simp; linear_combination -h01)
      (fun v ↦ by ext k; fin_cases k <;> simp)
  · simp only [hm1, ↓reduceIte, add_zero]
    have h1p : 1 + lam ≠ 0 := fun h ↦ hm1 (by linear_combination h)
    refine finrank_ker_eq_of_coords (matH03 lam) 10
      (![((0 : Fin 4), (0 : Fin 4)), (1, 1), (2, 0), (2, 1), (2, 2), (2, 3),
        (3, 0), (3, 1), (3, 2), (3, 3)])
      (fun v ↦ rowMat4K (v 0) 0 0 0 0 (v 1) 0 0
        (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9))
      (fun v ↦ v 0 + v 1)
      (fun v ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixDerivMap_apply, Matrix.mul_apply, matH03_apply]
        ring)
      (fun p ↦ by
        have h00 := ker_eq_entry p 0 0; have h11 := ker_eq_entry p 1 1
        have h01 := ker_eq_entry p 0 1; have h02 := ker_eq_entry p 0 2
        have h03 := ker_eq_entry p 0 3; have h21 := ker_eq_entry p 2 1
        have h31 := ker_eq_entry p 3 1
        simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
          false_and, ↓reduceIte, matH03_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero,
          zero_add, sub_zero] at h00 h11 h01 h02 h03 h21 h31
        have ha01 : p.1.1 0 1 = 0 := (mul_eq_zero.mp (by linear_combination h11)).resolve_left h1p
        have ha10 : p.1.1 1 0 = 0 := (mul_eq_zero.mp (by linear_combination h00)).resolve_left h1p
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
        · fin_cases i <;> fin_cases j <;> simp [ha01, ha10, h02, h03, h21, h31]
        · simp; linear_combination -h01)
      (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h04 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH04)) = 10 := by
  refine finrank_ker_eq_of_coords matH04 6
    (![((0 : Fin 4), (0 : Fin 4)), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)])
    (fun v ↦ rowMat4K (v 0) 0 0 0 0 (v 0) (v 1) 0 0 0 (v 0) 0
      (v 2) (v 3) (v 4) (v 5))
    (fun v ↦ 2 * v 0)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH04_apply]
      all_goals ring)
    (fun p ↦ by
      have h00 := ker_eq_entry p 0 0; have h01 := ker_eq_entry p 0 1
      have h10 := ker_eq_entry p 1 0; have h02 := ker_eq_entry p 0 2
      have h20 := ker_eq_entry p 2 0; have h03 := ker_eq_entry p 0 3
      have h12 := ker_eq_entry p 1 2; have h21 := ker_eq_entry p 2 1
      have h22 := ker_eq_entry p 2 2; have h13 := ker_eq_entry p 1 3
      have h23 := ker_eq_entry p 2 3
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH04_apply, mul_zero, zero_mul, mul_one,
        one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero,
        sub_neg_eq_add] at h00 h01 h10 h02 h20 h03 h12 h21 h22 h13 h23
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination (1 / 2 : ℂ) * (h01 + h10)
        · linear_combination (1 / 2 : ℂ) * (-h01 + h02 + h10 + h20)
        · linear_combination h03
        · linear_combination (1 / 2 : ℂ) * (-h02 + h20)
        · linear_combination (1 / 2 : ℂ) * (-h00 - h12 + h21 - h22)
        · linear_combination h13 + h23
        · linear_combination (1 / 2 : ℂ) * (h01 - h10)
        · linear_combination (1 / 2 : ℂ) * (h12 + h21)
        · linear_combination (1 / 2 : ℂ) * (-h00 + h22)
        · linear_combination -h13
      · simp; linear_combination -h00)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h05 (lam : ℂ) :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap (matH05 lam))) =
      10 + (if lam = 1 then 2 else 0) + (if lam = -1 then 2 else 0) := by
  by_cases h1 : lam = 1
  · subst h1
    simp only [↓reduceIte, show (1 : ℂ) ≠ -1 by norm_num, add_zero]
    refine finrank_ker_eq_of_coords (matH05 1) 8
      (![((0 : Fin 4), (0 : Fin 4)), (1, 0), (2, 0), (1, 1), (3, 0), (3, 1), (3, 2), (3, 3)])
      (fun v ↦ rowMat4K (v 0) (-v 2) (-v 1) 0 (v 1) (v 3) 0 0
        (v 2) 0 (2 * v 0 - v 3) 0 (v 4) (v 5) (v 6) (v 7))
      (fun v ↦ 2 * v 0)
      (fun v ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixDerivMap_apply, Matrix.mul_apply, matH05_apply]
        ring)
      (fun p ↦ by
        have h00 := ker_eq_entry p 0 0; have h01 := ker_eq_entry p 0 1
        have h02 := ker_eq_entry p 0 2; have h03 := ker_eq_entry p 0 3
        have h11 := ker_eq_entry p 1 1; have h12 := ker_eq_entry p 1 2
        have h22 := ker_eq_entry p 2 2; have h13 := ker_eq_entry p 1 3
        have h23 := ker_eq_entry p 2 3
        simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
          false_and, or_true, or_false, ↓reduceIte, matH05_apply, mul_zero, zero_mul, mul_one,
          one_mul, add_zero, zero_add, sub_zero] at h00 h01 h02 h03 h11 h12 h22 h13 h23
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
        · fin_cases i <;> fin_cases j <;> simp
          · linear_combination h01
          · linear_combination h02
          · linear_combination h03
          · linear_combination (1 / 2 : ℂ) * h22
          · linear_combination h23
          · linear_combination (1 / 2 : ℂ) * h11
          · linear_combination -h00 + h12
          · linear_combination h13
        · simp; linear_combination -h00)
      (fun v ↦ by ext k; fin_cases k <;> simp)
  · by_cases hm1 : lam = -1
    · subst hm1
      simp only [h1, ↓reduceIte, add_zero]
      refine finrank_ker_eq_of_coords (matH05 (-1)) 8
        (![((0 : Fin 4), (0 : Fin 4)), (1, 1), (1, 2), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3)])
        (fun v ↦ rowMat4K (v 0) 0 0 0 0 (v 1) (v 2) 0
          0 (v 3) (2 * v 0 - v 1) 0 (v 4) (v 5) (v 6) (v 7))
        (fun v ↦ 2 * v 0)
        (fun v ↦ by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matrixDerivMap_apply, Matrix.mul_apply, matH05_apply]
          all_goals ring)
        (fun p ↦ by
          have h00 := ker_eq_entry p 0 0; have h01 := ker_eq_entry p 0 1
          have h10 := ker_eq_entry p 1 0; have h02 := ker_eq_entry p 0 2
          have h20 := ker_eq_entry p 2 0; have h03 := ker_eq_entry p 0 3
          have h12 := ker_eq_entry p 1 2; have h13 := ker_eq_entry p 1 3
          have h23 := ker_eq_entry p 2 3
          simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
            false_and, or_true, or_false, ↓reduceIte, matH05_apply, mul_zero, zero_mul, mul_one,
            one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero]
            at h00 h01 h10 h02 h20 h03 h12 h13 h23
          refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
          · fin_cases i <;> fin_cases j <;> simp
            · linear_combination (1 / 2 : ℂ) * (h01 + h10)
            · linear_combination (1 / 2 : ℂ) * (h02 + h20)
            · linear_combination h03
            · linear_combination (1 / 2 : ℂ) * (h02 - h20)
            · linear_combination -h23
            · linear_combination (1 / 2 : ℂ) * (-h01 + h10)
            · linear_combination -h00 + h12
            · linear_combination h13
          · simp; linear_combination -h00)
        (fun v ↦ by ext k; fin_cases k <;> simp)
    · simp only [h1, hm1, ↓reduceIte, add_zero]
      have h1p : 1 + lam ≠ 0 := fun h ↦ hm1 (by linear_combination h)
      have h1m : lam - 1 ≠ 0 := fun h ↦ h1 (by linear_combination h)
      refine finrank_ker_eq_of_coords (matH05 lam) 6
        (![((0 : Fin 4), (0 : Fin 4)), (1, 1), (3, 0), (3, 1), (3, 2), (3, 3)])
        (fun v ↦ rowMat4K (v 0) 0 0 0 0 (v 1) 0 0
          0 0 (2 * v 0 - v 1) 0 (v 2) (v 3) (v 4) (v 5))
        (fun v ↦ 2 * v 0)
        (fun v ↦ by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matrixDerivMap_apply, Matrix.mul_apply, matH05_apply]
          all_goals ring)
        (fun p ↦ by
          have h00 := ker_eq_entry p 0 0; have h01 := ker_eq_entry p 0 1
          have h10 := ker_eq_entry p 1 0; have h02 := ker_eq_entry p 0 2
          have h20 := ker_eq_entry p 2 0; have h03 := ker_eq_entry p 0 3
          have h11 := ker_eq_entry p 1 1; have h12 := ker_eq_entry p 1 2
          have h22 := ker_eq_entry p 2 2; have h13 := ker_eq_entry p 1 3
          have h32 := ker_eq_entry p 3 2
          simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
            false_and, or_true, or_false, ↓reduceIte, matH05_apply, mul_zero, zero_mul, mul_one,
            one_mul, add_zero, zero_add, sub_zero]
            at h00 h01 h10 h02 h20 h03 h11 h12 h22 h13 h32
          have ha01 : p.1.1 0 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -h01 + lam * h10)).resolve_left h1m
          have ha02 : p.1.1 0 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination lam * h02 - h20)).resolve_left h1m
          have ha10 : p.1.1 1 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination -h02 + h20)).resolve_left h1m
          have ha12 : p.1.1 1 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination h22)).resolve_left h1p
          have ha20 : p.1.1 2 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination h01 - h10)).resolve_left h1m
          have ha21 : p.1.1 2 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination h11)).resolve_left h1p
          refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
          · fin_cases i <;> fin_cases j <;>
              simp [ha01, ha02, ha10, ha12, ha20, ha21, h03, h13, h32]
            linear_combination -h00 + h12
          · simp; linear_combination -h00)
        (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h06 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH06)) = 11 := by
  refine finrank_ker_eq_of_coords matH06 7
    (![((0 : Fin 4), (0 : Fin 4)), (0, 1), (1, 1), (3, 0), (3, 1), (3, 2), (3, 3)])
    (fun v ↦ rowMat4K (v 0) (v 1) 0 0 0 (v 2) 0 0
      0 (-v 1) (v 0) 0 (v 3) (v 4) (v 5) (v 6))
    (fun v ↦ v 0 + v 2)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, matH06_apply]
      ring)
    (fun p ↦ by
      have h00 := ker_eq_entry p 0 0; have h01 := ker_eq_entry p 0 1
      have h02 := ker_eq_entry p 0 2; have h03 := ker_eq_entry p 0 3
      have h10 := ker_eq_entry p 1 0; have h11 := ker_eq_entry p 1 1
      have h12 := ker_eq_entry p 1 2; have h13 := ker_eq_entry p 1 3
      have h21 := ker_eq_entry p 2 1; have h31 := ker_eq_entry p 3 1
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH06_apply, mul_zero, zero_mul, mul_one,
        one_mul, add_zero, zero_add, sub_zero] at h00 h01 h02 h03 h10 h11 h12 h13 h21 h31
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination h21
        · linear_combination h31
        · linear_combination h00
        · linear_combination -h00 + h02
        · linear_combination h03
        · linear_combination h10
        · linear_combination h11
        · linear_combination -h01 + h12
        · linear_combination h13
      · simp; linear_combination -h01)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h07 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH07)) = 10 := by
  refine finrank_ker_eq_of_coords matH07 6
    (![((1 : Fin 4), (1 : Fin 4)), (1, 2), (3, 0), (3, 1), (3, 2), (3, 3)])
    (fun v ↦ rowMat4K (v 0) (v 1) 0 0 0 (v 0) (v 1) 0
      0 0 (v 0) 0 (v 2) (v 3) (v 4) (v 5))
    (fun v ↦ 2 * v 0)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH07_apply]
      all_goals ring)
    (fun p ↦ by
      obtain ⟨h00, h01, h02, h03, _, h11, h12, h13, h20, h21, h22, h23, _, _, _, _⟩ := ker_eq_all p
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH07_apply, mul_zero, zero_mul, mul_one,
        one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero,
        sub_neg_eq_add] at h00 h01 h02 h03 h11 h12 h13 h20 h21 h22 h23
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination (1 / 2 : ℂ) * (h02 + h12 + h20 - h21)
        · linear_combination (1 / 2 : ℂ) * (h12 + h21)
        · linear_combination (1 / 2 : ℂ) * h22
        · linear_combination h03 + h13 + h23
        · linear_combination (1 / 2 : ℂ) * (-h02 + h20)
        · linear_combination -h03 - h13
        · linear_combination (1 / 2 : ℂ) * h00
        · linear_combination -(1 / 2 : ℂ) * h00 + h01 - (1 / 2 : ℂ) * (h02 - h20)
        · linear_combination h11 - (1 / 2 : ℂ) * (h12 - h21)
        · linear_combination h03
      · simp; linear_combination h11)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h08 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH08)) = 7 := by
  refine finrank_ker_eq_of_coords matH08 3
    (![((0 : Fin 4), (3 : Fin 4)), (1, 2), (0, 0)])
    (fun v ↦ rowMat4K (v 2) (v 1) 0 (v 0) 0 (v 2) (v 1) 0 0 0 (v 2) (v 1) 0 0 0 (v 2))
    (fun v ↦ 2 * v 2)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH08_apply]
      all_goals ring)
    (fun p ↦ by
      have h01 := ker_eq_entry p 0 1; have h02 := ker_eq_entry p 0 2
      have h03 := ker_eq_entry p 0 3; have h10 := ker_eq_entry p 1 0
      have h11 := ker_eq_entry p 1 1; have h12 := ker_eq_entry p 1 2
      have h13 := ker_eq_entry p 1 3; have h21 := ker_eq_entry p 2 1
      have h22 := ker_eq_entry p 2 2; have h23 := ker_eq_entry p 2 3
      have h30 := ker_eq_entry p 3 0; have h31 := ker_eq_entry p 3 1
      have h32 := ker_eq_entry p 3 2; have h33 := ker_eq_entry p 3 3
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH08_apply, mul_zero, zero_mul, mul_one,
        one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero,
        sub_neg_eq_add] at h01 h02 h03 h10 h11 h12 h13 h21 h22 h23 h30 h31 h32 h33
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination (1 / 2 : ℂ) * (-h13 - h23 + h31 - h32)
        · linear_combination (1 / 2 : ℂ) * (-h23 + h32 - h33)
        · linear_combination (1 / 2 : ℂ) * (h03 + h30)
        · linear_combination (1 / 2 : ℂ) * (h03 + h13 - h30 + h31)
        · linear_combination (1 / 2 : ℂ) * h33
        · linear_combination (1 / 2 : ℂ) * (-h01 + h10 - h11)
        · linear_combination (1 / 2 : ℂ) * (h01 - 2 * h02 + h03 - h10 + h11 - h12 - h21 + h30)
        · linear_combination (1 / 2 : ℂ) * (h03 - h12 + h13 + h21 - 2 * h22 - h30 + h31)
        · linear_combination -(1 / 2 : ℂ) * (h23 + h32)
        · linear_combination (1 / 2 : ℂ) * (h01 + h10)
        · linear_combination (1 / 2 : ℂ) * h11
        · linear_combination (1 / 2 : ℂ) * (h01 - 2 * h02 + h03 - h10 + h11 + h30)
        · linear_combination (1 / 2 : ℂ) * (h03 - 2 * h12 + 2 * h13 + 2 * h21 - 2 * h22 -
            h30 + 2 * h31)
      · simp; linear_combination h03 - h12 + h13 + h21 - h22 - h30 + h31)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h09 {lam : ℂ} (hm1 : lam ≠ -1) :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap (matH09 lam))) =
      7 + (if lam = 1 then 2 else 0) := by
  by_cases h1 : lam = 1
  · subst h1
    simp only [↓reduceIte]
    refine finrank_ker_eq_of_coords (matH09 1) 5
      (![((0 : Fin 4), (0 : Fin 4)), (0, 1), (0, 2), (3, 1), (3, 3)])
      (fun v ↦ rowMat4K (v 0) (v 1) (v 2) (2 * v 2) 0 (v 0) (-2 * v 2) 0
        0 (-2 * v 3) (v 4) 0 (2 * v 3) (v 3) (-v 1) (v 4))
      (fun v ↦ v 0 + v 4)
      (fun v ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH09_apply]
        all_goals ring)
      (fun p ↦ by
        obtain ⟨h00, h01, h02, h03, _, h11, h12, h13, h20, h21, h22, h23, _, _, h32, _⟩ :=
          ker_eq_all p
        simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
          false_and, or_true, or_false, ↓reduceIte, matH09_apply, mul_zero, zero_mul, mul_one,
          one_mul, add_zero, zero_add, sub_zero] at h00 h01 h02 h03 h11 h12 h13 h20 h21 h22 h23 h32
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
        · fin_cases i <;> fin_cases j <;> simp
          · linear_combination -h22 + h32
          · linear_combination -h02 + h20
          · linear_combination -h02 - h12 + h21
          · linear_combination h22
          · linear_combination h23 - h32
          · linear_combination (1 / 2 : ℂ) * h00
          · linear_combination h11
          · linear_combination -h12 - h13 + h21
          · linear_combination h02 + h03 - h20
          · linear_combination -(1 / 2 : ℂ) * h00 + h01 - h11
          · linear_combination h12
        · simp; linear_combination -h02 - h12 - h13 + h21)
      (fun v ↦ by ext k; fin_cases k <;> simp)
  · simp only [h1, ↓reduceIte, add_zero]
    have h1p : 1 + lam ≠ 0 := fun h ↦ hm1 (by linear_combination h)
    have h1sq : 1 - lam ^ 2 ≠ 0 := by
      have hf : 1 - lam ^ 2 = (1 - lam) * (1 + lam) := by ring
      rw [hf]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) h1p
    refine finrank_ker_eq_of_coords (matH09 lam) 3
      (![((0 : Fin 4), (1 : Fin 4)), (1, 1), (2, 2)])
      (fun v ↦ rowMat4K (v 1) (v 0) 0 0 0 (v 1) 0 0
        0 0 (v 2) 0 0 0 (-v 0) (v 2))
      (fun v ↦ v 1 + v 2)
      (fun v ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH09_apply]
        all_goals ring)
      (fun p ↦ by
        obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23⟩ := ker_eq_rows012 p
        have h32 := ker_eq_entry p 3 2; have h33 := ker_eq_entry p 3 3
        simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
          false_and, or_true, or_false, ↓reduceIte, matH09_apply, mul_zero, zero_mul, mul_one,
          one_mul, add_zero, zero_add, sub_zero]
          at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h32 h33
        have ha13 : p.1.1 1 3 = 0 := (mul_eq_zero.mp (by linear_combination h33)).resolve_left h1p
        have ha12 : p.1.1 1 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h23 - lam * h32 - ha13)).resolve_left h1sq
        have ha02 : p.1.1 0 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h22 - ha12)).resolve_left h1p
        have ha20 : p.1.1 2 0 = 0 := (mul_eq_zero.mp (by linear_combination h00)).resolve_left h1p
        have ha21 : p.1.1 2 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination h01 - lam * h10 - ha20)).resolve_left h1sq
        have ha31 : p.1.1 3 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination h11 - ha21)).resolve_left h1p
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
        · fin_cases i <;> fin_cases j <;>
            simp [ha02, ha12, ha13, ha20, ha21, ha31]
          · linear_combination h02 + lam * h12 - h21
          · linear_combination h32 - lam * ha12
          · linear_combination h20 - lam * h02
          · linear_combination h03 - h20 + lam * h02
          · linear_combination h10 - lam * ha21
          · linear_combination h12
          · linear_combination h13 + lam * h12 - h21
        · simp; linear_combination lam * h12 - h21)
      (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h10 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH10)) = 8 := by
  refine finrank_ker_eq_of_coords matH10 4
    (![((0 : Fin 4), (0 : Fin 4)), (1, 0), (1, 1), (1, 2)])
    (fun v ↦ rowMat4K (v 0) 0 (-v 1) 0 (v 1) (v 2) (v 3) 0
      0 0 (2 * v 0 - v 2) 0 (v 1) 0 (-v 3) (v 2))
    (fun v ↦ 2 * v 0)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, matH10_apply]
      ring)
    (fun p ↦ by
      obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23⟩ := ker_eq_rows012 p
      have h32 := ker_eq_entry p 3 2
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH10_apply, mul_zero, zero_mul, mul_one,
        one_mul, add_zero, zero_add, sub_zero]
        at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h32
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination h01
        · linear_combination h02
        · linear_combination h01 + h03 - h10
        · linear_combination h32
        · linear_combination -h01 + h10
        · linear_combination h11
        · linear_combination -h00 + h12
        · linear_combination -h11 + h13
        · linear_combination -h02 + h20
        · linear_combination h21
        · linear_combination h22
        · linear_combination -h12 + h23
      · simp; linear_combination -h00)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h11 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH11)) = 7 := by
  refine finrank_ker_eq_of_coords matH11 3
    (![((1 : Fin 4), (0 : Fin 4)), (0, 0), (1, 2)])
    (fun v ↦ rowMat4K (v 1) 0 0 (-v 0) (v 0) (v 1) (v 2) 0
      0 0 (v 1) (v 2) 0 0 0 (v 1))
    (fun v ↦ 2 * v 1)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH11_apply]
      all_goals ring)
    (fun p ↦ by
      obtain ⟨h00, h01, h02, h03, _, h11, h12, h13, h20, _, h22, h23, h30, h31, h32, h33⟩ :=
        ker_eq_all p
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH11_apply, mul_zero, zero_mul, mul_one,
        one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero,
        sub_neg_eq_add] at h00 h01 h02 h03 h11 h12 h13 h20 h22 h23 h30 h31 h32 h33
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination h01 - (1 / 2 : ℂ) * (h02 - h20)
        · linear_combination (1 / 2 : ℂ) * (h02 - h03 + h20 + h30)
        · linear_combination (1 / 2 : ℂ) * (h03 + h30)
        · linear_combination (1 / 2 : ℂ) * (-h00 + h13 - h22 + h23 + h31 - h32)
        · linear_combination (1 / 2 : ℂ) * h33
        · linear_combination (1 / 2 : ℂ) * (-h03 + h30)
        · linear_combination (1 / 2 : ℂ) * (-h13 + h31)
        · linear_combination -(1 / 2 : ℂ) * (h00 + h22)
        · linear_combination -(1 / 2 : ℂ) * (h23 + h32)
        · linear_combination (1 / 2 : ℂ) * (h02 - h20)
        · linear_combination (1 / 2 : ℂ) * h11
        · linear_combination (1 / 2 : ℂ) * (-h11 + 2 * h12 - h13 + h31)
        · linear_combination (1 / 2 : ℂ) * (-h00 + h22 - h23 + h32)
      · simp; linear_combination -h00)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h12 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH12)) = 9 := by
  refine finrank_ker_eq_of_coords matH12 5
    (![((0 : Fin 4), (1 : Fin 4)), (1, 1), (2, 3), (0, 2), (0, 3)])
    (fun v ↦ rowMat4K (v 1) (v 0) (v 3) (v 4) 0 (v 1) 0 (v 3)
      (-v 3) (v 4) (v 1) (v 2) 0 (-v 3) 0 (v 1))
    (fun v ↦ 2 * v 1)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH12_apply]
      all_goals ring)
    (fun p ↦ by
      have h01 := ker_eq_entry p 0 1; have h02 := ker_eq_entry p 0 2
      have h03 := ker_eq_entry p 0 3; have h10 := ker_eq_entry p 1 0
      have h11 := ker_eq_entry p 1 1; have h12 := ker_eq_entry p 1 2
      have h13 := ker_eq_entry p 1 3; have h21 := ker_eq_entry p 2 1
      have h23 := ker_eq_entry p 2 3; have h31 := ker_eq_entry p 3 1
      have h32 := ker_eq_entry p 3 2; have h33 := ker_eq_entry p 3 3
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH12_apply, mul_zero, zero_mul, mul_one,
        one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero,
        sub_neg_eq_add] at h01 h02 h03 h10 h11 h12 h13 h21 h23 h31 h32 h33
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination -(1 / 2 : ℂ) * h01 + (1 / 2 : ℂ) * h10 - h11
        · linear_combination (1 / 2 : ℂ) * (h01 + h10)
        · linear_combination (1 / 2 : ℂ) * (h12 + h21)
        · linear_combination (1 / 2 : ℂ) * (-h12 + h13 + h21 + h31)
        · linear_combination h02 - h03 + h12 - (1 / 2 : ℂ) * (h13 + h31)
        · linear_combination (1 / 2 : ℂ) * (-h13 + h31)
        · linear_combination -(1 / 2 : ℂ) * (h11 + h23 - h32 + h33)
        · linear_combination h02 + (1 / 2 : ℂ) * (h12 + h21)
        · linear_combination (1 / 2 : ℂ) * (h12 - h21)
        · linear_combination (1 / 2 : ℂ) * (h23 + h32)
        · linear_combination (1 / 2 : ℂ) * (-h11 + h33)
      · simp; linear_combination -h11)
    (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h13 {lam mu : ℂ} (hm : (Heisenberg5Model.h13 lam mu).IsCanonical) :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap (matH13 lam mu))) =
      7 + thetaParam lam mu := by
  rcases hm with ⟨hlam, hmu, hord⟩
  by_cases hlm1 : lam = -1
  · subst hlm1
    have hmu1 : mu = -1 := eq_neg_one_of_neg_one_sub_inRightHalfPlane hmu hord
    subst hmu1
    rw [thetaParam_neg_one_neg_one]
    refine finrank_ker_eq_of_coords (matH13 (-1) (-1)) 11
      (![((0 : Fin 4), (0 : Fin 4)), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2),
        (0, 2), (0, 3), (1, 2), (1, 3)])
      (fun v ↦ rowMat4K (v 0) (v 1) (v 7) (v 8) (v 2) (v 3) (v 9) (v 10)
        (-v 10) (v 8) (v 4) (v 5) (v 9) (-v 7) (v 6) (v 0 + v 3 - v 4))
      (fun v ↦ v 0 + v 3)
      (fun v ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixDerivMap_apply, Matrix.mul_apply, matH13_apply]
        ring)
      (fun p ↦ by
        have h01 := ker_eq_entry p 0 1; have h23 := ker_eq_entry p 2 3
        have h02 := ker_eq_entry p 0 2; have h03 := ker_eq_entry p 0 3
        have h12 := ker_eq_entry p 1 2; have h13 := ker_eq_entry p 1 3
        simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
          false_and, or_true, or_false, ↓reduceIte, matH13_apply, mul_zero, zero_mul, mul_one,
          one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero] at h01 h23 h02 h03 h12 h13
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
        · fin_cases i <;> fin_cases j <;> simp
          · linear_combination h03
          · linear_combination h13
          · linear_combination -h02
          · linear_combination -h12
          · linear_combination -h01 + h23
        · simp; linear_combination -h01)
      (fun v ↦ by ext k; fin_cases k <;> simp)
  · by_cases hmm1 : mu = -1
    · subst hmm1
      rw [thetaParam_neg_one_right lam hlm1]
      have h1p : 1 + lam ≠ 0 := fun h ↦ hlm1 (by linear_combination h)
      refine finrank_ker_eq_of_coords (matH13 lam (-1)) 5
        (![((0 : Fin 4), (0 : Fin 4)), (0, 1), (1, 0), (1, 1), (2, 2)])
        (fun v ↦ rowMat4K (v 0) (v 1) 0 0 (v 2) (v 3) 0 0
          0 0 (v 4) 0 0 0 0 (v 0 + v 3 - v 4))
        (fun v ↦ v 0 + v 3)
        (fun v ↦ by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [matrixDerivMap_apply, Matrix.mul_apply, matH13_apply]
          ring)
        (fun p ↦ by
          have h01 := ker_eq_entry p 0 1; have h22 := ker_eq_entry p 2 2
          have h33 := ker_eq_entry p 3 3; have h23 := ker_eq_entry p 2 3
          have h02 := ker_eq_entry p 0 2; have h20 := ker_eq_entry p 2 0
          have h03 := ker_eq_entry p 0 3; have h30 := ker_eq_entry p 3 0
          have h12 := ker_eq_entry p 1 2; have h21 := ker_eq_entry p 2 1
          have h13 := ker_eq_entry p 1 3; have h31 := ker_eq_entry p 3 1
          simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
            false_and, or_true, or_false, ↓reduceIte, matH13_apply, mul_zero, zero_mul, mul_one,
            one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero]
            at h01 h22 h33 h23 h02 h20 h03 h30 h12 h21 h13 h31
          have ha30 : p.1.1 3 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination h02 + h20)).resolve_left h1p
          have ha12 : p.1.1 1 2 = 0 := by linear_combination -h20 + ha30
          have ha20 : p.1.1 2 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination h03 + h30)).resolve_left h1p
          have ha13 : p.1.1 1 3 = 0 := by linear_combination h03 - ha20
          have ha31 : p.1.1 3 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination h12 + h21)).resolve_left h1p
          have ha02 : p.1.1 0 2 = 0 := by linear_combination h21 - ha31
          have ha21 : p.1.1 2 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination h13 + h31)).resolve_left h1p
          have ha03 : p.1.1 0 3 = 0 := by linear_combination -h13 + ha21
          have ha23 : p.1.1 2 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination h33)).resolve_left h1p
          have ha32 : p.1.1 3 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination h22)).resolve_left h1p
          refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
          · fin_cases i <;> fin_cases j <;>
              simp [ha02, ha03, ha12, ha13, ha20, ha21, ha23, ha30, ha31, ha32]
            linear_combination -h01 + h23
          · simp; linear_combination -h01)
        (fun v ↦ by ext k; fin_cases k <;> simp)
    · by_cases heq : mu = lam
      · subst heq
        by_cases hl1 : mu = 1
        · subst hl1
          rw [thetaParam_one_one]
          refine finrank_ker_eq_of_coords (matH13 1 1) 7
            (![((0 : Fin 4), (0 : Fin 4)), (1, 1), (2, 2), (0, 2), (0, 3), (1, 2), (1, 3)])
            (fun v ↦ rowMat4K (v 0) 0 (v 3) (v 4) 0 (v 1) (v 5) (v 6)
              (-v 6) (-v 4) (v 2) 0 (-v 5) (-v 3) 0 (v 0 + v 1 - v 2))
            (fun v ↦ v 0 + v 1)
            (fun v ↦ by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [matrixDerivMap_apply, Matrix.mul_apply, matH13_apply]
              ring)
            (fun p ↦ by
              have h00 := ker_eq_entry p 0 0; have h11 := ker_eq_entry p 1 1
              have h22 := ker_eq_entry p 2 2; have h33 := ker_eq_entry p 3 3
              have h01 := ker_eq_entry p 0 1; have h23 := ker_eq_entry p 2 3
              have h02 := ker_eq_entry p 0 2; have h03 := ker_eq_entry p 0 3
              have h12 := ker_eq_entry p 1 2; have h13 := ker_eq_entry p 1 3
              simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self,
                and_false, false_and, or_true, or_false, ↓reduceIte, matH13_apply, mul_zero,
                zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
                at h00 h11 h22 h33 h01 h23 h02 h03 h12 h13
              refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
              · fin_cases i <;> fin_cases j <;> simp
                · linear_combination (1 / 2 : ℂ) * h11
                · linear_combination (1 / 2 : ℂ) * h00
                · linear_combination h03
                · linear_combination h13
                · linear_combination (1 / 2 : ℂ) * h33
                · linear_combination h02
                · linear_combination h12
                · linear_combination (1 / 2 : ℂ) * h22
                · linear_combination -h01 + h23
              · simp; linear_combination -h01)
            (fun v ↦ by ext k; fin_cases k <;> simp)
        · rw [thetaParam_diag_of_ne mu hlm1 hl1]
          have h1p : 1 + mu ≠ 0 := fun h ↦ hlm1 (by linear_combination h)
          have h1sq : (mu - 1) * (mu + 1) ≠ 0 :=
            mul_ne_zero (fun h ↦ hl1 (by linear_combination h))
              (fun h ↦ hlm1 (by linear_combination h))
          refine finrank_ker_eq_of_coords (matH13 mu mu) 5
            (![((0 : Fin 4), (0 : Fin 4)), (1, 1), (2, 2), (0, 2), (1, 3)])
            (fun v ↦ rowMat4K (v 0) 0 (v 3) 0 0 (v 1) 0 (v 4)
              (-v 4) 0 (v 2) 0 0 (-v 3) 0 (v 0 + v 1 - v 2))
            (fun v ↦ v 0 + v 1)
            (fun v ↦ by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [matrixDerivMap_apply, Matrix.mul_apply, matH13_apply]
              all_goals ring)
            (fun p ↦ by
              have h00 := ker_eq_entry p 0 0; have h11 := ker_eq_entry p 1 1
              have h22 := ker_eq_entry p 2 2; have h33 := ker_eq_entry p 3 3
              have h01 := ker_eq_entry p 0 1; have h23 := ker_eq_entry p 2 3
              have h02 := ker_eq_entry p 0 2; have h20 := ker_eq_entry p 2 0
              have h03 := ker_eq_entry p 0 3; have h21 := ker_eq_entry p 2 1
              have h13 := ker_eq_entry p 1 3; have h31 := ker_eq_entry p 3 1
              simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self,
                and_false, false_and, or_true, or_false, ↓reduceIte, matH13_apply, mul_zero,
                zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
                at h00 h11 h22 h33 h01 h23 h02 h20 h03 h21 h13 h31
              have ha01 : p.1.1 0 1 = 0 :=
                (mul_eq_zero.mp (by linear_combination h11)).resolve_left h1p
              have ha03 : p.1.1 0 3 = 0 :=
                (mul_eq_zero.mp (by linear_combination mu * h13 - h31)).resolve_left h1sq
              have ha10 : p.1.1 1 0 = 0 :=
                (mul_eq_zero.mp (by linear_combination h00)).resolve_left h1p
              have ha12 : p.1.1 1 2 = 0 :=
                (mul_eq_zero.mp (by linear_combination -h02 + mu * h20)).resolve_left h1sq
              have ha21 : p.1.1 2 1 = 0 :=
                (mul_eq_zero.mp (by linear_combination -h13 + mu * h31)).resolve_left h1sq
              have ha23 : p.1.1 2 3 = 0 :=
                (mul_eq_zero.mp (by linear_combination h33)).resolve_left h1p
              have ha30 : p.1.1 3 0 = 0 :=
                (mul_eq_zero.mp (by linear_combination mu * h02 - h20)).resolve_left h1sq
              have ha32 : p.1.1 3 2 = 0 :=
                (mul_eq_zero.mp (by linear_combination h22)).resolve_left h1p
              refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
              · fin_cases i <;> fin_cases j <;>
                  simp [ha01, ha03, ha10, ha12, ha21, ha23, ha30, ha32]
                · linear_combination h03
                · linear_combination h21
                · linear_combination -h01 + h23
              · simp; linear_combination -h01)
            (fun v ↦ by ext k; fin_cases k <;> simp)
      · rw [thetaParam_generic hlm1 hmm1 heq]
        have h1lam : 1 + lam ≠ 0 := fun h ↦ hlm1 (by linear_combination h)
        have h1mu : 1 + mu ≠ 0 := fun h ↦ hmm1 (by linear_combination h)
        have hdiff : lam - mu ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
        have hprod : lam * mu - 1 ≠ 0 := by
          have h := one_sub_mul_ne_zero_of_inClosedUnitHalfDisk hlam hmu heq
          intro h0; apply h; linear_combination -h0
        refine finrank_ker_eq_of_coords (matH13 lam mu) 3
          (![((0 : Fin 4), (0 : Fin 4)), (1, 1), (2, 2)])
          (fun v ↦ rowMat4K (v 0) 0 0 0 0 (v 1) 0 0
            0 0 (v 2) 0 0 0 0 (v 0 + v 1 - v 2))
          (fun v ↦ v 0 + v 1)
          (fun v ↦ by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [matrixDerivMap_apply, Matrix.mul_apply, matH13_apply]
            all_goals ring)
          (fun p ↦ by
            have h00 := ker_eq_entry p 0 0; have h11 := ker_eq_entry p 1 1
            have h22 := ker_eq_entry p 2 2; have h33 := ker_eq_entry p 3 3
            have h01 := ker_eq_entry p 0 1; have h23 := ker_eq_entry p 2 3
            have h02 := ker_eq_entry p 0 2; have h20 := ker_eq_entry p 2 0
            have h03 := ker_eq_entry p 0 3; have h30 := ker_eq_entry p 3 0
            have h12 := ker_eq_entry p 1 2; have h21 := ker_eq_entry p 2 1
            have h13 := ker_eq_entry p 1 3; have h31 := ker_eq_entry p 3 1
            simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self,
              and_false, false_and, or_true, or_false, ↓reduceIte, matH13_apply, mul_zero,
              zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
              at h00 h11 h22 h33 h01 h23 h02 h20 h03 h30 h12 h21 h13 h31
            have ha01 : p.1.1 0 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination h11)).resolve_left h1mu
            have ha02 : p.1.1 0 2 = 0 :=
              (mul_eq_zero.mp (by linear_combination -h12 + lam * h21)).resolve_left hdiff
            have ha03 : p.1.1 0 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination lam * h13 - h31)).resolve_left hprod
            have ha10 : p.1.1 1 0 = 0 :=
              (mul_eq_zero.mp (by linear_combination h00)).resolve_left h1mu
            have ha12 : p.1.1 1 2 = 0 :=
              (mul_eq_zero.mp (by linear_combination -h02 + lam * h20)).resolve_left hprod
            have ha13 : p.1.1 1 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination lam * h03 - h30)).resolve_left hdiff
            have ha20 : p.1.1 2 0 = 0 :=
              (mul_eq_zero.mp (by linear_combination -mu * h03 + h30)).resolve_left hdiff
            have ha21 : p.1.1 2 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination -h13 + mu * h31)).resolve_left hprod
            have ha23 : p.1.1 2 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination h33)).resolve_left h1lam
            have ha30 : p.1.1 3 0 = 0 :=
              (mul_eq_zero.mp (by linear_combination mu * h02 - h20)).resolve_left hprod
            have ha31 : p.1.1 3 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination h12 - mu * h21)).resolve_left hdiff
            have ha32 : p.1.1 3 2 = 0 :=
              (mul_eq_zero.mp (by linear_combination h22)).resolve_left h1lam
            refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
            · fin_cases i <;> fin_cases j <;>
                simp [ha01, ha02, ha03, ha10, ha12, ha13, ha20, ha21, ha23, ha30, ha31, ha32]
              linear_combination -h01 + h23
            · simp; linear_combination -h01)
          (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h14 (lam : ℂ) :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap (matH14 lam))) =
      7 + (if lam = -1 then 4 else 0) := by
  by_cases hm1 : lam = -1
  · subst hm1
    simp only [↓reduceIte]
    refine finrank_ker_eq_of_coords (matH14 (-1)) 7
      (![((0 : Fin 4), (0 : Fin 4)), (0, 1), (1, 0), (1, 3), (2, 1), (2, 3), (3, 3)])
      (fun v ↦ rowMat4K (v 0) (v 1) 0 (-v 4) (v 2) (2 * v 6 - v 0) 0 (v 3)
        (v 3) (v 4) (v 6) (v 5) 0 0 0 (v 6))
      (fun v ↦ 2 * v 6)
      (fun v ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH14_apply]
        all_goals ring)
      (fun p ↦ by
        have h01 := ker_eq_entry p 0 1; have h02 := ker_eq_entry p 0 2
        have h03 := ker_eq_entry p 0 3; have h12 := ker_eq_entry p 1 2
        have h13 := ker_eq_entry p 1 3; have h23 := ker_eq_entry p 2 3
        have h30 := ker_eq_entry p 3 0; have h31 := ker_eq_entry p 3 1
        have h32 := ker_eq_entry p 3 2; have h33 := ker_eq_entry p 3 3
        simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
          false_and, or_true, or_false, ↓reduceIte, matH14_apply, mul_zero, zero_mul, mul_one,
          one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero,
          sub_neg_eq_add] at h01 h02 h03 h12 h13 h23 h30 h31 h32 h33
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
        · fin_cases i <;> fin_cases j <;> simp
          · linear_combination -h12 + (1 / 2 : ℂ) * (h13 + h31)
          · linear_combination (1 / 2 : ℂ) * (h31 - h13)
          · linear_combination h01 - h33
          · linear_combination h02 - (1 / 2 : ℂ) * (h03 + h30)
          · linear_combination (1 / 2 : ℂ) * (-h03 + h30)
          · linear_combination (1 / 2 : ℂ) * (-h23 + h32) - h33
          · linear_combination (1 / 2 : ℂ) * (h03 + h30)
          · linear_combination (1 / 2 : ℂ) * (h13 + h31)
          · linear_combination (1 / 2 : ℂ) * (h23 + h32)
        · simp; linear_combination -h33)
      (fun v ↦ by ext k; fin_cases k <;> simp)
  · simp only [hm1, ↓reduceIte, add_zero]
    have h1p : 1 + lam ≠ 0 := fun h ↦ hm1 (by linear_combination h)
    refine finrank_ker_eq_of_coords (matH14 lam) 3
      (![((0 : Fin 4), (0 : Fin 4)), (2, 3), (3, 3)])
      (fun v ↦ rowMat4K (v 0) 0 0 0 0 (2 * v 2 - v 0) 0 0
        0 0 (v 2) (v 1) 0 0 0 (v 2))
      (fun v ↦ 2 * v 2)
      (fun v ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matrixDerivMap_apply, Matrix.mul_apply, Fin.sum_univ_four, matH14_apply]
        all_goals ring)
      (fun p ↦ by
        have h00 := ker_eq_entry p 0 0; have h11 := ker_eq_entry p 1 1
        have h01 := ker_eq_entry p 0 1; have h23 := ker_eq_entry p 2 3
        have h32 := ker_eq_entry p 3 2; have h33 := ker_eq_entry p 3 3
        have h02 := ker_eq_entry p 0 2; have h20 := ker_eq_entry p 2 0
        have h03 := ker_eq_entry p 0 3; have h30 := ker_eq_entry p 3 0
        have h12 := ker_eq_entry p 1 2; have h21 := ker_eq_entry p 2 1
        have h13 := ker_eq_entry p 1 3; have h31 := ker_eq_entry p 3 1
        simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
          false_and, or_true, or_false, ↓reduceIte, matH14_apply, mul_zero, zero_mul, mul_one,
          one_mul, mul_neg, neg_mul, add_zero, zero_add, sub_zero,
          sub_neg_eq_add] at h00 h11 h01 h23 h32 h33 h02 h20 h03 h30 h12 h21 h13 h31
        have ha01 : p.1.1 0 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination h11)).resolve_left h1p
        have ha10 : p.1.1 1 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination h00)).resolve_left h1p
        have ha30 : p.1.1 3 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination lam * h02 - h20)).resolve_left h1p
        have ha31 : p.1.1 3 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination h12 - lam * h21)).resolve_left h1p
        have ha02 : p.1.1 0 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h12 + h21)).resolve_left h1p
        have ha12 : p.1.1 1 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination h02 + h20)).resolve_left h1p
        have ha03 : p.1.1 0 3 = 0 :=
          (mul_eq_zero.mp (by linear_combination h13 + h31 - 2 * ha31)).resolve_left h1p
        have ha13 : p.1.1 1 3 = 0 :=
          (mul_eq_zero.mp (by linear_combination h03 + h30 - 2 * ha30)).resolve_left h1p
        have ha20 : p.1.1 2 0 = 0 := by linear_combination -h03 + ha30 + ha13
        have ha21 : p.1.1 2 1 = 0 := by linear_combination h31 - ha03 - ha31
        refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
        · fin_cases i <;> fin_cases j <;>
            simp [ha01, ha02, ha03, ha10, ha12, ha13, ha20, ha21, ha30, ha31]
          · linear_combination h01 - h33
          · linear_combination (1 / 2 : ℂ) * (-h23 + h32) - h33
          · linear_combination (1 / 2 : ℂ) * (h23 + h32)
        · simp; linear_combination -h33)
      (fun v ↦ by ext k; fin_cases k <;> simp)

private lemma finrank_ker_h15 :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap matH15)) = 7 := by
  refine finrank_ker_eq_of_coords matH15 3
    (![((0 : Fin 4), (0 : Fin 4)), (1, 1), (0, 2)])
    (fun v ↦ rowMat4K (v 0) 0 (v 2) 0 0 (v 1) 0 0
      0 0 (v 0) 0 0 (-v 2) 0 (v 1))
    (fun v ↦ v 0 + v 1)
    (fun v ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [matrixDerivMap_apply, Matrix.mul_apply, matH15_apply]
      ring)
    (fun p ↦ by
      obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23⟩ := ker_eq_rows012 p
      have h31 := ker_eq_entry p 3 1; have h33 := ker_eq_entry p 3 3
      simp only [kerEntryEq, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, and_self, and_false,
        false_and, or_true, or_false, ↓reduceIte, matH15_apply, mul_zero, zero_mul, mul_one,
        one_mul, add_zero, zero_add, sub_zero]
        at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h31 h33
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) ?_
      · fin_cases i <;> fin_cases j <;> simp
        · linear_combination h11 - h13 + h33
        · linear_combination h31
        · linear_combination h00
        · linear_combination -h00 + h02
        · linear_combination h03 - h10
        · linear_combination h10
        · linear_combination h13 - h33
        · linear_combination -h01 + h12
        · linear_combination h33
        · linear_combination h20
        · linear_combination h21
        · linear_combination h00 - h02 + h22
        · linear_combination -h12 + h23
      · simp; linear_combination -h01)
    (fun v ↦ by ext k; fin_cases k <;> simp)

/-- For every canonical model `m : Heisenberg5Model`, the kernel dimension formula
$4 + \dim_{\mathbb{C}} \ker(\mathrm{matrixDerivMap}(m))$ recovers `m.derivationDim`. -/
theorem finrank_ker_matrixDerivMap_model {m : Heisenberg5Model} (hm : m.IsCanonical) :
    4 + Module.finrank ℂ (LinearMap.ker (matrixDerivMap m.toMatrix)) = m.derivationDim := by
  cases m with
  | h01 => exact finrank_ker_h01
  | h02 => exact finrank_ker_h02
  | h03 lam => exact finrank_ker_h03 lam
  | h04 => exact finrank_ker_h04
  | h05 lam => exact finrank_ker_h05 lam
  | h06 => exact finrank_ker_h06
  | h07 => exact finrank_ker_h07
  | h08 => exact finrank_ker_h08
  | h09 lam =>
      rw [Heisenberg5Model.isCanonical_h09] at hm
      exact finrank_ker_h09 hm.2.1
  | h10 => exact finrank_ker_h10
  | h11 => exact finrank_ker_h11
  | h12 => exact finrank_ker_h12
  | h13 lam mu => exact finrank_ker_h13 hm
  | h14 lam => exact finrank_ker_h14 lam
  | h15 => exact finrank_ker_h15

/-- For every canonical model `m : Heisenberg5Model`, the derivation Lie algebra of
`heisenbergStructOfMatrix m.toMatrix` has complex dimension `m.derivationDim`. -/
theorem finrank_derivationLieAlgebra_model {m : Heisenberg5Model} (hm : m.IsCanonical) :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (heisenbergStructOfMatrix m.toMatrix).Alg) =
      m.derivationDim := by
  rw [finrank_derivationLieAlgebra_heisenbergStructOfMatrix m.toMatrix_ne_zero]
  exact finrank_ker_matrixDerivMap_model hm

end KernelDimensions

end Papers.arxiv_2406_07557
