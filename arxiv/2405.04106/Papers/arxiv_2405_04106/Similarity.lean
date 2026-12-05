module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04106.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Similarity classes and the motivating SQD example in `M_2(F_q)`

This module establishes that `minpoly F A = A.charpoly` for non-scalar `2 × 2` matrices, proves
that quadratic minimal polynomial classes coincide with `GL_2(F)` similarity orbits, and
formalizes `Example \ref{ex:easy SQD}` from Rissner and Werner (`arXiv:2405.04106`), working under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.minpoly_conj` and
  `Papers.arxiv_2405_04106.minpoly_eq_charpoly_of_notMem_range_scalar`: invariance of minimal
  polynomials under conjugation and equality with the characteristic polynomial off scalar
  matrices.
* `Papers.arxiv_2405_04106.minpolyClass_eq_conjOrbit`: `C(m)` coincides with the `GL_2(F)`
  conjugacy class of any member when `deg m = 2`.
* `Papers.arxiv_2405_04106.exists_mem_minpolyClass_of_natDegree_eq_two`: every monic quadratic
  polynomial has a companion matrix representative in `C(m)`.
* `Papers.arxiv_2405_04106.not_isCore_easySQD_pair12`, `isCore_easySQD_pair13`, and
  `isCore_easySQD_scalar_union`: `Example \ref{ex:easy SQD}`.

## Source correspondence

* `section-results.tex:9-15`: similarity classes coincide with minimal polynomial classes.
* `section-prelim_and_sizes.tex:39-62`: `Example \ref{ex:easy SQD}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section MinpolyAndSimilarity

variable {F : Type*} [Field F]

private def conjMatrixAlgEquiv (U : GL (Fin 2) F) :
    Matrix (Fin 2) (Fin 2) F ≃ₐ[F] Matrix (Fin 2) (Fin 2) F where
  toFun A := (U : Matrix (Fin 2) (Fin 2) F) * A *
    ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  invFun A := ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * A *
    (U : Matrix (Fin 2) (Fin 2) F)
  left_inv A := by
    have hU' : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (U : Matrix (Fin 2) (Fin 2) F) = 1 := U.inv_mul
    simp only [mul_assoc, hU', mul_one]
    rw [← mul_assoc, hU', one_mul]
  right_inv A := by
    have hU : (U : Matrix (Fin 2) (Fin 2) F) *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := U.mul_inv
    simp only [mul_assoc, hU, mul_one]
    rw [← mul_assoc, hU, one_mul]
  map_mul' A B := by
    have hU' : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (U : Matrix (Fin 2) (Fin 2) F) = 1 := U.inv_mul
    calc
      (U : Matrix (Fin 2) (Fin 2) F) * (A * B) *
          ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
          ((U : Matrix (Fin 2) (Fin 2) F) * A * 1) *
            (B * ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) := by
            simp only [mul_one, mul_assoc]
      _ = ((U : Matrix (Fin 2) (Fin 2) F) * A *
            (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              (U : Matrix (Fin 2) (Fin 2) F))) *
            (B * ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) := by rw [hU']
      _ = ((U : Matrix (Fin 2) (Fin 2) F) * A *
              ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
            ((U : Matrix (Fin 2) (Fin 2) F) * B *
              ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) := by
            simp only [mul_assoc]
  map_add' A B := by simp [mul_add, add_mul]
  commutes' a := by
    have hU : (U : Matrix (Fin 2) (Fin 2) F) *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := U.mul_inv
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, mul_one, hU]

theorem minpoly_conj (U : GL (Fin 2) F) (A : Matrix (Fin 2) (Fin 2) F) :
    minpoly F ((U : Matrix (Fin 2) (Fin 2) F) * A *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) = minpoly F A :=
  minpoly.algEquiv_eq (conjMatrixAlgEquiv U) A

private lemma scalar_eq_smul_one (a : F) :
    Matrix.scalar (Fin 2) a = a • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

theorem minpoly_scalar (a : F) :
    minpoly F (Matrix.scalar (Fin 2) a) = X - C a := by
  have h1 : Matrix.scalar (Fin 2) a = algebraMap F (Matrix (Fin 2) (Fin 2) F) a := by
    rw [scalar_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  rw [h1]
  have hdvd : minpoly F (algebraMap F (Matrix (Fin 2) (Fin 2) F) a) ∣ X - C a := by
    refine minpoly.dvd F _ ?_
    simp [aeval_sub, aeval_X, aeval_C]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Matrix.isIntegral _)) (monic_X_sub_C a) hdvd
    (by
      have hpos : 0 < (minpoly F (algebraMap F (Matrix (Fin 2) (Fin 2) F) a)).natDegree :=
        minpoly.natDegree_pos (Matrix.isIntegral _)
      rw [natDegree_X_sub_C]; omega)).symm

theorem minpoly_eq_X_sub_C_iff {A : Matrix (Fin 2) (Fin 2) F} {a : F} :
    minpoly F A = X - C a ↔ A = Matrix.scalar (Fin 2) a := by
  constructor
  · intro h
    have hev : aeval A (X - C a) = 0 := by rw [← h]; exact minpoly.aeval F A
    simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_eq_zero] at hev
    rw [hev, scalar_eq_smul_one]
  · rintro rfl
    exact minpoly_scalar a

theorem isLin_iff_exists_X_sub_C {m : F[X]} :
    IsLin m ↔ ∃ a : F, m = X - C a := by
  rw [isLin_iff]
  constructor
  · rintro ⟨hm, hdeg⟩
    refine ⟨-m.coeff 0, ?_⟩
    have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
    have hlc : m.coeff 1 = 1 := by rw [← hdeg]; exact hm.leadingCoeff
    rw [h1, hlc, C_1, one_mul]
    simp [sub_eq_add_neg]
  · rintro ⟨a, rfl⟩
    exact ⟨monic_X_sub_C a, natDegree_X_sub_C a⟩

theorem notMem_range_scalar_of_natDegree_minpoly_eq_two {A : Matrix (Fin 2) (Fin 2) F}
    (hdeg : (minpoly F A).natDegree = 2) :
    A ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨a, rfl⟩
  rw [minpoly_scalar, natDegree_X_sub_C] at hdeg
  omega

theorem minpoly_eq_charpoly_of_notMem_range_scalar {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∉ Set.range (Matrix.scalar (Fin 2))) :
    minpoly F A = A.charpoly := by
  have hdvd : minpoly F A ∣ A.charpoly := Matrix.minpoly_dvd_charpoly A
  have hpos : 0 < (minpoly F A).natDegree := minpoly.natDegree_pos (Matrix.isIntegral A)
  have hle : (minpoly F A).natDegree ≤ 2 := by
    have := Polynomial.natDegree_le_of_dvd hdvd (Matrix.charpoly_monic A).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hne1 : (minpoly F A).natDegree ≠ 1 := by
    intro h1
    obtain ⟨a, ha⟩ := isLin_iff_exists_X_sub_C.mp
      (isLin_iff.mpr ⟨minpoly.monic (Matrix.isIntegral A), h1⟩)
    exact hA ⟨a, (minpoly_eq_X_sub_C_iff.mp ha).symm⟩
  have hdeg2 : (minpoly F A).natDegree = 2 := by omega
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Matrix.isIntegral A)) (Matrix.charpoly_monic A) hdvd ?_).symm
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hdeg2]

theorem trace_and_det_eq_of_mem_minpolyClass {m : F[X]}
    (hdeg : m.natDegree = 2) {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    A.trace = -m.coeff 1 ∧ A.det = m.coeff 0 := by
  rw [mem_minpolyClass_iff] at hA
  have hns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
    notMem_range_scalar_of_natDegree_minpoly_eq_two (hA ▸ hdeg)
  have hcp : A.charpoly = m := (minpoly_eq_charpoly_of_notMem_range_scalar hns).symm.trans hA
  rw [← hcp, Matrix.charpoly_fin_two]
  simp [coeff_X, coeff_C]

theorem eval_charpoly_fin_two (A : Matrix (Fin 2) (Fin 2) F) (c : F) :
    A.charpoly.eval c = (A - c • 1).det := by
  rw [Matrix.charpoly_fin_two]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  simp only [Matrix.det_fin_two, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, mul_one, mul_zero, sub_zero]
  ring

theorem exists_mem_minpolyClass_of_natDegree_eq_two {m : F[X]} (hm : m.Monic)
    (hdeg : m.natDegree = 2) :
    (minpolyClass F m).Nonempty := by
  refine ⟨TauCeti.companionFinTwo (-m.coeff 1) (m.coeff 0), ?_⟩
  rw [mem_minpolyClass_iff, minpoly_eq_charpoly_of_notMem_range_scalar
    (TauCeti.companionFinTwo_notMem_range_scalar (-m.coeff 1) (m.coeff 0)),
    Matrix.charpoly_fin_two, TauCeti.trace_companionFinTwo, TauCeti.det_companionFinTwo]
  ext k
  rcases k with _ | _ | k
  · simp [coeff_C]
  · simp [coeff_C]
  · by_cases hk : k = 0
    · subst hk
      have h2 : m.coeff 2 = 1 := by rw [← hdeg]; exact hm.leadingCoeff
      simp [h2]
    · have hk2 : m.natDegree < k + 2 := by rw [hdeg]; omega
      have hm0 : m.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk2
      have hX2 : ((X : F[X]) ^ 2).coeff (k + 2) = 0 := by
        rw [coeff_X_pow]; simp [hk]
      simp [hm0, hX2]

theorem minpolyClass_eq_conjOrbit {m : F[X]} (hdeg : m.natDegree = 2)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    minpolyClass F m = { B | ∃ U : GL (Fin 2) F,
      (U : Matrix (Fin 2) (Fin 2) F) * A *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = B } := by
  ext B
  constructor
  · intro hB
    have hAns : A ∉ Set.range (Matrix.scalar (Fin 2)) :=
      notMem_range_scalar_of_natDegree_minpoly_eq_two ((mem_minpolyClass_iff.mp hA) ▸ hdeg)
    have hBns : B ∉ Set.range (Matrix.scalar (Fin 2)) :=
      notMem_range_scalar_of_natDegree_minpoly_eq_two ((mem_minpolyClass_iff.mp hB) ▸ hdeg)
    obtain ⟨htA, hdA⟩ := trace_and_det_eq_of_mem_minpolyClass hdeg hA
    obtain ⟨htB, hdB⟩ := trace_and_det_eq_of_mem_minpolyClass hdeg hB
    obtain ⟨P, hP0, hAP⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo hAns
    obtain ⟨Q, hQ0, hBQ⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo hBns
    have hcomp : TauCeti.companionFinTwo A.trace A.det =
        TauCeti.companionFinTwo B.trace B.det := by
      rw [htA, htB, hdA, hdB]
    let uP : GL (Fin 2) F := Matrix.nonsingInvUnit P (Ne.isUnit hP0)
    let uQ : GL (Fin 2) F := Matrix.nonsingInvUnit Q (Ne.isUnit hQ0)
    refine ⟨uQ * uP⁻¹, ?_⟩
    have hPval : (uP : Matrix (Fin 2) (Fin 2) F) = P := rfl
    have hQval : (uQ : Matrix (Fin 2) (Fin 2) F) = Q := rfl
    have hC1 : ((uP⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * A *
        (uP : Matrix (Fin 2) (Fin 2) F) = TauCeti.companionFinTwo B.trace B.det := by
      have hP1 : A * (uP : Matrix (Fin 2) (Fin 2) F) =
          (uP : Matrix (Fin 2) (Fin 2) F) * TauCeti.companionFinTwo B.trace B.det := by
        rw [hPval, ← hcomp]; exact hAP
      rw [mul_assoc, hP1, ← mul_assoc, Units.inv_mul, one_mul]
    have hC2 : (uQ : Matrix (Fin 2) (Fin 2) F) * TauCeti.companionFinTwo B.trace B.det *
        ((uQ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = B := by
      have hQ1 : B * (uQ : Matrix (Fin 2) (Fin 2) F) =
          (uQ : Matrix (Fin 2) (Fin 2) F) * TauCeti.companionFinTwo B.trace B.det := by
        rw [hQval]; exact hBQ
      rw [← hQ1, mul_assoc, Units.mul_inv, mul_one]
    have hU1 : ((uQ * uP⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        (uQ : Matrix (Fin 2) (Fin 2) F) * ((uP⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) :=
      rfl
    have hU2 : (((uQ * uP⁻¹)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        (uP : Matrix (Fin 2) (Fin 2) F) * ((uQ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
      rw [_root_.mul_inv_rev, inv_inv]; rfl
    rw [hU1, hU2]
    calc
      (uQ : Matrix (Fin 2) (Fin 2) F) * ((uP⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          A * ((uP : Matrix (Fin 2) (Fin 2) F) *
            ((uQ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) =
          (uQ : Matrix (Fin 2) (Fin 2) F) *
            (((uP⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * A *
              (uP : Matrix (Fin 2) (Fin 2) F)) *
            ((uQ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
            simp only [mul_assoc]
      _ = B := by rw [hC1, hC2]
  · rintro ⟨U, rfl⟩
    rw [mem_minpolyClass_iff, minpoly_conj]
    exact mem_minpolyClass_iff.mp hA

end MinpolyAndSimilarity

section EasySQDExample

variable (F : Type*) [Field F]

/-- First matrix `A₁` of `Example \ref{ex:easy SQD}`. -/
def easySQD_A1 : Matrix (Fin 2) (Fin 2) F := !![1, 0; 0, 0]

/-- Second matrix `A₂` of `Example \ref{ex:easy SQD}`. -/
def easySQD_A2 : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 0]

/-- Third matrix `A₃` of `Example \ref{ex:easy SQD}`. -/
def easySQD_A3 : Matrix (Fin 2) (Fin 2) F := !![0, 0; 0, 1]

theorem easySQD_mem_minpolyClass :
    easySQD_A1 F ∈ minpolyClass F (X * (X - 1)) ∧
      easySQD_A2 F ∈ minpolyClass F (X * (X - 1)) ∧
      easySQD_A3 F ∈ minpolyClass F (X * (X - 1)) := by
  have hmin : ∀ A : Matrix (Fin 2) (Fin 2) F,
      A ∉ Set.range (Matrix.scalar (Fin 2)) → A.trace = 1 → A.det = 0 →
        A ∈ minpolyClass F (X * (X - 1)) := by
    intro A hns ht hd
    rw [mem_minpolyClass_iff, minpoly_eq_charpoly_of_notMem_range_scalar hns,
      Matrix.charpoly_fin_two, ht, hd]
    simp only [C_1, one_mul, C_0, add_zero]
    ring
  refine ⟨hmin _ ?_ ?_ ?_, hmin _ ?_ ?_ ?_, hmin _ ?_ ?_ ?_⟩
  · rintro ⟨a, ha⟩
    have h0 : a = 1 := by
      have := congrFun₂ ha 0 0
      simpa [easySQD_A1, Matrix.scalar_apply] using this
    have h1 : a = 0 := by
      have := congrFun₂ ha 1 1
      simpa [easySQD_A1, Matrix.scalar_apply] using this
    exact one_ne_zero (h0.symm.trans h1)
  · simp [easySQD_A1, Matrix.trace]
  · simp only [easySQD_A1, Matrix.det_fin_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rintro ⟨a, ha⟩
    have h0 := congrFun₂ ha 0 1
    simp [easySQD_A2, Matrix.scalar_apply] at h0
  · simp [easySQD_A2, Matrix.trace]
  · simp only [easySQD_A2, Matrix.det_fin_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rintro ⟨a, ha⟩
    have h0 : a = 0 := by
      have := congrFun₂ ha 0 0
      simpa [easySQD_A3, Matrix.scalar_apply] using this
    have h1 : a = 1 := by
      have := congrFun₂ ha 1 1
      simpa [easySQD_A3, Matrix.scalar_apply] using this
    exact zero_ne_one (h0.symm.trans h1)
  · simp [easySQD_A3, Matrix.trace]
  · simp only [easySQD_A3, Matrix.det_fin_two, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

theorem not_isCore_easySQD_pair12 [Finite F] :
    ¬ IsCore ({easySQD_A1 F, easySQD_A2 F} : Set (Matrix (Fin 2) (Fin 2) F)) := by
  have hm : ((X : F[X]) * (X - 1)).Monic :=
    (monic_X).mul (by rw [← C_1]; exact monic_X_sub_C 1)
  have hdeg : ((X : F[X]) * (X - 1)).natDegree = 2 := by
    rw [← C_1, natDegree_mul X_ne_zero (monic_X_sub_C (1 : F)).ne_zero, natDegree_X,
      natDegree_X_sub_C]
  have hsub : {easySQD_A1 F, easySQD_A2 F} ⊆ minpolyClass F (X * (X - 1)) := by
    intro A hA
    rcases hA with rfl | rfl
    · exact (easySQD_mem_minpolyClass F).1
    · exact (easySQD_mem_minpolyClass F).2.1
  rw [not_isCore_iff_exists_natDegree_eq_one hm hdeg hsub ⟨easySQD_A1 F, by simp⟩]
  refine ⟨C !![(0 : F), 1; 0, 0] * X, mem_nullIdeal_iff.mpr fun A hA => ?_, ?_⟩
  · rw [eval_mul_X, eval_C]
    rcases hA with rfl | rfl <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [easySQD_A1, easySQD_A2, Matrix.mul_apply]
  · have hne : !![(0 : F), 1; 0, 0] ≠ 0 := fun h => by
      have := congrFun₂ h 0 1; simp at this
    rw [natDegree_C_mul_X _ hne]

theorem isCore_easySQD_pair13 [Finite F] :
    IsCore ({easySQD_A1 F, easySQD_A3 F} : Set (Matrix (Fin 2) (Fin 2) F)) := by
  have hm : ((X : F[X]) * (X - 1)).Monic :=
    (monic_X).mul (by rw [← C_1]; exact monic_X_sub_C 1)
  have hdeg : ((X : F[X]) * (X - 1)).natDegree = 2 := by
    rw [← C_1, natDegree_mul X_ne_zero (monic_X_sub_C (1 : F)).ne_zero, natDegree_X,
      natDegree_X_sub_C]
  have hsub : {easySQD_A1 F, easySQD_A3 F} ⊆ minpolyClass F (X * (X - 1)) := by
    intro A hA
    rcases hA with rfl | rfl
    · exact (easySQD_mem_minpolyClass F).1
    · exact (easySQD_mem_minpolyClass F).2.2
  by_contra hnc
  obtain ⟨f, hf, hf1⟩ :=
    (not_isCore_iff_exists_natDegree_eq_one hm hdeg hsub ⟨easySQD_A1 F, by simp⟩).mp hnc
  rw [mem_nullIdeal_iff] at hf
  have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hf1.le
  have h1 : f.coeff 1 * easySQD_A1 F + f.coeff 0 = 0 := by
    have h := hf (easySQD_A1 F) (by simp)
    rwa [hf_eq, eval_add, eval_mul_X, eval_C, eval_C] at h
  have h3 : f.coeff 1 * easySQD_A3 F + f.coeff 0 = 0 := by
    have h := hf (easySQD_A3 F) (by simp)
    rwa [hf_eq, eval_add, eval_mul_X, eval_C, eval_C] at h
  have hdiff : f.coeff 1 * (easySQD_A1 F - easySQD_A3 F) = 0 := by
    rw [mul_sub]
    calc
      f.coeff 1 * easySQD_A1 F - f.coeff 1 * easySQD_A3 F =
          (f.coeff 1 * easySQD_A1 F + f.coeff 0) - (f.coeff 1 * easySQD_A3 F + f.coeff 0) := by
            abel
      _ = 0 := by rw [h1, h3, sub_self]
  have hdet : (easySQD_A1 F - easySQD_A3 F).det ≠ 0 := by
    simp only [easySQD_A1, easySQD_A3, Matrix.det_fin_two, Matrix.sub_apply, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  let U := Matrix.nonsingInvUnit (easySQD_A1 F - easySQD_A3 F) (Ne.isUnit hdet)
  have hc1 : f.coeff 1 = 0 := by
    calc
      f.coeff 1 = (f.coeff 1 * (U : Matrix (Fin 2) (Fin 2) F)) *
          ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
      _ = 0 := by rw [show (U : Matrix (Fin 2) (Fin 2) F) = easySQD_A1 F - easySQD_A3 F from rfl,
            hdiff, zero_mul]
  rw [← hf1] at hc1
  exact Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => by simp [h0] at hf1) hc1

theorem isCore_easySQD_scalar_union [Finite F]
    {S' : Set (Matrix (Fin 2) (Fin 2) F)} (hS' : S' ⊆ minpolyClass F (X * (X - 1))) :
    IsCore ({(0 : Matrix (Fin 2) (Fin 2) F), 1} ∪ S') := by
  set T : Set (Matrix (Fin 2) (Fin 2) F) := {(0 : Matrix (Fin 2) (Fin 2) F), 1} ∪ S'
  have hz : (0 : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) 0 := by
    rw [scalar_eq_smul_one, zero_smul]
  have ho : (1 : Matrix (Fin 2) (Fin 2) F) = Matrix.scalar (Fin 2) 1 := by
    rw [scalar_eq_smul_one, one_smul]
  have hphi : phiPoly F T = X * (X - 1) := by
    apply Polynomial.eq_of_monic_of_associated (phiPoly_monic T)
      ((monic_X).mul (by rw [← C_1]; exact monic_X_sub_C 1))
    rw [← dvd_dvd_iff_associated]
    refine ⟨phiPoly_dvd_iff.mpr fun A hA => ?_, ?_⟩
    · rcases hA with (rfl | rfl) | hA
      · have h0 : minpoly F (0 : Matrix (Fin 2) (Fin 2) F) = X := by
          rw [hz, minpoly_scalar, C_0, sub_zero]
        rw [h0]; exact dvd_mul_right _ _
      · have h1 : minpoly F (1 : Matrix (Fin 2) (Fin 2) F) = X - 1 := by
          rw [ho, minpoly_scalar, C_1]
        rw [h1]; exact dvd_mul_left _ _
      · rw [mem_minpolyClass_iff.mp (hS' hA)]
    · have h0 : X ∣ phiPoly F T := by
        have hm0 := minpoly_dvd_phiPoly (S := T) (A := 0) (by simp [T])
        rwa [hz, minpoly_scalar, C_0, sub_zero] at hm0
      have h1 : (X - 1) ∣ phiPoly F T := by
        have hm1 := minpoly_dvd_phiPoly (S := T) (A := 1) (by simp [T])
        rwa [ho, minpoly_scalar, C_1] at hm1
      have hcop : IsCoprime (X : F[X]) (X - 1) := ⟨1, -1, by ring⟩
      exact hcop.mul_dvd h0 h1
  rw [isCore_iff_forall_natDegree_ge, hphi]
  intro f hf hf0
  rw [mem_nullIdeal_iff] at hf
  have hdeg2 : ((X : F[X]) * (X - 1)).natDegree = 2 := by
    rw [← C_1, natDegree_mul X_ne_zero (monic_X_sub_C (1 : F)).ne_zero, natDegree_X,
      natDegree_X_sub_C]
  rw [hdeg2]
  by_contra! hlt
  have hf_eq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : f.natDegree ≤ 1)
  have hev0 : f.eval 0 = 0 := hf 0 (by simp [T])
  have hev1 : f.eval 1 = 0 := hf 1 (by simp [T])
  rw [hf_eq, eval_add, eval_mul_X, eval_C, eval_C, mul_zero, zero_add] at hev0
  rw [hf_eq, eval_add, eval_mul_X, eval_C, eval_C, mul_one, hev0, add_zero] at hev1
  rw [hf_eq, hev0, hev1, C_0, zero_mul, add_zero] at hf0
  exact hf0 rfl

end EasySQDExample

end Papers.arxiv_2405_04106
