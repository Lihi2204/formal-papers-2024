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
public import Papers.arxiv_2405_04106.Similarity
public import Papers.arxiv_2405_04106.SingleClass
public import Papers.arxiv_2405_04106.ClassSizes
public import Papers.arxiv_2405_04106.LModules
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Structural properties of `B`-sets in SQD classes of `M_2(F_q)`

This module formalizes `Lemma \ref{Bset lem}` and `Proposition \ref{Bset prop}` for split
quadratic distinct-root (`SQD`) minimal polynomial classes of `M_2(F_q)` from Rissner and Werner
(`arXiv:2405.04106`), working under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in arbitrary characteristic.

## Main declarations

* `Papers.arxiv_2405_04106.diagMat_mem_sqd`, `lModule_diagMat_fst`, `lModule_diagMat_snd`,
  `bubbleSet_diagMat_fst`, and `bubbleSet_diagMat_snd`: explicit normal forms for diagonal SQD
  matrices and their `B`-sets.
* `Papers.arxiv_2405_04106.bubbleSet_inter_eq_singleton`, `ncard_bubbleSet`,
  `mem_bubbleSet_union_of_det_sub_eq_zero`, `isUnit_sub_of_mem_bubbleSet_sdiff`,
  `bubbleSet_image_pairwiseDisjoint`, `sUnion_bubbleSet_image`, and `ncard_bubbleSet_image`:
  structural properties of `B`-sets (`Lemma \ref{Bset lem}`).
* `Papers.arxiv_2405_04106.not_isCore_of_subset_bubbleSet`,
  `subset_bubbleSet_or_of_not_isCore`, `not_isCore_iff_forall_subset_bubbleSet`, and
  `subset_bubbleSet_xor_of_not_isCore`: characterization of noncore subsets via `B`-sets
  (`Proposition \ref{Bset prop}`).

## Source correspondence

* `section-SQD.tex:213-281`: `Lemma \ref{Bset lem}` (parts 1–5).
* `section-SQD.tex:283-329`: `Proposition \ref{Bset prop}` (parts 1–4).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

section BsetLem

variable {F : Type*} [Field F]

private lemma sqd_poly_monic (a b : F) : ((X - C a) * (X - C b)).Monic :=
  (monic_X_sub_C a).mul (monic_X_sub_C b)

private lemma sqd_poly_natDegree (a b : F) : ((X - C a) * (X - C b)).natDegree = 2 := by
  rw [natDegree_mul (monic_X_sub_C a).ne_zero (monic_X_sub_C b).ne_zero,
    natDegree_X_sub_C, natDegree_X_sub_C]

private lemma notMem_range_scalar_of_diag_ne {A : Matrix (Fin 2) (Fin 2) F}
    (h : A 0 0 ≠ A 1 1) : A ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨c, hc⟩
  have h0 : c = A 0 0 := by simpa [Matrix.scalar_apply] using congrFun₂ hc 0 0
  have h1 : c = A 1 1 := by simpa [Matrix.scalar_apply] using congrFun₂ hc 1 1
  exact h (h0.symm.trans h1)

private lemma mem_sqd_minpolyClass_of_diag_ne {a b : F} {A : Matrix (Fin 2) (Fin 2) F}
    (hdiag : A 0 0 ≠ A 1 1) (ht : A.trace = a + b) (hd : A.det = a * b) :
    A ∈ minpolyClass F ((X - C a) * (X - C b)) := by
  rw [mem_minpolyClass_iff, minpoly_eq_charpoly_of_notMem_range_scalar
    (notMem_range_scalar_of_diag_ne hdiag), Matrix.charpoly_fin_two, ht, hd]
  simp only [sub_mul, mul_sub]
  ring_nf
  simp only [C_add, C_mul]
  ring

/-- The diagonal matrix `!![a, 0; 0, b]` lies in `C((X - a)(X - b))` whenever `a ≠ b`. -/
theorem diagMat_mem_sqd {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) :
    !![a, 0; 0, b] ∈ minpolyClass F m := by
  subst hm
  refine mem_sqd_minpolyClass_of_diag_ne hab ?_ ?_
  · simp [Matrix.trace]
  · simp [Matrix.det_fin_two]

/-- The singleton `L`-module `L({!![a, 0; 0, b]}, a)` equals `L_{[1, 0]}` for `a ≠ b`. -/
theorem lModule_diagMat_fst {a b : F} (hab : a ≠ b) :
    lModule {(!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) F)} a = lModuleVec ![1, 0] := by
  ext α
  rw [mem_lModule_iff, mem_lModuleVec_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h i
    have hi1 : (α * (!![a, 0; 0, b] - a • 1)) i 1 = 0 := congrFun₂ h i 1
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, sub_self, mul_zero, zero_ne_one,
      mul_one, zero_add] at hi1
    have hαi1 : α i 1 = 0 := (mul_eq_zero.mp hi1).resolve_right (sub_ne_zero.mpr hab.symm)
    refine ⟨α i 0, funext fun j => ?_⟩
    fin_cases j <;> simp [hαi1]
  · intro h
    choose y hy using h
    ext i j
    have hy0 := congrFun (hy i) 0
    have hy1 := congrFun (hy i) 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, mul_zero] at hy0 hy1
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hy1]

/-- The singleton `L`-module `L({!![a, 0; 0, b]}, b)` equals `L_{[0, 1]}` for `a ≠ b`. -/
theorem lModule_diagMat_snd {a b : F} (hab : a ≠ b) :
    lModule {(!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) F)} b = lModuleVec ![0, 1] := by
  ext α
  rw [mem_lModule_iff, mem_lModuleVec_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h i
    have hi0 : (α * (!![a, 0; 0, b] - b • 1)) i 0 = 0 := congrFun₂ h i 0
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, mul_one, one_ne_zero, sub_self, mul_zero, add_zero] at hi0
    have hαi0 : α i 0 = 0 := (mul_eq_zero.mp hi0).resolve_right (sub_ne_zero.mpr hab)
    refine ⟨α i 1, funext fun j => ?_⟩
    fin_cases j <;> simp [hαi0]
  · intro h
    choose y hy using h
    ext i j
    have hy0 := congrFun (hy i) 0
    have hy1 := congrFun (hy i) 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one] at hy0 hy1
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hy0]

/-- Explicit description of `B(!![a, 0; 0, b], a)` (`Lemma \ref{Bset lem}`, eq. `(4.2)`). -/
theorem bubbleSet_diagMat_fst {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) :
    bubbleSet m !![a, 0; 0, b] a = { B | ∃ c : F, B = !![a, 0; c, b] } := by
  have hA₀ := diagMat_mem_sqd hab hm
  rw [bubbleSet_eq_setOf_lModule_eq hm (.inl rfl) hA₀, lModule_diagMat_fst hab]
  ext B
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hB, hLB⟩
    have hmem : !![(1 : F), 0; 0, 0] ∈ lModule {B} a := by
      rw [hLB, mem_lModuleVec_iff]
      intro i
      fin_cases i
      · exact ⟨1, funext fun j => by fin_cases j <;> simp⟩
      · exact ⟨0, funext fun j => by fin_cases j <;> simp⟩
    have hmul : !![(1 : F), 0; 0, 0] * (B - a • 1) = 0 := mem_lModule_iff.mp hmem B rfl
    have h00 : B 0 0 = a := by
      have h := congrFun₂ hmul 0 0
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, mul_one, one_mul, zero_mul, add_zero,
        Matrix.zero_apply] at h
      exact sub_eq_zero.mp h
    have h01 : B 0 1 = 0 := by
      have h := congrFun₂ hmul 0 1
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_ne_one, ↓reduceIte, mul_zero, sub_zero, one_mul,
        Matrix.zero_apply] at h
      simpa using h
    obtain ⟨ht, _⟩ := trace_and_det_eq_of_mem_minpolyClass (hm ▸ sqd_poly_natDegree a b) hB
    have htr : B 0 0 + B 1 1 = a + b := by
      rw [← show B.trace = B 0 0 + B 1 1 from by simp [Matrix.trace, Fin.sum_univ_two], ht, hm]
      simp [coeff_X, coeff_C, mul_sub, sub_mul, coeff_mul_X]
      ring
    have h11 : B 1 1 = b := by linear_combination htr - h00
    refine ⟨B 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h11]
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hm]
      refine mem_sqd_minpolyClass_of_diag_ne hab (by simp [Matrix.trace]) ?_
      simp [Matrix.det_fin_two]
    · rw [← lModule_diagMat_fst hab]
      have hAtB : IsAtom (lModule {(!![a, 0; c, b] : Matrix (Fin 2) (Fin 2) F)} a) :=
        isAtom_lModule_singleton hm (.inl rfl) (by
          rw [hm]; exact mem_sqd_minpolyClass_of_diag_ne hab (by simp [Matrix.trace])
            (by simp [Matrix.det_fin_two]))
      have hAtV : IsAtom (lModuleVec (![1, 0] : Fin 2 → F)) :=
        isAtom_lModuleVec (fun h => one_ne_zero (α := F) (by
          have h0 := congrFun h 0; simp at h0))
      have hle : lModuleVec (![1, 0] : Fin 2 → F) ≤ lModule { !![a, 0; c, b] } a := by
        intro α hα
        rw [mem_lModule_iff]
        intro D hD
        rw [Set.mem_singleton_iff.mp hD]
        choose y hy using mem_lModuleVec_iff.mp hα
        ext i j
        have hy0 := congrFun (hy i) 0
        have hy1 := congrFun (hy i) 1
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, mul_zero] at hy0 hy1
        fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hy1]
      rw [lModule_diagMat_fst hab]
      exact ((hAtB.le_iff.mp hle).resolve_left hAtV.1).symm

/-- Explicit description of `B(!![a, 0; 0, b], b)` (`Lemma \ref{Bset lem}`, eq. `(4.2)`). -/
theorem bubbleSet_diagMat_snd {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) :
    bubbleSet m !![a, 0; 0, b] b = { B | ∃ c : F, B = !![a, c; 0, b] } := by
  have hA₀ := diagMat_mem_sqd hab hm
  rw [bubbleSet_eq_setOf_lModule_eq hm (.inr rfl) hA₀, lModule_diagMat_snd hab]
  ext B
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hB, hLB⟩
    have hmem : !![(0 : F), 1; 0, 0] ∈ lModule {B} b := by
      rw [hLB, mem_lModuleVec_iff]
      intro i
      fin_cases i
      · exact ⟨1, funext fun j => by fin_cases j <;> simp⟩
      · exact ⟨0, funext fun j => by fin_cases j <;> simp⟩
    have hmul : !![(0 : F), 1; 0, 0] * (B - b • 1) = 0 := mem_lModule_iff.mp hmem B rfl
    have h10 : B 1 0 = 0 := by
      have h := congrFun₂ hmul 0 0
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_ne_zero, ↓reduceIte, mul_zero, sub_zero, one_mul,
        Matrix.zero_apply] at h
      simpa using h
    have h11 : B 1 1 = b := by
      have h := congrFun₂ hmul 0 1
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, mul_one, zero_mul, one_mul, zero_add,
        Matrix.zero_apply] at h
      exact sub_eq_zero.mp h
    obtain ⟨ht, _⟩ := trace_and_det_eq_of_mem_minpolyClass (hm ▸ sqd_poly_natDegree a b) hB
    have htr : B 0 0 + B 1 1 = a + b := by
      rw [← show B.trace = B 0 0 + B 1 1 from by simp [Matrix.trace, Fin.sum_univ_two], ht, hm]
      simp [coeff_X, coeff_C, mul_sub, sub_mul, coeff_mul_X]
      ring
    have h00 : B 0 0 = a := by linear_combination htr - h11
    refine ⟨B 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hm]
      refine mem_sqd_minpolyClass_of_diag_ne hab (by simp [Matrix.trace]) ?_
      simp [Matrix.det_fin_two]
    · rw [← lModule_diagMat_snd hab]
      have hAtB : IsAtom (lModule {(!![a, c; 0, b] : Matrix (Fin 2) (Fin 2) F)} b) :=
        isAtom_lModule_singleton hm (.inr rfl) (by
          rw [hm]; exact mem_sqd_minpolyClass_of_diag_ne hab (by simp [Matrix.trace])
            (by simp [Matrix.det_fin_two]))
      have hAtV : IsAtom (lModuleVec (![0, 1] : Fin 2 → F)) :=
        isAtom_lModuleVec (fun h => one_ne_zero (α := F) (by
          have h1 := congrFun h 1; simp at h1))
      have hle : lModuleVec (![0, 1] : Fin 2 → F) ≤ lModule { !![a, c; 0, b] } b := by
        intro α hα
        rw [mem_lModule_iff]
        intro D hD
        rw [Set.mem_singleton_iff.mp hD]
        choose y hy using mem_lModuleVec_iff.mp hα
        ext i j
        have hy0 := congrFun (hy i) 0
        have hy1 := congrFun (hy i) 1
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, mul_one] at hy0 hy1
        fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hy0]
      rw [lModule_diagMat_snd hab]
      exact ((hAtB.le_iff.mp hle).resolve_left hAtV.1).symm

private lemma conj_diagMat_of_mem_minpolyClass {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    ∃ U : GL (Fin 2) F, (U : Matrix (Fin 2) (Fin 2) F) * !![a, 0; 0, b] *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = A := by
  have hA' := hA
  rw [minpolyClass_eq_conjOrbit (hm ▸ sqd_poly_natDegree a b) (diagMat_mem_sqd hab hm)] at hA'
  exact hA'

private lemma conj_injective (U : GL (Fin 2) F) :
    Function.Injective (fun B : Matrix (Fin 2) (Fin 2) F =>
      (U : Matrix (Fin 2) (Fin 2) F) * B * ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) := by
  intro X Y hXY
  have h2 : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      (U : Matrix (Fin 2) (Fin 2) F) = 1 := U.inv_mul
  have h := congrArg (fun M => ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
    (U : Matrix (Fin 2) (Fin 2) F)) hXY
  have hl : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      ((U : Matrix (Fin 2) (Fin 2) F) * X *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
      (U : Matrix (Fin 2) (Fin 2) F) = X := by
    simp only [mul_assoc, h2, mul_one]
    rw [← mul_assoc, h2, one_mul]
  have hr : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
      ((U : Matrix (Fin 2) (Fin 2) F) * Y *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
      (U : Matrix (Fin 2) (Fin 2) F) = Y := by
    simp only [mul_assoc, h2, mul_one]
    rw [← mul_assoc, h2, one_mul]
  rw [hl, hr] at h
  exact h

/-- Part 1 of `Lemma \ref{Bset lem}`: `B(A, a) ∩ B(A, b) = {A}` for all `A ∈ C((X - a)(X - b))`. -/
theorem bubbleSet_inter_eq_singleton {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ minpolyClass F m) :
    bubbleSet m A a ∩ bubbleSet m A b = {A} := by
  obtain ⟨U, rfl⟩ := conj_diagMat_of_mem_minpolyClass hab hm hA
  rw [bubbleSet_conj, bubbleSet_conj, ← Set.image_inter (conj_injective U)]
  have hinter :
      bubbleSet m !![a, 0; 0, b] a ∩ bubbleSet m !![a, 0; 0, b] b = { !![a, 0; 0, b] } := by
    rw [bubbleSet_diagMat_fst hab hm, bubbleSet_diagMat_snd hab hm]
    ext B
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩
      have hc : c = 0 := by simpa using congrFun₂ hd 1 0
      subst hc
      rfl
    · rintro rfl
      exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  rw [hinter, Set.image_singleton]

/-- Part 2 of `Lemma \ref{Bset lem}`: over `F_q`, `|B(A, r)| = q` for `r ∈ {a, b}` and
`A ∈ C((X - a)(X - b))`. -/
theorem ncard_bubbleSet [Fintype F] {m : F[X]} {a b r : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b)
    {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ minpolyClass F m) :
    (bubbleSet m A r).ncard = Fintype.card F := by
  obtain ⟨U, rfl⟩ := conj_diagMat_of_mem_minpolyClass hab hm hA
  rw [bubbleSet_conj, Set.ncard_image_of_injective _ (conj_injective U)]
  rcases hr with h_ra | h_rb
  · rw [h_ra, bubbleSet_diagMat_fst hab hm]
    have himg : { B : Matrix (Fin 2) (Fin 2) F | ∃ c : F, B = !![a, 0; c, b] } =
        Set.range (fun c : F => !![a, 0; c, b]) := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
    have hinj : Function.Injective (fun c : F => !![a, 0; c, b]) := fun c₁ c₂ h => by
      simpa using congrFun₂ h 1 0
    rw [himg, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  · rw [h_rb, bubbleSet_diagMat_snd hab hm]
    have himg : { B : Matrix (Fin 2) (Fin 2) F | ∃ c : F, B = !![a, c; 0, b] } =
        Set.range (fun c : F => !![a, c; 0, b]) := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm]
    have hinj : Function.Injective (fun c : F => !![a, c; 0, b]) := fun c₁ c₂ h => by
      simpa using congrFun₂ h 0 1
    rw [himg, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
      Nat.card_eq_fintype_card]

/-- Part 3 of `Lemma \ref{Bset lem}`: if `A, B ∈ C((X - a)(X - b))` and `(B - A).det = 0`, then
`B ∈ B(A, a) ∪ B(A, b)`. -/
theorem mem_bubbleSet_union_of_det_sub_eq_zero {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {A B : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ minpolyClass F m) (hB : B ∈ minpolyClass F m) (hdet : (B - A).det = 0) :
    B ∈ bubbleSet m A a ∪ bubbleSet m A b := by
  obtain ⟨U, rfl⟩ := conj_diagMat_of_mem_minpolyClass hab hm hA
  let B' := ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * B *
    (U : Matrix (Fin 2) (Fin 2) F)
  have hB' : B' ∈ minpolyClass F m := by
    rw [mem_minpolyClass_iff]
    simpa [B', inv_inv] using (minpoly_conj U⁻¹ B).trans (mem_minpolyClass_iff.mp hB)
  have hconjB : (U : Matrix (Fin 2) (Fin 2) F) * B' *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = B := by
    have hU : (U : Matrix (Fin 2) (Fin 2) F) *
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := U.mul_inv
    simp only [B', mul_assoc, hU, mul_one]
    rw [← mul_assoc, hU, one_mul]
  have hdet' : (B' - !![a, 0; 0, b]).det = 0 := by
    have h2 : ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
        (U : Matrix (Fin 2) (Fin 2) F) = 1 := U.inv_mul
    have hconj_sub : B' - !![a, 0; 0, b] =
        ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
          (B - (U : Matrix (Fin 2) (Fin 2) F) * !![a, 0; 0, b] *
            ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
          (U : Matrix (Fin 2) (Fin 2) F) := by
      rw [mul_sub, sub_mul]
      congr 1
      calc
        !![a, 0; 0, b] = 1 * !![a, 0; 0, b] * 1 := by rw [one_mul, mul_one]
        _ = (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              (U : Matrix (Fin 2) (Fin 2) F)) * !![a, 0; 0, b] *
              (((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
                (U : Matrix (Fin 2) (Fin 2) F)) := by rw [h2]
        _ = ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) *
              ((U : Matrix (Fin 2) (Fin 2) F) * !![a, 0; 0, b] *
                ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) *
              (U : Matrix (Fin 2) (Fin 2) F) := by simp only [mul_assoc]
    rw [hconj_sub, Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul]
  obtain ⟨ht, hd⟩ := trace_and_det_eq_of_mem_minpolyClass (hm ▸ sqd_poly_natDegree a b) hB'
  have htr : B' 0 0 + B' 1 1 = a + b := by
    rw [← show B'.trace = B' 0 0 + B' 1 1 from by simp [Matrix.trace, Fin.sum_univ_two], ht, hm]
    simp [coeff_X, coeff_C, mul_sub, sub_mul, coeff_mul_X]
    ring
  have hdt : B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0 = a * b := by
    rw [← Matrix.det_fin_two, hd, hm]
    simp [sub_mul, mul_sub, coeff_C, coeff_X]
  have hdet_eq : (B' 0 0 - a) * (B' 1 1 - b) - B' 0 1 * B' 1 0 = 0 := by
    simpa [Matrix.det_fin_two, Matrix.sub_apply] using hdet'
  have hprod : (B' 0 0 - a) * (a - b) = 0 := by linear_combination hdet_eq - hdt + a * htr
  have h00 : B' 0 0 = a :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hab))
  have h11 : B' 1 1 = b := by linear_combination htr - h00
  have h010 : B' 0 1 * B' 1 0 = 0 := by rw [h00, h11] at hdt; linear_combination -hdt
  rw [← hconjB, Set.mem_union, bubbleSet_conj, bubbleSet_conj, Set.mem_image, Set.mem_image]
  rcases mul_eq_zero.mp h010 with h01 | h10
  · left
    refine ⟨B', ?_, rfl⟩
    rw [bubbleSet_diagMat_fst hab hm]
    refine ⟨B' 1 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h11]
  · right
    refine ⟨B', ?_, rfl⟩
    rw [bubbleSet_diagMat_snd hab hm]
    refine ⟨B' 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

/-- Part 4 of `Lemma \ref{Bset lem}`: if `B ∈ B(A, a) \ {A}` and `C ∈ B(A, b) \ {A}`, then
`B - C` is invertible. -/
theorem isUnit_sub_of_mem_bubbleSet_sdiff {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {A B C : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ minpolyClass F m)
    (hB : B ∈ bubbleSet m A a \ {A}) (hC : C ∈ bubbleSet m A b \ {A}) :
    IsUnit (B - C) := by
  obtain ⟨U, rfl⟩ := conj_diagMat_of_mem_minpolyClass hab hm hA
  rw [bubbleSet_conj] at hB hC
  obtain ⟨⟨B', hB'mem, rfl⟩, hBne⟩ := hB
  obtain ⟨⟨C', hC'mem, rfl⟩, hCne⟩ := hC
  rw [bubbleSet_diagMat_fst hab hm] at hB'mem
  rw [bubbleSet_diagMat_snd hab hm] at hC'mem
  obtain ⟨c, rfl⟩ := hB'mem
  obtain ⟨d, rfl⟩ := hC'mem
  have hc0 : c ≠ 0 := fun hc => hBne (by subst hc; simp)
  have hd0 : d ≠ 0 := fun hd => hCne (by subst hd; simp)
  have hsub : (U : Matrix (Fin 2) (Fin 2) F) * !![a, 0; c, b] *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
      (U : Matrix (Fin 2) (Fin 2) F) * !![a, d; 0, b] *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (U : Matrix (Fin 2) (Fin 2) F) * (!![a, 0; c, b] - !![a, d; 0, b]) *
      ((U⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
    simp only [mul_sub, sub_mul]
  rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul]
  refine IsUnit.mul (IsUnit.mul ?_ ?_) ?_
  · rw [← Matrix.isUnit_iff_isUnit_det]
    exact U.isUnit
  · have hdet : (!![a, 0; c, b] - !![a, d; 0, b]).det = d * c := by
      simp [Matrix.det_fin_two]
    rw [hdet]
    exact (mul_ne_zero hd0 hc0).isUnit
  · rw [← Matrix.isUnit_iff_isUnit_det]
    exact U⁻¹.isUnit

/-- Part 5a of `Lemma \ref{Bset lem}`: distinct `B`-sets `B(-, r)` (`r ∈ {a, b}`) are disjoint. -/
theorem bubbleSet_image_pairwiseDisjoint {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b) :
    ((fun A => bubbleSet m A r) '' minpolyClass F m).PairwiseDisjoint id := by
  rintro S₁ ⟨A₁, hA₁, rfl⟩ S₂ ⟨A₂, hA₂, rfl⟩ hne
  change Disjoint (bubbleSet m A₁ r) (bubbleSet m A₂ r)
  rw [Set.disjoint_left]
  intro C hC₁ hC₂
  rw [bubbleSet_eq_setOf_lModule_eq hm hr hA₁] at hC₁
  rw [bubbleSet_eq_setOf_lModule_eq hm hr hA₂] at hC₂
  have hLeq : lModule {A₁} r = lModule {A₂} r := hC₁.2.symm.trans hC₂.2
  exact hne ((bubbleSet_eq_iff hm hr hA₁ hA₂).mpr hLeq)

/-- Part 5b of `Lemma \ref{Bset lem}`: the `B`-sets `B(-, r)` (`r ∈ {a, b}`) cover `C(m)`. -/
theorem sUnion_bubbleSet_image {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b) :
    ⋃₀ ((fun A => bubbleSet m A r) '' minpolyClass F m) = minpolyClass F m := by
  ext A
  simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨B, _, hAB⟩
    exact bubbleSet_subset_minpolyClass m B r hAB
  · intro hA
    refine ⟨A, hA, ?_⟩
    exact hr.elim (fun h => h ▸ (self_mem_bubbleSet hm hA).1)
      (fun h => h ▸ (self_mem_bubbleSet hm hA).2)

/-- Part 5c of `Lemma \ref{Bset lem}`: over `F_q`, there are `q + 1` distinct `B`-sets `B(-, r)`
for `r ∈ {a, b}`. -/
theorem ncard_bubbleSet_image [Fintype F] {m : F[X]} {a b r : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) (hr : r = a ∨ r = b) :
    ((fun A => bubbleSet m A r) '' minpolyClass F m).ncard = Fintype.card F + 1 := by
  classical
  let Bub := (fun A => bubbleSet m A r) '' minpolyClass F m
  let f : (Σ S : ↑Bub, ↑S.1) → ↑(minpolyClass F m) :=
    fun ⟨S, A, hA⟩ => ⟨A, by
      obtain ⟨B, _, hBS⟩ := S.2
      rw [← hBS] at hA
      exact bubbleSet_subset_minpolyClass m B r hA⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨S₁, A₁, h₁⟩ ⟨S₂, A₂, h₂⟩ heq
      have hA : A₁ = A₂ := congrArg Subtype.val heq
      subst hA
      have hS : S₁ = S₂ := by
        apply Subtype.ext
        by_contra hne
        exact (bubbleSet_image_pairwiseDisjoint hm hr S₁.2 S₂.2 hne).notMem_of_mem_left h₁ h₂
      subst hS
      rfl
    · rintro ⟨A, hA⟩
      have hAu : A ∈ ⋃₀ Bub := (sUnion_bubbleSet_image hm hr).symm ▸ hA
      obtain ⟨S, hSBub, hAS⟩ := Set.mem_sUnion.mp hAu
      exact ⟨⟨⟨S, hSBub⟩, A, hAS⟩, rfl⟩
  have hcard := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Nat.card_sigma, Nat.card_coe_set_eq] at hcard
  have hterm : ∀ S : ↑Bub, Nat.card ↑S.1 = Fintype.card F := fun S => by
    obtain ⟨A, hA, hS⟩ := S.2
    rw [← hS, Nat.card_coe_set_eq]
    exact ncard_bubbleSet hab hm hr hA
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
  have hsqd := ncard_minpolyClass_isSQD (isSQD_iff.mpr ⟨a, b, hab, hm⟩)
  rw [hsqd] at hcard
  have heq : Bub.ncard * Fintype.card F = (Fintype.card F + 1) * Fintype.card F := by
    rw [Nat.card_eq_fintype_card] at hcard
    rw [hcard]
    ring
  exact Nat.mul_right_cancel Fintype.card_pos heq

end BsetLem

section BsetProp

variable {F : Type*} [Field F] [Finite F]

/-- Part 1 of `Proposition \ref{Bset prop}`: every nonempty subset of a `B`-set `B(A, r)` is
noncore. -/
theorem not_isCore_of_subset_bubbleSet {m : F[X]} {a b r : F}
    (hm : m = (X - C a) * (X - C b)) {A : Matrix (Fin 2) (Fin 2) F}
    (hA : A ∈ minpolyClass F m) (hr : r = a ∨ r = b)
    {S : Set (Matrix (Fin 2) (Fin 2) F)} (hS : S ⊆ bubbleSet m A r) (hne : S.Nonempty) :
    ¬ IsCore S := by
  have hAt := isAtom_lModule_singleton hm hr hA
  obtain ⟨α, hα, hα0⟩ := (Submodule.ne_bot_iff _).mp hAt.1
  have hSm : S ⊆ minpolyClass F m := hS.trans (bubbleSet_subset_minpolyClass m A r)
  have hmon : m.Monic := hm ▸ sqd_poly_monic a b
  have hdeg : m.natDegree = 2 := hm ▸ sqd_poly_natDegree a b
  rw [not_isCore_iff_exists_natDegree_eq_one hmon hdeg hSm hne]
  refine ⟨C α * (X - C (Matrix.scalar (Fin 2) r)), ?_, ?_⟩
  · rw [← mem_lModule_iff_nullIdeal, mem_lModule_iff]
    intro B hBS
    have hB := hS hBS
    rw [bubbleSet_eq_setOf_lModule_eq hm hr hA] at hB
    exact (mem_lModule_iff.mp (hB.2.symm ▸ hα)) B rfl
  · have heq : C α * (X - C (Matrix.scalar (Fin 2) r)) =
        scalarPoly (Fin 2) (X - C r) * C α := by
      rw [← scalarPoly_C (n := Fin 2) r, ← scalarPoly_X (n := Fin 2), ← scalarPoly_sub]
      exact (commute_scalarPoly (Fin 2) (X - C r) (C α)).eq.symm
    rw [heq, (scalarPoly_monic (Fin 2) (monic_X_sub_C r)).natDegree_mul' (C_ne_zero.mpr hα0),
      scalarPoly_natDegree, natDegree_X_sub_C, natDegree_C]

/-- Part 2 of `Proposition \ref{Bset prop}`: if `S ⊆ C((X - a)(X - b))` is noncore and `A ∈ S`,
then `S ⊆ B(A, a)` or `S ⊆ B(A, b)`. -/
theorem subset_bubbleSet_or_of_not_isCore {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {S : Set (Matrix (Fin 2) (Fin 2) F)}
    (hS : S ⊆ minpolyClass F m) (hnc : ¬ IsCore S) {A : Matrix (Fin 2) (Fin 2) F} (hA : A ∈ S) :
    S ⊆ bubbleSet m A a ∨ S ⊆ bubbleSet m A b := by
  have hsqd : IsSQD m := isSQD_iff.mpr ⟨a, b, hab, hm⟩
  have hsing : ∀ B ∈ S, ∀ C ∈ S, ¬ IsUnit (B - C) := by
    have h := (isCore_iff_exists_isUnit_sub_of_isSQR_or_isSQD (.inr hsqd) hS ⟨A, hA⟩).not
    push Not at h
    exact h.mp hnc
  have hunion : S ⊆ bubbleSet m A a ∪ bubbleSet m A b := by
    intro B hB
    have hdet : (B - A).det = 0 := by
      have hnu := hsing B hB A hA
      rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] at hnu
    exact mem_bubbleSet_union_of_det_sub_eq_zero hab hm (hS hA) (hS hB) hdet
  by_contra! hnot
  obtain ⟨hnotA, hnotB⟩ := hnot
  rw [Set.not_subset] at hnotA hnotB
  obtain ⟨C, hCS, hCnA⟩ := hnotA
  obtain ⟨B, hBS, hBnB⟩ := hnotB
  have hCB : C ∈ bubbleSet m A b \ {A} := by
    refine ⟨(hunion hCS).resolve_left hCnA, ?_⟩
    rintro rfl
    exact hCnA (self_mem_bubbleSet hm (hS hA)).1
  have hBA : B ∈ bubbleSet m A a \ {A} := by
    refine ⟨(hunion hBS).resolve_right hBnB, ?_⟩
    rintro rfl
    exact hBnB (self_mem_bubbleSet hm (hS hA)).2
  exact hsing B hBS C hCS (isUnit_sub_of_mem_bubbleSet_sdiff hab hm (hS hA) hBA hCB)

/-- Part 3 of `Proposition \ref{Bset prop}`: a nonempty subset `S ⊆ C((X - a)(X - b))` is
noncore iff for every `A ∈ S`, `S ⊆ B(A, a)` or `S ⊆ B(A, b)`. -/
theorem not_isCore_iff_forall_subset_bubbleSet {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {S : Set (Matrix (Fin 2) (Fin 2) F)}
    (hS : S ⊆ minpolyClass F m) (hne : S.Nonempty) :
    ¬ IsCore S ↔ ∀ A ∈ S, S ⊆ bubbleSet m A a ∨ S ⊆ bubbleSet m A b := by
  refine ⟨fun hnc A hA => subset_bubbleSet_or_of_not_isCore hab hm hS hnc hA, fun h => ?_⟩
  obtain ⟨A, hA⟩ := hne
  rcases h A hA with ha | hb
  · exact not_isCore_of_subset_bubbleSet hm (hS hA) (.inl rfl) ha ⟨A, hA⟩
  · exact not_isCore_of_subset_bubbleSet hm (hS hA) (.inr rfl) hb ⟨A, hA⟩

/-- Part 4 of `Proposition \ref{Bset prop}`: if `S ⊆ C((X - a)(X - b))` is noncore with
`2 ≤ |S|`, then for every `A ∈ S`, `S ⊆ B(A, a)` and `S ⊆ B(A, b)` are mutually exclusive. -/
theorem subset_bubbleSet_xor_of_not_isCore {m : F[X]} {a b : F} (hab : a ≠ b)
    (hm : m = (X - C a) * (X - C b)) {S : Set (Matrix (Fin 2) (Fin 2) F)}
    (hS : S ⊆ minpolyClass F m) (hnc : ¬ IsCore S) (hcard : 2 ≤ S.ncard) :
    ∀ A ∈ S, Xor (S ⊆ bubbleSet m A a) (S ⊆ bubbleSet m A b) := by
  intro A hA
  have hnotBoth : ¬ (S ⊆ bubbleSet m A a ∧ S ⊆ bubbleSet m A b) := by
    rintro ⟨ha, hb⟩
    have hsub : S ⊆ {A} := by
      rw [← bubbleSet_inter_eq_singleton hab hm (hS hA)]
      exact Set.subset_inter ha hb
    have hle : S.ncard ≤ 1 := by
      simpa using Set.ncard_le_ncard hsub (Set.toFinite {A})
    omega
  rcases subset_bubbleSet_or_of_not_isCore hab hm hS hnc hA with ha | hb
  · exact .inl ⟨ha, fun hb => hnotBoth ⟨ha, hb⟩⟩
  · exact .inr ⟨hb, fun ha => hnotBoth ⟨ha, hb⟩⟩

end BsetProp

end Papers.arxiv_2405_04106
