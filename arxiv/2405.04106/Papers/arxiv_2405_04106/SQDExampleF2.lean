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
public import Papers.arxiv_2405_04106.LModules
public import Papers.arxiv_2405_04106.SQD
public import Mathlib.Algebra.Field.ZMod

import Papers.arxiv_2405_04106.Similarity

/-!
# `B`-sets in `C(X(X + 1))` over `F_2` (`Example \ref{F_2 bubble set ex}`)

This module formalizes `Example \ref{F_2 bubble set ex}` and `Figure \ref{F_2 bubble figure}` from
`section-SQD.tex` and `figure-B-sets-F2.tex` of Rissner and Werner (`arXiv:2405.04106`), working
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.f2A1`, ..., `Papers.arxiv_2405_04106.f2A6`: the six matrices of
  `C(X(X + 1))` in `M_2(F_2)`.
* `Papers.arxiv_2405_04106.f2_matrices_nodup`, `Papers.arxiv_2405_04106.f2_sqd_class_eq`,
  `Papers.arxiv_2405_04106.f2_figure_lModules`,
  `Papers.arxiv_2405_04106.f2_figure_bubbles`,
  `Papers.arxiv_2405_04106.f2_bubble_sizes_and_inter`,
  `Papers.arxiv_2405_04106.f2_unique_bubbles`, and
  `Papers.arxiv_2405_04106.f2_sqd_noncore_count`: explicit verification of `C(X(X + 1))`, its
  `L`-modules, its `B`-sets, and its `12` noncore subsets.

## Source correspondence

* `section-SQD.tex:158-203`, `figure-B-sets-F2.tex:1-56`: `Example \ref{F_2 bubble set ex}` and
  `Figure \ref{F_2 bubble figure}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

open Matrix Polynomial

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section F2Example

/-- First matrix `A₁ = !![0, 0; 0, 1]` of `Example \ref{F_2 bubble set ex}`. -/
def f2A1 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 0, 1]

/-- Second matrix `A₂ = !![0, 1; 0, 1]` of `Example \ref{F_2 bubble set ex}`. -/
def f2A2 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 0, 1]

/-- Third matrix `A₃ = !![0, 0; 1, 1]` of `Example \ref{F_2 bubble set ex}`. -/
def f2A3 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 0; 1, 1]

/-- Fourth matrix `A₄ = !![1, 0; 0, 0]` of `Example \ref{F_2 bubble set ex}`. -/
def f2A4 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 0, 0]

/-- Fifth matrix `A₅ = !![1, 1; 0, 0]` of `Example \ref{F_2 bubble set ex}`. -/
def f2A5 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 0]

/-- Sixth matrix `A₆ = !![1, 0; 1, 0]` of `Example \ref{F_2 bubble set ex}`. -/
def f2A6 : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 0; 1, 0]

theorem f2A1_def : f2A1 = !![0, 0; 0, 1] := by rw [f2A1]
theorem f2A2_def : f2A2 = !![0, 1; 0, 1] := by rw [f2A2]
theorem f2A3_def : f2A3 = !![0, 0; 1, 1] := by rw [f2A3]
theorem f2A4_def : f2A4 = !![1, 0; 0, 0] := by rw [f2A4]
theorem f2A5_def : f2A5 = !![1, 1; 0, 0] := by rw [f2A5]
theorem f2A6_def : f2A6 = !![1, 0; 1, 0] := by rw [f2A6]

private lemma f2_sqd_poly_eq :
    (X : (ZMod 2)[X]) * (X + 1) = (X - C 0) * (X - C 1) := by
  have h1 : (1 : (ZMod 2)[X]) = -1 := by
    ext k
    rcases k with _ | k <;> simp
  rw [C_0, sub_zero, C_1, sub_eq_add_neg, ← h1]

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact .inl rfl
  · exact .inr rfl

private lemma f2_mat_ne_of_entry {A B : Matrix (Fin 2) (Fin 2) (ZMod 2)} (i j : Fin 2)
    (h : A i j ≠ B i j) : A ≠ B :=
  fun hab => h (congrFun₂ hab i j)

/-- The six matrices `A₁, ..., A₆` are pairwise distinct. -/
theorem f2_matrices_nodup :
    ([f2A1, f2A2, f2A3, f2A4, f2A5, f2A6] :
      List (Matrix (Fin 2) (Fin 2) (ZMod 2))).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true]
  refine ⟨⟨f2_mat_ne_of_entry 0 1 (by simp [f2A1, f2A2]),
      f2_mat_ne_of_entry 1 0 (by simp [f2A1, f2A3]),
      f2_mat_ne_of_entry 0 0 (by simp [f2A1, f2A4]),
      f2_mat_ne_of_entry 0 0 (by simp [f2A1, f2A5]),
      f2_mat_ne_of_entry 0 0 (by simp [f2A1, f2A6])⟩,
    ⟨f2_mat_ne_of_entry 0 1 (by simp [f2A2, f2A3]),
      f2_mat_ne_of_entry 0 0 (by simp [f2A2, f2A4]),
      f2_mat_ne_of_entry 0 0 (by simp [f2A2, f2A5]),
      f2_mat_ne_of_entry 0 0 (by simp [f2A2, f2A6])⟩,
    ⟨f2_mat_ne_of_entry 0 0 (by simp [f2A3, f2A4]),
      f2_mat_ne_of_entry 0 0 (by simp [f2A3, f2A5]),
      f2_mat_ne_of_entry 0 0 (by simp [f2A3, f2A6])⟩,
    ⟨f2_mat_ne_of_entry 0 1 (by simp [f2A4, f2A5]),
      f2_mat_ne_of_entry 1 0 (by simp [f2A4, f2A6])⟩,
    ⟨f2_mat_ne_of_entry 0 1 (by simp [f2A5, f2A6]), not_false⟩⟩

private lemma f2_sqd_mem_iff {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    A ∈ minpolyClass (ZMod 2) (X * (X + 1)) ↔ A.trace = 1 ∧ A.det = 0 := by
  have hdeg : ((X : (ZMod 2)[X]) * (X + 1)).natDegree = 2 := by
    rw [f2_sqd_poly_eq, natDegree_mul (monic_X_sub_C 0).ne_zero (monic_X_sub_C 1).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C]
  constructor
  · intro hA
    obtain ⟨ht, hd⟩ := trace_and_det_eq_of_mem_minpolyClass hdeg hA
    have hmul : (X : (ZMod 2)[X]) * (X + 1) = X ^ 2 + X := by ring
    rw [hmul, coeff_add, coeff_X_pow, coeff_X] at ht hd
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, zero_add, OfNat.zero_ne_ofNat] at ht hd
    have hneg : -(1 : ZMod 2) = 1 := by decide
    exact ⟨ht.trans hneg, hd⟩
  · rintro ⟨ht, hd⟩
    have hns : A ∉ Set.range (Matrix.scalar (Fin 2)) := by
      rintro ⟨c, rfl⟩
      have h0 : (Matrix.scalar (Fin 2) c).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.scalar_apply,
          Matrix.diagonal_apply, ↓reduceIte]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [← two_mul, h2, zero_mul]
      rw [h0] at ht
      exact zero_ne_one ht
    rw [mem_minpolyClass_iff, minpoly_eq_charpoly_of_notMem_range_scalar hns,
      Matrix.charpoly_fin_two, ht, hd, map_one, map_zero, add_zero, one_mul, sub_eq_add_neg]
    have hneg : -(X : (ZMod 2)[X]) = X := by
      ext k
      simp only [coeff_neg]
      rcases zmod_two_eq_zero_or_one (X.coeff k) with hk | hk <;> rw [hk] <;> decide
    rw [hneg]
    ring

/-- The SQD minimal polynomial class `C(X(X + 1))` in `M_2(F_2)` consists of the six matrices
`f2A1, ..., f2A6` (`Example \ref{F_2 bubble set ex}`). -/
theorem f2_sqd_class_eq :
    minpolyClass (ZMod 2) (X * (X + 1)) = {f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} := by
  ext A
  simp only [f2_sqd_mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ht, hd⟩
    have htr : A 0 0 + A 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using ht
    have hdt : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by simpa [Matrix.det_fin_two] using hd
    have hdiag : (A 0 0 = 0 ∧ A 1 1 = 1) ∨ (A 0 0 = 1 ∧ A 1 1 = 0) := by
      rcases zmod_two_eq_zero_or_one (A 0 0) with h00 | h00 <;>
        rcases zmod_two_eq_zero_or_one (A 1 1) with h11 | h11
      · simp [h00, h11] at htr
      · exact .inl ⟨h00, h11⟩
      · exact .inr ⟨h00, h11⟩
      · exfalso; rw [h00, h11] at htr; exact absurd htr (by decide)
    have hoff : A 0 1 = 0 ∨ A 1 0 = 0 := by
      rcases hdiag with ⟨h00, h11⟩ | ⟨h00, h11⟩ <;>
        rw [h00, h11] at hdt <;>
        simp only [zero_mul, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hdt <;>
        exact hdt
    have hmake : ∀ a b c d : ZMod 2,
        A 0 0 = a → A 0 1 = b → A 1 0 = c → A 1 1 = d → A = !![a, b; c, d] := by
      rintro a b c d rfl rfl rfl rfl
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rcases hdiag with ⟨h00, h11⟩ | ⟨h00, h11⟩
    · rcases hoff with h01 | h10
      · rcases zmod_two_eq_zero_or_one (A 1 0) with h10 | h10
        · exact .inl ((hmake 0 0 0 1 h00 h01 h10 h11).trans f2A1_def.symm)
        · exact .inr (.inr (.inl ((hmake 0 0 1 1 h00 h01 h10 h11).trans f2A3_def.symm)))
      · rcases zmod_two_eq_zero_or_one (A 0 1) with h01 | h01
        · exact .inl ((hmake 0 0 0 1 h00 h01 h10 h11).trans f2A1_def.symm)
        · exact .inr (.inl ((hmake 0 1 0 1 h00 h01 h10 h11).trans f2A2_def.symm))
    · rcases hoff with h01 | h10
      · rcases zmod_two_eq_zero_or_one (A 1 0) with h10 | h10
        · exact .inr (.inr (.inr (.inl ((hmake 1 0 0 0 h00 h01 h10 h11).trans f2A4_def.symm))))
        · exact .inr (.inr (.inr (.inr (.inr
            ((hmake 1 0 1 0 h00 h01 h10 h11).trans f2A6_def.symm)))))
      · rcases zmod_two_eq_zero_or_one (A 0 1) with h01 | h01
        · exact .inr (.inr (.inr (.inl ((hmake 1 0 0 0 h00 h01 h10 h11).trans f2A4_def.symm))))
        · exact .inr (.inr (.inr (.inr (.inl
            ((hmake 1 1 0 0 h00 h01 h10 h11).trans f2A5_def.symm)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by simp [f2A1, Matrix.trace], by simp [f2A1, Matrix.det_fin_two]⟩
    · exact ⟨by simp [f2A2, Matrix.trace], by simp [f2A2, Matrix.det_fin_two]⟩
    · exact ⟨by simp [f2A3, Matrix.trace], by simp [f2A3, Matrix.det_fin_two]⟩
    · exact ⟨by simp [f2A4, Matrix.trace], by simp [f2A4, Matrix.det_fin_two]⟩
    · exact ⟨by simp [f2A5, Matrix.trace], by simp [f2A5, Matrix.det_fin_two]⟩
    · exact ⟨by simp [f2A6, Matrix.trace], by simp [f2A6, Matrix.det_fin_two]⟩

private lemma lModule_singleton_eq_lModuleVec_of_vecMul
    {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} (hA : A ∈ minpolyClass (ZMod 2) (X * (X + 1)))
    {r : ZMod 2} {v : Fin 2 → ZMod 2} (hv : v ≠ 0) (hvm : v ᵥ* (A - r • 1) = 0) :
    lModule {A} r = lModuleVec v := by
  have hAtL : IsAtom (lModule {A} r) :=
    isAtom_lModule_singleton f2_sqd_poly_eq (zmod_two_eq_zero_or_one r) hA
  have hAtV : IsAtom (lModuleVec v) := isAtom_lModuleVec hv
  have hle : lModuleVec v ≤ lModule {A} r := by
    intro α hα
    rw [mem_lModuleVec_iff] at hα
    rw [mem_lModule_iff]
    intro B hB
    rw [Set.mem_singleton_iff.mp hB]
    ext i j
    obtain ⟨y, hy⟩ := hα i
    have h0 := congrFun hvm j
    have hy0 := congrFun hy 0
    have hy1 := congrFun hy 1
    simp only [Pi.smul_apply, smul_eq_mul] at hy0 hy1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
    rw [hy0, hy1]
    linear_combination y * h0
  exact ((hAtL.le_iff.mp hle).resolve_left hAtV.1).symm

private lemma vec_nonzero_10 : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := fun h =>
  one_ne_zero (α := ZMod 2) (by simpa using congrFun h 0)

private lemma vec_nonzero_01 : (![0, 1] : Fin 2 → ZMod 2) ≠ 0 := fun h =>
  one_ne_zero (α := ZMod 2) (by simpa using congrFun h 1)

private lemma vec_nonzero_11 : (![1, 1] : Fin 2 → ZMod 2) ≠ 0 := fun h =>
  one_ne_zero (α := ZMod 2) (by simpa using congrFun h 0)

/-- The 12 singleton `L`-modules occurring in `Figure \ref{F_2 bubble figure}`. -/
theorem f2_figure_lModules :
    (lModule {f2A1} 0 = lModuleVec ![1, 0] ∧ lModule {f2A1} 1 = lModuleVec ![0, 1]) ∧
    (lModule {f2A2} 0 = lModuleVec ![1, 1] ∧ lModule {f2A2} 1 = lModuleVec ![0, 1]) ∧
    (lModule {f2A3} 0 = lModuleVec ![1, 0] ∧ lModule {f2A3} 1 = lModuleVec ![1, 1]) ∧
    (lModule {f2A4} 0 = lModuleVec ![0, 1] ∧ lModule {f2A4} 1 = lModuleVec ![1, 0]) ∧
    (lModule {f2A5} 0 = lModuleVec ![0, 1] ∧ lModule {f2A5} 1 = lModuleVec ![1, 1]) ∧
    (lModule {f2A6} 0 = lModuleVec ![1, 1] ∧ lModule {f2A6} 1 = lModuleVec ![1, 0]) := by
  have hm1 : f2A1 ∈ minpolyClass (ZMod 2) (X * (X + 1)) := by rw [f2_sqd_class_eq]; simp
  have hm2 : f2A2 ∈ minpolyClass (ZMod 2) (X * (X + 1)) := by rw [f2_sqd_class_eq]; simp
  have hm3 : f2A3 ∈ minpolyClass (ZMod 2) (X * (X + 1)) := by rw [f2_sqd_class_eq]; simp
  have hm4 : f2A4 ∈ minpolyClass (ZMod 2) (X * (X + 1)) := by rw [f2_sqd_class_eq]; simp
  have hm5 : f2A5 ∈ minpolyClass (ZMod 2) (X * (X + 1)) := by rw [f2_sqd_class_eq]; simp
  have hm6 : f2A6 ∈ minpolyClass (ZMod 2) (X * (X + 1)) := by rw [f2_sqd_class_eq]; simp
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  refine ⟨⟨lModule_singleton_eq_lModuleVec_of_vecMul hm1 vec_nonzero_10 ?_,
      lModule_singleton_eq_lModuleVec_of_vecMul hm1 vec_nonzero_01 ?_⟩,
    ⟨lModule_singleton_eq_lModuleVec_of_vecMul hm2 vec_nonzero_11 ?_,
      lModule_singleton_eq_lModuleVec_of_vecMul hm2 vec_nonzero_01 ?_⟩,
    ⟨lModule_singleton_eq_lModuleVec_of_vecMul hm3 vec_nonzero_10 ?_,
      lModule_singleton_eq_lModuleVec_of_vecMul hm3 vec_nonzero_11 ?_⟩,
    ⟨lModule_singleton_eq_lModuleVec_of_vecMul hm4 vec_nonzero_01 ?_,
      lModule_singleton_eq_lModuleVec_of_vecMul hm4 vec_nonzero_10 ?_⟩,
    ⟨lModule_singleton_eq_lModuleVec_of_vecMul hm5 vec_nonzero_01 ?_,
      lModule_singleton_eq_lModuleVec_of_vecMul hm5 vec_nonzero_11 ?_⟩,
    ⟨lModule_singleton_eq_lModuleVec_of_vecMul hm6 vec_nonzero_11 ?_,
      lModule_singleton_eq_lModuleVec_of_vecMul hm6 vec_nonzero_10 ?_⟩⟩
  · ext j; fin_cases j <;> simp [f2A1, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [f2A1, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [f2A2, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h2]
  · ext j; fin_cases j <;> simp [f2A2, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [f2A3, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [f2A3, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h2]
  · ext j; fin_cases j <;> simp [f2A4, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [f2A4, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [f2A5, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext j; fin_cases j <;> simp [f2A5, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h2]
  · ext j; fin_cases j <;> simp [f2A6, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h2]
  · ext j; fin_cases j <;> simp [f2A6, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma f2_lModuleVec_10_ne_11 :
    lModuleVec (![1, 0] : Fin 2 → ZMod 2) ≠ lModuleVec ![1, 1] :=
  fun h => zero_ne_one (lModuleVec_e0_add_injective h)

private lemma f2_lModuleVec_01_ne_10 :
    lModuleVec (![0, 1] : Fin 2 → ZMod 2) ≠ lModuleVec ![1, 0] :=
  lModuleVec_e1_ne_e0_add 0

private lemma f2_lModuleVec_01_ne_11 :
    lModuleVec (![0, 1] : Fin 2 → ZMod 2) ≠ lModuleVec ![1, 1] :=
  lModuleVec_e1_ne_e0_add 1

private lemma f2_bubbleSet_zero_eq_of_mem {A C : Matrix (Fin 2) (Fin 2) (ZMod 2)}
    (hA : A ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _))
    (hC : C ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _))
    (hCA : lModule {C} 0 = lModule {A} 0)
    (honly : ∀ B ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _),
      lModule {B} 0 = lModule {A} 0 → B = A ∨ B = C) :
    bubbleSet (X * (X + 1)) A 0 = {A, C} := by
  have hAm : A ∈ minpolyClass (ZMod 2) (X * (X + 1)) := f2_sqd_class_eq ▸ hA
  rw [bubbleSet_eq_setOf_lModule_eq f2_sqd_poly_eq (.inl rfl) hAm, f2_sqd_class_eq]
  ext B
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hB, hLB⟩ => honly B hB hLB, fun h => by
    rcases h with rfl | rfl
    · exact ⟨hA, rfl⟩
    · exact ⟨hC, hCA⟩⟩

private lemma f2_bubbleSet_one_eq_of_mem {A C : Matrix (Fin 2) (Fin 2) (ZMod 2)}
    (hA : A ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _))
    (hC : C ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _))
    (hCA : lModule {C} 1 = lModule {A} 1)
    (honly : ∀ B ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _),
      lModule {B} 1 = lModule {A} 1 → B = A ∨ B = C) :
    bubbleSet (X * (X + 1)) A 1 = {A, C} := by
  have hAm : A ∈ minpolyClass (ZMod 2) (X * (X + 1)) := f2_sqd_class_eq ▸ hA
  rw [bubbleSet_eq_setOf_lModule_eq f2_sqd_poly_eq (.inr rfl) hAm, f2_sqd_class_eq]
  ext B
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hB, hLB⟩ => honly B hB hLB, fun h => by
    rcases h with rfl | rfl
    · exact ⟨hA, rfl⟩
    · exact ⟨hC, hCA⟩⟩

/-- The 12 `B`-sets `B(A_i, 0)` and `B(A_i, 1)` from `Figure \ref{F_2 bubble figure}`. -/
theorem f2_figure_bubbles :
    (bubbleSet (X * (X + 1)) f2A1 0 = {f2A1, f2A3} ∧
      bubbleSet (X * (X + 1)) f2A1 1 = {f2A1, f2A2}) ∧
    (bubbleSet (X * (X + 1)) f2A2 0 = {f2A2, f2A6} ∧
      bubbleSet (X * (X + 1)) f2A2 1 = {f2A2, f2A1}) ∧
    (bubbleSet (X * (X + 1)) f2A3 0 = {f2A3, f2A1} ∧
      bubbleSet (X * (X + 1)) f2A3 1 = {f2A3, f2A5}) ∧
    (bubbleSet (X * (X + 1)) f2A4 0 = {f2A4, f2A5} ∧
      bubbleSet (X * (X + 1)) f2A4 1 = {f2A4, f2A6}) ∧
    (bubbleSet (X * (X + 1)) f2A5 0 = {f2A5, f2A4} ∧
      bubbleSet (X * (X + 1)) f2A5 1 = {f2A5, f2A3}) ∧
    (bubbleSet (X * (X + 1)) f2A6 0 = {f2A6, f2A2} ∧
      bubbleSet (X * (X + 1)) f2A6 1 = {f2A6, f2A4}) := by
  obtain ⟨⟨h10, h11⟩, ⟨h20, h21⟩, ⟨h30, h31⟩, ⟨h40, h41⟩, ⟨h50, h51⟩, ⟨h60, h61⟩⟩ :=
    f2_figure_lModules
  have h10' : ∀ {B}, B ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _) →
      lModule {B} 0 = lModuleVec ![1, 0] → B = f2A1 ∨ B = f2A3 := by
    rintro B (rfl | rfl | rfl | rfl | rfl | rfl) h
    · exact .inl rfl
    · exact absurd (h20.symm.trans h) f2_lModuleVec_10_ne_11.symm
    · exact .inr rfl
    · exact absurd (h40.symm.trans h) f2_lModuleVec_01_ne_10
    · exact absurd (h50.symm.trans h) f2_lModuleVec_01_ne_10
    · exact absurd (h60.symm.trans h) f2_lModuleVec_10_ne_11.symm
  have h11' : ∀ {B}, B ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _) →
      lModule {B} 0 = lModuleVec ![1, 1] → B = f2A2 ∨ B = f2A6 := by
    rintro B (rfl | rfl | rfl | rfl | rfl | rfl) h
    · exact absurd (h10.symm.trans h) f2_lModuleVec_10_ne_11
    · exact .inl rfl
    · exact absurd (h30.symm.trans h) f2_lModuleVec_10_ne_11
    · exact absurd (h40.symm.trans h) f2_lModuleVec_01_ne_11
    · exact absurd (h50.symm.trans h) f2_lModuleVec_01_ne_11
    · exact .inr rfl
  have h01' : ∀ {B}, B ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _) →
      lModule {B} 0 = lModuleVec ![0, 1] → B = f2A4 ∨ B = f2A5 := by
    rintro B (rfl | rfl | rfl | rfl | rfl | rfl) h
    · exact absurd (h10.symm.trans h) f2_lModuleVec_01_ne_10.symm
    · exact absurd (h20.symm.trans h) f2_lModuleVec_01_ne_11.symm
    · exact absurd (h30.symm.trans h) f2_lModuleVec_01_ne_10.symm
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (h60.symm.trans h) f2_lModuleVec_01_ne_11.symm
  have k01' : ∀ {B}, B ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _) →
      lModule {B} 1 = lModuleVec ![0, 1] → B = f2A1 ∨ B = f2A2 := by
    rintro B (rfl | rfl | rfl | rfl | rfl | rfl) h
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd (h31.symm.trans h) f2_lModuleVec_01_ne_11.symm
    · exact absurd (h41.symm.trans h) f2_lModuleVec_01_ne_10.symm
    · exact absurd (h51.symm.trans h) f2_lModuleVec_01_ne_11.symm
    · exact absurd (h61.symm.trans h) f2_lModuleVec_01_ne_10.symm
  have k11' : ∀ {B}, B ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _) →
      lModule {B} 1 = lModuleVec ![1, 1] → B = f2A3 ∨ B = f2A5 := by
    rintro B (rfl | rfl | rfl | rfl | rfl | rfl) h
    · exact absurd (h11.symm.trans h) f2_lModuleVec_01_ne_11
    · exact absurd (h21.symm.trans h) f2_lModuleVec_01_ne_11
    · exact .inl rfl
    · exact absurd (h41.symm.trans h) f2_lModuleVec_10_ne_11
    · exact .inr rfl
    · exact absurd (h61.symm.trans h) f2_lModuleVec_10_ne_11
  have k10' : ∀ {B}, B ∈ ({f2A1, f2A2, f2A3, f2A4, f2A5, f2A6} : Set _) →
      lModule {B} 1 = lModuleVec ![1, 0] → B = f2A4 ∨ B = f2A6 := by
    rintro B (rfl | rfl | rfl | rfl | rfl | rfl) h
    · exact absurd (h11.symm.trans h) f2_lModuleVec_01_ne_10
    · exact absurd (h21.symm.trans h) f2_lModuleVec_01_ne_10
    · exact absurd (h31.symm.trans h) f2_lModuleVec_10_ne_11.symm
    · exact .inl rfl
    · exact absurd (h51.symm.trans h) f2_lModuleVec_10_ne_11.symm
    · exact .inr rfl
  refine ⟨⟨f2_bubbleSet_zero_eq_of_mem (by simp) (by simp) (h30.trans h10.symm)
        (fun B hB h => h10' hB (h.trans h10)),
      f2_bubbleSet_one_eq_of_mem (by simp) (by simp) (h21.trans h11.symm)
        (fun B hB h => k01' hB (h.trans h11))⟩,
    ⟨f2_bubbleSet_zero_eq_of_mem (by simp) (by simp) (h60.trans h20.symm)
        (fun B hB h => h11' hB (h.trans h20)),
      f2_bubbleSet_one_eq_of_mem (by simp) (by simp) (h11.trans h21.symm)
        (fun B hB h => (k01' hB (h.trans h21)).symm)⟩,
    ⟨f2_bubbleSet_zero_eq_of_mem (by simp) (by simp) (h10.trans h30.symm)
        (fun B hB h => (h10' hB (h.trans h30)).symm),
      f2_bubbleSet_one_eq_of_mem (by simp) (by simp) (h51.trans h31.symm)
        (fun B hB h => k11' hB (h.trans h31))⟩,
    ⟨f2_bubbleSet_zero_eq_of_mem (by simp) (by simp) (h50.trans h40.symm)
        (fun B hB h => h01' hB (h.trans h40)),
      f2_bubbleSet_one_eq_of_mem (by simp) (by simp) (h61.trans h41.symm)
        (fun B hB h => k10' hB (h.trans h41))⟩,
    ⟨f2_bubbleSet_zero_eq_of_mem (by simp) (by simp) (h40.trans h50.symm)
        (fun B hB h => (h01' hB (h.trans h50)).symm),
      f2_bubbleSet_one_eq_of_mem (by simp) (by simp) (h31.trans h51.symm)
        (fun B hB h => (k11' hB (h.trans h51)).symm)⟩,
    ⟨f2_bubbleSet_zero_eq_of_mem (by simp) (by simp) (h20.trans h60.symm)
        (fun B hB h => (h11' hB (h.trans h60)).symm),
      f2_bubbleSet_one_eq_of_mem (by simp) (by simp) (h41.trans h61.symm)
        (fun B hB h => (k10' hB (h.trans h61)).symm)⟩⟩

/-- Every `A ∈ C(X(X + 1))` in `M_2(F_2)` has `|B(A, 0)| = |B(A, 1)| = 2` and
`B(A, 0) ∩ B(A, 1) = {A}` (`Example \ref{F_2 bubble set ex}`). -/
theorem f2_bubble_sizes_and_inter :
    ∀ A ∈ minpolyClass (ZMod 2) (X * (X + 1)),
      (bubbleSet (X * (X + 1)) A 0).ncard = 2 ∧
      (bubbleSet (X * (X + 1)) A 1).ncard = 2 ∧
      bubbleSet (X * (X + 1)) A 0 ∩ bubbleSet (X * (X + 1)) A 1 = {A} := by
  intro A hA
  refine ⟨?_, ?_, bubbleSet_inter_eq_singleton zero_ne_one f2_sqd_poly_eq hA⟩
  · rw [ncard_bubbleSet zero_ne_one f2_sqd_poly_eq (.inl rfl) hA, ZMod.card 2]
  · rw [ncard_bubbleSet zero_ne_one f2_sqd_poly_eq (.inr rfl) hA, ZMod.card 2]

/-- In `M_2(F_2)`, there are three distinct `B`-sets `B(-, 0)` and three distinct `B`-sets
`B(-, 1)` (`Example \ref{F_2 bubble set ex}`). -/
theorem f2_unique_bubbles :
    ((fun A => bubbleSet (X * (X + 1)) A 0) '' minpolyClass (ZMod 2) (X * (X + 1))) =
      {{f2A1, f2A3}, {f2A2, f2A6}, {f2A4, f2A5}} ∧
    ((fun A => bubbleSet (X * (X + 1)) A 1) '' minpolyClass (ZMod 2) (X * (X + 1))) =
      {{f2A1, f2A2}, {f2A3, f2A5}, {f2A4, f2A6}} := by
  obtain ⟨⟨b10, b11⟩, ⟨b20, b21⟩, ⟨b30, b31⟩, ⟨b40, b41⟩, ⟨b50, b51⟩, ⟨b60, b61⟩⟩ :=
    f2_figure_bubbles
  rw [f2_sqd_class_eq]
  constructor
  · ext S
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact .inl b10
      · exact .inr (.inl b20)
      · exact .inl (b30.trans (Set.pair_comm f2A3 f2A1))
      · exact .inr (.inr b40)
      · exact .inr (.inr (b50.trans (Set.pair_comm f2A5 f2A4)))
      · exact .inr (.inl (b60.trans (Set.pair_comm f2A6 f2A2)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨f2A1, .inl rfl, b10⟩
      · exact ⟨f2A2, .inr (.inl rfl), b20⟩
      · exact ⟨f2A4, .inr (.inr (.inr (.inl rfl))), b40⟩
  · ext S
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact .inl b11
      · exact .inl (b21.trans (Set.pair_comm f2A2 f2A1))
      · exact .inr (.inl b31)
      · exact .inr (.inr b41)
      · exact .inr (.inl (b51.trans (Set.pair_comm f2A5 f2A3)))
      · exact .inr (.inr (b61.trans (Set.pair_comm f2A6 f2A4)))
    · rintro (rfl | rfl | rfl)
      · exact ⟨f2A1, .inl rfl, b11⟩
      · exact ⟨f2A3, .inr (.inr (.inl rfl)), b31⟩
      · exact ⟨f2A4, .inr (.inr (.inr (.inl rfl))), b41⟩

/-- The SQD class `C(X(X + 1))` in `M_2(F_2)` contains `12` noncore subsets
(`Example \ref{F_2 bubble set ex}`). -/
theorem f2_sqd_noncore_count :
    Nat.card { S : Set (Matrix (Fin 2) (Fin 2) (ZMod 2)) //
      S ⊆ minpolyClass (ZMod 2) (X * (X + 1)) ∧ ¬ IsCore S } = 12 := by
  have hsqd : IsSQD ((X : (ZMod 2)[X]) * (X + 1)) :=
    isSQD_iff.mpr ⟨0, 1, zero_ne_one, f2_sqd_poly_eq⟩
  rw [natCard_noncore_subsets_isSQD hsqd, ZMod.card 2]
  norm_num

end F2Example

end Papers.arxiv_2405_04106
