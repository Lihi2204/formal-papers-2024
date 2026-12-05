/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08436.ProjectiveCharts

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Conic-Line Arrangement Example 1

Formalization of Example 1 from Section 3 of Piotr Pokora, *"On Poincaré polynomials for plane
curves with quasi-homogeneous singularities"* (`arXiv:2412.08436`, Bull. London Math. Soc. 2025,
`source.tex`, lines 247--257):
an arrangement of `6` lines and `1` smooth conic with weak combinatorics `(6, 1; 12, 3, 1)` and
combinatorial Poincaré polynomial `𝔓(𝒞ℒ; t) = 1 + 7t + 16t²`, which does not split over `ℚ` and
therefore is not free by Theorem 1.5 (`\ref{main}`).

## Main declarations
- `Papers.«arxiv-2412.08436».ex1C`, `ex1Deg`, `ex1_isConicLineArrangement`,
  `ex1_hasOnlyOrdinarySingularities`, `ex1_mult_le_four`, `ex1_weakCombinatorics`,
  `ex1_combinatorialPoincarePoly`, `ex1_not_splits`, `ex1_not_free`

## Source correspondence
- Section 3, Example 1 (`source.tex`, lines 247--257): `ex1C`, `ex1Deg`,
  `ex1_isConicLineArrangement`, `ex1_hasOnlyOrdinarySingularities`, `ex1_weakCombinatorics`,
  `ex1_combinatorialPoincarePoly`, `ex1_not_splits`, `ex1_not_free`.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open Finset MvPolynomial
open scoped BigOperators

private lemma vec3_zero_ex1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one_ex1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two_ex1 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma pderiv_X_sq_ex1 (i j : Fin 3) :
    pderiv i (X j ^ 2 : PlanePoly) = if i = j then C 2 * X j else 0 := by
  by_cases hij : i = j <;> simp [hij, pderiv_X, map_ofNat]

private lemma fin7_cases_ex1 (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> decide

private lemma fin16_cases_ex1 (k : Fin 16) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by
  fin_cases k <;> decide

private lemma singCount_eq_sum_ex1
    {ι : Type*} {s : Finset ι} {C : ι → PlanePoly} {N : ℕ} {pt : Fin N → ProjPlane}
    (hpt : Function.Injective pt)
    (hsing : projSingFinset (arrangementPoly s C) = Finset.univ.map ⟨pt, hpt⟩) (r : ℕ) :
    singCount s C r = ∑ k : Fin N, if pointMult s C (pt k) = r then 1 else 0 := by
  classical
  rw [singCount_eq_card_filter, hsing, card_map_filter_eq_sum pt hpt]

private lemma singCount_eq_zero_of_le_ex1
    {ι : Type*} {s : Finset ι} {C : ι → PlanePoly} {N : ℕ} {pt : Fin N → ProjPlane}
    (hpt : Function.Injective pt)
    (hsing : projSingFinset (arrangementPoly s C) = Finset.univ.map ⟨pt, hpt⟩)
    (hle : ∀ k : Fin N, pointMult s C (pt k) ≤ 4) {r : ℕ} (hr : 5 ≤ r) :
    singCount s C r = 0 := by
  classical
  rw [singCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp _
  simp only [hsing, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
  obtain ⟨k, -, rfl⟩ := hp
  have := hle k
  omega

private lemma hasOnlyOrdinary_and_le_four_ex1
    {ι : Type*} {s : Finset ι} {deg : ι → ℕ} {C : ι → PlanePoly}
    (hC : IsCurveArrangement s deg C) (hs : s.Nonempty)
    {N : ℕ} {pt : Fin N → ProjPlane} (hpt : Function.Injective pt)
    (hsing : projSingFinset (arrangementPoly s C) = Finset.univ.map ⟨pt, hpt⟩)
    (hord : ∀ k : Fin N, IsOrdinarySingularityAt (pointMult s C (pt k)) (pt k)
      (arrangementPoly s C))
    (hle : ∀ k : Fin N, pointMult s C (pt k) ≤ 4) :
    HasOnlyOrdinarySingularities s C ∧
      ∀ p ∈ projSingLocus (arrangementPoly s C), pointMult s C p ≤ 4 := by
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp_fin : p ∈ projSingFinset (arrangementPoly s C) :=
      (mem_projSingFinset_iff hC.isHomogeneous (hC.one_le_sum_deg hs) hC.squarefree).mpr hp
    simp only [hsing, Finset.mem_map, Function.Embedding.coeFn_mk] at hp_fin
    obtain ⟨k, -, rfl⟩ := hp_fin
    exact ⟨pointMult s C (pt k), hord k⟩
  · have hp_fin : p ∈ projSingFinset (arrangementPoly s C) :=
      (mem_projSingFinset_iff hC.isHomogeneous (hC.one_le_sum_deg hs) hC.squarefree).mpr hp
    simp only [hsing, Finset.mem_map, Function.Embedding.coeFn_mk] at hp_fin
    obtain ⟨k, -, rfl⟩ := hp_fin
    exact hle k

section Example1

/-- The `7` defining homogeneous ternary forms of the `6`-line and `1`-conic arrangement:
`C₀ = -24x² - 23y² + 76yz + 195z²` and `6` lines `C₁, …, C₆`. -/
noncomputable def ex1C (i : Fin 7) : PlanePoly :=
  match i.1 with
  | 0 => C (-24) * X 0 ^ 2 - C 23 * X 1 ^ 2 + C 76 * X 1 * X 2 + C 195 * X 2 ^ 2
  | 1 => X 1 - C 3 * X 0 - C 5 * X 2
  | 2 => X 1 + C 3 * X 0 - C 5 * X 2
  | 3 => X 1 + X 2
  | 4 => X 1 - C 3 * X 2
  | 5 => X 0
  | _ => X 0 + X 1 + X 2

private lemma ex1C_0 :
    ex1C 0 = C (-24) * X 0 ^ 2 - C 23 * X 1 ^ 2 + C 76 * X 1 * X 2 + C 195 * X 2 ^ 2 := rfl
private lemma ex1C_1 : ex1C 1 = X 1 - C 3 * X 0 - C 5 * X 2 := rfl
private lemma ex1C_2 : ex1C 2 = X 1 + C 3 * X 0 - C 5 * X 2 := rfl
private lemma ex1C_3 : ex1C 3 = X 1 + X 2 := rfl
private lemma ex1C_4 : ex1C 4 = X 1 - C 3 * X 2 := rfl
private lemma ex1C_5 : ex1C 5 = X 0 := rfl
private lemma ex1C_6 : ex1C 6 = X 0 + X 1 + X 2 := rfl

/-- Component degrees `(2, 1, 1, 1, 1, 1, 1)` of `ex1C`. -/
def ex1Deg (i : Fin 7) : ℕ :=
  match i.1 with
  | 0 => 2
  | _ => 1

private lemma ex1Deg_0 : ex1Deg 0 = 2 := rfl
private lemma ex1Deg_1 : ex1Deg 1 = 1 := rfl
private lemma ex1Deg_2 : ex1Deg 2 = 1 := rfl
private lemma ex1Deg_3 : ex1Deg 3 = 1 := rfl
private lemma ex1Deg_4 : ex1Deg 4 = 1 := rfl
private lemma ex1Deg_5 : ex1Deg 5 = 1 := rfl
private lemma ex1Deg_6 : ex1Deg 6 = 1 := rfl

private def ex1EvalI (i : Fin 7) (v : Fin 3 → ℤ) : ℤ :=
  match i.1 with
  | 0 => -24 * v 0 ^ 2 - 23 * v 1 ^ 2 + 76 * v 1 * v 2 + 195 * v 2 ^ 2
  | 1 => v 1 - 3 * v 0 - 5 * v 2
  | 2 => v 1 + 3 * v 0 - 5 * v 2
  | 3 => v 1 + v 2
  | 4 => v 1 - 3 * v 2
  | 5 => v 0
  | _ => v 0 + v 1 + v 2

private lemma ex1EvalI_0 (v : Fin 3 → ℤ) :
    ex1EvalI 0 v = -24 * v 0 ^ 2 - 23 * v 1 ^ 2 + 76 * v 1 * v 2 + 195 * v 2 ^ 2 := rfl
private lemma ex1EvalI_1 (v : Fin 3 → ℤ) : ex1EvalI 1 v = v 1 - 3 * v 0 - 5 * v 2 := rfl
private lemma ex1EvalI_2 (v : Fin 3 → ℤ) : ex1EvalI 2 v = v 1 + 3 * v 0 - 5 * v 2 := rfl
private lemma ex1EvalI_3 (v : Fin 3 → ℤ) : ex1EvalI 3 v = v 1 + v 2 := rfl
private lemma ex1EvalI_4 (v : Fin 3 → ℤ) : ex1EvalI 4 v = v 1 - 3 * v 2 := rfl
private lemma ex1EvalI_5 (v : Fin 3 → ℤ) : ex1EvalI 5 v = v 0 := rfl
private lemma ex1EvalI_6 (v : Fin 3 → ℤ) : ex1EvalI 6 v = v 0 + v 1 + v 2 := rfl

private lemma ex1C_eval_int (i : Fin 7) (v : Fin 3 → ℤ) :
    eval (fun c ↦ (v c : ℂ)) (ex1C i) = ((ex1EvalI i v : ℤ) : ℂ) := by
  rcases fin7_cases_ex1 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [ex1C_0, ex1EvalI_0]
  · simp [ex1C_1, ex1EvalI_1]
  · simp [ex1C_2, ex1EvalI_2]
  · simp [ex1C_3, ex1EvalI_3]
  · simp [ex1C_4, ex1EvalI_4]
  · simp [ex1C_5, ex1EvalI_5]
  · simp [ex1C_6, ex1EvalI_6]

private lemma ex1C_eval_scaled_zero (i : Fin 7) (s : ℤ) (hs : s ≠ 0) (v : Fin 3 → ℤ) :
    eval (fun c ↦ ((v c : ℂ) / (s : ℂ))) (ex1C i) =
      if i = 0 then ((ex1EvalI 0 v : ℤ) : ℂ) / ((s : ℂ) ^ 2)
      else ((ex1EvalI i v : ℤ) : ℂ) / (s : ℂ) := by
  have hsC : (s : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs
  rcases fin7_cases_ex1 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [ite_true, ex1C_0, ex1EvalI_0, map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
      Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
    field_simp [hsC]
  · simp only [Fin.reduceEq, ite_false, ex1C_1, ex1EvalI_1, map_sub, map_mul, eval_C, eval_X,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  · simp only [Fin.reduceEq, ite_false, ex1C_2, ex1EvalI_2, map_add, map_sub, map_mul, eval_C,
      eval_X, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  · simp only [Fin.reduceEq, ite_false, ex1C_3, ex1EvalI_3, map_add, eval_X, Int.cast_add]
    ring
  · simp only [Fin.reduceEq, ite_false, ex1C_4, ex1EvalI_4, map_sub, map_mul, eval_C, eval_X,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    ring
  · simp [ex1C_5, ex1EvalI_5]
  · simp only [Fin.reduceEq, ite_false, ex1C_6, ex1EvalI_6, map_add, eval_X, Int.cast_add]
    ring

private lemma ex1C_isHomogeneous (i : Fin 7) : (ex1C i).IsHomogeneous (ex1Deg i) := by
  rcases fin7_cases_ex1 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex1C_0, ex1Deg_0]
    exact (((isHomogeneous_C_mul_X_sq (-24) 0).sub (isHomogeneous_C_mul_X_sq 23 1)).add
      (isHomogeneous_C_mul_X_mul_X 76 1 2)).add (isHomogeneous_C_mul_X_sq 195 2)
  · rw [ex1C_1, ex1Deg_1]
    exact ((isHomogeneous_X_three 1).sub (isHomogeneous_C_mul_X_three 3 0)).sub
      (isHomogeneous_C_mul_X_three 5 2)
  · rw [ex1C_2, ex1Deg_2]
    exact ((isHomogeneous_X_three 1).add (isHomogeneous_C_mul_X_three 3 0)).sub
      (isHomogeneous_C_mul_X_three 5 2)
  · rw [ex1C_3, ex1Deg_3]; exact (isHomogeneous_X_three 1).add (isHomogeneous_X_three 2)
  · rw [ex1C_4, ex1Deg_4]; exact (isHomogeneous_X_three 1).sub (isHomogeneous_C_mul_X_three 3 2)
  · rw [ex1C_5, ex1Deg_5]; exact isHomogeneous_X_three 0
  · rw [ex1C_6, ex1Deg_6]
    exact ((isHomogeneous_X_three 0).add (isHomogeneous_X_three 1)).add (isHomogeneous_X_three 2)

private lemma ex1C_smooth (i : Fin 7) : IsSmoothPlaneCurve (ex1Deg i) (ex1C i) := by
  have hhom := ex1C_isHomogeneous i
  rcases fin7_cases_ex1 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex1Deg_0] at hhom ⊢
    refine isSmoothPlaneCurve_two_of_projSingLocus_eq_empty hhom ?_
    refine Set.eq_empty_of_subset_empty fun p hp ↦ ?_
    have hp' := (mem_projSingLocus_iff_forall_pderiv hhom (by omega)).mp hp
    have hev (k : Fin 3) : eval p.rep (pderiv k (ex1C 0)) = 0 :=
      (mem_projZeroLocus_iff_eval_rep hhom.pderiv p).mp (hp' k)
    have h0 : p.rep 0 = 0 := by
      have h := hev 0
      simpa [ex1C_0] using h
    have h1 : -46 * p.rep 1 + 76 * p.rep 2 = 0 := by
      have h := hev 1
      simp [ex1C_0] at h
      linear_combination h
    have h2 : 76 * p.rep 1 + 390 * p.rep 2 = 0 := by
      have h := hev 2
      simp [ex1C_0] at h
      linear_combination h
    apply p.rep_ne_zero; ext k; fin_cases k
    · exact h0
    · change p.rep 1 = 0; linear_combination -(195 / 11858 : ℂ) * h1 + (38 / 11858 : ℂ) * h2
    · change p.rep 2 = 0; linear_combination (38 / 11858 : ℂ) * h1 + (23 / 11858 : ℂ) * h2
  · rw [ex1Deg_1] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 0, 1]) h0
      simp [ex1C_1, vec3_two_ex1] at h
  · rw [ex1Deg_2] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 0, 1]) h0
      simp [ex1C_2, vec3_two_ex1] at h
  · rw [ex1Deg_3] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 0, 1]) h0
      simp [ex1C_3, vec3_two_ex1] at h
  · rw [ex1Deg_4] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 0, 1]) h0
      simp [ex1C_4, vec3_two_ex1] at h
  · rw [ex1Deg_5] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0
      simp [ex1C_5] at h
  · rw [ex1Deg_6] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0
      simp [ex1C_6, vec3_two_ex1] at h

private lemma ex1C_pairwise_ne :
    ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)).Pairwise
      fun i j ↦ projZeroLocus (ex1C i) ≠ projZeroLocus (ex1C j) := by
  have hsymm : Std.Symm (fun i j : Fin 7 ↦ projZeroLocus (ex1C i) ≠ projZeroLocus (ex1C j)) :=
    ⟨fun _ _ h ↦ h.symm⟩
  suffices hlt : ∀ {i j : Fin 7}, i < j → projZeroLocus (ex1C i) ≠ projZeroLocus (ex1C j) by
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt h
    · exact (hij rfl).elim
    · exact hsymm.symm _ _ (hlt h)
  intro i j hij
  have sep (v : Fin 3 → ℤ) (hv : v ≠ 0) (hi : ex1EvalI i v = 0) (hj : ex1EvalI j v ≠ 0) :
      projZeroLocus (ex1C i) ≠ projZeroLocus (ex1C j) :=
    projZeroLocus_ne_of_exists_eval (ex1C_isHomogeneous i) (ex1C_isHomogeneous j)
      (fun c ↦ (v c : ℂ))
      (fun h0 ↦ hv (funext fun c ↦ Int.cast_injective
        (show ((v c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by simpa using congrFun h0 c)))
      (by rw [ex1C_eval_int, hi, Int.cast_zero])
      (by rw [ex1C_eval_int]; exact Int.cast_ne_zero.mpr hj)
  rcases fin7_cases_ex1 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases_ex1 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hij (by decide)
    | exact sep ![0, 5, 1] (by decide) (by decide) (by decide)
    | exact sep ![-2, -1, 1] (by decide) (by decide) (by decide)
    | exact sep ![2, -1, 1] (by decide) (by decide) (by decide)
    | exact sep ![0, 3, 1] (by decide) (by decide) (by decide)
    | exact sep ![1, 3, 1] (by decide) (by decide) (by decide)

/-- `ex1C` is a conic-line arrangement of `6` lines and `1` smooth conic. -/
theorem ex1_isConicLineArrangement : IsConicLineArrangement Finset.univ ex1Deg ex1C :=
  ⟨⟨fun i _ ↦ ex1C_smooth i, ex1C_pairwise_ne⟩,
    fun i _ ↦ by rcases fin7_cases_ex1 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

private lemma exists_ex1S : ∃ s : ℂ, s ^ 2 = 8233 :=
  IsAlgClosed.exists_pow_nat_eq (8233 : ℂ) (by decide : 0 < 2)

private noncomputable def ex1S : ℂ := exists_ex1S.choose

private lemma ex1S_sq : ex1S ^ 2 = 8233 := exists_ex1S.choose_spec

private lemma ex1S_ne_zero : ex1S ≠ 0 := fun h0 ↦ by
  have h := ex1S_sq; rw [h0] at h; norm_num at h

private noncomputable def ex1Y1 : ℂ := (14 + ex1S) / 47
private noncomputable def ex1Y2 : ℂ := (14 - ex1S) / 47

private lemma ex1Y1_quad : -47 * ex1Y1 ^ 2 + 28 * ex1Y1 + 171 = 0 := by
  have hs := ex1S_sq
  dsimp only [ex1Y1]
  linear_combination -(1 / 47 : ℂ) * hs

private lemma ex1Y2_quad : -47 * ex1Y2 ^ 2 + 28 * ex1Y2 + 171 = 0 := by
  have hs := ex1S_sq
  dsimp only [ex1Y2]
  linear_combination -(1 / 47 : ℂ) * hs

private def ex1PtNumI (k : Fin 14) : Fin 3 → ℤ :=
  match k.1 with
  | 0 => ![0, 5, 1]
  | 1 => ![-2, -1, 1]
  | 2 => ![2, -1, 1]
  | 3 => ![0, -1, 1]
  | 4 => ![1, 0, 0]
  | 5 => ![0, -39, 23]
  | 6 => ![0, 3, 1]
  | 7 => ![-3, 3, 1]
  | 8 => ![3, 3, 1]
  | 9 => ![-2, 9, 3]
  | 10 => ![2, 9, 3]
  | 11 => ![-4, 3, 1]
  | 12 => ![-3, 1, 2]
  | _ => ![3, -4, 1]

private def ex1PtDenI (k : Fin 14) : ℤ :=
  match k.1 with
  | 5 => 23
  | 9 | 10 => 3
  | 12 => 2
  | _ => 1

private lemma ex1PtDenI_pos (k : Fin 14) : 0 < ex1PtDenI k := by
  fin_cases k <;> decide

private noncomputable def ex1PtVec (k : Fin 16) : Fin 3 → ℂ :=
  match k.1 with
  | 0 => ![0, 5, 1]
  | 1 => ![-2, -1, 1]
  | 2 => ![2, -1, 1]
  | 3 => ![0, -1, 1]
  | 4 => ![1, 0, 0]
  | 5 => ![0, -39 / 23, 1]
  | 6 => ![0, 3, 1]
  | 7 => ![-3, 3, 1]
  | 8 => ![3, 3, 1]
  | 9 => ![-2 / 3, 3, 1]
  | 10 => ![2 / 3, 3, 1]
  | 11 => ![-4, 3, 1]
  | 12 => ![-3 / 2, 1 / 2, 1]
  | 13 => ![3, -4, 1]
  | 14 => ![-ex1Y1 - 1, ex1Y1, 1]
  | _ => ![-ex1Y2 - 1, ex1Y2, 1]

private lemma ex1PtVec_eq_scaled (k : Fin 14) :
    ex1PtVec k.castSucc.castSucc =
      fun c ↦ ((ex1PtNumI k c : ℂ) / (ex1PtDenI k : ℂ)) := by
  fin_cases k <;> ext c <;> fin_cases c <;>
    simp [ex1PtVec, ex1PtNumI, ex1PtDenI] <;> norm_num

private lemma ex1PtVec_14 : ex1PtVec 14 = ![-ex1Y1 - 1, ex1Y1, 1] := rfl
private lemma ex1PtVec_15 : ex1PtVec 15 = ![-ex1Y2 - 1, ex1Y2, 1] := rfl

private lemma ex1PtVec_ne_zero (k : Fin 16) : ex1PtVec k ≠ 0 := by
  rcases fin16_cases_ex1 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro h0
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 0)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)
  · exact one_ne_zero (congrFun h0 2)

private noncomputable def ex1Pt (k : Fin 16) : ProjPlane :=
  Projectivization.mk ℂ (ex1PtVec k) (ex1PtVec_ne_zero k)

private lemma ex1Pt_injective : Function.Injective ex1Pt := by
  refine mkProj_injective_of_normalized ex1PtVec ex1PtVec_ne_zero ?_ ?_
  · intro k
    rcases fin16_cases_ex1 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
  · have hcross : ∀ k₁ k₂ : Fin 14,
        (∀ c : Fin 3, ex1PtNumI k₁ c * ex1PtDenI k₂ = ex1PtNumI k₂ c * ex1PtDenI k₁) →
          k₁ = k₂ := by
      decide
    have hscaled_ne {k₁ k₂ : Fin 14} (hne : k₁ ≠ k₂) :
        ex1PtVec k₁.castSucc.castSucc ≠ ex1PtVec k₂.castSucc.castSucc := by
      intro heq
      have hc (c : Fin 3) :
          ex1PtNumI k₁ c * ex1PtDenI k₂ = ex1PtNumI k₂ c * ex1PtDenI k₁ := by
        have hd1 : (ex1PtDenI k₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex1PtDenI_pos k₁))
        have hd2 : (ex1PtDenI k₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex1PtDenI_pos k₂))
        have hfc := congrFun heq c
        rw [ex1PtVec_eq_scaled k₁, ex1PtVec_eq_scaled k₂, div_eq_div_iff hd1 hd2] at hfc
        exact Int.cast_injective
          (show (((ex1PtNumI k₁ c * ex1PtDenI k₂ : ℤ) : ℂ)) =
            (((ex1PtNumI k₂ c * ex1PtDenI k₁ : ℤ) : ℂ)) by
              rw [Int.cast_mul, Int.cast_mul]; exact hfc)
      exact hne (hcross k₁ k₂ hc)
    have hnot_sqrt : ∀ k : Fin 14,
        ((47 * ex1PtNumI k 1 - 14 * ex1PtDenI k) : ℤ) ^ 2 ≠ 8233 * (ex1PtDenI k) ^ 2 := by
      decide
    have hy1_not_rat (k : Fin 14) : ex1PtVec k.castSucc.castSucc ≠ ex1PtVec 14 := by
      intro heq
      have h1 : ex1PtVec k.castSucc.castSucc 1 = ex1Y1 := congrFun heq 1
      have hval := congrFun (ex1PtVec_eq_scaled k) 1
      rw [hval] at h1
      have hd : (ex1PtDenI k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex1PtDenI_pos k))
      have hy_rat : 47 * (ex1PtNumI k 1 : ℂ) = (14 + ex1S) * (ex1PtDenI k : ℂ) := by
        dsimp only [ex1Y1] at h1
        have h1' := (div_eq_div_iff hd (by norm_num : (47 : ℂ) ≠ 0)).mp h1
        linear_combination h1'
      have hs_sq : ex1S ^ 2 = 8233 := ex1S_sq
      have hden_sq : ((47 * ex1PtNumI k 1 - 14 * ex1PtDenI k) : ℤ) ^ 2 =
          8233 * (ex1PtDenI k) ^ 2 := by
        apply Int.cast_injective (α := ℂ)
        simp only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        linear_combination (47 * (ex1PtNumI k 1 : ℂ) - 14 * (ex1PtDenI k : ℂ) +
          ex1S * (ex1PtDenI k : ℂ)) * hy_rat + (ex1PtDenI k : ℂ) ^ 2 * hs_sq
      exact hnot_sqrt k hden_sq
    have hy2_not_rat (k : Fin 14) : ex1PtVec k.castSucc.castSucc ≠ ex1PtVec 15 := by
      intro heq
      have h1 : ex1PtVec k.castSucc.castSucc 1 = ex1Y2 := congrFun heq 1
      have hval := congrFun (ex1PtVec_eq_scaled k) 1
      rw [hval] at h1
      have hd : (ex1PtDenI k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex1PtDenI_pos k))
      have hy_rat : 47 * (ex1PtNumI k 1 : ℂ) = (14 - ex1S) * (ex1PtDenI k : ℂ) := by
        dsimp only [ex1Y2] at h1
        have h1' := (div_eq_div_iff hd (by norm_num : (47 : ℂ) ≠ 0)).mp h1
        linear_combination h1'
      have hs_sq : ex1S ^ 2 = 8233 := ex1S_sq
      have hden_sq : ((47 * ex1PtNumI k 1 - 14 * ex1PtDenI k) : ℤ) ^ 2 =
          8233 * (ex1PtDenI k) ^ 2 := by
        apply Int.cast_injective (α := ℂ)
        simp only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        linear_combination (47 * (ex1PtNumI k 1 : ℂ) - 14 * (ex1PtDenI k : ℂ) -
          ex1S * (ex1PtDenI k : ℂ)) * hy_rat + (ex1PtDenI k : ℂ) ^ 2 * hs_sq
      exact hnot_sqrt k hden_sq
    have hy12 : ex1PtVec 14 ≠ ex1PtVec 15 := fun heq ↦ by
      have h1 : ex1Y1 = ex1Y2 := congrFun heq 1
      dsimp only [ex1Y1, ex1Y2] at h1
      apply ex1S_ne_zero
      linear_combination (47 / 2 : ℂ) * h1
    intro k₁ k₂ heq
    rcases Nat.lt_or_ge k₁.1 14 with h₁ | h₁ <;> rcases Nat.lt_or_ge k₂.1 14 with h₂ | h₂
    · let k₁' : Fin 14 := ⟨k₁.1, h₁⟩
      let k₂' : Fin 14 := ⟨k₂.1, h₂⟩
      by_contra hne
      apply hscaled_ne
        (show k₁' ≠ k₂' from fun h ↦ hne (Fin.ext (congrArg (fun x : Fin 14 ↦ x.1) h)))
      exact heq
    · let k₁' : Fin 14 := ⟨k₁.1, h₁⟩
      have hk₂ : k₂ = 14 ∨ k₂ = 15 := by omega
      rcases hk₂ with rfl | rfl
      · exact absurd heq (hy1_not_rat k₁')
      · exact absurd heq (hy2_not_rat k₁')
    · let k₂' : Fin 14 := ⟨k₂.1, h₂⟩
      have hk₁ : k₁ = 14 ∨ k₁ = 15 := by omega
      rcases hk₁ with rfl | rfl
      · exact absurd heq.symm (hy1_not_rat k₂')
      · exact absurd heq.symm (hy2_not_rat k₂')
    · have hk₁ : k₁ = 14 ∨ k₁ = 15 := by omega
      have hk₂ : k₂ = 14 ∨ k₂ = 15 := by omega
      rcases hk₁ with rfl | rfl <;> rcases hk₂ with rfl | rfl
      · rfl
      · exact absurd heq hy12
      · exact absurd heq.symm hy12
      · rfl

private def ex1Branch (k : Fin 16) : Finset (Fin 7) :=
  match k.1 with
  | 0 => {0, 1, 2, 5}
  | 1 => {0, 1, 3}
  | 2 => {0, 2, 3}
  | 3 => {3, 5, 6}
  | 4 => {3, 4}
  | 5 => {0, 5}
  | 6 => {4, 5}
  | 7 => {0, 4}
  | 8 => {0, 4}
  | 9 => {1, 4}
  | 10 => {2, 4}
  | 11 => {4, 6}
  | 12 => {1, 6}
  | 13 => {2, 6}
  | 14 => {0, 6}
  | _ => {0, 6}

private def ex1Mult (k : Fin 16) : ℕ :=
  match k.1 with
  | 0 => 4
  | 1 | 2 | 3 => 3
  | _ => 2

private lemma ex1Branch_card (k : Fin 16) : (ex1Branch k).card = ex1Mult k := by
  fin_cases k <;> decide

private lemma ex1_eval_quad_line6 {y : ℂ} (hy : -47 * y ^ 2 + 28 * y + 171 = 0)
    (i : Fin 7) : eval ![-y - 1, y, 1] (ex1C i) = 0 ↔ i ∈ ({0, 6} : Finset (Fin 7)) := by
  rcases fin7_cases_ex1 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex1C_0]
    refine (iff_true_intro ?_).trans (by decide : True ↔ (0 : Fin 7) ∈ ({0, 6} : Finset (Fin 7)))
    simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
      vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1]
    linear_combination hy
  · rw [ex1C_1]
    refine (iff_false_intro fun h0 ↦ ?_).trans
      (by decide : False ↔ (1 : Fin 7) ∈ ({0, 6} : Finset (Fin 7)))
    simp only [map_sub, map_mul, eval_C, eval_X,
      vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1] at h0
    have hcontra : (1386 : ℂ) = 0 := by linear_combination 8 * hy + (94 * y - 9) * h0
    norm_num at hcontra
  · rw [ex1C_2]
    refine (iff_false_intro fun h0 ↦ ?_).trans
      (by decide : False ↔ (2 : Fin 7) ∈ ({0, 6} : Finset (Fin 7)))
    simp only [map_add, map_sub, map_mul, eval_C, eval_X,
      vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1] at h0
    have hcontra : (1386 : ℂ) = 0 := by linear_combination -2 * hy + (47 * y - 216) * h0
    norm_num at hcontra
  · rw [ex1C_3]
    refine (iff_false_intro fun h0 ↦ ?_).trans
      (by decide : False ↔ (3 : Fin 7) ∈ ({0, 6} : Finset (Fin 7)))
    simp only [map_add, eval_X, vec3_one_ex1, vec3_two_ex1] at h0
    have hcontra : (96 : ℂ) = 0 := by linear_combination hy + (47 * y - 75) * h0
    norm_num at hcontra
  · rw [ex1C_4]
    refine (iff_false_intro fun h0 ↦ ?_).trans
      (by decide : False ↔ (4 : Fin 7) ∈ ({0, 6} : Finset (Fin 7)))
    simp only [map_sub, map_mul, eval_C, eval_X, vec3_one_ex1, vec3_two_ex1] at h0
    have hcontra : (168 : ℂ) = 0 := by linear_combination -hy - (47 * y + 113) * h0
    norm_num at hcontra
  · rw [ex1C_5]
    refine (iff_false_intro fun h0 ↦ ?_).trans
      (by decide : False ↔ (5 : Fin 7) ∈ ({0, 6} : Finset (Fin 7)))
    simp only [eval_X, vec3_zero_ex1] at h0
    have hcontra : (96 : ℂ) = 0 := by linear_combination hy - (47 * y - 75) * h0
    norm_num at hcontra
  · rw [ex1C_6]
    refine (iff_true_intro ?_).trans (by decide : True ↔ (6 : Fin 7) ∈ ({0, 6} : Finset (Fin 7)))
    simp only [map_add, eval_X, vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1]
    ring

private lemma ex1_pointBranchFinset (k : Fin 16) :
    pointBranchFinset Finset.univ ex1C (ex1Pt k) = ex1Branch k := by
  have hdec0 : ∀ k' : Fin 14, ex1EvalI 0 (ex1PtNumI k') = 0 ↔
      (0 : Fin 7) ∈ ex1Branch k'.castSucc.castSucc := by
    decide
  have hdec : ∀ (k' : Fin 14) (i : Fin 7), ex1EvalI i (ex1PtNumI k') = 0 ↔
      i ∈ ex1Branch k'.castSucc.castSucc := by
    decide
  refine pointBranchFinset_eq_of_iff Finset.univ (ex1Branch k) ex1C (ex1Pt k)
    (Finset.subset_univ _) fun i _ ↦ ?_
  rw [ex1Pt, mem_projZeroLocus_mk (ex1C_isHomogeneous i)]
  rcases Nat.lt_or_ge k.1 14 with hk | hk
  · let k' : Fin 14 := ⟨k.1, hk⟩
    have hkeq : k = k'.castSucc.castSucc := Fin.ext rfl
    rw [hkeq, ex1PtVec_eq_scaled k']
    have hden : (ex1PtDenI k' : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex1PtDenI_pos k'))
    have hden2 : (ex1PtDenI k' : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    rw [ex1C_eval_scaled_zero i (ex1PtDenI k') (ne_of_gt (ex1PtDenI_pos k')) (ex1PtNumI k')]
    split_ifs with hi0
    · subst hi0
      rw [div_eq_zero_iff, or_iff_left hden2, Int.cast_eq_zero]
      exact hdec0 k'
    · rw [div_eq_zero_iff, or_iff_left hden, Int.cast_eq_zero]
      exact hdec k' i
  · have h1415 : k = 14 ∨ k = 15 := by omega
    rcases h1415 with rfl | rfl
    · rw [ex1PtVec_14, ex1_eval_quad_line6 ex1Y1_quad i]; rfl
    · rw [ex1PtVec_15, ex1_eval_quad_line6 ex1Y2_quad i]; rfl

private lemma ex1_pointMult (k : Fin 16) : pointMult Finset.univ ex1C (ex1Pt k) = ex1Mult k := by
  rw [pointMult_def, ex1_pointBranchFinset, ex1Branch_card]

private lemma ex1_mem_image_of_aff_quad_line6 {x y : ℂ}
    (h0 : eval ![x, y, 1] (ex1C 0) = 0) (h6 : eval ![x, y, 1] (ex1C 6) = 0) :
    affPt x y ∈ Finset.univ.map ⟨ex1Pt, ex1Pt_injective⟩ := by
  rw [ex1C_0] at h0; rw [ex1C_6] at h6
  simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
    vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1] at h0 h6
  have hx : x = -y - 1 := by linear_combination h6
  have hy : (47 * y - 14 - ex1S) * (47 * y - 14 + ex1S) = 0 := by
    have hs := ex1S_sq
    linear_combination -47 * h0 - 1128 * (x - y - 1) * h6 - hs
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  rcases mul_eq_zero.mp hy with h1 | h2
  · have hy_eq : y = ex1Y1 := by dsimp [ex1Y1]; linear_combination (1 / 47 : ℂ) * h1
    refine ⟨14, Finset.mem_univ _, ?_⟩
    rw [affPt_def]
    dsimp only [ex1Pt]
    congr 1; exact show ex1PtVec 14 = ![x, y, 1] from by simp [ex1PtVec, hx, hy_eq]
  · have hy_eq : y = ex1Y2 := by dsimp [ex1Y2]; linear_combination (1 / 47 : ℂ) * h2
    refine ⟨15, Finset.mem_univ _, ?_⟩
    rw [affPt_def]
    dsimp only [ex1Pt]
    congr 1; exact show ex1PtVec 15 = ![x, y, 1] from by simp [ex1PtVec, hx, hy_eq]

private lemma ex1_projSingFinset_eq :
    projSingFinset (arrangementPoly Finset.univ ex1C) =
      Finset.univ.map ⟨ex1Pt, ex1Pt_injective⟩ := by
  refine projSingFinset_eq_of_iff Finset.univ ex1_isConicLineArrangement.1
    Finset.univ_nonempty (Finset.univ.map ⟨ex1Pt, ex1Pt_injective⟩) fun p ↦ ?_
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s₁.card)
    have hip : p ∈ projZeroLocus (ex1C i) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hi)).2
    have hjp : p ∈ projZeroLocus (ex1C j) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hj)).2
    suffices hlt : ∀ {a b : Fin 7}, a < b → p ∈ projZeroLocus (ex1C a) →
        p ∈ projZeroLocus (ex1C b) → p ∈ Finset.univ.map ⟨ex1Pt, ex1Pt_injective⟩ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt h hip hjp
      · exact (hij rfl).elim
      · exact hlt h hjp hip
    rcases eq_affPt_or_z_zero p with ⟨x, y, rfl⟩ | ⟨u, v, huv, rfl⟩
    · intro a b hab ha hb
      rw [mem_projZeroLocus_affPt (ex1C_isHomogeneous a)] at ha
      rw [mem_projZeroLocus_affPt (ex1C_isHomogeneous b)] at hb
      have mem_k (k : Fin 16) (v₀ v₁ : ℂ) (hv : ex1PtVec k = ![v₀, v₁, 1])
          (hx : x = v₀) (hy : y = v₁) : affPt x y ∈ Finset.univ.map ⟨ex1Pt, ex1Pt_injective⟩ := by
        refine Finset.mem_map.mpr ⟨k, Finset.mem_univ _, ?_⟩
        rw [affPt_def]
        dsimp only [Function.Embedding.coeFn_mk, ex1Pt]
        congr 1; exact hv.trans (by simp [hx, hy])
      have hv5 : ex1PtVec 5 = ![0, -39 / 23, 1] := rfl
      have hv9 : ex1PtVec 9 = ![-2 / 3, 3, 1] := rfl
      have hv10 : ex1PtVec 10 = ![2 / 3, 3, 1] := rfl
      have hv12 : ex1PtVec 12 = ![-3 / 2, 1 / 2, 1] := rfl
      have h0_eq : eval ![x, y, 1] (ex1C 0) = -24 * x ^ 2 - 23 * y ^ 2 + 76 * y + 195 := by
        rw [ex1C_0]; simp
      have h1_eq : eval ![x, y, 1] (ex1C 1) = y - 3 * x - 5 := by
        rw [ex1C_1]; simp
      have h2_eq : eval ![x, y, 1] (ex1C 2) = y + 3 * x - 5 := by
        rw [ex1C_2]; simp
      have h3_eq : eval ![x, y, 1] (ex1C 3) = y + 1 := by
        rw [ex1C_3]; simp
      have h4_eq : eval ![x, y, 1] (ex1C 4) = y - 3 := by
        rw [ex1C_4]; simp
      have h5_eq : eval ![x, y, 1] (ex1C 5) = x := by
        rw [ex1C_5]; simp
      have h6_eq : eval ![x, y, 1] (ex1C 6) = x + y + 1 := by
        rw [ex1C_6]; simp
      rcases fin7_cases_ex1 a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin7_cases_ex1 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd hab (by decide)
      · rw [h0_eq] at ha; rw [h1_eq] at hb
        have hfac : -231 * x * (x + 2) = 0 := by linear_combination ha + (23 * y + 69 * x + 39) * hb
        have hy : y = 3 * x + 5 := by linear_combination hb
        rcases mul_eq_zero.mp hfac with hx0 | hx2
        · exact mem_k 0 0 5 rfl (by linear_combination -(1 / 231 : ℂ) * hx0)
            (by rw [hy]; linear_combination -(3 / 231 : ℂ) * hx0)
        · exact mem_k 1 (-2) (-1) rfl (by linear_combination hx2)
            (by rw [hy]; linear_combination 3 * hx2)
      · rw [h0_eq] at ha; rw [h2_eq] at hb
        have hfac : -231 * x * (x - 2) = 0 := by linear_combination ha + (23 * y - 69 * x + 39) * hb
        have hy : y = -3 * x + 5 := by linear_combination hb
        rcases mul_eq_zero.mp hfac with hx0 | hx2
        · exact mem_k 0 0 5 rfl (by linear_combination -(1 / 231 : ℂ) * hx0)
            (by rw [hy]; linear_combination (3 / 231 : ℂ) * hx0)
        · exact mem_k 2 2 (-1) rfl (by linear_combination hx2)
            (by rw [hy]; linear_combination -3 * hx2)
      · rw [h0_eq] at ha; rw [h3_eq] at hb
        have hy : y = -1 := by linear_combination hb
        have hfac : -24 * (x - 2) * (x + 2) = 0 := by linear_combination ha + (23 * y - 99) * hb
        rcases mul_eq_zero.mp hfac with hx2 | hx2'
        · exact mem_k 2 2 (-1) rfl (by linear_combination -(1 / 24 : ℂ) * hx2) hy
        · exact mem_k 1 (-2) (-1) rfl (by linear_combination hx2') hy
      · rw [h0_eq] at ha; rw [h4_eq] at hb
        have hy : y = 3 := by linear_combination hb
        have hfac : -24 * (x - 3) * (x + 3) = 0 := by linear_combination ha + (23 * y - 7) * hb
        rcases mul_eq_zero.mp hfac with hx3 | hx3'
        · exact mem_k 8 3 3 rfl (by linear_combination -(1 / 24 : ℂ) * hx3) hy
        · exact mem_k 7 (-3) 3 rfl (by linear_combination hx3') hy
      · rw [h0_eq] at ha; rw [h5_eq] at hb
        have hx : x = 0 := hb
        have hfac : -(y - 5) * (23 * y + 39) = 0 := by linear_combination ha + (24 * x) * hb
        rcases mul_eq_zero.mp hfac with hy5 | hy39
        · exact mem_k 0 0 5 rfl hx (by linear_combination -hy5)
        · exact mem_k 5 0 (-39 / 23) hv5 hx (by linear_combination (1 / 23 : ℂ) * hy39)
      · exact ex1_mem_image_of_aff_quad_line6 ha hb
      · rw [h1_eq] at ha; rw [h2_eq] at hb
        exact mem_k 0 0 5 rfl
          (by linear_combination -(1 / 6 : ℂ) * ha + (1 / 6 : ℂ) * hb)
          (by linear_combination (1 / 2 : ℂ) * ha + (1 / 2 : ℂ) * hb)
      · rw [h1_eq] at ha; rw [h3_eq] at hb
        exact mem_k 1 (-2) (-1) rfl
          (by linear_combination -(1 / 3 : ℂ) * ha + (1 / 3 : ℂ) * hb)
          (by linear_combination hb)
      · rw [h1_eq] at ha; rw [h4_eq] at hb
        exact mem_k 9 (-2 / 3) 3 hv9
          (by linear_combination -(1 / 3 : ℂ) * ha + (1 / 3 : ℂ) * hb)
          (by linear_combination hb)
      · rw [h1_eq] at ha; rw [h5_eq] at hb
        exact mem_k 0 0 5 rfl (by linear_combination hb) (by linear_combination ha + 3 * hb)
      · rw [h1_eq] at ha; rw [h6_eq] at hb
        exact mem_k 12 (-3 / 2) (1 / 2) hv12
          (by linear_combination -(1 / 4 : ℂ) * ha + (1 / 4 : ℂ) * hb)
          (by linear_combination (1 / 4 : ℂ) * ha + (3 / 4 : ℂ) * hb)
      · rw [h2_eq] at ha; rw [h3_eq] at hb
        exact mem_k 2 2 (-1) rfl
          (by linear_combination (1 / 3 : ℂ) * ha - (1 / 3 : ℂ) * hb)
          (by linear_combination hb)
      · rw [h2_eq] at ha; rw [h4_eq] at hb
        exact mem_k 10 (2 / 3) 3 hv10
          (by linear_combination (1 / 3 : ℂ) * ha - (1 / 3 : ℂ) * hb)
          (by linear_combination hb)
      · rw [h2_eq] at ha; rw [h5_eq] at hb
        exact mem_k 0 0 5 rfl (by linear_combination hb) (by linear_combination ha - 3 * hb)
      · rw [h2_eq] at ha; rw [h6_eq] at hb
        exact mem_k 13 3 (-4) rfl
          (by linear_combination (1 / 2 : ℂ) * ha - (1 / 2 : ℂ) * hb)
          (by linear_combination -(1 / 2 : ℂ) * ha + (3 / 2 : ℂ) * hb)
      · rw [h3_eq] at ha; rw [h4_eq] at hb
        exfalso; have hc : (4 : ℂ) = 0 := by linear_combination ha - hb
        norm_num at hc
      · rw [h3_eq] at ha; rw [h5_eq] at hb
        exact mem_k 3 0 (-1) rfl (by linear_combination hb) (by linear_combination ha)
      · rw [h3_eq] at ha; rw [h6_eq] at hb
        exact mem_k 3 0 (-1) rfl (by linear_combination -ha + hb) (by linear_combination ha)
      · rw [h4_eq] at ha; rw [h5_eq] at hb
        exact mem_k 6 0 3 rfl (by linear_combination hb) (by linear_combination ha)
      · rw [h4_eq] at ha; rw [h6_eq] at hb
        exact mem_k 11 (-4) 3 rfl (by linear_combination -ha + hb) (by linear_combination ha)
      · rw [h5_eq] at ha; rw [h6_eq] at hb
        exact mem_k 3 0 (-1) rfl (by linear_combination ha) (by linear_combination -ha + hb)
    · intro a b hab ha hb
      rcases eq_infYPt_or_infDiagPt huv with hinf | ⟨m, hinf⟩
      · rw [hinf, mem_projZeroLocus_infYPt (ex1C_isHomogeneous a)] at ha
        rw [hinf, mem_projZeroLocus_infYPt (ex1C_isHomogeneous b)] at hb
        exfalso
        have h0_eq : eval ![0, 1, 0] (ex1C 0) = -23 := by rw [ex1C_0]; simp
        have h1_eq : eval ![0, 1, 0] (ex1C 1) = 1 := by rw [ex1C_1]; simp
        have h2_eq : eval ![0, 1, 0] (ex1C 2) = 1 := by rw [ex1C_2]; simp
        have h3_eq : eval ![0, 1, 0] (ex1C 3) = 1 := by rw [ex1C_3]; simp
        have h4_eq : eval ![0, 1, 0] (ex1C 4) = 1 := by rw [ex1C_4]; simp
        have h6_eq : eval ![0, 1, 0] (ex1C 6) = 1 := by rw [ex1C_6]; simp
        rcases fin7_cases_ex1 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hab (Fin.not_lt_zero _)
        · rw [h1_eq] at hb; exact one_ne_zero hb
        · rw [h2_eq] at hb; exact one_ne_zero hb
        · rw [h3_eq] at hb; exact one_ne_zero hb
        · rw [h4_eq] at hb; exact one_ne_zero hb
        · rcases fin7_cases_ex1 a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [h0_eq] at ha; norm_num at ha
          · rw [h1_eq] at ha; exact one_ne_zero ha
          · rw [h2_eq] at ha; exact one_ne_zero ha
          · rw [h3_eq] at ha; exact one_ne_zero ha
          · rw [h4_eq] at ha; exact one_ne_zero ha
          · exact absurd hab (by decide)
          · exact absurd hab (by decide)
        · rw [h6_eq] at hb; exact one_ne_zero hb
      · rw [hinf, mem_projZeroLocus_infDiagPt (ex1C_isHomogeneous a)] at ha
        rw [hinf, mem_projZeroLocus_infDiagPt (ex1C_isHomogeneous b)] at hb
        have mem4 (hm : m = 0) : infDiagPt m ∈ Finset.univ.map ⟨ex1Pt, ex1Pt_injective⟩ := by
          refine Finset.mem_map.mpr ⟨4, Finset.mem_univ _, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          rw [ex1Pt, hm]; rfl
        have h0_eq : eval ![1, m, 0] (ex1C 0) = -24 - 23 * m ^ 2 := by
          rw [ex1C_0]; simp
        have h1_eq : eval ![1, m, 0] (ex1C 1) = m - 3 := by
          rw [ex1C_1]; simp
        have h2_eq : eval ![1, m, 0] (ex1C 2) = m + 3 := by
          rw [ex1C_2]; simp
        have h3_eq : eval ![1, m, 0] (ex1C 3) = m := by
          rw [ex1C_3]; simp
        have h4_eq : eval ![1, m, 0] (ex1C 4) = m := by
          rw [ex1C_4]; simp
        have h5_eq : eval ![1, m, 0] (ex1C 5) = 1 := by
          rw [ex1C_5]; simp
        have h6_eq : eval ![1, m, 0] (ex1C 6) = 1 + m := by
          rw [ex1C_6]; simp
        rw [hinf]
        rcases fin7_cases_ex1 a with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases fin7_cases_ex1 b with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try exact absurd hab (by decide)
        · rw [h0_eq] at ha; rw [h1_eq] at hb
          exfalso; have hc : (231 : ℂ) = 0 := by linear_combination -ha - (23 * m + 69) * hb
          norm_num at hc
        · rw [h0_eq] at ha; rw [h2_eq] at hb
          exfalso; have hc : (231 : ℂ) = 0 := by linear_combination -ha - (23 * m - 69) * hb
          norm_num at hc
        · rw [h0_eq] at ha; rw [h3_eq] at hb
          exfalso; have hc : (24 : ℂ) = 0 := by linear_combination -ha - 23 * m * hb
          norm_num at hc
        · rw [h0_eq] at ha; rw [h4_eq] at hb
          exfalso; have hc : (24 : ℂ) = 0 := by linear_combination -ha - 23 * m * hb
          norm_num at hc
        · rw [h5_eq] at hb; exact absurd hb one_ne_zero
        · rw [h0_eq] at ha; rw [h6_eq] at hb
          exfalso; have hc : (47 : ℂ) = 0 := by linear_combination -ha - (23 * m - 23) * hb
          norm_num at hc
        · rw [h1_eq] at ha; rw [h2_eq] at hb
          exfalso; have hc : (6 : ℂ) = 0 := by linear_combination -ha + hb
          norm_num at hc
        · rw [h3_eq] at hb; exact mem4 hb
        · rw [h4_eq] at hb; exact mem4 hb
        · rw [h5_eq] at hb; exact absurd hb one_ne_zero
        · rw [h1_eq] at ha; rw [h6_eq] at hb
          exfalso; have hc : (4 : ℂ) = 0 := by linear_combination -ha + hb
          norm_num at hc
        · rw [h3_eq] at hb; exact mem4 hb
        · rw [h4_eq] at hb; exact mem4 hb
        · rw [h5_eq] at hb; exact absurd hb one_ne_zero
        · rw [h2_eq] at ha; rw [h6_eq] at hb
          exfalso; have hc : (2 : ℂ) = 0 := by linear_combination ha - hb
          norm_num at hc
        · rw [h3_eq] at ha; exact mem4 ha
        · rw [h3_eq] at ha; exact mem4 ha
        · rw [h3_eq] at ha; exact mem4 ha
        · rw [h4_eq] at ha; exact mem4 ha
        · rw [h4_eq] at ha; exact mem4 ha
        · rw [h5_eq] at ha; exact absurd ha one_ne_zero
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    rw [ex1_pointMult k]
    fin_cases k <;> decide

private noncomputable def ex1Dir (i : Fin 7) (x y : ℂ) : Fin 2 → ℂ :=
  match i.1 with
  | 0 => ![-48 * x, -46 * y + 76]
  | 1 => ![-3, 1]
  | 2 => ![3, 1]
  | 3 => ![0, 1]
  | 4 => ![0, 1]
  | 5 => ![1, 0]
  | _ => ![1, 1]

private lemma ex1Dir_0 (x y : ℂ) : ex1Dir 0 x y = ![-48 * x, -46 * y + 76] := rfl
private lemma ex1Dir_1 (x y : ℂ) : ex1Dir 1 x y = ![-3, 1] := rfl
private lemma ex1Dir_2 (x y : ℂ) : ex1Dir 2 x y = ![3, 1] := rfl
private lemma ex1Dir_3 (x y : ℂ) : ex1Dir 3 x y = ![0, 1] := rfl
private lemma ex1Dir_4 (x y : ℂ) : ex1Dir 4 x y = ![0, 1] := rfl
private lemma ex1Dir_5 (x y : ℂ) : ex1Dir 5 x y = ![1, 0] := rfl
private lemma ex1Dir_6 (x y : ℂ) : ex1Dir 6 x y = ![1, 1] := rfl

private lemma ex1_chart_linear (i : Fin 7) (x y : ℂ)
    (heval : eval ![x, y, 1] (ex1C i) = 0) :
    homogeneousComponent 1 (chartPoly (translationFrame ![x, y]) (ex1C i)) =
      C (ex1Dir i x y 0) * X 0 + C (ex1Dir i x y 1) * X 1 := by
  rcases fin7_cases_ex1 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex1C_0] at heval ⊢; rw [ex1Dir_0]
    simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X,
      vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1] at heval
    have hq : (C (-24) * X 0 ^ 2 - C 23 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
      have h0 : (C (-24) * X 0 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
        simpa using (isHomogeneous_C (Fin 2) (-24 : ℂ)).mul ((isHomogeneous_X ℂ (0 : Fin 2)).pow 2)
      have h1 : (C 23 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
        simpa using (isHomogeneous_C (Fin 2) (23 : ℂ)).mul ((isHomogeneous_X ℂ (1 : Fin 2)).pow 2)
      exact h0.sub h1
    refine homogeneousComponent_one_of_eq_linear_add_quad hq ?_
    have hlin : -24 * x ^ 2 - 23 * y ^ 2 + 76 * y + 195 = 0 := by linear_combination heval
    have hevalC : C (-24 * x ^ 2 - 23 * y ^ 2 + 76 * y + 195) = (0 : MvPolynomial (Fin 2) ℂ) := by
      rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_add, map_sub, map_mul, map_pow, map_neg,
      map_ofNat, aeval_X, vec3_two_ex1,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex1C_1] at heval ⊢; rw [ex1Dir_1]
    simp only [map_sub, map_mul, eval_C, eval_X, vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y - 3 * x - 5 = 0 := by linear_combination heval
    have hevalC : C (y - 3 * x - 5) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_sub, map_mul, map_neg, map_one, map_ofNat,
      aeval_X, vec3_two_ex1, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex1C_2] at heval ⊢; rw [ex1Dir_2]
    simp only [map_add, map_sub, map_mul, eval_C, eval_X,
      vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y + 3 * x - 5 = 0 := by linear_combination heval
    have hevalC : C (y + 3 * x - 5) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_add, map_sub, map_mul, map_one, map_ofNat,
      aeval_X, vec3_two_ex1, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex1C_3] at heval ⊢; rw [ex1Dir_3]
    simp only [map_add, eval_X, vec3_one_ex1, vec3_two_ex1] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y + 1 = 0 := by linear_combination heval
    have hevalC : C (y + 1) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_add, map_zero, map_one, aeval_X,
      vec3_two_ex1, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex1C_4] at heval ⊢; rw [ex1Dir_4]
    simp only [map_sub, map_mul, eval_C, eval_X, vec3_one_ex1, vec3_two_ex1] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y - 3 = 0 := by linear_combination heval
    have hevalC : C (y - 3) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_sub, map_mul, map_zero, map_one, map_ofNat,
      aeval_X, vec3_two_ex1, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex1C_5] at heval ⊢; rw [ex1Dir_5]
    simp only [eval_X, vec3_zero_ex1] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hevalC : C x = (0 : MvPolynomial (Fin 2) ℂ) := by rw [heval, map_zero]
    simp only [chartPoly_translationFrame, map_zero, map_one, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hevalC
  · rw [ex1C_6] at heval ⊢; rw [ex1Dir_6]
    simp only [map_add, eval_X, vec3_zero_ex1, vec3_one_ex1, vec3_two_ex1] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : x + y + 1 = 0 := by linear_combination heval
    have hevalC : C (x + y + 1) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_add, map_one, aeval_X,
      vec3_two_ex1, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC

private lemma ex1_ordinary_at (k : Fin 16) :
    IsOrdinarySingularityAt (pointMult Finset.univ ex1C (ex1Pt k)) (ex1Pt k)
      (arrangementPoly Finset.univ ex1C) := by
  rw [ex1_pointMult k]
  have aff_case (x y : ℂ) (hk : ex1Pt k = affPt x y)
      (hb_eq : pointBranchFinset Finset.univ ex1C (affPt x y) = ex1Branch k)
      (hcard : 2 ≤ (ex1Branch k).card)
      (hdet : ((ex1Branch k : Finset (Fin 7)) : Set (Fin 7)).Pairwise
        fun i j ↦ ex1Dir i x y 0 * ex1Dir j x y 1 - ex1Dir i x y 1 * ex1Dir j x y 0 ≠ 0) :
      IsOrdinarySingularityAt (ex1Mult k) (ex1Pt k) (arrangementPoly Finset.univ ex1C) := by
    rw [hk, ← ex1Branch_card k]
    refine isOrdinarySingularityAt_arrangementPoly_of_chartPoly ex1_isConicLineArrangement.1
      (isFrameAt_affPt x y) hb_eq hcard (fun i hi ↦ ?_) hdet
    have hip : affPt x y ∈ projZeroLocus (ex1C i) :=
      (mem_pointBranchFinset_iff.mp (hb_eq ▸ hi)).2
    exact ex1_chart_linear i x y ((mem_projZeroLocus_affPt (ex1C_isHomogeneous i) x y).mp hip)
  have hsymm (x y : ℂ) (a b : Fin 7) :
      (ex1Dir a x y 0 * ex1Dir b x y 1 - ex1Dir a x y 1 * ex1Dir b x y 0 ≠ 0) →
      (ex1Dir b x y 0 * ex1Dir a x y 1 - ex1Dir b x y 1 * ex1Dir a x y 0 ≠ 0) :=
    det_two_symm (fun i ↦ ex1Dir i x y) a b
  rcases fin16_cases_ex1 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine aff_case 0 5 rfl (ex1_pointBranchFinset 0) (by decide) ?_
    exact pairwise_quad_of_symm (hsymm 0 5)
      (by simp [ex1Dir]; norm_num) (by simp [ex1Dir]; norm_num) (by simp [ex1Dir]; norm_num)
      (by simp [ex1Dir]; norm_num) (by simp [ex1Dir]) (by simp [ex1Dir])
  · refine aff_case (-2) (-1) rfl (ex1_pointBranchFinset 1) (by decide) ?_
    exact pairwise_triple_of_symm (hsymm (-2) (-1))
      (by simp [ex1Dir]; norm_num) (by simp [ex1Dir]) (by simp [ex1Dir])
  · refine aff_case 2 (-1) rfl (ex1_pointBranchFinset 2) (by decide) ?_
    exact pairwise_triple_of_symm (hsymm 2 (-1))
      (by simp [ex1Dir]; norm_num) (by simp [ex1Dir]) (by simp [ex1Dir])
  · refine aff_case 0 (-1) rfl (ex1_pointBranchFinset 3) (by decide) ?_
    exact pairwise_triple_of_symm (hsymm 0 (-1))
      (by simp [ex1Dir]) (by simp [ex1Dir]) (by simp [ex1Dir])
  · have hpt4 : ex1Pt 4 = infDiagPt 0 := rfl
    rw [hpt4]
    have hb4 : pointBranchFinset Finset.univ ex1C (infDiagPt 0) = {3, 4} := by
      rw [← hpt4, ex1_pointBranchFinset 4]; rfl
    have hcard4 : (2 : ℕ) = ({3, 4} : Finset (Fin 7)).card := by decide
    dsimp only [ex1Mult]; rw [hcard4]
    refine isOrdinarySingularityAt_arrangementPoly_of_chartPoly ex1_isConicLineArrangement.1
      (isFrameAt_frameInfDiag 0) hb4 (by decide)
      (v := fun i ↦ if i = 3 then ![1, 1] else ![1, -3]) (fun i hi ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex1C_3, chartPoly_frameInfDiag, vec3_two_ex1]
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex1C_4, chartPoly_frameInfDiag, vec3_two_ex1]; ring
    · exact pairwise_pair_of_symm (det_two_symm' _) (by norm_num)
  · refine aff_case 0 (-39 / 23) rfl (ex1_pointBranchFinset 5) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm 0 (-39 / 23)) (by simp [ex1Dir]; norm_num)
  · refine aff_case 0 3 rfl (ex1_pointBranchFinset 6) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm 0 3) (by simp [ex1Dir])
  · refine aff_case (-3) 3 rfl (ex1_pointBranchFinset 7) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm (-3) 3) (by simp [ex1Dir])
  · refine aff_case 3 3 rfl (ex1_pointBranchFinset 8) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm 3 3) (by simp [ex1Dir])
  · refine aff_case (-2 / 3) 3 rfl (ex1_pointBranchFinset 9) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm (-2 / 3) 3) (by simp [ex1Dir])
  · refine aff_case (2 / 3) 3 rfl (ex1_pointBranchFinset 10) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm (2 / 3) 3) (by simp [ex1Dir])
  · refine aff_case (-4) 3 rfl (ex1_pointBranchFinset 11) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm (-4) 3) (by simp [ex1Dir])
  · refine aff_case (-3 / 2) (1 / 2) rfl (ex1_pointBranchFinset 12) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm (-3 / 2) (1 / 2)) (by simp [ex1Dir]; norm_num)
  · refine aff_case 3 (-4) rfl (ex1_pointBranchFinset 13) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm 3 (-4)) (by simp [ex1Dir]; norm_num)
  · refine aff_case (-ex1Y1 - 1) ex1Y1 rfl (ex1_pointBranchFinset 14) (by decide) ?_
    refine pairwise_pair_of_symm (hsymm _ _) fun h0 ↦ ?_
    simp only [ex1Dir_0, ex1Dir_6, Matrix.cons_val_zero, Matrix.cons_val_one, ex1Y1] at h0
    apply ex1S_ne_zero; linear_combination (1 / 2 : ℂ) * h0
  · refine aff_case (-ex1Y2 - 1) ex1Y2 rfl (ex1_pointBranchFinset 15) (by decide) ?_
    refine pairwise_pair_of_symm (hsymm _ _) fun h0 ↦ ?_
    simp only [ex1Dir_0, ex1Dir_6, Matrix.cons_val_zero, Matrix.cons_val_one, ex1Y2] at h0
    apply ex1S_ne_zero; linear_combination -(1 / 2 : ℂ) * h0

/-- The conic-line arrangement of `6` lines and `1` smooth conic has only ordinary
singularities. -/
theorem ex1_hasOnlyOrdinarySingularities :
    HasOnlyOrdinarySingularities Finset.univ ex1C := by
  classical
  exact (hasOnlyOrdinary_and_le_four_ex1 ex1_isConicLineArrangement.1 Finset.univ_nonempty
    ex1Pt_injective ex1_projSingFinset_eq ex1_ordinary_at fun k ↦ by
      rw [ex1_pointMult]; fin_cases k <;> decide).1

/-- Every singularity of the conic-line arrangement `ex1C` has multiplicity at most `4`
(so quasi-homogeneity holds automatically). -/
theorem ex1_mult_le_four :
    ∀ p ∈ projSingLocus (arrangementPoly Finset.univ ex1C), pointMult Finset.univ ex1C p ≤ 4 := by
  classical
  exact (hasOnlyOrdinary_and_le_four_ex1 ex1_isConicLineArrangement.1 Finset.univ_nonempty
    ex1Pt_injective ex1_projSingFinset_eq ex1_ordinary_at fun k ↦ by
      rw [ex1_pointMult]; fin_cases k <;> decide).2

/-- Weak combinatorics `W(𝒞ℒ) = (6, 1; 12, 3, 1)` for `ex1C`. -/
theorem ex1_weakCombinatorics :
    degCount Finset.univ ex1Deg 1 = 6 ∧ degCount Finset.univ ex1Deg 2 = 1 ∧
      singCount Finset.univ ex1C 2 = 12 ∧ singCount Finset.univ ex1C 3 = 3 ∧
      singCount Finset.univ ex1C 4 = 1 ∧ ∀ r ≥ 5, singCount Finset.univ ex1C r = 0 := by
  classical
  have hcnt (r : ℕ) : singCount Finset.univ ex1C r =
      ∑ k : Fin 16, if ex1Mult k = r then 1 else 0 := by
    rw [singCount_eq_sum_ex1 ex1Pt_injective ex1_projSingFinset_eq r]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ex1_pointMult k]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [degCount_eq_card_filter]; decide
  · rw [degCount_eq_card_filter]; decide
  · rw [hcnt 2]; decide
  · rw [hcnt 3]; decide
  · rw [hcnt 4]; decide
  · exact singCount_eq_zero_of_le_ex1 ex1Pt_injective ex1_projSingFinset_eq
      (fun k ↦ by rw [ex1_pointMult]; fin_cases k <;> decide) hr

/-- Combinatorial Poincaré polynomial `𝔓(𝒞ℒ; t) = 1 + 7t + 16t²` for `ex1C`. -/
theorem ex1_combinatorialPoincarePoly :
    combinatorialPoincarePoly Finset.univ ex1Deg ex1C =
      1 + Polynomial.C 7 * Polynomial.X + Polynomial.C 16 * Polynomial.X ^ 2 := by
  obtain ⟨hd1, hd2, hn2, hn3, hn4, hn5⟩ := ex1_weakCombinatorics
  rw [combinatorialPoincarePoly_def, hd1, hd2]
  have hsum : (∑ r ∈ (Finset.Icc 2 7 : Finset ℕ),
      ((r : ℚ) - 1) * (singCount Finset.univ ex1C r : ℚ)) = 21 := by
    rw [show (Finset.Icc 2 7 : Finset ℕ) = {2, 3, 4, 5, 6, 7} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hn2, hn3, hn4, hn5 5 (by omega), hn5 6 (by omega), hn5 7 (by omega)]
    norm_num
  have hcard : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  rw [hcard, hsum]
  norm_num

/-- The combinatorial Poincaré polynomial `1 + 7t + 16t²` of `ex1C` does not split over `ℚ`. -/
theorem ex1_not_splits : ¬ (combinatorialPoincarePoly Finset.univ ex1Deg ex1C).Splits := by
  rw [ex1_combinatorialPoincarePoly]
  exact not_splits_one_add_quadratic_of_disc_neg (by norm_num) (by norm_num)

/-- The conic-line arrangement `ex1C` is not free (via splitting failure of `𝔓(𝒞ℒ; t)`). -/
theorem ex1_not_free : ¬ IsFreePlaneCurve 8 (arrangementPoly Finset.univ ex1C) := by
  have hdeg : (∑ i ∈ (Finset.univ : Finset (Fin 7)), ex1Deg i) = 8 := by decide
  intro hfree
  exact ex1_not_splits (conicLine_combinatorialPoincarePoly_splits_of_mult_le_four
    ex1_isConicLineArrangement ex1_hasOnlyOrdinarySingularities ex1_mult_le_four (hdeg ▸ hfree))

end Example1

end Papers.arxiv_2412_08436
