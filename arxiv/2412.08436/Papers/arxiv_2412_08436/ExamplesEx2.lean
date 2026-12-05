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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Conic-Line Arrangement Example 2

Formalization of Example 2 from Section 3 of Piotr Pokora, *"On Poincaré polynomials for plane
curves with quasi-homogeneous singularities"* (`arXiv:2412.08436`, Bull. London Math. Soc. 2025,
`source.tex`, lines 258--268):
an arrangement of `9` lines and `1` smooth conic with weak combinatorics `(9, 1; 6, 4, 6)`,
total Tjurina number `τ(𝒞ℒ) = 76`, freeness of degree `11` with exponents `(4, 6)` via
Hilbert--Burch cross product of degree-`4` and degree-`6` syzygies, and combinatorial Poincaré
polynomial `𝔓(𝒞ℒ; t) = 1 + 10t + 24t² = (1 + 4t)(1 + 6t)` splitting over `ℚ`.

## Main declarations
- `Papers.«arxiv-2412.08436».ex2C`, `ex2Deg`, `ex2_isConicLineArrangement`,
  `ex2_hasOnlyOrdinarySingularities`, `ex2_mult_le_four`, `ex2_weakCombinatorics`,
  `ex2_totalTjurinaNumber`, `ex2_isFreePlaneCurve`, `ex2_combinatorialPoincarePoly`,
  `ex2_combinatorialPoincarePoly_eq_mul`, `ex2_combinatorialPoincarePoly_splits`

## Source correspondence
- Section 3, Example 2 (`source.tex`, lines 258--268): `ex2C`, `ex2Deg`,
  `ex2_isConicLineArrangement`, `ex2_hasOnlyOrdinarySingularities`, `ex2_weakCombinatorics`,
  `ex2_totalTjurinaNumber`, `ex2_isFreePlaneCurve`, `ex2_combinatorialPoincarePoly`,
  `ex2_combinatorialPoincarePoly_eq_mul`, `ex2_combinatorialPoincarePoly_splits`.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open Finset MvPolynomial
open scoped BigOperators

private lemma vec3_zero_ex2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one_ex2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two_ex2 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma pderiv_X_sq_ex2 (i j : Fin 3) :
    pderiv i (X j ^ 2 : PlanePoly) = if i = j then C 2 * X j else 0 := by
  by_cases hij : i = j <;> simp [hij, pderiv_X, map_ofNat]

private lemma fin10_cases_ex2 (i : Fin 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  fin_cases i <;> decide

private lemma fin16_cases_ex2 (k : Fin 16) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by
  fin_cases k <;> decide

private lemma singCount_eq_sum_ex2
    {ι : Type*} {s : Finset ι} {C : ι → PlanePoly} {N : ℕ} {pt : Fin N → ProjPlane}
    (hpt : Function.Injective pt)
    (hsing : projSingFinset (arrangementPoly s C) = Finset.univ.map ⟨pt, hpt⟩) (r : ℕ) :
    singCount s C r = ∑ k : Fin N, if pointMult s C (pt k) = r then 1 else 0 := by
  classical
  rw [singCount_eq_card_filter, hsing, card_map_filter_eq_sum pt hpt]

private lemma singCount_eq_zero_of_le_ex2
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

private lemma hasOnlyOrdinary_and_le_four_ex2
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

section Example2

/-- The `10` defining homogeneous ternary forms of the `9`-line and `1`-conic arrangement:
`9` lines `x, y, x - z, x + z, y - z, y + z, y - x - z, y - x + z, y - x` and `1` smooth conic
`-x² + xy - y² + z²`. -/
noncomputable def ex2C (i : Fin 10) : PlanePoly :=
  match i.1 with
  | 0 => X 0
  | 1 => X 1
  | 2 => X 0 - X 2
  | 3 => X 0 + X 2
  | 4 => X 1 - X 2
  | 5 => X 1 + X 2
  | 6 => X 1 - X 0 - X 2
  | 7 => X 1 - X 0 + X 2
  | 8 => X 1 - X 0
  | _ => -X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2

private lemma ex2C_0 : ex2C 0 = X 0 := rfl
private lemma ex2C_1 : ex2C 1 = X 1 := rfl
private lemma ex2C_2 : ex2C 2 = X 0 - X 2 := rfl
private lemma ex2C_3 : ex2C 3 = X 0 + X 2 := rfl
private lemma ex2C_4 : ex2C 4 = X 1 - X 2 := rfl
private lemma ex2C_5 : ex2C 5 = X 1 + X 2 := rfl
private lemma ex2C_6 : ex2C 6 = X 1 - X 0 - X 2 := rfl
private lemma ex2C_7 : ex2C 7 = X 1 - X 0 + X 2 := rfl
private lemma ex2C_8 : ex2C 8 = X 1 - X 0 := rfl
private lemma ex2C_9 : ex2C 9 = -X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2 := rfl

/-- Component degrees `(1, 1, 1, 1, 1, 1, 1, 1, 1, 2)` of `ex2C`. -/
def ex2Deg (i : Fin 10) : ℕ :=
  match i.1 with
  | 9 => 2
  | _ => 1

private lemma ex2Deg_0 : ex2Deg 0 = 1 := rfl
private lemma ex2Deg_1 : ex2Deg 1 = 1 := rfl
private lemma ex2Deg_2 : ex2Deg 2 = 1 := rfl
private lemma ex2Deg_3 : ex2Deg 3 = 1 := rfl
private lemma ex2Deg_4 : ex2Deg 4 = 1 := rfl
private lemma ex2Deg_5 : ex2Deg 5 = 1 := rfl
private lemma ex2Deg_6 : ex2Deg 6 = 1 := rfl
private lemma ex2Deg_7 : ex2Deg 7 = 1 := rfl
private lemma ex2Deg_8 : ex2Deg 8 = 1 := rfl
private lemma ex2Deg_9 : ex2Deg 9 = 2 := rfl

private def ex2EvalI (i : Fin 10) (v : Fin 3 → ℤ) : ℤ :=
  match i.1 with
  | 0 => v 0
  | 1 => v 1
  | 2 => v 0 - v 2
  | 3 => v 0 + v 2
  | 4 => v 1 - v 2
  | 5 => v 1 + v 2
  | 6 => v 1 - v 0 - v 2
  | 7 => v 1 - v 0 + v 2
  | 8 => v 1 - v 0
  | _ => -v 0 ^ 2 + v 0 * v 1 - v 1 ^ 2 + v 2 ^ 2

private lemma ex2EvalI_0 (v : Fin 3 → ℤ) : ex2EvalI 0 v = v 0 := rfl
private lemma ex2EvalI_1 (v : Fin 3 → ℤ) : ex2EvalI 1 v = v 1 := rfl
private lemma ex2EvalI_2 (v : Fin 3 → ℤ) : ex2EvalI 2 v = v 0 - v 2 := rfl
private lemma ex2EvalI_3 (v : Fin 3 → ℤ) : ex2EvalI 3 v = v 0 + v 2 := rfl
private lemma ex2EvalI_4 (v : Fin 3 → ℤ) : ex2EvalI 4 v = v 1 - v 2 := rfl
private lemma ex2EvalI_5 (v : Fin 3 → ℤ) : ex2EvalI 5 v = v 1 + v 2 := rfl
private lemma ex2EvalI_6 (v : Fin 3 → ℤ) : ex2EvalI 6 v = v 1 - v 0 - v 2 := rfl
private lemma ex2EvalI_7 (v : Fin 3 → ℤ) : ex2EvalI 7 v = v 1 - v 0 + v 2 := rfl
private lemma ex2EvalI_8 (v : Fin 3 → ℤ) : ex2EvalI 8 v = v 1 - v 0 := rfl
private lemma ex2EvalI_9 (v : Fin 3 → ℤ) :
    ex2EvalI 9 v = -v 0 ^ 2 + v 0 * v 1 - v 1 ^ 2 + v 2 ^ 2 := rfl

private lemma ex2C_eval_int (i : Fin 10) (v : Fin 3 → ℤ) :
    eval (fun c ↦ (v c : ℂ)) (ex2C i) = ((ex2EvalI i v : ℤ) : ℂ) := by
  rcases fin10_cases_ex2 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [ex2C_0, ex2EvalI_0]
  · simp [ex2C_1, ex2EvalI_1]
  · simp [ex2C_2, ex2EvalI_2]
  · simp [ex2C_3, ex2EvalI_3]
  · simp [ex2C_4, ex2EvalI_4]
  · simp [ex2C_5, ex2EvalI_5]
  · simp [ex2C_6, ex2EvalI_6]
  · simp [ex2C_7, ex2EvalI_7]
  · simp [ex2C_8, ex2EvalI_8]
  · simp [ex2C_9, ex2EvalI_9]

private lemma ex2C_isHomogeneous (i : Fin 10) : (ex2C i).IsHomogeneous (ex2Deg i) := by
  rcases fin10_cases_ex2 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex2C_0, ex2Deg_0]; exact isHomogeneous_X_three 0
  · rw [ex2C_1, ex2Deg_1]; exact isHomogeneous_X_three 1
  · rw [ex2C_2, ex2Deg_2]; exact (isHomogeneous_X_three 0).sub (isHomogeneous_X_three 2)
  · rw [ex2C_3, ex2Deg_3]; exact (isHomogeneous_X_three 0).add (isHomogeneous_X_three 2)
  · rw [ex2C_4, ex2Deg_4]; exact (isHomogeneous_X_three 1).sub (isHomogeneous_X_three 2)
  · rw [ex2C_5, ex2Deg_5]; exact (isHomogeneous_X_three 1).add (isHomogeneous_X_three 2)
  · rw [ex2C_6, ex2Deg_6]
    exact ((isHomogeneous_X_three 1).sub (isHomogeneous_X_three 0)).sub (isHomogeneous_X_three 2)
  · rw [ex2C_7, ex2Deg_7]
    exact ((isHomogeneous_X_three 1).sub (isHomogeneous_X_three 0)).add (isHomogeneous_X_three 2)
  · rw [ex2C_8, ex2Deg_8]; exact (isHomogeneous_X_three 1).sub (isHomogeneous_X_three 0)
  · rw [ex2C_9, ex2Deg_9]
    have h0 : (-X 0 ^ 2 : PlanePoly).IsHomogeneous 2 := ((isHomogeneous_X_three 0).pow 2).neg
    have h01 : (X 0 * X 1 : PlanePoly).IsHomogeneous 2 :=
      (isHomogeneous_X_three 0).mul (isHomogeneous_X_three 1)
    have h1 : (X 1 ^ 2 : PlanePoly).IsHomogeneous 2 := (isHomogeneous_X_three 1).pow 2
    have h2 : (X 2 ^ 2 : PlanePoly).IsHomogeneous 2 := (isHomogeneous_X_three 2).pow 2
    exact ((h0.add h01).sub h1).add h2

private lemma ex2C_smooth (i : Fin 10) : IsSmoothPlaneCurve (ex2Deg i) (ex2C i) := by
  have hhom := ex2C_isHomogeneous i
  rcases fin10_cases_ex2 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex2Deg_0] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [ex2C_0] at h
  · rw [ex2Deg_1] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [ex2C_1] at h
  · rw [ex2Deg_2] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [ex2C_2, vec3_two_ex2] at h
  · rw [ex2Deg_3] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [ex2C_3, vec3_two_ex2] at h
  · rw [ex2Deg_4] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [ex2C_4, vec3_two_ex2] at h
  · rw [ex2Deg_5] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [ex2C_5, vec3_two_ex2] at h
  · rw [ex2Deg_6] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [ex2C_6, vec3_two_ex2] at h
  · rw [ex2Deg_7] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [ex2C_7, vec3_two_ex2] at h
  · rw [ex2Deg_8] at hhom ⊢
    exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [ex2C_8] at h
  · rw [ex2Deg_9] at hhom ⊢
    refine isSmoothPlaneCurve_two_of_projSingLocus_eq_empty hhom ?_
    refine Set.eq_empty_of_subset_empty fun p hp ↦ ?_
    have hp' := (mem_projSingLocus_iff_forall_pderiv hhom (by omega)).mp hp
    have hev (k : Fin 3) : eval p.rep (pderiv k (ex2C 9)) = 0 :=
      (mem_projZeroLocus_iff_eval_rep hhom.pderiv p).mp (hp' k)
    have h0 : -2 * p.rep 0 + p.rep 1 = 0 := by
      have h : (-2 : ℂ) * p.rep 0 + p.rep 1 = 0 := by simpa [ex2C_9] using hev 0
      exact h
    have h1 : p.rep 0 - 2 * p.rep 1 = 0 := by
      have h : p.rep 0 - 2 * p.rep 1 = 0 := by
        have h' := hev 1
        rw [ex2C_9] at h'
        simpa using h'
      exact h
    have h2 : p.rep 2 = 0 := by
      have h' := hev 2
      rw [ex2C_9] at h'
      simpa using h'
    apply p.rep_ne_zero; ext k; fin_cases k
    · change p.rep 0 = 0; linear_combination -(2 / 3 : ℂ) * h0 - (1 / 3 : ℂ) * h1
    · change p.rep 1 = 0; linear_combination -(1 / 3 : ℂ) * h0 - (2 / 3 : ℂ) * h1
    · exact h2

private lemma ex2C_pairwise_ne :
    ((Finset.univ : Finset (Fin 10)) : Set (Fin 10)).Pairwise
      fun i j ↦ projZeroLocus (ex2C i) ≠ projZeroLocus (ex2C j) := by
  have hsymm : Std.Symm (fun i j : Fin 10 ↦ projZeroLocus (ex2C i) ≠ projZeroLocus (ex2C j)) :=
    ⟨fun _ _ h ↦ h.symm⟩
  suffices hlt : ∀ {i j : Fin 10}, i < j → projZeroLocus (ex2C i) ≠ projZeroLocus (ex2C j) by
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt h
    · exact (hij rfl).elim
    · exact hsymm.symm _ _ (hlt h)
  intro i j hij
  have sep (v : Fin 3 → ℤ) (hv : v ≠ 0) (hi : ex2EvalI i v = 0) (hj : ex2EvalI j v ≠ 0) :
      projZeroLocus (ex2C i) ≠ projZeroLocus (ex2C j) :=
    projZeroLocus_ne_of_exists_eval (ex2C_isHomogeneous i) (ex2C_isHomogeneous j)
      (fun c ↦ (v c : ℂ))
      (fun h0 ↦ hv (funext fun c ↦ Int.cast_injective
        (show ((v c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by simpa using congrFun h0 c)))
      (by rw [ex2C_eval_int, hi, Int.cast_zero])
      (by rw [ex2C_eval_int]; exact Int.cast_ne_zero.mpr hj)
  rcases fin10_cases_ex2 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin10_cases_ex2 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hij (by decide)
    | exact sep ![0, 1, 0] (by decide) (by decide) (by decide)
    | exact sep ![0, 0, 1] (by decide) (by decide) (by decide)
    | exact sep ![1, 0, 0] (by decide) (by decide) (by decide)
    | exact sep ![1, 0, 1] (by decide) (by decide) (by decide)
    | exact sep ![0, 1, 1] (by decide) (by decide) (by decide)
    | exact sep ![2, 1, 1] (by decide) (by decide) (by decide)
    | exact sep ![1, 2, 1] (by decide) (by decide) (by decide)

/-- `ex2C` is a conic-line arrangement of `9` lines and `1` smooth conic. -/
theorem ex2_isConicLineArrangement : IsConicLineArrangement Finset.univ ex2Deg ex2C :=
  ⟨⟨fun i _ ↦ ex2C_smooth i, ex2C_pairwise_ne⟩,
    fun i _ ↦ by rcases fin10_cases_ex2 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide⟩

private def ex2PtVecI (k : Fin 16) : Fin 3 → ℤ :=
  match k.1 with
  | 0 => ![-1, -1, 1]
  | 1 => ![-1, 0, 1]
  | 2 => ![0, -1, 1]
  | 3 => ![0, 1, 1]
  | 4 => ![1, 0, 1]
  | 5 => ![1, 1, 1]
  | 6 => ![0, 0, 1]
  | 7 => ![0, 1, 0]
  | 8 => ![1, 0, 0]
  | 9 => ![1, 1, 0]
  | 10 => ![-1, 1, 1]
  | 11 => ![1, -1, 1]
  | 12 => ![-1, -2, 1]
  | 13 => ![1, 2, 1]
  | 14 => ![-2, -1, 1]
  | _ => ![2, 1, 1]

private def ex2PtVec (k : Fin 16) : Fin 3 → ℂ := fun c ↦ (ex2PtVecI k c : ℂ)

private lemma ex2PtVec_ne_zero (k : Fin 16) : ex2PtVec k ≠ 0 := by
  have hq : ex2PtVecI k ≠ 0 := by revert k; decide
  exact fun h0 ↦ hq (funext fun c ↦ Int.cast_injective
    (show ((ex2PtVecI k c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by simpa [ex2PtVec] using congrFun h0 c))

private noncomputable def ex2Pt (k : Fin 16) : ProjPlane :=
  Projectivization.mk ℂ (ex2PtVec k) (ex2PtVec_ne_zero k)

private lemma ex2Pt_injective : Function.Injective ex2Pt := by
  have hdec : ∀ k₁ k₂ : Fin 16, (∀ c : Fin 3, ex2PtVecI k₁ c = ex2PtVecI k₂ c) → k₁ = k₂ := by
    decide
  refine mkProj_injective_of_normalized ex2PtVec ex2PtVec_ne_zero ?_ ?_
  · intro k
    have hq : ex2PtVecI k 2 = 1 ∨
        (ex2PtVecI k 0 = 1 ∧ ex2PtVecI k 2 = 0) ∨
        (ex2PtVecI k 0 = 0 ∧ ex2PtVecI k 1 = 1 ∧ ex2PtVecI k 2 = 0) := by
      revert k; decide
    rcases hq with h | ⟨h0, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl (by simp [ex2PtVec, h])
    · exact Or.inr (Or.inl ⟨by simp [ex2PtVec, h0], by simp [ex2PtVec, h2]⟩)
    · exact Or.inr (Or.inr ⟨by simp [ex2PtVec, h0], by simp [ex2PtVec, h1],
        by simp [ex2PtVec, h2]⟩)
  · intro k₁ k₂ heq
    exact hdec k₁ k₂ fun c ↦
      Int.cast_injective (show ((ex2PtVecI k₁ c : ℤ) : ℂ) = ((ex2PtVecI k₂ c : ℤ) : ℂ) from
        congrFun heq c)

private def ex2Branch (k : Fin 16) : Finset (Fin 10) :=
  match k.1 with
  | 0 => {3, 5, 8, 9}
  | 1 => {1, 3, 6, 9}
  | 2 => {0, 5, 7, 9}
  | 3 => {0, 4, 6, 9}
  | 4 => {1, 2, 7, 9}
  | 5 => {2, 4, 8, 9}
  | 6 => {0, 1, 8}
  | 7 => {0, 2, 3}
  | 8 => {1, 4, 5}
  | 9 => {6, 7, 8}
  | 10 => {3, 4}
  | 11 => {2, 5}
  | 12 => {3, 7}
  | 13 => {2, 6}
  | 14 => {5, 6}
  | _ => {4, 7}

private def ex2Mult (k : Fin 16) : ℕ :=
  match k.1 with
  | 0 | 1 | 2 | 3 | 4 | 5 => 4
  | 6 | 7 | 8 | 9 => 3
  | _ => 2

private lemma ex2Branch_card (k : Fin 16) : (ex2Branch k).card = ex2Mult k := by
  fin_cases k <;> decide

private lemma ex2_pointBranchFinset (k : Fin 16) :
    pointBranchFinset Finset.univ ex2C (ex2Pt k) = ex2Branch k := by
  have hdec : ∀ (k' : Fin 16) (i : Fin 10), ex2EvalI i (ex2PtVecI k') = 0 ↔ i ∈ ex2Branch k' := by
    decide
  refine pointBranchFinset_eq_of_iff Finset.univ (ex2Branch k) ex2C (ex2Pt k)
    (Finset.subset_univ _) fun i _ ↦ ?_
  rw [ex2Pt, mem_projZeroLocus_mk (ex2C_isHomogeneous i)]
  change eval (fun c ↦ (ex2PtVecI k c : ℂ)) (ex2C i) = 0 ↔ i ∈ ex2Branch k
  rw [ex2C_eval_int, Int.cast_eq_zero]
  exact hdec k i

private lemma ex2_pointMult (k : Fin 16) : pointMult Finset.univ ex2C (ex2Pt k) = ex2Mult k := by
  rw [pointMult_def, ex2_pointBranchFinset, ex2Branch_card]

private lemma ex2_mem_image_of_aff_grid {x y : ℂ}
    (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) :
    affPt x y ∈ Finset.univ.map ⟨ex2Pt, ex2Pt_injective⟩ := by
  have mem_k (k : Fin 16) (hx' : x = ex2PtVec k 0) (hy' : y = ex2PtVec k 1)
      (hz' : ex2PtVec k 2 = 1) : affPt x y ∈ Finset.univ.map ⟨ex2Pt, ex2Pt_injective⟩ := by
    refine Finset.mem_map.mpr ⟨k, Finset.mem_univ _, ?_⟩
    dsimp only [Function.Embedding.coeFn_mk]
    rw [ex2Pt, affPt_def]
    congr 1; ext c; fin_cases c <;> simp [hx', hy', hz']
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact mem_k 6 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
  · exact mem_k 3 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
  · exact mem_k 2 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
  · exact mem_k 4 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
  · exact mem_k 5 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
  · exact mem_k 11 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
  · exact mem_k 1 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
  · exact mem_k 10 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
  · exact mem_k 0 (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])

private lemma ex2_projSingFinset_eq :
    projSingFinset (arrangementPoly Finset.univ ex2C) =
      Finset.univ.map ⟨ex2Pt, ex2Pt_injective⟩ := by
  have htail_mem : ∀ a : Fin 10, a ∉ ({0, 2, 3} : Finset (Fin 10)) →
      a ∉ ({1, 4, 5} : Finset (Fin 10)) → a ∈ ({6, 7, 8, 9} : Finset (Fin 10)) := by
    decide
  refine projSingFinset_eq_of_iff Finset.univ ex2_isConicLineArrangement.1
    Finset.univ_nonempty (Finset.univ.map ⟨ex2Pt, ex2Pt_injective⟩) fun p ↦ ?_
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s₁.card)
    have hip : p ∈ projZeroLocus (ex2C i) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hi)).2
    have hjp : p ∈ projZeroLocus (ex2C j) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hj)).2
    rcases eq_affPt_or_z_zero p with ⟨x, y, rfl⟩ | ⟨u, v, huv, rfl⟩
    · have mem_k (k : Fin 16) (hx : x = ex2PtVec k 0) (hy : y = ex2PtVec k 1)
          (hz : ex2PtVec k 2 = 1) : affPt x y ∈ Finset.univ.map ⟨ex2Pt, ex2Pt_injective⟩ := by
        refine Finset.mem_map.mpr ⟨k, Finset.mem_univ _, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [ex2Pt, affPt_def]
        congr 1; ext c; fin_cases c <;> simp [hx, hy, hz]
      have hx_of_023 {a : Fin 10} (ha : a ∈ ({0, 2, 3} : Finset (Fin 10)))
          (hap : affPt x y ∈ projZeroLocus (ex2C a)) : x = 0 ∨ x = 1 ∨ x = -1 := by
        rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous a)] at hap
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · rw [ex2C_0, eval_X, vec3_zero_ex2] at hap; exact Or.inl hap
        · rw [ex2C_2, map_sub, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hap
          exact Or.inr (Or.inl (sub_eq_zero.mp hap))
        · rw [ex2C_3, map_add, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hap
          exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hap))
      have hy_of_145 {a : Fin 10} (ha : a ∈ ({1, 4, 5} : Finset (Fin 10)))
          (hap : affPt x y ∈ projZeroLocus (ex2C a)) : y = 0 ∨ y = 1 ∨ y = -1 := by
        rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous a)] at hap
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · rw [ex2C_1, eval_X, vec3_one_ex2] at hap; exact Or.inl hap
        · rw [ex2C_4, map_sub, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hap
          exact Or.inr (Or.inl (sub_eq_zero.mp hap))
        · rw [ex2C_5, map_add, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hap
          exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hap))
      have h6_eq : eval ![x, y, 1] (ex2C 6) = y - x - 1 := by
        rw [ex2C_6]; simp
      have h7_eq : eval ![x, y, 1] (ex2C 7) = y - x + 1 := by
        rw [ex2C_7]; simp
      have h8_eq : eval ![x, y, 1] (ex2C 8) = y - x := by
        rw [ex2C_8]; simp
      have h9_eq : eval ![x, y, 1] (ex2C 9) = -x ^ 2 + x * y - y ^ 2 + 1 := by
        rw [ex2C_9]; simp
      have hfrom_x {b : Fin 10} (hb : b ∈ ({6, 7, 8, 9} : Finset (Fin 10)))
          (hx : x = 0 ∨ x = 1 ∨ x = -1) (hbp : affPt x y ∈ projZeroLocus (ex2C b)) :
          affPt x y ∈ Finset.univ.map ⟨ex2Pt, ex2Pt_injective⟩ := by
        rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous b)] at hbp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · rw [h6_eq] at hbp
          rcases hx with rfl | rfl | rfl
          · exact ex2_mem_image_of_aff_grid (Or.inl rfl)
              (Or.inr (Or.inl (by linear_combination hbp)))
          · exact mem_k 13 (by simp [ex2PtVec, ex2PtVecI])
              (by simp only [ex2PtVec, ex2PtVecI]; norm_num; linear_combination hbp)
              (by simp [ex2PtVec, ex2PtVecI])
          · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr rfl))
              (Or.inl (by linear_combination hbp))
        · rw [h7_eq] at hbp
          rcases hx with rfl | rfl | rfl
          · exact ex2_mem_image_of_aff_grid (Or.inl rfl)
              (Or.inr (Or.inr (by linear_combination hbp)))
          · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl rfl))
              (Or.inl (by linear_combination hbp))
          · exact mem_k 12 (by simp [ex2PtVec, ex2PtVecI])
              (by simp only [ex2PtVec, ex2PtVecI]; norm_num; linear_combination hbp)
              (by simp [ex2PtVec, ex2PtVecI])
        · rw [h8_eq] at hbp
          rcases hx with rfl | rfl | rfl
          · exact ex2_mem_image_of_aff_grid (Or.inl rfl)
              (Or.inl (by linear_combination hbp))
          · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl rfl))
              (Or.inr (Or.inl (by linear_combination hbp)))
          · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr rfl))
              (Or.inr (Or.inr (by linear_combination hbp)))
        · rw [h9_eq] at hbp
          rcases hx with rfl | rfl | rfl
          · have hfac : -(y - 1) * (y + 1) = 0 := by linear_combination hbp
            rcases mul_eq_zero.mp hfac with hy1 | hy2
            · exact ex2_mem_image_of_aff_grid (Or.inl rfl)
                (Or.inr (Or.inl (by linear_combination -hy1)))
            · exact ex2_mem_image_of_aff_grid (Or.inl rfl)
                (Or.inr (Or.inr (by linear_combination hy2)))
          · have hfac : -y * (y - 1) = 0 := by linear_combination hbp
            rcases mul_eq_zero.mp hfac with hy0 | hy1
            · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl rfl))
                (Or.inl (by linear_combination -hy0))
            · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl rfl))
                (Or.inr (Or.inl (by linear_combination hy1)))
          · have hfac : -y * (y + 1) = 0 := by linear_combination hbp
            rcases mul_eq_zero.mp hfac with hy0 | hy1
            · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr rfl))
                (Or.inl (by linear_combination -hy0))
            · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr rfl))
                (Or.inr (Or.inr (by linear_combination hy1)))
      have hfrom_y {b : Fin 10} (hb : b ∈ ({6, 7, 8, 9} : Finset (Fin 10)))
          (hy : y = 0 ∨ y = 1 ∨ y = -1) (hbp : affPt x y ∈ projZeroLocus (ex2C b)) :
          affPt x y ∈ Finset.univ.map ⟨ex2Pt, ex2Pt_injective⟩ := by
        rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous b)] at hbp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · rw [h6_eq] at hbp
          rcases hy with rfl | rfl | rfl
          · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr (by linear_combination -hbp)))
              (Or.inl rfl)
          · exact ex2_mem_image_of_aff_grid (Or.inl (by linear_combination -hbp))
              (Or.inr (Or.inl rfl))
          · exact mem_k 14 (by simp only [ex2PtVec, ex2PtVecI]; norm_num; linear_combination -hbp)
              (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
        · rw [h7_eq] at hbp
          rcases hy with rfl | rfl | rfl
          · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl (by linear_combination -hbp)))
              (Or.inl rfl)
          · exact mem_k 15 (by simp only [ex2PtVec, ex2PtVecI]; norm_num; linear_combination -hbp)
              (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
          · exact ex2_mem_image_of_aff_grid (Or.inl (by linear_combination -hbp))
              (Or.inr (Or.inr rfl))
        · rw [h8_eq] at hbp
          rcases hy with rfl | rfl | rfl
          · exact ex2_mem_image_of_aff_grid (Or.inl (by linear_combination -hbp)) (Or.inl rfl)
          · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl (by linear_combination -hbp)))
              (Or.inr (Or.inl rfl))
          · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr (by linear_combination -hbp)))
              (Or.inr (Or.inr rfl))
        · rw [h9_eq] at hbp
          rcases hy with rfl | rfl | rfl
          · have hfac : -(x - 1) * (x + 1) = 0 := by linear_combination hbp
            rcases mul_eq_zero.mp hfac with hx1 | hx2
            · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl (by linear_combination -hx1)))
                (Or.inl rfl)
            · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr (by linear_combination hx2)))
                (Or.inl rfl)
          · have hfac : -x * (x - 1) = 0 := by linear_combination hbp
            rcases mul_eq_zero.mp hfac with hx0 | hx1
            · exact ex2_mem_image_of_aff_grid (Or.inl (by linear_combination -hx0))
                (Or.inr (Or.inl rfl))
            · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl (by linear_combination hx1)))
                (Or.inr (Or.inl rfl))
          · have hfac : -x * (x + 1) = 0 := by linear_combination hbp
            rcases mul_eq_zero.mp hfac with hx0 | hx1
            · exact ex2_mem_image_of_aff_grid (Or.inl (by linear_combination -hx0))
                (Or.inr (Or.inr rfl))
            · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr (by linear_combination hx1)))
                (Or.inr (Or.inr rfl))
      by_cases hi0 : i ∈ ({0, 2, 3} : Finset (Fin 10))
      · by_cases hj0 : j ∈ ({0, 2, 3} : Finset (Fin 10))
        · exfalso
          rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous i)] at hip
          rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous j)] at hjp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi0 hj0
          rcases hi0 with rfl | rfl | rfl <;> rcases hj0 with rfl | rfl | rfl
          · exact hij rfl
          · rw [ex2C_0, eval_X, vec3_zero_ex2] at hip
            rw [ex2C_2, map_sub, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hjp
            have hc : (1 : ℂ) = 0 := by linear_combination hip - hjp
            exact one_ne_zero hc
          · rw [ex2C_0, eval_X, vec3_zero_ex2] at hip
            rw [ex2C_3, map_add, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hjp
            have hc : (1 : ℂ) = 0 := by linear_combination -hip + hjp
            exact one_ne_zero hc
          · rw [ex2C_2, map_sub, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hip
            rw [ex2C_0, eval_X, vec3_zero_ex2] at hjp
            have hc : (1 : ℂ) = 0 := by linear_combination -hip + hjp
            exact one_ne_zero hc
          · exact hij rfl
          · rw [ex2C_2, map_sub, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hip
            rw [ex2C_3, map_add, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hjp
            have hc : (2 : ℂ) = 0 := by linear_combination -hip + hjp
            norm_num at hc
          · rw [ex2C_3, map_add, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hip
            rw [ex2C_0, eval_X, vec3_zero_ex2] at hjp
            have hc : (1 : ℂ) = 0 := by linear_combination hip - hjp
            exact one_ne_zero hc
          · rw [ex2C_3, map_add, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hip
            rw [ex2C_2, map_sub, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hjp
            have hc : (2 : ℂ) = 0 := by linear_combination hip - hjp
            norm_num at hc
          · exact hij rfl
        · by_cases hj1 : j ∈ ({1, 4, 5} : Finset (Fin 10))
          · exact ex2_mem_image_of_aff_grid (hx_of_023 hi0 hip) (hy_of_145 hj1 hjp)
          · exact hfrom_x (htail_mem j hj0 hj1) (hx_of_023 hi0 hip) hjp
      · by_cases hi1 : i ∈ ({1, 4, 5} : Finset (Fin 10))
        · by_cases hj0 : j ∈ ({0, 2, 3} : Finset (Fin 10))
          · exact ex2_mem_image_of_aff_grid (hx_of_023 hj0 hjp) (hy_of_145 hi1 hip)
          · by_cases hj1 : j ∈ ({1, 4, 5} : Finset (Fin 10))
            · exfalso
              rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous i)] at hip
              rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous j)] at hjp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 hj1
              rcases hi1 with rfl | rfl | rfl <;> rcases hj1 with rfl | rfl | rfl
              · exact hij rfl
              · rw [ex2C_1, eval_X, vec3_one_ex2] at hip
                rw [ex2C_4, map_sub, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hjp
                have hc : (1 : ℂ) = 0 := by linear_combination hip - hjp
                exact one_ne_zero hc
              · rw [ex2C_1, eval_X, vec3_one_ex2] at hip
                rw [ex2C_5, map_add, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hjp
                have hc : (1 : ℂ) = 0 := by linear_combination -hip + hjp
                exact one_ne_zero hc
              · rw [ex2C_4, map_sub, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hip
                rw [ex2C_1, eval_X, vec3_one_ex2] at hjp
                have hc : (1 : ℂ) = 0 := by linear_combination -hip + hjp
                exact one_ne_zero hc
              · exact hij rfl
              · rw [ex2C_4, map_sub, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hip
                rw [ex2C_5, map_add, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hjp
                have hc : (2 : ℂ) = 0 := by linear_combination -hip + hjp
                norm_num at hc
              · rw [ex2C_5, map_add, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hip
                rw [ex2C_1, eval_X, vec3_one_ex2] at hjp
                have hc : (1 : ℂ) = 0 := by linear_combination hip - hjp
                exact one_ne_zero hc
              · rw [ex2C_5, map_add, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hip
                rw [ex2C_4, map_sub, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hjp
                have hc : (2 : ℂ) = 0 := by linear_combination hip - hjp
                norm_num at hc
              · exact hij rfl
            · exact hfrom_y (htail_mem j hj0 hj1) (hy_of_145 hi1 hip) hjp
        · by_cases hj0 : j ∈ ({0, 2, 3} : Finset (Fin 10))
          · exact hfrom_x (htail_mem i hi0 hi1) (hx_of_023 hj0 hjp) hip
          · by_cases hj1 : j ∈ ({1, 4, 5} : Finset (Fin 10))
            · exact hfrom_y (htail_mem i hi0 hi1) (hy_of_145 hj1 hjp) hip
            · rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous i)] at hip
              rw [mem_projZeroLocus_affPt (ex2C_isHomogeneous j)] at hjp
              have hi_tail := htail_mem i hi0 hi1
              have hj_tail := htail_mem j hj0 hj1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi_tail hj_tail
              rcases hi_tail with rfl | rfl | rfl | rfl <;>
                rcases hj_tail with rfl | rfl | rfl | rfl
              · exact absurd rfl hij
              · rw [h6_eq] at hip; rw [h7_eq] at hjp
                exfalso; have hc : (2 : ℂ) = 0 := by linear_combination -hip + hjp
                norm_num at hc
              · rw [h6_eq] at hip; rw [h8_eq] at hjp
                exfalso; have hc : (1 : ℂ) = 0 := by linear_combination -hip + hjp
                exact one_ne_zero hc
              · rw [h6_eq] at hip; rw [h9_eq] at hjp
                have hfac : x * (x + 1) = 0 := by
                  linear_combination -hjp - (y + 1) * hip
                rcases mul_eq_zero.mp hfac with hx0 | hx1
                · exact ex2_mem_image_of_aff_grid (Or.inl hx0)
                    (Or.inr (Or.inl (by linear_combination hip + hx0)))
                · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr (by linear_combination hx1)))
                    (Or.inl (by linear_combination hip + hx1))
              · rw [h7_eq] at hip; rw [h6_eq] at hjp
                exfalso; have hc : (2 : ℂ) = 0 := by linear_combination hip - hjp
                norm_num at hc
              · exact absurd rfl hij
              · rw [h7_eq] at hip; rw [h8_eq] at hjp
                exfalso; have hc : (1 : ℂ) = 0 := by linear_combination hip - hjp
                exact one_ne_zero hc
              · rw [h7_eq] at hip; rw [h9_eq] at hjp
                have hfac : x * (x - 1) = 0 := by
                  linear_combination -hjp - (y - 1) * hip
                rcases mul_eq_zero.mp hfac with hx0 | hx1
                · exact ex2_mem_image_of_aff_grid (Or.inl hx0)
                    (Or.inr (Or.inr (by linear_combination hip + hx0)))
                · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl (by linear_combination hx1)))
                    (Or.inl (by linear_combination hip + hx1))
              · rw [h8_eq] at hip; rw [h6_eq] at hjp
                exfalso; have hc : (1 : ℂ) = 0 := by linear_combination hip - hjp
                exact one_ne_zero hc
              · rw [h8_eq] at hip; rw [h7_eq] at hjp
                exfalso; have hc : (1 : ℂ) = 0 := by linear_combination -hip + hjp
                exact one_ne_zero hc
              · exact absurd rfl hij
              · rw [h8_eq] at hip; rw [h9_eq] at hjp
                have hfac : (x - 1) * (x + 1) = 0 := by
                  linear_combination -hjp - y * hip
                rcases mul_eq_zero.mp hfac with hx1 | hx2
                · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl (by linear_combination hx1)))
                    (Or.inr (Or.inl (by linear_combination hip + hx1)))
                · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr (by linear_combination hx2)))
                    (Or.inr (Or.inr (by linear_combination hip + hx2)))
              · rw [h9_eq] at hip; rw [h6_eq] at hjp
                have hfac : x * (x + 1) = 0 := by
                  linear_combination -hip - (y + 1) * hjp
                rcases mul_eq_zero.mp hfac with hx0 | hx1
                · exact ex2_mem_image_of_aff_grid (Or.inl hx0)
                    (Or.inr (Or.inl (by linear_combination hjp + hx0)))
                · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr (by linear_combination hx1)))
                    (Or.inl (by linear_combination hjp + hx1))
              · rw [h9_eq] at hip; rw [h7_eq] at hjp
                have hfac : x * (x - 1) = 0 := by
                  linear_combination -hip - (y - 1) * hjp
                rcases mul_eq_zero.mp hfac with hx0 | hx1
                · exact ex2_mem_image_of_aff_grid (Or.inl hx0)
                    (Or.inr (Or.inr (by linear_combination hjp + hx0)))
                · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl (by linear_combination hx1)))
                    (Or.inl (by linear_combination hjp + hx1))
              · rw [h9_eq] at hip; rw [h8_eq] at hjp
                have hfac : (x - 1) * (x + 1) = 0 := by
                  linear_combination -hip - y * hjp
                rcases mul_eq_zero.mp hfac with hx1 | hx2
                · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inl (by linear_combination hx1)))
                    (Or.inr (Or.inl (by linear_combination hjp + hx1)))
                · exact ex2_mem_image_of_aff_grid (Or.inr (Or.inr (by linear_combination hx2)))
                    (Or.inr (Or.inr (by linear_combination hjp + hx2)))
              · exact absurd rfl hij
    · rcases eq_infYPt_or_infDiagPt huv with hinf | ⟨m, hinf⟩
      · rw [hinf]
        refine Finset.mem_map.mpr ⟨7, Finset.mem_univ _, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]
        refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
        ext c; fin_cases c <;> simp [ex2PtVec, ex2PtVecI]
      · rw [hinf, mem_projZeroLocus_infDiagPt (ex2C_isHomogeneous i)] at hip
        rw [hinf, mem_projZeroLocus_infDiagPt (ex2C_isHomogeneous j)] at hjp
        have hm01 (a : Fin 10) (hap : eval ![1, m, 0] (ex2C a) = 0) :
            m = 0 ∨ m = 1 ∨ a = 9 := by
          rcases fin10_cases_ex2 a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [ex2C_0, eval_X, vec3_zero_ex2] at hap; exact absurd hap one_ne_zero
          · rw [ex2C_1, eval_X, vec3_one_ex2] at hap; exact Or.inl hap
          · rw [ex2C_2, map_sub, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hap
            norm_num at hap
          · rw [ex2C_3, map_add, eval_X, eval_X, vec3_zero_ex2, vec3_two_ex2] at hap
            norm_num at hap
          · rw [ex2C_4, map_sub, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hap
            exact Or.inl (sub_zero m ▸ hap)
          · rw [ex2C_5, map_add, eval_X, eval_X, vec3_one_ex2, vec3_two_ex2] at hap
            exact Or.inl (add_zero m ▸ hap)
          · rw [ex2C_6, map_sub, map_sub, eval_X, eval_X, eval_X,
              vec3_zero_ex2, vec3_one_ex2, vec3_two_ex2] at hap
            exact Or.inr (Or.inl (by linear_combination hap))
          · rw [ex2C_7, map_add, map_sub, eval_X, eval_X, eval_X,
              vec3_zero_ex2, vec3_one_ex2, vec3_two_ex2] at hap
            exact Or.inr (Or.inl (by linear_combination hap))
          · rw [ex2C_8, map_sub, eval_X, eval_X, vec3_zero_ex2, vec3_one_ex2] at hap
            exact Or.inr (Or.inl (sub_eq_zero.mp hap))
          · exact Or.inr (Or.inr rfl)
        have hm_eq : m = 0 ∨ m = 1 := by
          rcases hm01 i hip with h | h | rfl
          · exact Or.inl h
          · exact Or.inr h
          · rcases hm01 j hjp with h | h | rfl
            · exact Or.inl h
            · exact Or.inr h
            · exact (hij rfl).elim
        rw [hinf]
        rcases hm_eq with rfl | rfl
        · refine Finset.mem_map.mpr ⟨8, Finset.mem_univ _, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
          ext c; fin_cases c <;> simp [ex2PtVec, ex2PtVecI]
        · refine Finset.mem_map.mpr ⟨9, Finset.mem_univ _, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
          ext c; fin_cases c <;> simp [ex2PtVec, ex2PtVecI]
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    rw [ex2_pointMult k]
    fin_cases k <;> decide

private noncomputable def ex2Dir (i : Fin 10) (x y : ℂ) : Fin 2 → ℂ :=
  match i.1 with
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 0]
  | 3 => ![1, 0]
  | 4 => ![0, 1]
  | 5 => ![0, 1]
  | 6 => ![-1, 1]
  | 7 => ![-1, 1]
  | 8 => ![-1, 1]
  | _ => ![-2 * x + y, x - 2 * y]

private lemma ex2Dir_0 (x y : ℂ) : ex2Dir 0 x y = ![1, 0] := rfl
private lemma ex2Dir_1 (x y : ℂ) : ex2Dir 1 x y = ![0, 1] := rfl
private lemma ex2Dir_2 (x y : ℂ) : ex2Dir 2 x y = ![1, 0] := rfl
private lemma ex2Dir_3 (x y : ℂ) : ex2Dir 3 x y = ![1, 0] := rfl
private lemma ex2Dir_4 (x y : ℂ) : ex2Dir 4 x y = ![0, 1] := rfl
private lemma ex2Dir_5 (x y : ℂ) : ex2Dir 5 x y = ![0, 1] := rfl
private lemma ex2Dir_6 (x y : ℂ) : ex2Dir 6 x y = ![-1, 1] := rfl
private lemma ex2Dir_7 (x y : ℂ) : ex2Dir 7 x y = ![-1, 1] := rfl
private lemma ex2Dir_8 (x y : ℂ) : ex2Dir 8 x y = ![-1, 1] := rfl
private lemma ex2Dir_9 (x y : ℂ) : ex2Dir 9 x y = ![-2 * x + y, x - 2 * y] := rfl

private lemma ex2_chart_linear (i : Fin 10) (x y : ℂ)
    (heval : eval ![x, y, 1] (ex2C i) = 0) :
    homogeneousComponent 1 (chartPoly (translationFrame ![x, y]) (ex2C i)) =
      C (ex2Dir i x y 0) * X 0 + C (ex2Dir i x y 1) * X 1 := by
  rcases fin10_cases_ex2 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex2C_0] at heval ⊢; rw [ex2Dir_0]
    simp only [eval_X, vec3_zero_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hevalC : C x = (0 : MvPolynomial (Fin 2) ℂ) := by rw [heval, map_zero]
    simp only [chartPoly_translationFrame, map_zero, map_one, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hevalC
  · rw [ex2C_1] at heval ⊢; rw [ex2Dir_1]
    simp only [eval_X, vec3_one_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hevalC : C y = (0 : MvPolynomial (Fin 2) ℂ) := by rw [heval, map_zero]
    simp only [chartPoly_translationFrame, map_zero, map_one, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hevalC
  · rw [ex2C_2] at heval ⊢; rw [ex2Dir_2]
    simp only [map_sub, eval_X, vec3_zero_ex2, vec3_two_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : x - 1 = 0 := by linear_combination heval
    have hevalC : C (x - 1) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_sub, map_zero, map_one, aeval_X,
      vec3_two_ex2, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex2C_3] at heval ⊢; rw [ex2Dir_3]
    simp only [map_add, eval_X, vec3_zero_ex2, vec3_two_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : x + 1 = 0 := by linear_combination heval
    have hevalC : C (x + 1) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_add, map_zero, map_one, aeval_X,
      vec3_two_ex2, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex2C_4] at heval ⊢; rw [ex2Dir_4]
    simp only [map_sub, eval_X, vec3_one_ex2, vec3_two_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y - 1 = 0 := by linear_combination heval
    have hevalC : C (y - 1) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_sub, map_zero, map_one, aeval_X,
      vec3_two_ex2, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex2C_5] at heval ⊢; rw [ex2Dir_5]
    simp only [map_add, eval_X, vec3_one_ex2, vec3_two_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y + 1 = 0 := by linear_combination heval
    have hevalC : C (y + 1) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_add, map_zero, map_one, aeval_X,
      vec3_two_ex2, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex2C_6] at heval ⊢; rw [ex2Dir_6]
    simp only [map_sub, eval_X, vec3_zero_ex2, vec3_one_ex2, vec3_two_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y - x - 1 = 0 := by linear_combination heval
    have hevalC : C (y - x - 1) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_sub, map_neg, map_one, aeval_X,
      vec3_two_ex2, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex2C_7] at heval ⊢; rw [ex2Dir_7]
    simp only [map_add, map_sub, eval_X, vec3_zero_ex2, vec3_one_ex2, vec3_two_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y - x + 1 = 0 := by linear_combination heval
    have hevalC : C (y - x + 1) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_add, map_sub, map_neg, map_one, aeval_X,
      vec3_two_ex2, Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex2C_8] at heval ⊢; rw [ex2Dir_8]
    simp only [map_sub, eval_X, vec3_zero_ex2, vec3_one_ex2] at heval
    refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
    have hlin : y - x = 0 := by linear_combination heval
    have hevalC : C (y - x) = (0 : MvPolynomial (Fin 2) ℂ) := by rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_sub, map_neg, map_one, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC
  · rw [ex2C_9] at heval ⊢; rw [ex2Dir_9]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, eval_X,
      vec3_zero_ex2, vec3_one_ex2, vec3_two_ex2] at heval
    have hq : (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
      have h0 : (-X 0 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
        ((isHomogeneous_X ℂ (0 : Fin 2)).pow 2).neg
      have h01 : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
        (isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2))
      have h1 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
        (isHomogeneous_X ℂ (1 : Fin 2)).pow 2
      exact (h0.add h01).sub h1
    refine homogeneousComponent_one_of_eq_linear_add_quad hq ?_
    have hlin : -x ^ 2 + x * y - y ^ 2 + 1 = 0 := by linear_combination heval
    have hevalC : C (-x ^ 2 + x * y - y ^ 2 + 1) = (0 : MvPolynomial (Fin 2) ℂ) := by
      rw [hlin, map_zero]
    simp only [chartPoly_translationFrame, map_add, map_sub, map_mul, map_pow, map_neg,
      map_one, map_ofNat, aeval_X, vec3_two_ex2,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hevalC ⊢
    linear_combination hevalC

private lemma ex2_ordinary_at (k : Fin 16) :
    IsOrdinarySingularityAt (pointMult Finset.univ ex2C (ex2Pt k)) (ex2Pt k)
      (arrangementPoly Finset.univ ex2C) := by
  rw [ex2_pointMult k]
  have aff_case (x y : ℂ) (hk : ex2Pt k = affPt x y)
      (hb_eq : pointBranchFinset Finset.univ ex2C (affPt x y) = ex2Branch k)
      (hcard : 2 ≤ (ex2Branch k).card)
      (hdet : ((ex2Branch k : Finset (Fin 10)) : Set (Fin 10)).Pairwise
        fun i j ↦ ex2Dir i x y 0 * ex2Dir j x y 1 - ex2Dir i x y 1 * ex2Dir j x y 0 ≠ 0) :
      IsOrdinarySingularityAt (ex2Mult k) (ex2Pt k) (arrangementPoly Finset.univ ex2C) := by
    rw [hk, ← ex2Branch_card k]
    refine isOrdinarySingularityAt_arrangementPoly_of_chartPoly ex2_isConicLineArrangement.1
      (isFrameAt_affPt x y) hb_eq hcard (fun i hi ↦ ?_) hdet
    have hip : affPt x y ∈ projZeroLocus (ex2C i) :=
      (mem_pointBranchFinset_iff.mp (hb_eq ▸ hi)).2
    exact ex2_chart_linear i x y ((mem_projZeroLocus_affPt (ex2C_isHomogeneous i) x y).mp hip)
  have hsymm (x y : ℂ) (a b : Fin 10) :
      (ex2Dir a x y 0 * ex2Dir b x y 1 - ex2Dir a x y 1 * ex2Dir b x y 0 ≠ 0) →
      (ex2Dir b x y 0 * ex2Dir a x y 1 - ex2Dir b x y 1 * ex2Dir a x y 0 ≠ 0) :=
    det_two_symm' (fun i ↦ ex2Dir i x y) a b
  have mk_aff (k' : Fin 16) (x y : ℂ) (hv0 : ex2PtVec k' 0 = x) (hv1 : ex2PtVec k' 1 = y)
      (hv2 : ex2PtVec k' 2 = 1) : ex2Pt k' = affPt x y := by
    refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
    ext c; fin_cases c <;> simp [hv0, hv1, hv2]
  rcases fin16_cases_ex2 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hpt : ex2Pt 0 = affPt (-1) (-1) := mk_aff 0 (-1) (-1)
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case (-1) (-1) hpt (hpt ▸ ex2_pointBranchFinset 0) (by decide) ?_
    exact pairwise_quad_of_symm (hsymm (-1) (-1))
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir]; norm_num)
      (by simp [ex2Dir]) (by simp [ex2Dir]; norm_num) (by simp [ex2Dir]; norm_num)
  · have hpt : ex2Pt 1 = affPt (-1) 0 := mk_aff 1 (-1) 0
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case (-1) 0 hpt (hpt ▸ ex2_pointBranchFinset 1) (by decide) ?_
    exact pairwise_quad_of_symm (hsymm (-1) 0)
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir])
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir]; norm_num)
  · have hpt : ex2Pt 2 = affPt 0 (-1) := mk_aff 2 0 (-1)
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case 0 (-1) hpt (hpt ▸ ex2_pointBranchFinset 2) (by decide) ?_
    exact pairwise_quad_of_symm (hsymm 0 (-1))
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir])
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir]; norm_num)
  · have hpt : ex2Pt 3 = affPt 0 1 := mk_aff 3 0 1
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case 0 1 hpt (hpt ▸ ex2_pointBranchFinset 3) (by decide) ?_
    exact pairwise_quad_of_symm (hsymm 0 1)
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir])
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir]; norm_num)
  · have hpt : ex2Pt 4 = affPt 1 0 := mk_aff 4 1 0
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case 1 0 hpt (hpt ▸ ex2_pointBranchFinset 4) (by decide) ?_
    exact pairwise_quad_of_symm (hsymm 1 0)
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir])
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir]; norm_num)
  · have hpt : ex2Pt 5 = affPt 1 1 := mk_aff 5 1 1
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case 1 1 hpt (hpt ▸ ex2_pointBranchFinset 5) (by decide) ?_
    exact pairwise_quad_of_symm (hsymm 1 1)
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir]; norm_num)
      (by simp [ex2Dir]) (by simp [ex2Dir]; norm_num) (by simp [ex2Dir]; norm_num)
  · have hpt : ex2Pt 6 = affPt 0 0 := mk_aff 6 0 0
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case 0 0 hpt (hpt ▸ ex2_pointBranchFinset 6) (by decide) ?_
    exact pairwise_triple_of_symm (hsymm 0 0)
      (by simp [ex2Dir]) (by simp [ex2Dir]) (by simp [ex2Dir])
  · have hpt7 : ex2Pt 7 = infYPt := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
      ext c; fin_cases c <;> simp [ex2PtVec, ex2PtVecI]⟩
    rw [hpt7]
    change IsOrdinarySingularityAt 3 infYPt (arrangementPoly Finset.univ ex2C)
    rw [show (3 : ℕ) = ({0, 2, 3} : Finset (Fin 10)).card by decide]
    refine isOrdinarySingularityAt_arrangementPoly_of_chartPoly ex2_isConicLineArrangement.1
      isFrameAt_frameInfY (hpt7 ▸ ex2_pointBranchFinset 7) (by decide)
      (v := fun i ↦ if i = 0 then ![1, 0] else if i = 2 then ![1, -1] else ![1, 1])
      (fun i hi ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_0, chartPoly_frameInfY]
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_2, chartPoly_frameInfY]; ring
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_3, chartPoly_frameInfY]
    · exact pairwise_triple_of_symm (det_two_symm' _)
        (by norm_num) (by norm_num) (by norm_num)
  · have hpt8 : ex2Pt 8 = infDiagPt 0 := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
      ext c; fin_cases c <;> simp [ex2PtVec, ex2PtVecI]⟩
    rw [hpt8]
    change IsOrdinarySingularityAt 3 (infDiagPt 0) (arrangementPoly Finset.univ ex2C)
    rw [show (3 : ℕ) = ({1, 4, 5} : Finset (Fin 10)).card by decide]
    refine isOrdinarySingularityAt_arrangementPoly_of_chartPoly ex2_isConicLineArrangement.1
      (isFrameAt_frameInfDiag 0) (hpt8 ▸ ex2_pointBranchFinset 8) (by decide)
      (v := fun i ↦ if i = 1 then ![1, 0] else if i = 4 then ![1, -1] else ![1, 1])
      (fun i hi ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_1, chartPoly_frameInfDiag]
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_4, chartPoly_frameInfDiag]; ring
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_5, chartPoly_frameInfDiag]
    · exact pairwise_triple_of_symm (det_two_symm' _)
        (by norm_num) (by norm_num) (by norm_num)
  · have hpt9 : ex2Pt 9 = infDiagPt 1 := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
      ext c; fin_cases c <;> simp [ex2PtVec, ex2PtVecI]⟩
    rw [hpt9]
    change IsOrdinarySingularityAt 3 (infDiagPt 1) (arrangementPoly Finset.univ ex2C)
    rw [show (3 : ℕ) = ({6, 7, 8} : Finset (Fin 10)).card by decide]
    refine isOrdinarySingularityAt_arrangementPoly_of_chartPoly ex2_isConicLineArrangement.1
      (isFrameAt_frameInfDiag 1) (hpt9 ▸ ex2_pointBranchFinset 9) (by decide)
      (v := fun i ↦ if i = 6 then ![1, -1] else if i = 7 then ![1, 1] else ![1, 0])
      (fun i hi ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_6, chartPoly_frameInfDiag]; ring
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_7, chartPoly_frameInfDiag]
      · refine homogeneousComponent_one_of_eq_linear_add_quad (isHomogeneous_zero (Fin 2) ℂ 2) ?_
        simp [ex2C_8, chartPoly_frameInfDiag]
    · exact pairwise_triple_of_symm (det_two_symm' _)
        (by norm_num) (by norm_num) (by norm_num)
  · have hpt : ex2Pt 10 = affPt (-1) 1 := mk_aff 10 (-1) 1
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case (-1) 1 hpt (hpt ▸ ex2_pointBranchFinset 10) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm (-1) 1) (by simp [ex2Dir])
  · have hpt : ex2Pt 11 = affPt 1 (-1) := mk_aff 11 1 (-1)
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case 1 (-1) hpt (hpt ▸ ex2_pointBranchFinset 11) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm 1 (-1)) (by simp [ex2Dir])
  · have hpt : ex2Pt 12 = affPt (-1) (-2) := mk_aff 12 (-1) (-2)
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case (-1) (-2) hpt (hpt ▸ ex2_pointBranchFinset 12) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm (-1) (-2)) (by simp [ex2Dir])
  · have hpt : ex2Pt 13 = affPt 1 2 := mk_aff 13 1 2
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case 1 2 hpt (hpt ▸ ex2_pointBranchFinset 13) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm 1 2) (by simp [ex2Dir])
  · have hpt : ex2Pt 14 = affPt (-2) (-1) := mk_aff 14 (-2) (-1)
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case (-2) (-1) hpt (hpt ▸ ex2_pointBranchFinset 14) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm (-2) (-1)) (by simp [ex2Dir])
  · have hpt : ex2Pt 15 = affPt 2 1 := mk_aff 15 2 1
      (by simp [ex2PtVec, ex2PtVecI]) (by simp [ex2PtVec, ex2PtVecI])
      (by simp [ex2PtVec, ex2PtVecI])
    refine aff_case 2 1 hpt (hpt ▸ ex2_pointBranchFinset 15) (by decide) ?_
    exact pairwise_pair_of_symm (hsymm 2 1) (by simp [ex2Dir])

/-- The conic-line arrangement `ex2C` admits only ordinary singularities. -/
theorem ex2_hasOnlyOrdinarySingularities :
    HasOnlyOrdinarySingularities Finset.univ ex2C := by
  classical
  exact (hasOnlyOrdinary_and_le_four_ex2 ex2_isConicLineArrangement.1 Finset.univ_nonempty
    ex2Pt_injective ex2_projSingFinset_eq ex2_ordinary_at fun k ↦ by
      rw [ex2_pointMult]; fin_cases k <;> decide).1

/-- Every singularity of the conic-line arrangement `ex2C` has multiplicity at most `4`
(so quasi-homogeneity holds automatically). -/
theorem ex2_mult_le_four :
    ∀ p ∈ projSingLocus (arrangementPoly Finset.univ ex2C), pointMult Finset.univ ex2C p ≤ 4 := by
  classical
  exact (hasOnlyOrdinary_and_le_four_ex2 ex2_isConicLineArrangement.1 Finset.univ_nonempty
    ex2Pt_injective ex2_projSingFinset_eq ex2_ordinary_at fun k ↦ by
      rw [ex2_pointMult]; fin_cases k <;> decide).2

/-- Weak combinatorics `W(𝒞ℒ) = (9, 1; 6, 4, 6)` for `ex2C`. -/
theorem ex2_weakCombinatorics :
    degCount Finset.univ ex2Deg 1 = 9 ∧ degCount Finset.univ ex2Deg 2 = 1 ∧
      singCount Finset.univ ex2C 2 = 6 ∧ singCount Finset.univ ex2C 3 = 4 ∧
      singCount Finset.univ ex2C 4 = 6 ∧ ∀ r ≥ 5, singCount Finset.univ ex2C r = 0 := by
  classical
  have hcnt (r : ℕ) : singCount Finset.univ ex2C r =
      ∑ k : Fin 16, if ex2Mult k = r then 1 else 0 := by
    rw [singCount_eq_sum_ex2 ex2Pt_injective ex2_projSingFinset_eq r]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ex2_pointMult k]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [degCount_eq_card_filter]; decide
  · rw [degCount_eq_card_filter]; decide
  · rw [hcnt 2]; decide
  · rw [hcnt 3]; decide
  · rw [hcnt 4]; decide
  · exact singCount_eq_zero_of_le_ex2 ex2Pt_injective ex2_projSingFinset_eq
      (fun k ↦ by rw [ex2_pointMult]; fin_cases k <;> decide) hr

/-- Total Tjurina number `τ(𝒞ℒ) = 76` for `ex2C`. -/
theorem ex2_totalTjurinaNumber :
    totalTjurinaNumber (arrangementPoly Finset.univ ex2C) = 76 := by
  classical
  obtain ⟨_, _, hn2, hn3, hn4, hn5⟩ := ex2_weakCombinatorics
  rw [totalTjurinaNumber_eq_sum_ord_of_mult_le_four ex2_isConicLineArrangement.1
    ex2_hasOnlyOrdinarySingularities ex2_mult_le_four]
  have hcard : (Finset.univ : Finset (Fin 10)).card = 10 := by simp
  rw [hcard, show (Finset.Icc 2 10 : Finset ℕ) = {2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hn2, hn3, hn4, hn5 5 (by omega), hn5 6 (by omega), hn5 7 (by omega),
    hn5 8 (by omega), hn5 9 (by omega), hn5 10 (by omega)]
  norm_num

private noncomputable def ex2Syz1 (i : Fin 3) : PlanePoly :=
  match i.1 with
  | 0 => C (-3) * X 0 ^ 4 + C 10 * X 0 ^ 3 * X 1 - C 12 * X 0 ^ 2 * X 1 ^ 2 +
      C 8 * X 0 * X 1 ^ 3 + C 11 * X 0 ^ 2 * X 2 ^ 2 - C 22 * X 0 * X 1 * X 2 ^ 2
  | 1 => C 8 * X 0 ^ 3 * X 1 - C 12 * X 0 ^ 2 * X 1 ^ 2 + C 10 * X 0 * X 1 ^ 3 -
      C 3 * X 1 ^ 4 - C 22 * X 0 * X 1 * X 2 ^ 2 + C 11 * X 1 ^ 2 * X 2 ^ 2
  | _ => C 8 * X 0 ^ 3 * X 2 - C 12 * X 0 ^ 2 * X 1 * X 2 -
      C 12 * X 0 * X 1 ^ 2 * X 2 + C 8 * X 1 ^ 3 * X 2

private noncomputable def ex2Syz2 (i : Fin 3) : PlanePoly :=
  match i.1 with
  | 0 => C 128 * X 0 * X 2 ^ 5 + C 114 * X 0 * X 1 ^ 2 * X 2 ^ 3 +
      C 136 * X 0 * X 1 ^ 4 * X 2 - C 653 * X 0 ^ 2 * X 1 * X 2 ^ 3 -
      C 76 * X 0 ^ 2 * X 1 ^ 3 * X 2 + C 114 * X 0 ^ 3 * X 2 ^ 3 -
      C 342 * X 0 ^ 3 * X 1 ^ 2 * X 2 + C 429 * X 0 ^ 4 * X 1 * X 2 -
      C 66 * X 0 ^ 5 * X 2
  | 1 => C 128 * X 1 * X 2 ^ 5 - C 425 * X 1 ^ 3 * X 2 ^ 3 +
      C 81 * X 1 ^ 5 * X 2 + C 964 * X 0 * X 1 ^ 2 * X 2 ^ 3 -
      C 208 * X 0 * X 1 ^ 4 * X 2 - C 964 * X 0 ^ 2 * X 1 * X 2 ^ 3 +
      C 736 * X 0 ^ 2 * X 1 ^ 3 * X 2 - C 1056 * X 0 ^ 3 * X 1 ^ 2 * X 2 +
      C 528 * X 0 ^ 4 * X 1 * X 2
  | _ => C (-48) * X 2 ^ 6 + C 224 * X 1 ^ 2 * X 2 ^ 4 -
      C 392 * X 1 ^ 4 * X 2 ^ 2 - C 224 * X 0 * X 1 * X 2 ^ 4 +
      C 980 * X 0 * X 1 ^ 3 * X 2 ^ 2 + C 224 * X 0 ^ 2 * X 2 ^ 4 -
      C 980 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 + C 528 * X 0 ^ 2 * X 1 ^ 4 -
      C 1056 * X 0 ^ 3 * X 1 ^ 3 + C 528 * X 0 ^ 4 * X 1 ^ 2

private lemma isHomogeneous_C_mul_mon {c : ℂ} {d : ℕ} {p : PlanePoly} (hp : p.IsHomogeneous d) :
    (C c * p).IsHomogeneous d := by
  simpa using (isHomogeneous_C (Fin 3) c).mul hp

private lemma hom_C_mul_ex2 {d : ℕ} (c : ℂ) {p : PlanePoly} (hp : p.IsHomogeneous d) :
    (C c * p).IsHomogeneous d :=
  isHomogeneous_C_mul_mon hp

private lemma hom_mul_ex2 {a b : ℕ} {p q : PlanePoly}
    (hp : p.IsHomogeneous a) (hq : q.IsHomogeneous b) : (p * q).IsHomogeneous (a + b) :=
  hp.mul hq

private lemma hom_pow1_ex2 {k : Fin 3} : (X k : PlanePoly).IsHomogeneous 1 :=
  isHomogeneous_X_three k
private lemma hom_pow2_ex2 {k : Fin 3} : (X k ^ 2 : PlanePoly).IsHomogeneous 2 := hom_pow1_ex2.pow 2
private lemma hom_pow3_ex2 {k : Fin 3} : (X k ^ 3 : PlanePoly).IsHomogeneous 3 := hom_pow1_ex2.pow 3
private lemma hom_pow4_ex2 {k : Fin 3} : (X k ^ 4 : PlanePoly).IsHomogeneous 4 := hom_pow1_ex2.pow 4
private lemma hom_pow5_ex2 {k : Fin 3} : (X k ^ 5 : PlanePoly).IsHomogeneous 5 := hom_pow1_ex2.pow 5
private lemma hom_pow6_ex2 {k : Fin 3} : (X k ^ 6 : PlanePoly).IsHomogeneous 6 := hom_pow1_ex2.pow 6

private lemma ex2Syz1_0 :
    ex2Syz1 0 = C (-3) * X 0 ^ 4 + C 10 * X 0 ^ 3 * X 1 - C 12 * X 0 ^ 2 * X 1 ^ 2 +
      C 8 * X 0 * X 1 ^ 3 + C 11 * X 0 ^ 2 * X 2 ^ 2 - C 22 * X 0 * X 1 * X 2 ^ 2 := rfl

private lemma ex2Syz1_1 :
    ex2Syz1 1 = C 8 * X 0 ^ 3 * X 1 - C 12 * X 0 ^ 2 * X 1 ^ 2 + C 10 * X 0 * X 1 ^ 3 -
      C 3 * X 1 ^ 4 - C 22 * X 0 * X 1 * X 2 ^ 2 + C 11 * X 1 ^ 2 * X 2 ^ 2 := rfl

private lemma ex2Syz1_2 :
    ex2Syz1 2 = C 8 * X 0 ^ 3 * X 2 - C 12 * X 0 ^ 2 * X 1 * X 2 -
      C 12 * X 0 * X 1 ^ 2 * X 2 + C 8 * X 1 ^ 3 * X 2 := rfl

private lemma ex2Syz2_0 :
    ex2Syz2 0 = C 128 * X 0 * X 2 ^ 5 + C 114 * X 0 * X 1 ^ 2 * X 2 ^ 3 +
      C 136 * X 0 * X 1 ^ 4 * X 2 - C 653 * X 0 ^ 2 * X 1 * X 2 ^ 3 -
      C 76 * X 0 ^ 2 * X 1 ^ 3 * X 2 + C 114 * X 0 ^ 3 * X 2 ^ 3 -
      C 342 * X 0 ^ 3 * X 1 ^ 2 * X 2 + C 429 * X 0 ^ 4 * X 1 * X 2 -
      C 66 * X 0 ^ 5 * X 2 := rfl

private lemma ex2Syz2_1 :
    ex2Syz2 1 = C 128 * X 1 * X 2 ^ 5 - C 425 * X 1 ^ 3 * X 2 ^ 3 +
      C 81 * X 1 ^ 5 * X 2 + C 964 * X 0 * X 1 ^ 2 * X 2 ^ 3 -
      C 208 * X 0 * X 1 ^ 4 * X 2 - C 964 * X 0 ^ 2 * X 1 * X 2 ^ 3 +
      C 736 * X 0 ^ 2 * X 1 ^ 3 * X 2 - C 1056 * X 0 ^ 3 * X 1 ^ 2 * X 2 +
      C 528 * X 0 ^ 4 * X 1 * X 2 := rfl

private lemma ex2Syz2_2 :
    ex2Syz2 2 = C (-48) * X 2 ^ 6 + C 224 * X 1 ^ 2 * X 2 ^ 4 -
      C 392 * X 1 ^ 4 * X 2 ^ 2 - C 224 * X 0 * X 1 * X 2 ^ 4 +
      C 980 * X 0 * X 1 ^ 3 * X 2 ^ 2 + C 224 * X 0 ^ 2 * X 2 ^ 4 -
      C 980 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 + C 528 * X 0 ^ 2 * X 1 ^ 4 -
      C 1056 * X 0 ^ 3 * X 1 ^ 3 + C 528 * X 0 ^ 4 * X 1 ^ 2 := rfl

private lemma hom_t1_ex2 {c : ℂ} {k : Fin 3} : (C c * X k : PlanePoly).IsHomogeneous 1 :=
  hom_C_mul_ex2 c hom_pow1_ex2

private lemma hom_t4_ex2 {c : ℂ} {k : Fin 3} : (C c * X k ^ 4 : PlanePoly).IsHomogeneous 4 :=
  hom_C_mul_ex2 c hom_pow4_ex2

private lemma hom_t6_ex2 {c : ℂ} {k : Fin 3} : (C c * X k ^ 6 : PlanePoly).IsHomogeneous 6 :=
  hom_C_mul_ex2 c hom_pow6_ex2

private lemma hom_mul_rfl {a b c : ℕ} {p q : PlanePoly}
    (hp : p.IsHomogeneous a) (hq : q.IsHomogeneous b) (hc : a + b = c := by rfl) :
    (p * q).IsHomogeneous c :=
  hc ▸ hp.mul hq

private lemma ex2Syz1_isHomogeneous (i : Fin 3) : (ex2Syz1 i).IsHomogeneous 4 := by
  fin_cases i
  · change (ex2Syz1 0).IsHomogeneous 4
    rw [ex2Syz1_0]
    exact (((((hom_t4_ex2 (k := 0)).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 0))) (hom_pow1_ex2 (k := 1)))).sub
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0))) (hom_pow2_ex2 (k := 1)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow1_ex2 (k := 0))) (hom_pow3_ex2 (k := 1)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0))) (hom_pow2_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow1_ex2 (k := 1))) (hom_pow2_ex2 (k := 2)))
  · change (ex2Syz1 1).IsHomogeneous 4
    rw [ex2Syz1_1]
    exact (((((hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 0)))
        (hom_pow1_ex2 (k := 1))).sub
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0))) (hom_pow2_ex2 (k := 1)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow1_ex2 (k := 0))) (hom_pow3_ex2 (k := 1)))).sub
      (hom_t4_ex2 (k := 1))).sub
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow1_ex2 (k := 1)))
        (hom_pow2_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 1))) (hom_pow2_ex2 (k := 2)))
  · change (ex2Syz1 2).IsHomogeneous 4
    rw [ex2Syz1_2]
    exact (((hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 0)))
        (hom_pow1_ex2 (k := 2))).sub
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0)))
        (hom_pow1_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow2_ex2 (k := 1)))
        (hom_pow1_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))

private lemma ex2Syz2_isHomogeneous (i : Fin 3) : (ex2Syz2 i).IsHomogeneous 6 := by
  fin_cases i
  · change (ex2Syz2 0).IsHomogeneous 6
    rw [ex2Syz2_0]
    exact ((((((((hom_mul_rfl hom_t1_ex2 (hom_pow5_ex2 (k := 2))).add
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow2_ex2 (k := 1)))
        (hom_pow3_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow4_ex2 (k := 1)))
        (hom_pow1_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0)))
        (hom_pow1_ex2 (k := 1))) (hom_pow3_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0)))
        (hom_pow3_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 0))) (hom_pow3_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 0)))
        (hom_pow2_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow4_ex2 (k := 0)))
        (hom_pow1_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow5_ex2 (k := 0))) (hom_pow1_ex2 (k := 2)))
  · change (ex2Syz2 1).IsHomogeneous 6
    rw [ex2Syz2_1]
    exact ((((((((hom_mul_rfl hom_t1_ex2 (hom_pow5_ex2 (k := 2))).sub
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 1))) (hom_pow3_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow5_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow2_ex2 (k := 1)))
        (hom_pow3_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow4_ex2 (k := 1)))
        (hom_pow1_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0)))
        (hom_pow1_ex2 (k := 1))) (hom_pow3_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0)))
        (hom_pow3_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 0)))
        (hom_pow2_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow4_ex2 (k := 0)))
        (hom_pow1_ex2 (k := 1))) (hom_pow1_ex2 (k := 2)))
  · change (ex2Syz2 2).IsHomogeneous 6
    rw [ex2Syz2_2]
    exact (((((((((hom_t6_ex2 (k := 2)).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 1))) (hom_pow4_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow4_ex2 (k := 1))) (hom_pow2_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow1_ex2 (k := 1)))
        (hom_pow4_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_mul_ex2 hom_t1_ex2 (hom_pow3_ex2 (k := 1)))
        (hom_pow2_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0))) (hom_pow4_ex2 (k := 2)))).sub
      (hom_mul_rfl (hom_mul_ex2 (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0)))
        (hom_pow2_ex2 (k := 1))) (hom_pow2_ex2 (k := 2)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow2_ex2 (k := 0))) (hom_pow4_ex2 (k := 1)))).sub
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow3_ex2 (k := 0))) (hom_pow3_ex2 (k := 1)))).add
      (hom_mul_rfl (hom_C_mul_ex2 _ (hom_pow4_ex2 (k := 0))) (hom_pow2_ex2 (k := 1)))

private lemma arrangementPoly_ex2C_eq :
    arrangementPoly Finset.univ ex2C =
      X 0 * (X 1 * ((X 0 - X 2) * ((X 0 + X 2) * ((X 1 - X 2) *
        ((X 1 + X 2) * ((X 1 - X 0 - X 2) * ((X 1 - X 0 + X 2) *
          ((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2))))))))) := by
  rw [arrangementPoly_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

private lemma pderiv_ex2F_0 :
    pderiv 0 (arrangementPoly Finset.univ ex2C) =
      (X 1 * ((X 0 - X 2) * ((X 0 + X 2) * ((X 1 - X 2) * ((X 1 + X 2) *
        ((X 1 - X 0 - X 2) * ((X 1 - X 0 + X 2) * ((X 1 - X 0) *
          (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2))))))))) +
      X 0 * (X 1 * ((((X 0 + X 2) * ((X 1 - X 2) * ((X 1 + X 2) *
        ((X 1 - X 0 - X 2) * ((X 1 - X 0 + X 2) * ((X 1 - X 0) *
          (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))))))) +
        (X 0 - X 2) * (((X 1 - X 2) * ((X 1 + X 2) * ((X 1 - X 0 - X 2) *
          ((X 1 - X 0 + X 2) * ((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))))) +
        (X 0 + X 2) * ((X 1 - X 2) * ((X 1 + X 2) * (
          (-((X 1 - X 0 + X 2) * ((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))) +
          (X 1 - X 0 - X 2) * ((-((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2))) +
          (X 1 - X 0 + X 2) * (-(-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2) +
            (X 1 - X 0) * (-(C 2 * X 0) + X 1))))))))) := by
  rw [arrangementPoly_ex2C_eq]
  simp only [map_add, map_sub, map_neg, pderiv_mul, pderiv_X_sq_ex2, pderiv_X,
    Pi.single_apply, Fin.reduceEq, ite_false, ite_true, mul_zero,
    add_zero, sub_zero, zero_mul, zero_add]
  ring

private lemma pderiv_ex2F_1 :
    pderiv 1 (arrangementPoly Finset.univ ex2C) =
      X 0 * ((((X 0 - X 2) * ((X 0 + X 2) * ((X 1 - X 2) * ((X 1 + X 2) *
        ((X 1 - X 0 - X 2) * ((X 1 - X 0 + X 2) * ((X 1 - X 0) *
          (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2))))))))) +
      X 1 * ((X 0 - X 2) * ((X 0 + X 2) * ((((X 1 + X 2) * ((X 1 - X 0 - X 2) *
        ((X 1 - X 0 + X 2) * ((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))))) +
        (X 1 - X 2) * (((X 1 - X 0 - X 2) * ((X 1 - X 0 + X 2) * ((X 1 - X 0) *
          (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))) +
        (X 1 + X 2) * ((((X 1 - X 0 + X 2) * ((X 1 - X 0) *
          (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))) +
        (X 1 - X 0 - X 2) * ((((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2))) +
        (X 1 - X 0 + X 2) * ((-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2) +
          (X 1 - X 0) * (X 0 - C 2 * X 1))))))))) := by
  rw [arrangementPoly_ex2C_eq]
  simp only [map_add, map_sub, map_neg, pderiv_mul, pderiv_X_sq_ex2, pderiv_X,
    Pi.single_apply, Fin.reduceEq, ite_false, ite_true, mul_one,
    add_zero, sub_zero, zero_mul, zero_add]
  ring

private lemma pderiv_ex2F_2 :
    pderiv 2 (arrangementPoly Finset.univ ex2C) =
      X 0 * (X 1 * ((-(X 0 + X 2) * ((X 1 - X 2) * ((X 1 + X 2) *
        ((X 1 - X 0 - X 2) * ((X 1 - X 0 + X 2) * ((X 1 - X 0) *
          (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))))) +
        (X 0 - X 2) * (((X 1 - X 2) * ((X 1 + X 2) * ((X 1 - X 0 - X 2) *
          ((X 1 - X 0 + X 2) * ((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))))) +
        (X 0 + X 2) * (-((X 1 + X 2) * ((X 1 - X 0 - X 2) * ((X 1 - X 0 + X 2) *
          ((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2))))) +
        (X 1 - X 2) * (((X 1 - X 0 - X 2) * ((X 1 - X 0 + X 2) * ((X 1 - X 0) *
          (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)))) +
        (X 1 + X 2) * (-((X 1 - X 0 + X 2) * ((X 1 - X 0) *
          (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2))) +
        (X 1 - X 0 - X 2) * (((X 1 - X 0) * (-X 0 ^ 2 + X 0 * X 1 - X 1 ^ 2 + X 2 ^ 2)) +
        (X 1 - X 0 + X 2) * ((X 1 - X 0) * (C 2 * X 2)))))))))) := by
  rw [arrangementPoly_ex2C_eq]
  simp only [map_add, map_sub, map_neg, pderiv_mul, pderiv_X_sq_ex2, pderiv_X,
    Pi.single_apply, Fin.reduceEq, ite_false, ite_true, mul_zero,
    add_zero, sub_zero, zero_mul, zero_add]
  ring

private lemma ex2_crossProduct_eq :
    crossProduct ex2Syz1 ex2Syz2 =
      (C 528 : PlanePoly) • fun i : Fin 3 ↦ pderiv i (arrangementPoly Finset.univ ex2C) := by
  funext i
  fin_cases i
  · change (crossProduct ex2Syz1 ex2Syz2) 0 =
      C 528 * pderiv 0 (arrangementPoly Finset.univ ex2C)
    simp only [cross_apply, Matrix.cons_val_zero]
    rw [ex2Syz1_1, ex2Syz1_2, ex2Syz2_1, ex2Syz2_2, pderiv_ex2F_0]
    simp only [map_neg, map_ofNat]
    ring
  · change (crossProduct ex2Syz1 ex2Syz2) 1 =
      C 528 * pderiv 1 (arrangementPoly Finset.univ ex2C)
    simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ex2Syz1_2, ex2Syz1_0, ex2Syz2_2, ex2Syz2_0, pderiv_ex2F_1]
    simp only [map_neg, map_ofNat]
    ring
  · change (crossProduct ex2Syz1 ex2Syz2) 2 =
      C 528 * pderiv 2 (arrangementPoly Finset.univ ex2C)
    simp only [cross_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [ex2Syz1_0, ex2Syz1_1, ex2Syz2_0, ex2Syz2_1, pderiv_ex2F_2]
    simp only [map_neg, map_ofNat]
    ring

/-- The conic-line arrangement `ex2C` is free of degree `11` with exponents `(4, 6)`. -/
theorem ex2_isFreePlaneCurve :
    IsFreePlaneCurve 11 (arrangementPoly Finset.univ ex2C) ∧
      planeCurveExponents 11 (arrangementPoly Finset.univ ex2C) = (4, 6) := by
  have hdeg : (∑ i ∈ (Finset.univ : Finset (Fin 10)), ex2Deg i) = 11 := by decide
  have hf_hom : (arrangementPoly Finset.univ ex2C).IsHomogeneous 11 :=
    hdeg ▸ ex2_isConicLineArrangement.1.isHomogeneous
  obtain ⟨hfree, hmdr⟩ := isFreePlaneCurve_and_mdr_of_crossProduct_eq hf_hom (by omega)
    ex2_isConicLineArrangement.1.squarefree ex2Syz1_isHomogeneous ex2Syz2_isHomogeneous
    (by omega : 4 ≤ 6) (by norm_num : (528 : ℂ) ≠ 0) ex2_crossProduct_eq
  refine ⟨hfree, ?_⟩
  rw [planeCurveExponents_def, hmdr]

/-- Combinatorial Poincaré polynomial `𝔓(𝒞ℒ; t) = 1 + 10t + 24t²` for `ex2C`. -/
theorem ex2_combinatorialPoincarePoly :
    combinatorialPoincarePoly Finset.univ ex2Deg ex2C =
      1 + Polynomial.C 10 * Polynomial.X + Polynomial.C 24 * Polynomial.X ^ 2 := by
  obtain ⟨hd1, hd2, hn2, hn3, hn4, hn5⟩ := ex2_weakCombinatorics
  rw [combinatorialPoincarePoly_def, hd1, hd2]
  have hsum : (∑ r ∈ (Finset.Icc 2 10 : Finset ℕ),
      ((r : ℚ) - 1) * (singCount Finset.univ ex2C r : ℚ)) = 32 := by
    rw [show (Finset.Icc 2 10 : Finset ℕ) = {2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hn2, hn3, hn4, hn5 5 (by omega), hn5 6 (by omega), hn5 7 (by omega),
      hn5 8 (by omega), hn5 9 (by omega), hn5 10 (by omega)]
    norm_num
  have hcard : (Finset.univ : Finset (Fin 10)).card = 10 := by simp
  rw [hcard, hsum]
  norm_num

/-- Factorization `𝔓(𝒞ℒ; t) = (1 + 4t)(1 + 6t)` for `ex2C`. -/
theorem ex2_combinatorialPoincarePoly_eq_mul :
    combinatorialPoincarePoly Finset.univ ex2Deg ex2C =
      (1 + Polynomial.C 4 * Polynomial.X) * (1 + Polynomial.C 6 * Polynomial.X) := by
  rw [ex2_combinatorialPoincarePoly, one_add_mul_one_add]
  norm_num

/-- The combinatorial Poincaré polynomial `𝔓(𝒞ℒ; t)` of `ex2C` splits over `ℚ`. -/
theorem ex2_combinatorialPoincarePoly_splits :
    (combinatorialPoincarePoly Finset.univ ex2Deg ex2C).Splits := by
  rw [ex2_combinatorialPoincarePoly_eq_mul]
  exact splits_one_add_mul_one_add 4 6

end Example2

end Papers.arxiv_2412_08436
