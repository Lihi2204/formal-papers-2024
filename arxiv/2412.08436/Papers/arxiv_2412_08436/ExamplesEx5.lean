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

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Conic Arrangement Example 5

Formalization of Example 5 from Section 3 of Piotr Pokora, *"On Poincaré polynomials for plane
curves with quasi-homogeneous singularities"* (`arXiv:2412.08436`, Bull. London Math. Soc. 2025,
`source.tex`, lines 322--326):
an arrangement `𝒞` of `k = 3` smooth conics
`(-3x² + xy + xz + yz)(-3y² + yz + xy + xz)(-3z² + xz + yz + xy) = 0` admitting one ordinary
triple point `[1 : 1 : 1]` (`n₃ = 1`) and three singularities of type `A₅` at `[1 : 0 : 0]`,
`[0 : 1 : 0]`, and `[0 : 0 : 1]` (`t₅ = 3`), which is free with exponents `(2, 3)` and has
combinatorial Poincaré polynomial `𝔓(𝒞; t) = 1 + 5t + 6t² = (1 + 2t)(1 + 3t)`.

## Main declarations
- `Papers.«arxiv-2412.08436».ex5C`, `ex5_isTwoArrangement`, `ex5_hasOnlyConicASingularities`,
  `ex5_counts`, `ex5_isFreePlaneCurve`, `ex5_poincarePoly`, `ex5_poincarePoly_eq_mul`,
  `ex5_poincarePoly_splits`

## Source correspondence
- Section 3, Example 5 (`source.tex`, lines 322--326).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open Filter Finset MvPolynomial Topology
open TauCeti (analyticGerms)
open scoped BigOperators

section Example5

private lemma vec3_zero_ex5 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one_ex5 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two_ex5 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma fin3_cases_ex5 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma fin4_cases_ex5 (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> decide

private lemma pderiv_X_sq_ex5 (i j : Fin 3) :
    pderiv i (X j ^ 2 : PlanePoly) = if i = j then C 2 * X j else 0 := by
  by_cases hij : i = j <;> simp [hij, pderiv_X, map_ofNat]

private lemma pderiv_X_mul_X_ex5 (k i j : Fin 3) :
    pderiv k (X i * X j : PlanePoly) =
      (if k = i then X j else 0) + (if k = j then X i else 0) := by
  rcases fin3_cases_ex5 k with rfl | rfl | rfl <;>
    rcases fin3_cases_ex5 i with rfl | rfl | rfl <;>
    rcases fin3_cases_ex5 j with rfl | rfl | rfl <;>
    simp [pderiv_X, add_comm]

/-- The `3` defining homogeneous quadratic ternary forms `-3x² + xy + xz + yz`,
`-3y² + yz + xy + xz`, and `-3z² + xz + yz + xy`. -/
noncomputable def ex5C (i : Fin 3) : PlanePoly :=
  match i.1 with
  | 0 => -C 3 * X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2
  | 1 => -C 3 * X 1 ^ 2 + X 1 * X 2 + X 0 * X 1 + X 0 * X 2
  | _ => -C 3 * X 2 ^ 2 + X 0 * X 2 + X 1 * X 2 + X 0 * X 1

private lemma ex5C_0 :
    ex5C 0 = -C 3 * X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2 := rfl

private lemma ex5C_1 :
    ex5C 1 = -C 3 * X 1 ^ 2 + X 1 * X 2 + X 0 * X 1 + X 0 * X 2 := rfl

private lemma ex5C_2 :
    ex5C 2 = -C 3 * X 2 ^ 2 + X 0 * X 2 + X 1 * X 2 + X 0 * X 1 := rfl

private def ex5EvalI (i : Fin 3) (v : Fin 3 → ℤ) : ℤ :=
  match i.1 with
  | 0 => -3 * v 0 ^ 2 + v 0 * v 1 + v 0 * v 2 + v 1 * v 2
  | 1 => -3 * v 1 ^ 2 + v 1 * v 2 + v 0 * v 1 + v 0 * v 2
  | _ => -3 * v 2 ^ 2 + v 0 * v 2 + v 1 * v 2 + v 0 * v 1

private lemma ex5EvalI_0 (v : Fin 3 → ℤ) :
    ex5EvalI 0 v = -3 * v 0 ^ 2 + v 0 * v 1 + v 0 * v 2 + v 1 * v 2 := rfl

private lemma ex5EvalI_1 (v : Fin 3 → ℤ) :
    ex5EvalI 1 v = -3 * v 1 ^ 2 + v 1 * v 2 + v 0 * v 1 + v 0 * v 2 := rfl

private lemma ex5EvalI_2 (v : Fin 3 → ℤ) :
    ex5EvalI 2 v = -3 * v 2 ^ 2 + v 0 * v 2 + v 1 * v 2 + v 0 * v 1 := rfl

private lemma ex5C_eval_int (i : Fin 3) (v : Fin 3 → ℤ) :
    eval (fun c ↦ (v c : ℂ)) (ex5C i) = ((ex5EvalI i v : ℤ) : ℂ) := by
  rcases fin3_cases_ex5 i with rfl | rfl | rfl
  · simp [ex5C_0, ex5EvalI_0]
  · simp [ex5C_1, ex5EvalI_1]
  · simp [ex5C_2, ex5EvalI_2]

private lemma isHomogeneous_neg_C_mul_X_sq (c : ℂ) (j : Fin 3) :
    (-C c * X j ^ 2 : PlanePoly).IsHomogeneous 2 := by
  have h : (-C c * X j ^ 2 : PlanePoly) = C (-c) * X j ^ 2 := by simp [map_neg]
  rw [h]
  exact isHomogeneous_C_mul_X_sq (-c) j

private lemma pderiv_neg_C_mul_X_sq_ex5 (k j : Fin 3) (c : ℂ) :
    pderiv k (-C c * X j ^ 2 : PlanePoly) = if k = j then C (-2 * c) * X j else 0 := by
  have h : (-C c * X j ^ 2 : PlanePoly) = C (-c) * X j ^ 2 := by rw [← map_neg]
  rw [h, pderiv_C_mul, pderiv_X_sq_ex5]
  by_cases hkj : k = j
  · subst hkj
    simp only [ite_true]
    rw [← mul_assoc, ← map_mul, show (-c) * 2 = -2 * c by ring]
  · simp [hkj]

private lemma ex5C_isHomogeneous (i : Fin 3) : (ex5C i).IsHomogeneous 2 := by
  rcases fin3_cases_ex5 i with rfl | rfl | rfl
  · rw [ex5C_0]
    exact ((isHomogeneous_neg_C_mul_X_sq 3 0).add
      ((isHomogeneous_X_three 0).mul (isHomogeneous_X_three 1))).add
      ((isHomogeneous_X_three 0).mul (isHomogeneous_X_three 2)) |>.add
      ((isHomogeneous_X_three 1).mul (isHomogeneous_X_three 2))
  · rw [ex5C_1]
    exact ((isHomogeneous_neg_C_mul_X_sq 3 1).add
      ((isHomogeneous_X_three 1).mul (isHomogeneous_X_three 2))).add
      ((isHomogeneous_X_three 0).mul (isHomogeneous_X_three 1)) |>.add
      ((isHomogeneous_X_three 0).mul (isHomogeneous_X_three 2))
  · rw [ex5C_2]
    exact ((isHomogeneous_neg_C_mul_X_sq 3 2).add
      ((isHomogeneous_X_three 0).mul (isHomogeneous_X_three 2))).add
      ((isHomogeneous_X_three 1).mul (isHomogeneous_X_three 2)) |>.add
      ((isHomogeneous_X_three 0).mul (isHomogeneous_X_three 1))

private lemma ex5C_smooth (i : Fin 3) : IsSmoothPlaneCurve 2 (ex5C i) := by
  have hhom := ex5C_isHomogeneous i
  refine isSmoothPlaneCurve_two_of_projSingLocus_eq_empty hhom ?_
  refine Set.eq_empty_of_subset_empty fun p hp ↦ ?_
  have hp' := (mem_projSingLocus_iff_forall_pderiv hhom (by omega)).mp hp
  have hev (k : Fin 3) : eval p.rep (pderiv k (ex5C i)) = 0 :=
    (mem_projZeroLocus_iff_eval_rep hhom.pderiv p).mp (hp' k)
  rcases fin3_cases_ex5 i with rfl | rfl | rfl
  · have h0 := hev 0; have h1 := hev 1; have h2 := hev 2
    rw [ex5C_0] at h0 h1 h2
    simp only [map_add, pderiv_neg_C_mul_X_sq_ex5, pderiv_X_mul_X_ex5,
      Fin.reduceEq, ite_false, ite_true, add_zero, zero_add] at h0 h1 h2
    simp only [map_mul, eval_X, map_neg, map_ofNat] at h0 h1 h2
    apply p.rep_ne_zero; ext k; fin_cases k
    · change p.rep 0 = 0; linear_combination -(1 / 8 : ℂ) * h0 + (1 / 8 : ℂ) * h1 + (1 / 8 : ℂ) * h2
    · change p.rep 1 = 0; linear_combination (1 / 8 : ℂ) * h0 - (1 / 8 : ℂ) * h1 + (7 / 8 : ℂ) * h2
    · change p.rep 2 = 0; linear_combination (1 / 8 : ℂ) * h0 + (7 / 8 : ℂ) * h1 - (1 / 8 : ℂ) * h2
  · have h0 := hev 0; have h1 := hev 1; have h2 := hev 2
    rw [ex5C_1] at h0 h1 h2
    simp only [map_add, pderiv_neg_C_mul_X_sq_ex5, pderiv_X_mul_X_ex5,
      Fin.reduceEq, ite_false, ite_true, add_zero, zero_add] at h0 h1 h2
    simp only [map_mul, eval_X, map_neg, map_ofNat] at h0 h1 h2
    apply p.rep_ne_zero; ext k; fin_cases k
    · change p.rep 0 = 0; linear_combination -(1 / 8 : ℂ) * h0 + (1 / 8 : ℂ) * h1 + (7 / 8 : ℂ) * h2
    · change p.rep 1 = 0; linear_combination (1 / 8 : ℂ) * h0 - (1 / 8 : ℂ) * h1 + (1 / 8 : ℂ) * h2
    · change p.rep 2 = 0; linear_combination (7 / 8 : ℂ) * h0 + (1 / 8 : ℂ) * h1 - (1 / 8 : ℂ) * h2
  · have h0 := hev 0; have h1 := hev 1; have h2 := hev 2
    rw [ex5C_2] at h0 h1 h2
    simp only [map_add, pderiv_neg_C_mul_X_sq_ex5, pderiv_X_mul_X_ex5,
      Fin.reduceEq, ite_false, ite_true, add_zero, zero_add] at h0 h1 h2
    simp only [map_mul, eval_X, map_neg, map_ofNat] at h0 h1 h2
    apply p.rep_ne_zero; ext k; fin_cases k
    · change p.rep 0 = 0; linear_combination -(1 / 8 : ℂ) * h0 + (7 / 8 : ℂ) * h1 + (1 / 8 : ℂ) * h2
    · change p.rep 1 = 0; linear_combination (7 / 8 : ℂ) * h0 - (1 / 8 : ℂ) * h1 + (1 / 8 : ℂ) * h2
    · change p.rep 2 = 0; linear_combination (1 / 8 : ℂ) * h0 + (1 / 8 : ℂ) * h1 - (1 / 8 : ℂ) * h2

private lemma ex5C_pairwise_ne :
    ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).Pairwise
      fun i j ↦ projZeroLocus (ex5C i) ≠ projZeroLocus (ex5C j) := by
  have hsymm : Std.Symm (fun i j : Fin 3 ↦ projZeroLocus (ex5C i) ≠ projZeroLocus (ex5C j)) :=
    ⟨fun _ _ h ↦ h.symm⟩
  suffices hlt : ∀ {i j : Fin 3}, i < j → projZeroLocus (ex5C i) ≠ projZeroLocus (ex5C j) by
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt h
    · exact (hij rfl).elim
    · exact hsymm.symm _ _ (hlt h)
  intro i j hij
  have sep (v : Fin 3 → ℤ) (hv : v ≠ 0) (hi : ex5EvalI i v ≠ 0) (hj : ex5EvalI j v = 0) :
      projZeroLocus (ex5C i) ≠ projZeroLocus (ex5C j) :=
    (projZeroLocus_ne_of_exists_eval (ex5C_isHomogeneous j) (ex5C_isHomogeneous i)
      (fun c ↦ (v c : ℂ))
      (fun h0 ↦ hv (funext fun c ↦ Int.cast_injective
        (show ((v c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by simpa using congrFun h0 c)))
      (by rw [ex5C_eval_int, hj, Int.cast_zero])
      (by rw [ex5C_eval_int]; exact Int.cast_ne_zero.mpr hi)).symm
  rcases fin3_cases_ex5 i with rfl | rfl | rfl <;>
    rcases fin3_cases_ex5 j with rfl | rfl | rfl
  all_goals first
    | exact absurd hij (by decide)
    | exact sep ![1, 0, 0] (by decide) (by decide) (by decide)
    | exact sep ![0, 1, 0] (by decide) (by decide) (by decide)

/-- `ex5C` is an arrangement of `3` smooth conics. -/
theorem ex5_isTwoArrangement : IsCurveArrangement Finset.univ (fun _ : Fin 3 ↦ 2) ex5C :=
  ⟨fun i _ ↦ ex5C_smooth i, ex5C_pairwise_ne⟩

private def ex5PtVecI (k : Fin 4) : Fin 3 → ℤ :=
  match k.1 with
  | 0 => ![1, 1, 1]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | _ => ![0, 0, 1]

private noncomputable def ex5PtVec (k : Fin 4) : Fin 3 → ℂ :=
  fun c ↦ (ex5PtVecI k c : ℂ)

private lemma ex5PtVec_ne_zero (k : Fin 4) : ex5PtVec k ≠ 0 := by
  rcases fin4_cases_ex5 k with rfl | rfl | rfl | rfl
  · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 by simpa [ex5PtVec, ex5PtVecI] using congrFun h 0)
  · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 by simpa [ex5PtVec, ex5PtVecI] using congrFun h 0)
  · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 by simpa [ex5PtVec, ex5PtVecI] using congrFun h 1)
  · exact fun h ↦ one_ne_zero (show (1 : ℂ) = 0 by simpa [ex5PtVec, ex5PtVecI] using congrFun h 2)

private noncomputable def ex5Pt (k : Fin 4) : ProjPlane :=
  Projectivization.mk ℂ (ex5PtVec k) (ex5PtVec_ne_zero k)

private lemma ex5Pt_injective : Function.Injective ex5Pt := by
  have hdec : ∀ k₁ k₂ : Fin 4, ex5PtVecI k₁ = ex5PtVecI k₂ → k₁ = k₂ := by decide
  refine mkProj_injective_of_normalized ex5PtVec ex5PtVec_ne_zero ?_ ?_
  · intro k
    rcases fin4_cases_ex5 k with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp [ex5PtVec, ex5PtVecI])
    · exact Or.inr (Or.inl ⟨by simp [ex5PtVec, ex5PtVecI], by simp [ex5PtVec, ex5PtVecI]⟩)
    · exact Or.inr (Or.inr ⟨by simp [ex5PtVec, ex5PtVecI], by simp [ex5PtVec, ex5PtVecI],
        by simp [ex5PtVec, ex5PtVecI]⟩)
    · exact Or.inl (by simp [ex5PtVec, ex5PtVecI])
  · intro k₁ k₂ heq
    exact hdec k₁ k₂ (funext fun c ↦
      Int.cast_injective (show ((ex5PtVecI k₁ c : ℤ) : ℂ) = ((ex5PtVecI k₂ c : ℤ) : ℂ) from
        congrFun heq c))

private def ex5Branch (k : Fin 4) : Finset (Fin 3) :=
  match k.1 with
  | 0 => {0, 1, 2}
  | 1 => {1, 2}
  | 2 => {0, 2}
  | _ => {0, 1}

private lemma ex5_pointBranchFinset (k : Fin 4) :
    pointBranchFinset Finset.univ ex5C (ex5Pt k) = ex5Branch k := by
  have hdec : ∀ (k' : Fin 4) (i : Fin 3), ex5EvalI i (ex5PtVecI k') = 0 ↔ i ∈ ex5Branch k' := by
    decide
  refine pointBranchFinset_eq_of_iff Finset.univ (ex5Branch k) ex5C (ex5Pt k)
    (Finset.subset_univ _) fun i _ ↦ ?_
  rw [ex5Pt, mem_projZeroLocus_mk (ex5C_isHomogeneous i)]
  change eval (fun c ↦ (ex5PtVecI k c : ℂ)) (ex5C i) = 0 ↔ i ∈ ex5Branch k
  rw [ex5C_eval_int, Int.cast_eq_zero]
  exact hdec k i

private lemma ex5_projSingFinset_eq :
    projSingFinset (arrangementPoly Finset.univ ex5C) =
      Finset.univ.map ⟨ex5Pt, ex5Pt_injective⟩ := by
  refine projSingFinset_eq_of_iff Finset.univ ex5_isTwoArrangement
    Finset.univ_nonempty (Finset.univ.map ⟨ex5Pt, ex5Pt_injective⟩) fun p ↦ ?_
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s₁.card)
    have hip : p ∈ projZeroLocus (ex5C i) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hi)).2
    have hjp : p ∈ projZeroLocus (ex5C j) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hj)).2
    suffices hlt : ∀ {a b : Fin 3}, a < b → p ∈ projZeroLocus (ex5C a) →
        p ∈ projZeroLocus (ex5C b) → p ∈ Finset.univ.map ⟨ex5Pt, ex5Pt_injective⟩ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt h hip hjp
      · exact (hij rfl).elim
      · exact hlt h hjp hip
    have mem_k (k : Fin 4) (hpk : p = ex5Pt k) : p ∈ Finset.univ.map ⟨ex5Pt, ex5Pt_injective⟩ :=
      Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hpk.symm⟩
    rcases eq_affPt_or_z_zero p with ⟨x, y, rfl⟩ | ⟨u, v, huv, rfl⟩
    · intro a b hab ha hb
      rw [mem_projZeroLocus_affPt (ex5C_isHomogeneous a)] at ha
      rw [mem_projZeroLocus_affPt (ex5C_isHomogeneous b)] at hb
      have h0 : eval ![x, y, 1] (ex5C 0) = -3 * x ^ 2 + x * y + x + y := by
        rw [ex5C_0]; simp
      have h1 : eval ![x, y, 1] (ex5C 1) = -3 * y ^ 2 + y + x * y + x := by
        rw [ex5C_1]; simp
      have h2 : eval ![x, y, 1] (ex5C 2) = -3 + x + y + x * y := by
        rw [ex5C_2]; simp
      have mk_aff (k : Fin 4) (hx : x = ex5PtVec k 0) (hy : y = ex5PtVec k 1)
          (hz : ex5PtVec k 2 = 1) : affPt x y = ex5Pt k := by
        refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
        ext c; fin_cases c <;> simp [hx, hy, hz]
      rcases fin3_cases_ex5 a with rfl | rfl | rfl <;>
        rcases fin3_cases_ex5 b with rfl | rfl | rfl
      all_goals try exact absurd hab (by decide)
      · rw [h0] at ha; rw [h1] at hb
        have hxy : (x - y) * (x + y) = 0 := by linear_combination -(1 / 3 : ℂ) * (ha - hb)
        rcases mul_eq_zero.mp hxy with hsub | hadd
        · have hx_fac : x * (x - 1) = 0 := by
            linear_combination -(1 / 2 : ℂ) * ha - (x / 2 + 1 / 2) * hsub
          rcases mul_eq_zero.mp hx_fac with hx0 | hx1
          · exact mem_k 3 (mk_aff 3 (by simp [ex5PtVec, ex5PtVecI, hx0])
              (by simp [ex5PtVec, ex5PtVecI]; linear_combination hx0 - hsub)
              (by simp [ex5PtVec, ex5PtVecI]))
          · exact mem_k 0 (mk_aff 0 (by simp [ex5PtVec, ex5PtVecI]; linear_combination hx1)
              (by simp [ex5PtVec, ex5PtVecI]; linear_combination hx1 - hsub)
              (by simp [ex5PtVec, ex5PtVecI]))
        · have hx2 : x ^ 2 = 0 := by linear_combination -(1 / 4 : ℂ) * ha + ((x + 1) / 4) * hadd
          have hx0 : x = 0 := eq_zero_of_pow_eq_zero hx2
          exact mem_k 3 (mk_aff 3 (by simp [ex5PtVec, ex5PtVecI, hx0])
            (by simp [ex5PtVec, ex5PtVecI]; linear_combination hadd - hx0)
            (by simp [ex5PtVec, ex5PtVecI]))
      · rw [h0] at ha; rw [h2] at hb
        have hx2 : (x - 1) * (x + 1) = 0 := by linear_combination -(1 / 3 : ℂ) * (ha - hb)
        rcases mul_eq_zero.mp hx2 with hx1 | hx1
        · have hy1 : y - 1 = 0 := by linear_combination (1 / 2 : ℂ) * hb - (y / 2 + 1 / 2) * hx1
          exact mem_k 0 (mk_aff 0 (by simp [ex5PtVec, ex5PtVecI]; linear_combination hx1)
            (by simp [ex5PtVec, ex5PtVecI]; linear_combination hy1)
            (by simp [ex5PtVec, ex5PtVecI]))
        · exfalso; have hc : (-4 : ℂ) = 0 := by
            linear_combination hb - (y + 1) * hx1
          norm_num at hc
      · rw [h1] at ha; rw [h2] at hb
        have hy2 : (y - 1) * (y + 1) = 0 := by linear_combination -(1 / 3 : ℂ) * (ha - hb)
        rcases mul_eq_zero.mp hy2 with hy1 | hy1
        · have hx1 : x - 1 = 0 := by linear_combination (1 / 2 : ℂ) * hb - (x / 2 + 1 / 2) * hy1
          exact mem_k 0 (mk_aff 0 (by simp [ex5PtVec, ex5PtVecI]; linear_combination hx1)
            (by simp [ex5PtVec, ex5PtVecI]; linear_combination hy1)
            (by simp [ex5PtVec, ex5PtVecI]))
        · exfalso; have hc : (-4 : ℂ) = 0 := by
            linear_combination hb - (x + 1) * hy1
          norm_num at hc
    · intro a b hab ha hb
      rcases eq_infYPt_or_infDiagPt huv with hinf | ⟨m, hinf⟩
      · exact mem_k 2 (by
          rw [hinf]
          refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
          ext c; fin_cases c <;> simp [ex5PtVec, ex5PtVecI])
      · rw [hinf, mem_projZeroLocus_infDiagPt (ex5C_isHomogeneous a)] at ha
        rw [hinf, mem_projZeroLocus_infDiagPt (ex5C_isHomogeneous b)] at hb
        have h0 : eval ![1, m, 0] (ex5C 0) = -3 + m := by rw [ex5C_0]; simp
        have h1 : eval ![1, m, 0] (ex5C 1) = -3 * m ^ 2 + m := by rw [ex5C_1]; simp
        have h2 : eval ![1, m, 0] (ex5C 2) = m := by rw [ex5C_2]; simp
        have inf_eq1 (hm : m = 0) : infDiagPt m = ex5Pt 1 := by
          refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
          ext c; fin_cases c <;> simp [ex5PtVec, ex5PtVecI, hm]
        rcases fin3_cases_ex5 a with rfl | rfl | rfl <;>
          rcases fin3_cases_ex5 b with rfl | rfl | rfl
        all_goals try exact absurd hab (by decide)
        · rw [h0] at ha; rw [h1] at hb
          exfalso; have hc : (-24 : ℂ) = 0 := by linear_combination hb + (3 * m + 8) * ha
          norm_num at hc
        · rw [h0] at ha; rw [h2] at hb
          exfalso; have hc : (-3 : ℂ) = 0 := by linear_combination ha - hb
          norm_num at hc
        · rw [h2] at hb; exact mem_k 1 (by rw [hinf]; exact inf_eq1 hb)
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    rw [pointMult_def, ex5_pointBranchFinset]
    fin_cases k <;> decide

private lemma arrangementPoly_ex5C_eq :
    arrangementPoly Finset.univ ex5C =
      (-C 3 * X 0 ^ 2 + X 0 * X 1 + X 0 * X 2 + X 1 * X 2) *
        ((-C 3 * X 1 ^ 2 + X 1 * X 2 + X 0 * X 1 + X 0 * X 2) *
          (-C 3 * X 2 ^ 2 + X 0 * X 2 + X 1 * X 2 + X 0 * X 1)) := by
  rw [arrangementPoly_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

private lemma ex5_ordinary_at_triple :
    IsOrdinarySingularityAt 3 (ex5Pt 0) (arrangementPoly Finset.univ ex5C) := by
  have hpt0 : ex5Pt 0 = affPt 1 1 := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
    ext c; fin_cases c <;> simp [ex5PtVec, ex5PtVecI]⟩
  rw [hpt0]
  have hbranch0 : pointBranchFinset Finset.univ ex5C (affPt 1 1) = ({0, 1, 2} : Finset (Fin 3)) :=
    hpt0 ▸ ex5_pointBranchFinset 0
  let v : Fin 3 → Fin 2 → ℂ := fun i ↦
    match i.1 with
    | 0 => ![-4, 2]
    | 1 => ![2, -4]
    | _ => ![2, 2]
  have hcard3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  have hord : IsOrdinarySingularityAt ({0, 1, 2} : Finset (Fin 3)).card (affPt 1 1)
      (arrangementPoly Finset.univ ex5C) := by
    refine isOrdinarySingularityAt_arrangementPoly_of_chartPoly ex5_isTwoArrangement
      (isFrameAt_affPt 1 1) hbranch0 (by decide) (v := v) (fun i _hi ↦ ?_) ?_
    · rcases fin3_cases_ex5 i with rfl | rfl | rfl
      · have hq0 : (-C 3 * X 0 ^ 2 + X 0 * X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
          have hneg : (-C 3 * X 0 ^ 2 : MvPolynomial (Fin 2) ℂ) = C (-3) * X 0 ^ 2 := by
            simp [map_neg]
          have h0 : (C (-3) * X 0 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
            simpa using (isHomogeneous_C (Fin 2) (-3)).mul ((isHomogeneous_X ℂ (0 : Fin 2)).pow 2)
          rw [hneg]
          exact h0.add ((isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2)))
        rw [ex5C_0, chartPoly_translationFrame]
        refine homogeneousComponent_one_of_eq_linear_add_quad hq0 ?_
        simp [v, map_ofNat]; ring
      · have hq1 : (-C 3 * X 1 ^ 2 + X 0 * X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
          have hneg : (-C 3 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = C (-3) * X 1 ^ 2 := by
            simp [map_neg]
          have h1 : (C (-3) * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 := by
            simpa using (isHomogeneous_C (Fin 2) (-3)).mul ((isHomogeneous_X ℂ (1 : Fin 2)).pow 2)
          rw [hneg]
          exact h1.add ((isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2)))
        rw [ex5C_1, chartPoly_translationFrame]
        refine homogeneousComponent_one_of_eq_linear_add_quad hq1 ?_
        simp [v, map_ofNat]; ring
      · have hq2 : (X 0 * X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
          (isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ (1 : Fin 2))
        rw [ex5C_2, chartPoly_translationFrame]
        refine homogeneousComponent_one_of_eq_linear_add_quad hq2 ?_
        simp [v, map_ofNat]; ring
    · refine pairwise_triple_of_symm (det_two_symm' v) ?_ ?_ ?_ <;> (simp [v]; norm_num)
  rwa [hcard3] at hord

private lemma ex5_isASingularity_of_chart {p : ProjPlane} {A : GL (Fin 3) ℂ}
    (hA : IsFrameAt A p)
    (hchart : ∀ u v : ℂ, eval ![u, v] (chartPoly A (arrangementPoly Finset.univ ex5C)) =
      (-3 + u + v + u * v) * (-3 * u ^ 2 + u * v + u + v) * (-3 * v ^ 2 + u * v + u + v)) :
    IsASingularityAt 5 p (arrangementPoly Finset.univ ex5C) := by
  have hf_hom : (arrangementPoly Finset.univ ex5C).IsHomogeneous 6 := by
    simpa [show (∑ _i : Fin 3, 2) = 6 by decide] using ex5_isTwoArrangement.isHomogeneous
  let pj (j : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j
  let g₁ : (Fin 2 → ℂ) → ℂ := fun z ↦ z 1 - z 0 * (1 - 3 * z 0) / (1 + z 0)
  let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z ↦ ![z 0, g₁ z]
  have hone_plus : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ 1 + z 0) 0 :=
    analyticAt_const.add ((pj 0).analyticAt 0)
  have hrat : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ z 0 * (1 - 3 * z 0) / (1 + z 0)) 0 :=
    (((pj 0).analyticAt 0).mul (analyticAt_const.sub
      (analyticAt_const.mul ((pj 0).analyticAt 0)))).div hone_plus (by norm_num)
  have hg₁_an : AnalyticAt ℂ g₁ 0 := ((pj 1).analyticAt 0).sub hrat
  have hg₁0 : g₁ 0 = 0 := by simp [g₁]
  have hnum_fd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 0 * (1 - 3 * z 0)) (pj 0) 0 := by
    have h1 : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 1 - 3 * z 0) ((-3 : ℂ) • pj 0) 0 := by
      have hp0 : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 0) (pj 0) 0 := (pj 0).hasFDerivAt
      have hneg := (hp0.const_mul (-3 : ℂ)).const_add (1 : ℂ)
      simpa only [sub_eq_add_neg, neg_mul] using hneg
    have hm : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 0 * (1 - 3 * z 0))
        ((0 : Fin 2 → ℂ) 0 • ((-3 : ℂ) • pj 0) + (1 - 3 * (0 : Fin 2 → ℂ) 0) • pj 0) 0 :=
      (pj 0).hasFDerivAt.mul h1
    have hmeq :
        ((0 : Fin 2 → ℂ) 0 • ((-3 : ℂ) • pj 0) + (1 - 3 * (0 : Fin 2 → ℂ) 0) • pj 0) = pj 0 := by
      ext v
      simp
    rwa [hmeq] at hm
  have hden_fd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ 1 + z 0) (pj 0) 0 :=
    (pj 0).hasFDerivAt.const_add 1
  have hg₁_fd : HasFDerivAt g₁ (pj 1 - pj 0) 0 := by
    have hc := (hasDerivAt_inv (by norm_num : 1 + (0 : Fin 2 → ℂ) 0 ≠ 0)).comp_hasFDerivAt
      (0 : Fin 2 → ℂ) hden_fd
    have hmul := hnum_fd.mul hc
    have heq : (fun z : Fin 2 → ℂ ↦ z 0 * (1 - 3 * z 0) / (1 + z 0)) =
        (fun z : Fin 2 → ℂ ↦ z 0 * (1 - 3 * z 0)) *
          ((fun y : ℂ ↦ y⁻¹) ∘ fun z : Fin 2 → ℂ ↦ 1 + z 0) :=
      funext fun z ↦ div_eq_mul_inv _ _
    have hderiv_eq :
        ((0 : Fin 2 → ℂ) 0 * (1 - 3 * (0 : Fin 2 → ℂ) 0)) •
            (-((1 + (0 : Fin 2 → ℂ) 0) ^ 2)⁻¹ • pj 0) +
          (1 + (0 : Fin 2 → ℂ) 0)⁻¹ • pj 0 = pj 0 := by
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, sub_zero, zero_mul,
        zero_add, add_zero, inv_one, one_mul]
    have hdiv : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 0 * (1 - 3 * z 0) / (1 + z 0)) (pj 0) 0 := by
      rw [heq, ← hderiv_eq]
      exact hmul
    exact (pj 1).hasFDerivAt.sub hdiv
  let L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi ![pj 0, pj 1 - pj 0])
    (ContinuousLinearMap.pi ![pj 0, pj 1 + pj 0])
    (fun w ↦ by ext i; fin_cases i <;> simp [pj])
    (fun w ↦ by ext i; fin_cases i <;> simp [pj])
  have hg_an : AnalyticAt ℂ g 0 :=
    AnalyticAt.pi fun i ↦ by
      fin_cases i
      · exact (pj 0).analyticAt 0
      · exact hg₁_an
  have hg0 : g 0 = 0 := by ext i; fin_cases i <;> simp [g, hg₁0]
  have hg_fd : fderiv ℂ g 0 = L := (hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact (pj 0).hasFDerivAt
    · exact hg₁_fd).fderiv
  have hg : IsLocalBiholomorphismAtZero g := ⟨hg_an, hg0, L, hg_fd⟩
  let B : (Fin 2 → ℂ) → ℂ := fun z ↦ (1 + 8 * z 0 - 17 * z 0 ^ 2) / (1 + z 0)
  let Chat : (Fin 2 → ℂ) → ℂ := fun z ↦ 24 * (1 - z 0) / (1 + z 0) ^ 2
  let disc : (Fin 2 → ℂ) → ℂ := fun z ↦ B z ^ 2 + 12 * z 0 ^ 3 * Chat z
  have hB : AnalyticAt ℂ B 0 :=
    ((analyticAt_const.add (analyticAt_const.mul ((pj 0).analyticAt 0))).sub
      (analyticAt_const.mul (((pj 0).analyticAt 0).pow 2))).div hone_plus (by norm_num)
  have hB0 : B 0 = 1 := by simp [B]
  have hChat : AnalyticAt ℂ Chat 0 :=
    (analyticAt_const.mul (analyticAt_const.sub ((pj 0).analyticAt 0))).div
      (hone_plus.pow 2) (by norm_num)
  have hChat0 : Chat 0 = 24 := by simp [Chat]
  have hdisc : AnalyticAt ℂ disc 0 :=
    (hB.pow 2).add ((analyticAt_const.mul (((pj 0).analyticAt 0).pow 3)).mul hChat)
  have hdisc0 : disc 0 = 1 := by simp [disc, hB0]
  let s : (Fin 2 → ℂ) → ℂ := fun z ↦ Complex.exp ((2 : ℂ)⁻¹ * Complex.log (disc z))
  have hs : AnalyticAt ℂ s 0 :=
    (analyticAt_const.mul (hdisc.clog (hdisc0.symm ▸ Complex.one_mem_slitPlane))).cexp
  have hs0 : s 0 = 1 := by simp [s, hdisc0]
  have hs_sq : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), s z ^ 2 = disc z := by
    filter_upwards [hdisc.continuousAt.eventually_ne (hdisc0.symm ▸ one_ne_zero)] with z hdz
    change (Complex.exp ((2 : ℂ)⁻¹ * Complex.log (disc z))) ^ 2 = disc z
    rw [← Complex.exp_nat_mul]
    simp [Complex.exp_log hdz]
  let w_den : (Fin 2 → ℂ) → ℂ := fun z ↦ B z + s z
  have hw_den : AnalyticAt ℂ w_den 0 := hB.add hs
  have hw_den0 : w_den 0 = 2 := by simp [w_den, hB0, hs0]; norm_num
  let u : (Fin 2 → ℂ) → ℂ := fun z ↦
    (-3 + z 0 + g₁ z + z 0 * g₁ z) * (1 + z 0) * (-3 * z 1 + (B z + s z) * (2 : ℂ)⁻¹)
  let a : (Fin 2 → ℂ) → ℂ := fun _ ↦ 0
  let b : (Fin 2 → ℂ) → ℂ := fun z ↦ 2 * Chat z / (B z + s z)
  have hu : AnalyticAt ℂ u 0 := by
    have hfac1 : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ -3 + z 0 + g₁ z + z 0 * g₁ z) 0 :=
      ((analyticAt_const.add ((pj 0).analyticAt 0)).add hg₁_an).add
        (((pj 0).analyticAt 0).mul hg₁_an)
    have hfac3 : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ -3 * z 1 + (B z + s z) * (2 : ℂ)⁻¹) 0 :=
      (analyticAt_const.mul ((pj 1).analyticAt 0)).add (hw_den.mul analyticAt_const)
    exact (hfac1.mul hone_plus).mul hfac3
  have ha : AnalyticAt ℂ a 0 := analyticAt_const
  have hb : AnalyticAt ℂ b 0 :=
    (analyticAt_const.mul hChat).div hw_den (by change w_den 0 ≠ 0; rw [hw_den0]; norm_num)
  have hu0 : u 0 ≠ 0 := by
    dsimp [u]
    rw [hg₁0, hB0, hs0]
    norm_num
  have hab0 : a 0 ≠ b 0 := by
    dsimp [a, b]
    rw [hChat0, hB0, hs0]
    norm_num
  refine isASingularityAt_of_pullback_unit_mul_branches (m := 3) (by omega) hf_hom hA hg hu ha hb
    hu0 hab0 ?_
  have hz0_nhd : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), 1 + z 0 ≠ 0 :=
    hone_plus.continuousAt.eventually_ne (by norm_num)
  have hden_nhd : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), B z + s z ≠ 0 :=
    hw_den.continuousAt.eventually_ne (by rw [hw_den0]; norm_num)
  filter_upwards [hs_sq, hz0_nhd, hden_nhd] with z hssq hz0 hden
  rw [hchart (z 0) (g₁ z)]
  have hf1 : -3 * z 0 ^ 2 + z 0 * g₁ z + z 0 + g₁ z = (1 + z 0) * z 1 := by
    dsimp [g₁]; field_simp [hz0]; ring
  have hf2 : -3 * g₁ z ^ 2 + z 0 * g₁ z + z 0 + g₁ z =
      -3 * z 1 ^ 2 + B z * z 1 + Chat z * z 0 ^ 3 := by
    dsimp [g₁, B, Chat]; field_simp [hz0]; ring
  have hquad : -3 * z 1 ^ 2 + B z * z 1 + Chat z * z 0 ^ 3 =
      (-3 * z 1 + (B z + s z) * (2 : ℂ)⁻¹) * (z 1 + b z * z 0 ^ 3) := by
    dsimp [b]
    have hssq' : s z ^ 2 = B z ^ 2 + 12 * z 0 ^ 3 * Chat z := hssq
    have hc : 12 * z 0 ^ 3 * Chat z = s z ^ 2 - B z ^ 2 := by rw [hssq']; ring
    have hfac : (z 1 * (-3 * z 1 + B z) + Chat z * z 0 ^ 3) * (B z + s z) * 2 =
        (-(3 * z 1 * 2) + (B z + s z)) * (z 1 * (B z + s z) + Chat z * z 0 ^ 3 * 2) := by
      calc (z 1 * (-3 * z 1 + B z) + Chat z * z 0 ^ 3) * (B z + s z) * 2
          = (z 1 * (-3 * z 1 + B z)) * (B z + s z) * 2 +
              (12 * z 0 ^ 3 * Chat z) * (B z + s z) / 6 := by ring
        _ = (z 1 * (-3 * z 1 + B z)) * (B z + s z) * 2 +
              (s z ^ 2 - B z ^ 2) * (B z + s z) / 6 := by rw [hc]
        _ = (-(3 * z 1 * 2) + (B z + s z)) *
              (z 1 * (B z + s z) + (s z ^ 2 - B z ^ 2) / 6) := by ring
        _ = (-(3 * z 1 * 2) + (B z + s z)) *
              (z 1 * (B z + s z) + (12 * z 0 ^ 3 * Chat z) / 6) := by rw [hc]
        _ = (-(3 * z 1 * 2) + (B z + s z)) *
              (z 1 * (B z + s z) + Chat z * z 0 ^ 3 * 2) := by ring
    field_simp [hden]
    linear_combination hfac
  rw [hf1, hf2, hquad]
  have hu_eq : u z =
      (-3 + z 0 + g₁ z + z 0 * g₁ z) * (1 + z 0) * (-3 * z 1 + (B z + s z) * (2 : ℂ)⁻¹) := rfl
  have ha_eq : a z = 0 := rfl
  rw [hu_eq, ha_eq]
  ring

private lemma ex5_a5_at_one :
    IsASingularityAt 5 (ex5Pt 1) (arrangementPoly Finset.univ ex5C) := by
  have hpt : ex5Pt 1 = infDiagPt 0 := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
    ext c; fin_cases c <;> simp [ex5PtVec, ex5PtVecI]⟩
  rw [hpt]
  refine ex5_isASingularity_of_chart (isFrameAt_frameInfDiag 0) fun u v ↦ ?_
  rw [arrangementPoly_ex5C_eq]
  simp only [chartPoly_frameInfDiag, map_mul, map_add, map_neg, map_pow, eval_C, eval_X,
    map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two_ex5,
    map_ofNat, add_zero]
  ring

private lemma ex5_a5_at_two :
    IsASingularityAt 5 (ex5Pt 2) (arrangementPoly Finset.univ ex5C) := by
  have hpt : ex5Pt 2 = infYPt := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
    ext c; fin_cases c <;> simp [ex5PtVec, ex5PtVecI]⟩
  rw [hpt]
  refine ex5_isASingularity_of_chart isFrameAt_frameInfY fun u v ↦ ?_
  rw [arrangementPoly_ex5C_eq]
  simp only [chartPoly_frameInfY, map_mul, map_add, map_neg, map_pow, eval_X,
    map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two_ex5, map_ofNat]
  ring

private lemma ex5_a5_at_three :
    IsASingularityAt 5 (ex5Pt 3) (arrangementPoly Finset.univ ex5C) := by
  have hpt : ex5Pt 3 = affPt 0 0 := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by
    ext c; fin_cases c <;> simp [ex5PtVec, ex5PtVecI]⟩
  rw [hpt]
  refine ex5_isASingularity_of_chart (isFrameAt_affPt 0 0) fun u v ↦ ?_
  rw [arrangementPoly_ex5C_eq]
  simp only [chartPoly_translationFrame, map_mul, map_add, map_neg, map_pow, eval_C, eval_X,
    map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two_ex5,
    map_ofNat, add_zero]
  ring

/-- The `3`-conic arrangement `ex5C` admits only conic-$A$ singularities (one ordinary triple
point `n₃ = 1` and three singularities of type `A₅`). -/
theorem ex5_hasOnlyConicASingularities :
    HasOnlyConicASingularities Finset.univ ex5C := by
  classical
  intro p hp
  have hp_fin : p ∈ projSingFinset (arrangementPoly Finset.univ ex5C) :=
    (mem_projSingFinset_iff ex5_isTwoArrangement.isHomogeneous
      (ex5_isTwoArrangement.one_le_sum_deg Finset.univ_nonempty)
      ex5_isTwoArrangement.squarefree).mpr hp
  simp only [ex5_projSingFinset_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hp_fin
  obtain ⟨k, -, rfl⟩ := hp_fin
  rcases fin4_cases_ex5 k with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl ex5_ordinary_at_triple)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ex5_a5_at_one))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ex5_a5_at_two))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ex5_a5_at_three))))

/-- Singularity counts for `ex5C`: `n₂ = 0`, `n₃ = 1`, `n₄ = 0`, `t₃ = 0`, `t₅ = 3`, `t₇ = 0`. -/
theorem ex5_counts :
    ordSingCount Finset.univ ex5C 2 = 0 ∧
      ordSingCount Finset.univ ex5C 3 = 1 ∧
      ordSingCount Finset.univ ex5C 4 = 0 ∧
      aSingCount Finset.univ ex5C 3 = 0 ∧
      aSingCount Finset.univ ex5C 5 = 3 ∧
      aSingCount Finset.univ ex5C 7 = 0 := by
  classical
  have ex5_a5_at_k {k : Fin 4} (hk : k ≠ 0) :
      IsASingularityAt 5 (ex5Pt k) (arrangementPoly Finset.univ ex5C) := by
    fin_cases k
    · exact absurd rfl hk
    · exact ex5_a5_at_one
    · exact ex5_a5_at_two
    · exact ex5_a5_at_three
  have hord_char (r : ℕ) (k : Fin 4) :
      IsOrdinarySingularityAt r (ex5Pt k) (arrangementPoly Finset.univ ex5C) ↔
        (k = 0 ∧ r = 3) := by
    refine ⟨fun hord ↦ ?_, ?_⟩
    · by_cases hk : k = 0
      · subst hk
        exact ⟨rfl, (ex5_isTwoArrangement.eq_pointMult_of_isOrdinarySingularityAt hord).trans
          (by rw [pointMult_def, ex5_pointBranchFinset]; decide)⟩
      · exfalso
        have hmult2 : pointMult Finset.univ ex5C (ex5Pt k) = 2 := by
          rw [pointMult_def, ex5_pointBranchFinset]
          rcases fin4_cases_ex5 k with rfl | rfl | rfl | rfl
          · exact absurd rfl hk
          all_goals decide
        have hr2 : r = 2 :=
          (ex5_isTwoArrangement.eq_pointMult_of_isOrdinarySingularityAt hord).trans hmult2
        have hμ_ord : localMilnorNumber (ex5Pt k) (arrangementPoly Finset.univ ex5C) =
            ((r - 1) ^ 2 : ℕ) :=
          analyticMilnorNumber_eq_of_isOrdinarySingularity hord
        subst hr2
        have hμ5 : localMilnorNumber (ex5Pt k) (arrangementPoly Finset.univ ex5C) = (5 : ℕ) :=
          (ex5_a5_at_k hk).invariants.2.2
        rw [hμ5] at hμ_ord; norm_num at hμ_ord
    · rintro ⟨rfl, rfl⟩
      exact ex5_ordinary_at_triple
  have ha_eq5 {m : ℕ} (hm : m = 3 ∨ m = 5 ∨ m = 7) (k : Fin 4) :
      IsASingularityAt m (ex5Pt k) (arrangementPoly Finset.univ ex5C) ↔
        (k ≠ 0 ∧ m = 5) := by
    refine ⟨fun ha ↦ ?_, fun ⟨hk, hm5⟩ ↦ ?_⟩
    · by_cases hk : k = 0
      · subst hk
        exfalso
        have hμ3 : localMilnorNumber (ex5Pt 0) (arrangementPoly Finset.univ ex5C) = (4 : ℕ) := by
          have h := analyticMilnorNumber_eq_of_isOrdinarySingularity
            ex5_ordinary_at_triple
          norm_num at h
          exact h
        have hμa : localMilnorNumber (ex5Pt 0) (arrangementPoly Finset.univ ex5C) = (m : ℕ) :=
          ha.invariants.2.2
        rw [hμ3] at hμa
        have hmeq : (4 : ℕ∞) = (m : ℕ∞) := hμa
        have hm4 : m = 4 := (Nat.cast_injective hmeq).symm
        rcases hm with rfl | rfl | rfl <;> omega
      · have hτa : localTjurinaNumber (ex5Pt k) (arrangementPoly Finset.univ ex5C) = (m : ℕ) :=
          ha.invariants.2.1
        have hτ5 : localTjurinaNumber (ex5Pt k) (arrangementPoly Finset.univ ex5C) = (5 : ℕ) :=
          (ex5_a5_at_k hk).invariants.2.1
        rw [hτ5] at hτa
        exact ⟨hk, (Nat.cast_injective hτa).symm⟩
    · exact hm5 ▸ ex5_a5_at_k hk
  have hord_cnt (r : ℕ) :
      ordSingCount Finset.univ ex5C r =
        ∑ k : Fin 4, if (k = 0 ∧ r = 3) then 1 else 0 := by
    rw [ordSingCount_eq_card_filter, ex5_projSingFinset_eq,
      card_map_filter_eq_sum ex5Pt ex5Pt_injective]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [hord_char r k]
  have ha_cnt {m : ℕ} (hm : m = 3 ∨ m = 5 ∨ m = 7) :
      aSingCount Finset.univ ex5C m =
        ∑ k : Fin 4, if (k ≠ 0 ∧ m = 5) then 1 else 0 := by
    rw [aSingCount_eq_card_filter, ex5_projSingFinset_eq,
      card_map_filter_eq_sum ex5Pt ex5Pt_injective]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [ha_eq5 hm k]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hord_cnt 2]; decide
  · rw [hord_cnt 3]; decide
  · rw [hord_cnt 4]; decide
  · rw [ha_cnt (Or.inl rfl)]; decide
  · rw [ha_cnt (Or.inr (Or.inl rfl))]; decide
  · rw [ha_cnt (Or.inr (Or.inr rfl))]; decide

private noncomputable def ex5Syz1 (i : Fin 3) : PlanePoly :=
  match i.1 with
  | 0 => C 6 * X 0 ^ 2 - C 6 * X 0 * X 1 - C 6 * X 0 * X 2 - C 6 * X 1 * X 2
  | 1 => C 6 * X 1 ^ 2 - C 6 * X 0 * X 1 - C 6 * X 0 * X 2 - C 6 * X 1 * X 2
  | _ => C 6 * X 2 ^ 2 - C 6 * X 0 * X 1 - C 6 * X 0 * X 2 - C 6 * X 1 * X 2

private lemma ex5Syz1_0 :
    ex5Syz1 0 = C 6 * X 0 ^ 2 - C 6 * X 0 * X 1 - C 6 * X 0 * X 2 - C 6 * X 1 * X 2 := rfl

private lemma ex5Syz1_1 :
    ex5Syz1 1 = C 6 * X 1 ^ 2 - C 6 * X 0 * X 1 - C 6 * X 0 * X 2 - C 6 * X 1 * X 2 := rfl

private lemma ex5Syz1_2 :
    ex5Syz1 2 = C 6 * X 2 ^ 2 - C 6 * X 0 * X 1 - C 6 * X 0 * X 2 - C 6 * X 1 * X 2 := rfl

private noncomputable def ex5Syz2 (i : Fin 3) : PlanePoly :=
  match i.1 with
  | 0 => X 0 ^ 3 - C 6 * X 0 ^ 2 * X 1 + C 3 * X 0 ^ 2 * X 2 + C 3 * X 0 * X 1 ^ 2 -
      C 2 * X 0 * X 2 ^ 2 + C 3 * X 1 ^ 2 * X 2 - C 2 * X 1 * X 2 ^ 2
  | 1 => -C 2 * X 0 ^ 2 * X 1 - C 2 * X 0 ^ 2 * X 2 + C 6 * X 0 * X 1 ^ 2 - C 2 * X 1 ^ 3
  | _ => X 0 * X 1 ^ 2 - C 3 * X 0 * X 2 ^ 2 + X 1 ^ 2 * X 2 + X 2 ^ 3

private lemma ex5Syz2_0 :
    ex5Syz2 0 = X 0 ^ 3 - C 6 * X 0 ^ 2 * X 1 + C 3 * X 0 ^ 2 * X 2 + C 3 * X 0 * X 1 ^ 2 -
      C 2 * X 0 * X 2 ^ 2 + C 3 * X 1 ^ 2 * X 2 - C 2 * X 1 * X 2 ^ 2 := rfl

private lemma ex5Syz2_1 :
    ex5Syz2 1 = -C 2 * X 0 ^ 2 * X 1 - C 2 * X 0 ^ 2 * X 2 + C 6 * X 0 * X 1 ^ 2 - C 2 * X 1 ^ 3 :=
  rfl

private lemma ex5Syz2_2 :
    ex5Syz2 2 = X 0 * X 1 ^ 2 - C 3 * X 0 * X 2 ^ 2 + X 1 ^ 2 * X 2 + X 2 ^ 3 := rfl

private lemma isHomogeneous_C_mul_sq_mul_X {c : ℂ} {i j : Fin 3} :
    (C c * X i ^ 2 * X j : PlanePoly).IsHomogeneous 3 := by
  simpa [mul_assoc] using (isHomogeneous_C (Fin 3) c).mul
    (((isHomogeneous_X_three i).pow 2).mul (isHomogeneous_X_three j))

private lemma isHomogeneous_C_mul_X_mul_sq {c : ℂ} {i j : Fin 3} :
    (C c * X i * X j ^ 2 : PlanePoly).IsHomogeneous 3 := by
  simpa [mul_assoc] using (isHomogeneous_C (Fin 3) c).mul
    ((isHomogeneous_X_three i).mul ((isHomogeneous_X_three j).pow 2))

private lemma ex5Syz1_isHomogeneous (i : Fin 3) : (ex5Syz1 i).IsHomogeneous 2 := by
  rcases fin3_cases_ex5 i with rfl | rfl | rfl
  · rw [ex5Syz1_0]
    exact (((isHomogeneous_C_mul_X_sq 6 0).sub (isHomogeneous_C_mul_X_mul_X 6 0 1)).sub
      (isHomogeneous_C_mul_X_mul_X 6 0 2)).sub (isHomogeneous_C_mul_X_mul_X 6 1 2)
  · rw [ex5Syz1_1]
    exact (((isHomogeneous_C_mul_X_sq 6 1).sub (isHomogeneous_C_mul_X_mul_X 6 0 1)).sub
      (isHomogeneous_C_mul_X_mul_X 6 0 2)).sub (isHomogeneous_C_mul_X_mul_X 6 1 2)
  · rw [ex5Syz1_2]
    exact (((isHomogeneous_C_mul_X_sq 6 2).sub (isHomogeneous_C_mul_X_mul_X 6 0 1)).sub
      (isHomogeneous_C_mul_X_mul_X 6 0 2)).sub (isHomogeneous_C_mul_X_mul_X 6 1 2)

private lemma ex5Syz2_isHomogeneous (i : Fin 3) : (ex5Syz2 i).IsHomogeneous 3 := by
  rcases fin3_cases_ex5 i with rfl | rfl | rfl
  · rw [ex5Syz2_0]
    exact ((((((isHomogeneous_X_three 0).pow 3).sub isHomogeneous_C_mul_sq_mul_X).add
      isHomogeneous_C_mul_sq_mul_X).add isHomogeneous_C_mul_X_mul_sq).sub
      isHomogeneous_C_mul_X_mul_sq).add isHomogeneous_C_mul_sq_mul_X |>.sub
      isHomogeneous_C_mul_X_mul_sq
  · rw [ex5Syz2_1]
    have hneg1 : (-C 2 * X 0 ^ 2 * X 1 : PlanePoly) = C (-2) * X 0 ^ 2 * X 1 := by
      simp [map_neg]
    have hneg1' : (-C 2 * X 0 ^ 2 * X 1 : PlanePoly).IsHomogeneous 3 := by
      rw [hneg1]; exact isHomogeneous_C_mul_sq_mul_X
    have hlast : (C (2 : ℂ) * X 1 ^ 3 : PlanePoly).IsHomogeneous 3 := by
      simpa using (isHomogeneous_C (Fin 3) 2).mul ((isHomogeneous_X_three 1).pow 3)
    exact ((hneg1'.sub isHomogeneous_C_mul_sq_mul_X).add
      isHomogeneous_C_mul_X_mul_sq).sub hlast
  · rw [ex5Syz2_2]
    exact ((((isHomogeneous_X_three 0).mul ((isHomogeneous_X_three 1).pow 2)).sub
      isHomogeneous_C_mul_X_mul_sq).add
      (((isHomogeneous_X_three 1).pow 2).mul (isHomogeneous_X_three 2))).add
      ((isHomogeneous_X_three 2).pow 3)

private lemma pderiv_ex5C_0 (k : Fin 3) :
    pderiv k (ex5C 0) =
      (if k = 0 then C (-6 : ℂ) * X 0 else 0) + (if k = 0 then X 1 else 0) +
        (if k = 1 then X 0 else 0) + (if k = 0 then X 2 else 0) + (if k = 2 then X 0 else 0) +
        (if k = 1 then X 2 else 0) + (if k = 2 then X 1 else 0) := by
  rw [ex5C_0, map_add, map_add, map_add, pderiv_neg_C_mul_X_sq_ex5, pderiv_X_mul_X_ex5,
    pderiv_X_mul_X_ex5, pderiv_X_mul_X_ex5]
  norm_num; ring

private lemma pderiv_ex5C_1 (k : Fin 3) :
    pderiv k (ex5C 1) =
      (if k = 1 then C (-6 : ℂ) * X 1 else 0) + (if k = 1 then X 2 else 0) +
        (if k = 2 then X 1 else 0) + (if k = 0 then X 1 else 0) + (if k = 1 then X 0 else 0) +
        (if k = 0 then X 2 else 0) + (if k = 2 then X 0 else 0) := by
  rw [ex5C_1, map_add, map_add, map_add, pderiv_neg_C_mul_X_sq_ex5, pderiv_X_mul_X_ex5,
    pderiv_X_mul_X_ex5, pderiv_X_mul_X_ex5]
  norm_num; ring

private lemma pderiv_ex5C_2 (k : Fin 3) :
    pderiv k (ex5C 2) =
      (if k = 2 then C (-6 : ℂ) * X 2 else 0) + (if k = 0 then X 2 else 0) +
        (if k = 2 then X 0 else 0) + (if k = 1 then X 2 else 0) + (if k = 2 then X 1 else 0) +
        (if k = 0 then X 1 else 0) + (if k = 1 then X 0 else 0) := by
  rw [ex5C_2, map_add, map_add, map_add, pderiv_neg_C_mul_X_sq_ex5, pderiv_X_mul_X_ex5,
    pderiv_X_mul_X_ex5, pderiv_X_mul_X_ex5]
  norm_num; ring

private lemma ex5_crossProduct_eq :
    crossProduct ex5Syz1 ex5Syz2 =
      (C (1 : ℂ) : PlanePoly) • fun i : Fin 3 ↦ pderiv i (arrangementPoly Finset.univ ex5C) := by
  have hprod : arrangementPoly Finset.univ ex5C = ex5C 0 * (ex5C 1 * ex5C 2) := by
    rw [arrangementPoly_def]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  funext i
  rcases fin3_cases_ex5 i with rfl | rfl | rfl
  · simp only [cross_apply, Matrix.cons_val_zero,
      Pi.smul_apply, smul_eq_mul, map_one, one_mul, hprod, pderiv_mul]
    rw [pderiv_ex5C_0, pderiv_ex5C_1, pderiv_ex5C_2, ex5C_0, ex5C_1, ex5C_2,
      ex5Syz1_1, ex5Syz1_2, ex5Syz2_1, ex5Syz2_2]
    simp only [Fin.reduceEq, ite_false, ite_true, add_zero, zero_add, map_neg, map_ofNat]
    ring
  · simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, map_one, one_mul, hprod, pderiv_mul]
    rw [pderiv_ex5C_0, pderiv_ex5C_1, pderiv_ex5C_2, ex5C_0, ex5C_1, ex5C_2,
      ex5Syz1_2, ex5Syz1_0, ex5Syz2_2, ex5Syz2_0]
    simp only [Fin.reduceEq, ite_false, ite_true, add_zero, zero_add, map_neg, map_ofNat]
    ring
  · simp only [cross_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.smul_apply, smul_eq_mul, map_one, one_mul, hprod, pderiv_mul]
    rw [pderiv_ex5C_0, pderiv_ex5C_1, pderiv_ex5C_2, ex5C_0, ex5C_1, ex5C_2,
      ex5Syz1_0, ex5Syz1_1, ex5Syz2_0, ex5Syz2_1]
    simp only [Fin.reduceEq, ite_false, ite_true, add_zero, zero_add, map_neg, map_ofNat]
    ring

/-- The `3`-conic arrangement `ex5C` is free with exponents `(2, 3)`. -/
theorem ex5_isFreePlaneCurve :
    IsFreePlaneCurve 6 (arrangementPoly Finset.univ ex5C) ∧
      planeCurveExponents 6 (arrangementPoly Finset.univ ex5C) = (2, 3) := by
  have hsum : (∑ _i : Fin 3, 2) = 6 := by decide
  have hf_hom : (arrangementPoly Finset.univ ex5C).IsHomogeneous 6 :=
    hsum ▸ ex5_isTwoArrangement.isHomogeneous
  obtain ⟨hfree, hmdr⟩ := isFreePlaneCurve_and_mdr_of_crossProduct_eq hf_hom (by omega)
    ex5_isTwoArrangement.squarefree ex5Syz1_isHomogeneous ex5Syz2_isHomogeneous (by omega)
    one_ne_zero ex5_crossProduct_eq
  refine ⟨hfree, ?_⟩
  simp [planeCurveExponents_def, hmdr]

/-- Combinatorial Poincaré polynomial `𝔓(𝒞; t) = 1 + 5t + 6t²` for `ex5C`. -/
theorem ex5_poincarePoly :
    conicArrangementPoincarePoly Finset.univ ex5C =
      1 + Polynomial.C 5 * Polynomial.X + Polynomial.C 6 * Polynomial.X ^ 2 := by
  obtain ⟨hn2, hn3, hn4, ht3, ht5, ht7⟩ := ex5_counts
  rw [conicArrangementPoincarePoly_def, hn2, hn3, hn4, ht3, ht5, ht7]
  have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
  rw [hcard]
  norm_num

/-- Factorization `𝔓(𝒞; t) = (1 + 2t)(1 + 3t)` for `ex5C`. -/
theorem ex5_poincarePoly_eq_mul :
    conicArrangementPoincarePoly Finset.univ ex5C =
      (1 + Polynomial.C 2 * Polynomial.X) * (1 + Polynomial.C 3 * Polynomial.X) := by
  have hk : 2 ≤ (Finset.univ : Finset (Fin 3)).card := by decide
  have hcard : (2 * (Finset.univ : Finset (Fin 3)).card) = 6 := by decide
  have h := conicArrangement_aSing_poincare_eq hk ex5_isTwoArrangement
    ex5_hasOnlyConicASingularities (hcard ▸ ex5_isFreePlaneCurve.1)
  have hexp : planeCurveExponents (2 * (Finset.univ : Finset (Fin 3)).card)
      (arrangementPoly Finset.univ ex5C) = (2, 3) := by
    simpa [hcard] using ex5_isFreePlaneCurve.2
  dsimp only at h
  rw [hexp] at h
  exact h

/-- The combinatorial Poincaré polynomial `𝔓(𝒞; t)` of `ex5C` splits over `ℚ`. -/
theorem ex5_poincarePoly_splits :
    (conicArrangementPoincarePoly Finset.univ ex5C).Splits := by
  rw [ex5_poincarePoly_eq_mul]
  exact splits_one_add_mul_one_add 2 3

end Example5

end Papers.arxiv_2412_08436
