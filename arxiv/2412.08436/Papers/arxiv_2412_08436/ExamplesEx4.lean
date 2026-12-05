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
# Section 3 Conic Arrangement Example 4

Formalization of Example 4 from Section 3 of Piotr Pokora, *"On Poincaré polynomials for plane
curves with quasi-homogeneous singularities"* (`arXiv:2412.08436`, Bull. London Math. Soc. 2025,
`source.tex`, lines 315--321):
the arrangement `𝒞` of `4` smooth conics
`(xy - z²)(xy + z²)(x² + y² - 2z²)(x² + y² + 2z²) = 0` admitting `12` singularities of type
`A₃` and zero other singularities, with Poincaré polynomial `𝔓(𝒞; t) = 1 + 7t + 13t²`, which does
not split over `ℚ` and hence is not free by Theorem 1.6 (`\ref{conics}`).

## Main declarations
- `Papers.«arxiv-2412.08436».ex4C`, `ex4_isTwoArrangement`, `ex4_hasOnlyConicASingularities`,
  `ex4_counts`, `ex4_poincarePoly`, `ex4_not_splits`, `ex4_not_free`

## Source correspondence
- Section 3, Example 4 (`source.tex`, lines 315--321).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open Filter Finset MvPolynomial Topology
open TauCeti (analyticGerms)
open scoped BigOperators

section Example4

private lemma vec3_zero_ex4 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 0 = a := rfl
private lemma vec3_one_ex4 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 1 = b := rfl
private lemma vec3_two_ex4 {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma fin4_cases_ex4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private lemma fin12_cases_ex4 (k : Fin 12) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
      k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 := by
  fin_cases k <;> decide

private lemma pderiv_X_sq_ex4 (i j : Fin 3) :
    pderiv i (X j ^ 2 : PlanePoly) = if i = j then C 2 * X j else 0 := by
  by_cases hij : i = j <;> simp [hij, pderiv_X, map_ofNat]

/-- The `4` defining homogeneous quadratic ternary forms `xy - z²`, `xy + z²`,
`x² + y² - 2z²`, and `x² + y² + 2z²`. -/
noncomputable def ex4C (i : Fin 4) : PlanePoly :=
  match i.1 with
  | 0 => X 0 * X 1 - X 2 ^ 2
  | 1 => X 0 * X 1 + X 2 ^ 2
  | 2 => X 0 ^ 2 + X 1 ^ 2 - C 2 * X 2 ^ 2
  | _ => X 0 ^ 2 + X 1 ^ 2 + C 2 * X 2 ^ 2

private lemma ex4C_0 : ex4C 0 = X 0 * X 1 - X 2 ^ 2 := rfl
private lemma ex4C_1 : ex4C 1 = X 0 * X 1 + X 2 ^ 2 := rfl
private lemma ex4C_2 : ex4C 2 = X 0 ^ 2 + X 1 ^ 2 - C 2 * X 2 ^ 2 := rfl
private lemma ex4C_3 : ex4C 3 = X 0 ^ 2 + X 1 ^ 2 + C 2 * X 2 ^ 2 := rfl

private def ex4EvalI (i : Fin 4) (v : Fin 3 → ℤ) : ℤ :=
  match i.1 with
  | 0 => v 0 * v 1 - v 2 ^ 2
  | 1 => v 0 * v 1 + v 2 ^ 2
  | 2 => v 0 ^ 2 + v 1 ^ 2 - 2 * v 2 ^ 2
  | _ => v 0 ^ 2 + v 1 ^ 2 + 2 * v 2 ^ 2

private lemma ex4EvalI_0 (v : Fin 3 → ℤ) : ex4EvalI 0 v = v 0 * v 1 - v 2 ^ 2 := rfl
private lemma ex4EvalI_1 (v : Fin 3 → ℤ) : ex4EvalI 1 v = v 0 * v 1 + v 2 ^ 2 := rfl
private lemma ex4EvalI_2 (v : Fin 3 → ℤ) : ex4EvalI 2 v = v 0 ^ 2 + v 1 ^ 2 - 2 * v 2 ^ 2 := rfl
private lemma ex4EvalI_3 (v : Fin 3 → ℤ) : ex4EvalI 3 v = v 0 ^ 2 + v 1 ^ 2 + 2 * v 2 ^ 2 := rfl

private lemma ex4C_eval_int (i : Fin 4) (v : Fin 3 → ℤ) :
    eval (fun c ↦ (v c : ℂ)) (ex4C i) = ((ex4EvalI i v : ℤ) : ℂ) := by
  rcases fin4_cases_ex4 i with rfl | rfl | rfl | rfl
  · simp [ex4C_0, ex4EvalI_0]
  · simp [ex4C_1, ex4EvalI_1]
  · simp [ex4C_2, ex4EvalI_2]
  · simp [ex4C_3, ex4EvalI_3]

private lemma ex4C_isHomogeneous (i : Fin 4) : (ex4C i).IsHomogeneous 2 := by
  rcases fin4_cases_ex4 i with rfl | rfl | rfl | rfl
  · rw [ex4C_0]
    exact ((isHomogeneous_X_three 0).mul (isHomogeneous_X_three 1)).sub
      ((isHomogeneous_X_three 2).pow 2)
  · rw [ex4C_1]
    exact ((isHomogeneous_X_three 0).mul (isHomogeneous_X_three 1)).add
      ((isHomogeneous_X_three 2).pow 2)
  · rw [ex4C_2]
    exact (((isHomogeneous_X_three 0).pow 2).add ((isHomogeneous_X_three 1).pow 2)).sub
      (isHomogeneous_C_mul_X_sq 2 2)
  · rw [ex4C_3]
    exact (((isHomogeneous_X_three 0).pow 2).add ((isHomogeneous_X_three 1).pow 2)).add
      (isHomogeneous_C_mul_X_sq 2 2)

private lemma ex4C_smooth (i : Fin 4) : IsSmoothPlaneCurve 2 (ex4C i) := by
  have hhom := ex4C_isHomogeneous i
  refine isSmoothPlaneCurve_two_of_projSingLocus_eq_empty hhom ?_
  refine Set.eq_empty_of_subset_empty fun p hp ↦ ?_
  have hp' := (mem_projSingLocus_iff_forall_pderiv hhom (by omega)).mp hp
  have hev (k : Fin 3) : eval p.rep (pderiv k (ex4C i)) = 0 :=
    (mem_projZeroLocus_iff_eval_rep hhom.pderiv p).mp (hp' k)
  rcases fin4_cases_ex4 i with rfl | rfl | rfl | rfl
  · have h0 : p.rep 1 = 0 := by
      have h := hev 0; rw [ex4C_0] at h; simpa [pderiv_X_sq_ex4] using h
    have h1 : p.rep 0 = 0 := by
      have h := hev 1; rw [ex4C_0] at h; simpa [pderiv_X_sq_ex4] using h
    have h2 : -2 * p.rep 2 = 0 := by
      have h := hev 2; rw [ex4C_0] at h
      have h' : -(2 * p.rep 2) = 0 := by simpa [pderiv_X_sq_ex4] using h
      linear_combination h'
    apply p.rep_ne_zero; ext k; fin_cases k
    · exact h1
    · exact h0
    · change p.rep 2 = 0; linear_combination -(1 / 2 : ℂ) * h2
  · have h0 : p.rep 1 = 0 := by
      have h := hev 0; rw [ex4C_1] at h; simpa [pderiv_X_sq_ex4] using h
    have h1 : p.rep 0 = 0 := by
      have h := hev 1; rw [ex4C_1] at h; simpa [pderiv_X_sq_ex4] using h
    have h2 : 2 * p.rep 2 = 0 := by
      have h := hev 2; rw [ex4C_1] at h; simpa [pderiv_X_sq_ex4] using h
    apply p.rep_ne_zero; ext k; fin_cases k
    · exact h1
    · exact h0
    · change p.rep 2 = 0; linear_combination (1 / 2 : ℂ) * h2
  · have h0 : 2 * p.rep 0 = 0 := by
      have h := hev 0; rw [ex4C_2] at h; simpa [pderiv_X_sq_ex4] using h
    have h1 : 2 * p.rep 1 = 0 := by
      have h := hev 1; rw [ex4C_2] at h; simpa [pderiv_X_sq_ex4] using h
    have h2 : -4 * p.rep 2 = 0 := by
      have h := hev 2; rw [ex4C_2] at h
      have h' : -(2 * (2 * p.rep 2)) = 0 := by simpa [pderiv_X_sq_ex4] using h
      linear_combination h'
    apply p.rep_ne_zero; ext k; fin_cases k
    · change p.rep 0 = 0; linear_combination (1 / 2 : ℂ) * h0
    · change p.rep 1 = 0; linear_combination (1 / 2 : ℂ) * h1
    · change p.rep 2 = 0; linear_combination -(1 / 4 : ℂ) * h2
  · have h0 : 2 * p.rep 0 = 0 := by
      have h := hev 0; rw [ex4C_3] at h; simpa [pderiv_X_sq_ex4] using h
    have h1 : 2 * p.rep 1 = 0 := by
      have h := hev 1; rw [ex4C_3] at h; simpa [pderiv_X_sq_ex4] using h
    have h2 : 4 * p.rep 2 = 0 := by
      have h := hev 2; rw [ex4C_3] at h
      have h' : 2 * (2 * p.rep 2) = 0 := by simpa [pderiv_X_sq_ex4] using h
      linear_combination h'
    apply p.rep_ne_zero; ext k; fin_cases k
    · change p.rep 0 = 0; linear_combination (1 / 2 : ℂ) * h0
    · change p.rep 1 = 0; linear_combination (1 / 2 : ℂ) * h1
    · change p.rep 2 = 0; linear_combination (1 / 4 : ℂ) * h2

private lemma ex4C_pairwise_ne :
    ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).Pairwise
      fun i j ↦ projZeroLocus (ex4C i) ≠ projZeroLocus (ex4C j) := by
  have hsymm : Std.Symm (fun i j : Fin 4 ↦ projZeroLocus (ex4C i) ≠ projZeroLocus (ex4C j)) :=
    ⟨fun _ _ h ↦ h.symm⟩
  suffices hlt : ∀ {i j : Fin 4}, i < j → projZeroLocus (ex4C i) ≠ projZeroLocus (ex4C j) by
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt h
    · exact (hij rfl).elim
    · exact hsymm.symm _ _ (hlt h)
  intro i j hij
  have sep (v : Fin 3 → ℤ) (hv : v ≠ 0) (hi : ex4EvalI i v = 0) (hj : ex4EvalI j v ≠ 0) :
      projZeroLocus (ex4C i) ≠ projZeroLocus (ex4C j) :=
    projZeroLocus_ne_of_exists_eval (ex4C_isHomogeneous i) (ex4C_isHomogeneous j)
      (fun c ↦ (v c : ℂ))
      (fun h0 ↦ hv (funext fun c ↦ Int.cast_injective
        (show ((v c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by simpa using congrFun h0 c)))
      (by rw [ex4C_eval_int, hi, Int.cast_zero])
      (by rw [ex4C_eval_int]; exact Int.cast_ne_zero.mpr hj)
  rcases fin4_cases_ex4 i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases_ex4 j with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hij (by decide)
    | exact sep ![1, 1, 1] (by decide) (by decide) (by decide)
    | exact sep ![1, 0, 0] (by decide) (by decide) (by decide)

/-- `ex4C` is an arrangement of `4` smooth conics. -/
theorem ex4_isTwoArrangement : IsCurveArrangement Finset.univ (fun _ : Fin 4 ↦ 2) ex4C :=
  ⟨fun i _ ↦ ex4C_smooth i, ex4C_pairwise_ne⟩

private noncomputable def ex4PtVec (k : Fin 12) : Fin 3 → ℂ :=
  match k.1 with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![1, Complex.I, 0]
  | 3 => ![1, -Complex.I, 0]
  | 4 => ![1, 1, 1]
  | 5 => ![-1, -1, 1]
  | 6 => ![1, -1, 1]
  | 7 => ![-1, 1, 1]
  | 8 => ![Complex.I, -Complex.I, 1]
  | 9 => ![-Complex.I, Complex.I, 1]
  | 10 => ![Complex.I, Complex.I, 1]
  | _ => ![-Complex.I, -Complex.I, 1]

private lemma ex4PtVec_ne_zero (k : Fin 12) : ex4PtVec k ≠ 0 := by
  rcases fin12_cases_ex4 k with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun h ↦ one_ne_zero (congrFun h 0)
  · exact fun h ↦ one_ne_zero (congrFun h 1)
  · exact fun h ↦ one_ne_zero (congrFun h 0)
  · exact fun h ↦ one_ne_zero (congrFun h 0)
  all_goals exact fun h ↦ one_ne_zero (congrFun h 2)

private noncomputable def ex4Pt (k : Fin 12) : ProjPlane :=
  Projectivization.mk ℂ (ex4PtVec k) (ex4PtVec_ne_zero k)

private def ex4PtVecI (k : Fin 12) : Fin 3 → ℤ × ℤ :=
  match k.1 with
  | 0 => ![(1, 0), (0, 0), (0, 0)]
  | 1 => ![(0, 0), (1, 0), (0, 0)]
  | 2 => ![(1, 0), (0, 1), (0, 0)]
  | 3 => ![(1, 0), (0, -1), (0, 0)]
  | 4 => ![(1, 0), (1, 0), (1, 0)]
  | 5 => ![(-1, 0), (-1, 0), (1, 0)]
  | 6 => ![(1, 0), (-1, 0), (1, 0)]
  | 7 => ![(-1, 0), (1, 0), (1, 0)]
  | 8 => ![(0, 1), (0, -1), (1, 0)]
  | 9 => ![(0, -1), (0, 1), (1, 0)]
  | 10 => ![(0, 1), (0, 1), (1, 0)]
  | _ => ![(0, -1), (0, -1), (1, 0)]

private lemma ex4PtVec_eq_pair (k : Fin 12) (c : Fin 3) :
    ex4PtVec k c = ((ex4PtVecI k c).1 : ℂ) + ((ex4PtVecI k c).2 : ℂ) * Complex.I := by
  rcases fin12_cases_ex4 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> fin_cases c <;> simp [ex4PtVec, ex4PtVecI]

private lemma ex4Pt_injective : Function.Injective ex4Pt := by
  have hdec : ∀ k₁ k₂ : Fin 12, ex4PtVecI k₁ = ex4PtVecI k₂ → k₁ = k₂ := by decide
  refine mkProj_injective_of_normalized ex4PtVec ex4PtVec_ne_zero ?_ ?_
  · intro k
    rcases fin12_cases_ex4 k with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    all_goals exact Or.inl rfl
  · intro k₁ k₂ heq
    refine hdec k₁ k₂ (funext fun c ↦ ?_)
    have hc := congrFun heq c
    rw [ex4PtVec_eq_pair k₁ c, ex4PtVec_eq_pair k₂ c] at hc
    have hre := congrArg Complex.re hc
    have him := congrArg Complex.im hc
    simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.intCast_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at hre him
    exact Prod.ext (Int.cast_injective hre) (Int.cast_injective him)

private def ex4Branch (k : Fin 12) : Finset (Fin 4) :=
  match k.1 with
  | 0 | 1 => {0, 1}
  | 2 | 3 => {2, 3}
  | 4 | 5 => {0, 2}
  | 6 | 7 => {1, 2}
  | 8 | 9 => {0, 3}
  | _ => {1, 3}

private lemma ex4_pointBranchFinset (k : Fin 12) :
    pointBranchFinset Finset.univ ex4C (ex4Pt k) = ex4Branch k := by
  refine pointBranchFinset_eq_of_iff Finset.univ (ex4Branch k) ex4C (ex4Pt k)
    (Finset.subset_univ _) fun i _ ↦ ?_
  rw [ex4Pt, mem_projZeroLocus_mk (ex4C_isHomogeneous i)]
  rcases fin12_cases_ex4 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
    rcases fin4_cases_ex4 i with rfl | rfl | rfl | rfl <;>
    simp [ex4C_0, ex4C_1, ex4C_2, ex4C_3, ex4PtVec, ex4Branch, Complex.I_sq] <;>
    norm_num

private lemma ex4_projSingFinset_eq :
    projSingFinset (arrangementPoly Finset.univ ex4C) =
      Finset.univ.map ⟨ex4Pt, ex4Pt_injective⟩ := by
  refine projSingFinset_eq_of_iff Finset.univ ex4_isTwoArrangement
    Finset.univ_nonempty (Finset.univ.map ⟨ex4Pt, ex4Pt_injective⟩) fun p ↦ ?_
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s₁.card)
    have hip : p ∈ projZeroLocus (ex4C i) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hi)).2
    have hjp : p ∈ projZeroLocus (ex4C j) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hj)).2
    suffices hlt : ∀ {a b : Fin 4}, a < b → p ∈ projZeroLocus (ex4C a) →
        p ∈ projZeroLocus (ex4C b) → p ∈ Finset.univ.map ⟨ex4Pt, ex4Pt_injective⟩ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt h hip hjp
      · exact (hij rfl).elim
      · exact hlt h hjp hip
    have mem_k (k : Fin 12) (hpk : p = ex4Pt k) : p ∈ Finset.univ.map ⟨ex4Pt, ex4Pt_injective⟩ :=
      Finset.mem_map.mpr ⟨k, Finset.mem_univ _, hpk.symm⟩
    rcases eq_affPt_or_z_zero p with ⟨x, y, rfl⟩ | ⟨u, v, huv, rfl⟩
    · intro a b hab ha hb
      rw [mem_projZeroLocus_affPt (ex4C_isHomogeneous a)] at ha
      rw [mem_projZeroLocus_affPt (ex4C_isHomogeneous b)] at hb
      have h0 : eval ![x, y, 1] (ex4C 0) = x * y - 1 := by rw [ex4C_0]; simp
      have h1 : eval ![x, y, 1] (ex4C 1) = x * y + 1 := by rw [ex4C_1]; simp
      have h2 : eval ![x, y, 1] (ex4C 2) = x ^ 2 + y ^ 2 - 2 := by rw [ex4C_2]; simp
      have h3 : eval ![x, y, 1] (ex4C 3) = x ^ 2 + y ^ 2 + 2 := by rw [ex4C_3]; simp
      have mk_aff (k : Fin 12) (hx : x = ex4PtVec k 0) (hy : y = ex4PtVec k 1)
          (hz : ex4PtVec k 2 = 1) : affPt x y = ex4Pt k := by
        refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
        ext c; fin_cases c <;> simp [hx, hy, hz]
      rcases fin4_cases_ex4 a with rfl | rfl | rfl | rfl <;>
        rcases fin4_cases_ex4 b with rfl | rfl | rfl | rfl
      all_goals try exact absurd hab (by decide)
      · rw [h0] at ha; rw [h1] at hb
        exfalso; have hc : (2 : ℂ) = 0 := by linear_combination -ha + hb
        norm_num at hc
      · rw [h0] at ha; rw [h2] at hb
        have hxy : (x - y) ^ 2 = 0 := by linear_combination hb - 2 * ha
        have hxy0 : x - y = 0 := eq_zero_of_pow_eq_zero hxy
        have hx2 : (x - 1) * (x + 1) = 0 := by linear_combination ha + x * hxy0
        rcases mul_eq_zero.mp hx2 with hx1 | hx1
        · exact mem_k 4 (mk_aff 4 (by simp [ex4PtVec]; linear_combination hx1)
            (by simp [ex4PtVec]; linear_combination hx1 - hxy0) rfl)
        · exact mem_k 5 (mk_aff 5 (by simp [ex4PtVec]; linear_combination hx1)
            (by simp [ex4PtVec]; linear_combination hx1 - hxy0) rfl)
      · rw [h0] at ha; rw [h3] at hb
        have hxy : (x + y) ^ 2 = 0 := by linear_combination hb + 2 * ha
        have hxy0 : x + y = 0 := eq_zero_of_pow_eq_zero hxy
        have hx2 : (x - Complex.I) * (x + Complex.I) = 0 := by
          linear_combination -ha + x * hxy0 - Complex.I_sq
        rcases mul_eq_zero.mp hx2 with hxi | hxi
        · exact mem_k 8 (mk_aff 8 (by simp [ex4PtVec]; linear_combination hxi)
            (by simp [ex4PtVec]; linear_combination hxy0 - hxi) rfl)
        · exact mem_k 9 (mk_aff 9 (by simp [ex4PtVec]; linear_combination hxi)
            (by simp [ex4PtVec]; linear_combination hxy0 - hxi) rfl)
      · rw [h1] at ha; rw [h2] at hb
        have hxy : (x + y) ^ 2 = 0 := by linear_combination hb + 2 * ha
        have hxy0 : x + y = 0 := eq_zero_of_pow_eq_zero hxy
        have hx2 : (x - 1) * (x + 1) = 0 := by linear_combination -ha + x * hxy0
        rcases mul_eq_zero.mp hx2 with hx1 | hx1
        · exact mem_k 6 (mk_aff 6 (by simp [ex4PtVec]; linear_combination hx1)
            (by simp [ex4PtVec]; linear_combination hxy0 - hx1) rfl)
        · exact mem_k 7 (mk_aff 7 (by simp [ex4PtVec]; linear_combination hx1)
            (by simp [ex4PtVec]; linear_combination hxy0 - hx1) rfl)
      · rw [h1] at ha; rw [h3] at hb
        have hxy : (x - y) ^ 2 = 0 := by linear_combination hb - 2 * ha
        have hxy0 : x - y = 0 := eq_zero_of_pow_eq_zero hxy
        have hx2 : (x - Complex.I) * (x + Complex.I) = 0 := by
          linear_combination ha + x * hxy0 - Complex.I_sq
        rcases mul_eq_zero.mp hx2 with hxi | hxi
        · exact mem_k 10 (mk_aff 10 (by simp [ex4PtVec]; linear_combination hxi)
            (by simp [ex4PtVec]; linear_combination hxi - hxy0) rfl)
        · exact mem_k 11 (mk_aff 11 (by simp [ex4PtVec]; linear_combination hxi)
            (by simp [ex4PtVec]; linear_combination hxi - hxy0) rfl)
      · rw [h2] at ha; rw [h3] at hb
        exfalso; have hc : (4 : ℂ) = 0 := by linear_combination -ha + hb
        norm_num at hc
    · intro a b hab ha hb
      rcases eq_infYPt_or_infDiagPt huv with hinf | ⟨m, hinf⟩
      · exact mem_k 1 (by rw [hinf]; rfl)
      · rw [hinf, mem_projZeroLocus_infDiagPt (ex4C_isHomogeneous a)] at ha
        rw [hinf, mem_projZeroLocus_infDiagPt (ex4C_isHomogeneous b)] at hb
        have h0 : eval ![1, m, 0] (ex4C 0) = m := by rw [ex4C_0]; simp
        have h1 : eval ![1, m, 0] (ex4C 1) = m := by rw [ex4C_1]; simp
        have h2 : eval ![1, m, 0] (ex4C 2) = 1 + m ^ 2 := by rw [ex4C_2]; simp
        have h3 : eval ![1, m, 0] (ex4C 3) = 1 + m ^ 2 := by rw [ex4C_3]; simp
        have inf_eq (k : Fin 12) (hm : m = ex4PtVec k 1)
            (h0k : ex4PtVec k 0 = 1) (h2k : ex4PtVec k 2 = 0) : infDiagPt m = ex4Pt k := by
          refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
          ext c; fin_cases c <;> simp [hm, h0k, h2k]
        rcases fin4_cases_ex4 a with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases_ex4 b with rfl | rfl | rfl | rfl
        all_goals try exact absurd hab (by decide)
        · rw [h0] at ha
          exact mem_k 0 (by rw [hinf]; exact inf_eq 0 (by simpa [ex4PtVec] using ha) rfl rfl)
        · rw [h0] at ha; rw [h2] at hb
          exfalso; have hc : (1 : ℂ) = 0 := by linear_combination hb - m * ha
          exact one_ne_zero hc
        · rw [h0] at ha; rw [h3] at hb
          exfalso; have hc : (1 : ℂ) = 0 := by linear_combination hb - m * ha
          exact one_ne_zero hc
        · rw [h1] at ha; rw [h2] at hb
          exfalso; have hc : (1 : ℂ) = 0 := by linear_combination hb - m * ha
          exact one_ne_zero hc
        · rw [h1] at ha; rw [h3] at hb
          exfalso; have hc : (1 : ℂ) = 0 := by linear_combination hb - m * ha
          exact one_ne_zero hc
        · rw [h2] at ha
          have hm2 : (m - Complex.I) * (m + Complex.I) = 0 := by
            linear_combination ha - Complex.I_sq
          rcases mul_eq_zero.mp hm2 with hmi | hmi
          · exact mem_k 2 (by
              rw [hinf]; exact inf_eq 2 (by simp [ex4PtVec]; linear_combination hmi) rfl rfl)
          · exact mem_k 3 (by
              rw [hinf]; exact inf_eq 3 (by simp [ex4PtVec]; linear_combination hmi) rfl rfl)
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    rw [pointMult_def, ex4_pointBranchFinset]
    fin_cases k <;> decide

private lemma arrangementPoly_ex4C_eq :
    arrangementPoly Finset.univ ex4C =
      (X 0 * X 1 - X 2 ^ 2) * ((X 0 * X 1 + X 2 ^ 2) *
        ((X 0 ^ 2 + X 1 ^ 2 - C 2 * X 2 ^ 2) * (X 0 ^ 2 + X 1 ^ 2 + C 2 * X 2 ^ 2))) := by
  rw [arrangementPoly_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

private lemma ex4_isASingularity_inf_pair_zero {p : ProjPlane} {A : GL (Fin 3) ℂ}
    (hA : IsFrameAt A p)
    (heval : ∀ z : Fin 2 → ℂ, eval ![z 1, z 0] (chartPoly A (arrangementPoly Finset.univ ex4C)) =
      ((1 + z 1 ^ 2 - 2 * z 0 ^ 2) * (1 + z 1 ^ 2 + 2 * z 0 ^ 2)) *
        (z 1 + (-1) * z 0 ^ 2) * (z 1 + 1 * z 0 ^ 2)) :
    IsASingularityAt 3 p (arrangementPoly Finset.univ ex4C) := by
  have hf_hom : (arrangementPoly Finset.univ ex4C).IsHomogeneous 8 := by
    simpa using ex4_isTwoArrangement.isHomogeneous
  let pj (j : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j
  let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z ↦ ![z 1, z 0]
  let L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi ![pj 1, pj 0])
    (ContinuousLinearMap.pi ![pj 1, pj 0])
    (fun w ↦ by ext i; fin_cases i <;> rfl)
    (fun w ↦ by ext i; fin_cases i <;> rfl)
  have hg_an : AnalyticAt ℂ g 0 :=
    AnalyticAt.pi fun i ↦ by fin_cases i <;> exact (pj _).analyticAt 0
  have hg0 : g 0 = 0 := by ext i; fin_cases i <;> rfl
  have hg_fd : fderiv ℂ g 0 = L := (hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact (pj 1).hasFDerivAt
    · exact (pj 0).hasFDerivAt).fderiv
  have hg : IsLocalBiholomorphismAtZero g := ⟨hg_an, hg0, L, hg_fd⟩
  let u : (Fin 2 → ℂ) → ℂ := fun z ↦ (1 + z 1 ^ 2 - 2 * z 0 ^ 2) * (1 + z 1 ^ 2 + 2 * z 0 ^ 2)
  have hu : AnalyticAt ℂ u 0 :=
    ((analyticAt_const.add (((pj 1).analyticAt 0).pow 2)).sub
        (analyticAt_const.mul (((pj 0).analyticAt 0).pow 2))).mul
      ((analyticAt_const.add (((pj 1).analyticAt 0).pow 2)).add
        (analyticAt_const.mul (((pj 0).analyticAt 0).pow 2)))
  exact isASingularityAt_of_pullback_unit_mul_branches (m := 2) (by omega) hf_hom hA hg
    hu analyticAt_const analyticAt_const (by simp [u]) (by norm_num)
    (Filter.Eventually.of_forall heval)

private lemma ex4_isASingularity_inf_imag {s : ℂ} (hs : s ^ 2 = -1) :
    IsASingularityAt 3 (infDiagPt s) (arrangementPoly Finset.univ ex4C) := by
  have hf_hom : (arrangementPoly Finset.univ ex4C).IsHomogeneous 8 := by
    simpa using ex4_isTwoArrangement.isHomogeneous
  let pj (j : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j
  let q : (Fin 2 → ℂ) → ℂ := fun z ↦ 1 - 2 * s * z 1
  have hq : AnalyticAt ℂ q 0 :=
    analyticAt_const.sub (analyticAt_const.mul ((pj 1).analyticAt 0))
  have hq0 : q 0 = 1 := by simp [q]
  let r : (Fin 2 → ℂ) → ℂ := fun z ↦ Complex.exp ((2 : ℂ)⁻¹ * Complex.log (q z))
  have hr : AnalyticAt ℂ r 0 :=
    (analyticAt_const.mul (hq.clog (hq0.symm ▸ Complex.one_mem_slitPlane))).cexp
  have hr0 : r 0 = 1 := by simp [r, hq0]
  have hr_sq : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), r z ^ 2 = q z := by
    filter_upwards [hq.continuousAt.eventually_ne (hq0.symm ▸ one_ne_zero)] with z hqz
    change (Complex.exp ((2 : ℂ)⁻¹ * Complex.log (q z))) ^ 2 = q z
    rw [← Complex.exp_nat_mul]
    simp [Complex.exp_log hqz]
  let g₀ : (Fin 2 → ℂ) → ℂ := fun z ↦ s * (r z - 1)
  have hg₀_an : AnalyticAt ℂ g₀ 0 := analyticAt_const.mul (hr.sub analyticAt_const)
  have hg₀0 : g₀ 0 = 0 := by simp [g₀, hr0]
  have hq_fd : HasFDerivAt q (-((2 * s) • pj 1)) 0 := by
    have h : HasFDerivAt q (0 - (2 * s) • pj 1) 0 :=
      (hasFDerivAt_const (1 : ℂ) (0 : Fin 2 → ℂ)).sub ((pj 1).hasFDerivAt.const_mul (2 * s))
    rwa [zero_sub] at h
  have hlog_fd : HasFDerivAt (fun z ↦ Complex.log (q z)) (-((2 * s) • pj 1)) 0 := by
    simpa [hq0] using hq_fd.clog (hq0.symm ▸ Complex.one_mem_slitPlane)
  have hr_fd : HasFDerivAt r (-s • pj 1) 0 := by
    have hmul : HasFDerivAt (fun z ↦ (2 : ℂ)⁻¹ * Complex.log (q z)) (-s • pj 1) 0 := by
      have h := hlog_fd.const_mul (2 : ℂ)⁻¹
      have hfeq : (2 : ℂ)⁻¹ • -((2 * s) • pj 1) = -s • pj 1 := by
        ext v
        simp only [smul_apply, neg_apply, smul_eq_mul]
        ring
      rwa [hfeq] at h
    have hexp := hmul.cexp
    have he0 : Complex.exp ((2 : ℂ)⁻¹ * Complex.log (q 0)) = 1 := by simp [hq0]
    simpa [r, he0] using hexp
  have hg₀_fd : HasFDerivAt g₀ (pj 1) 0 := by
    have h := (hr_fd.sub_const (1 : ℂ)).const_mul s
    have hfeq : s • (-s • pj 1) = pj 1 := by
      ext v
      simp only [smul_apply, smul_eq_mul]
      calc s * (-s * (pj 1 v)) = -(s ^ 2) * (pj 1 v) := by ring
        _ = -(-1) * (pj 1 v) := by rw [hs]
        _ = pj 1 v := by ring
    rwa [hfeq] at h
  let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z ↦ ![g₀ z, z 0]
  have hg_an : AnalyticAt ℂ g 0 :=
    AnalyticAt.pi fun i ↦ by
      fin_cases i
      · exact hg₀_an
      · exact (pj 0).analyticAt 0
  have hg0 : g 0 = 0 := by ext i; fin_cases i <;> simp [g, hg₀0]
  let L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi ![pj 1, pj 0])
    (ContinuousLinearMap.pi ![pj 1, pj 0])
    (fun w ↦ by ext i; fin_cases i <;> rfl)
    (fun w ↦ by ext i; fin_cases i <;> rfl)
  have hg_fd : fderiv ℂ g 0 = L := (hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hg₀_fd
    · exact (pj 0).hasFDerivAt).fderiv
  have hg : IsLocalBiholomorphismAtZero g := ⟨hg_an, hg0, L, hg_fd⟩
  let u : (Fin 2 → ℂ) → ℂ := fun z ↦ -4 * ((g₀ z + s) ^ 2 - z 0 ^ 4)
  have hu : AnalyticAt ℂ u 0 :=
    analyticAt_const.mul (((hg₀_an.add analyticAt_const).pow 2).sub (((pj 0).analyticAt 0).pow 4))
  have hu0 : u 0 ≠ 0 := by
    intro h0
    have hval : -4 * (s ^ 2) = 0 := by simpa [u, hg₀0] using h0
    rw [hs] at hval; norm_num at hval
  have ha : AnalyticAt ℂ (fun _ : Fin 2 → ℂ ↦ s) 0 := analyticAt_const
  have hb : AnalyticAt ℂ (fun _ : Fin 2 → ℂ ↦ -s) 0 := analyticAt_const
  have hab0 : s ≠ -s := by
    intro h0
    have hs0 : s = 0 := by linear_combination (1 / 2 : ℂ) * h0
    rw [hs0] at hs; norm_num at hs
  refine isASingularityAt_of_pullback_unit_mul_branches (m := 2) (by omega) hf_hom
    (isFrameAt_frameInfDiag s) hg hu ha hb hu0 hab0 ?_
  filter_upwards [hr_sq] with z hrz
  have h1sq : 1 + (g₀ z + s) ^ 2 = 2 * s * z 1 := by
    have hr' : g₀ z + s = s * r z := by dsimp [g₀]; ring
    rw [hr', mul_pow, hrz]
    dsimp [q]
    calc 1 + s ^ 2 * (1 - 2 * s * z 1)
        = 1 + (-1) * (1 - 2 * s * z 1) := by rw [hs]
      _ = 2 * s * z 1 := by ring
  have heval_lhs :
      eval (g z) (chartPoly (frameInfDiag s) (arrangementPoly Finset.univ ex4C)) =
        ((g₀ z + s) - z 0 ^ 2) * (((g₀ z + s) + z 0 ^ 2) *
          ((1 + (g₀ z + s) ^ 2 - 2 * z 0 ^ 2) * (1 + (g₀ z + s) ^ 2 + 2 * z 0 ^ 2))) := by
    rw [arrangementPoly_ex4C_eq]
    simp only [chartPoly_frameInfDiag, g, map_mul, map_sub, map_add, map_pow, eval_C, eval_X,
      map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two_ex4, map_ofNat]
    ring
  rw [heval_lhs]
  have h_id :
      ((g₀ z + s) - z 0 ^ 2) * (((g₀ z + s) + z 0 ^ 2) *
        ((1 + (g₀ z + s) ^ 2 - 2 * z 0 ^ 2) * (1 + (g₀ z + s) ^ 2 + 2 * z 0 ^ 2))) =
      ((g₀ z + s) ^ 2 - z 0 ^ 4) *
        (((1 + (g₀ z + s) ^ 2) - 2 * z 0 ^ 2) * ((1 + (g₀ z + s) ^ 2) + 2 * z 0 ^ 2)) := by
    ring
  rw [h_id, h1sq]
  dsimp only [u]
  calc ((g₀ z + s) ^ 2 - z 0 ^ 4) * ((2 * s * z 1 - 2 * z 0 ^ 2) * (2 * s * z 1 + 2 * z 0 ^ 2))
      = ((g₀ z + s) ^ 2 - z 0 ^ 4) * (4 * s ^ 2 * z 1 ^ 2 - 4 * z 0 ^ 4) := by ring
    _ = ((g₀ z + s) ^ 2 - z 0 ^ 4) * (4 * (-1) * z 1 ^ 2 + 4 * (-1) * z 0 ^ 4) := by rw [hs]; ring
    _ = (-4 * ((g₀ z + s) ^ 2 - z 0 ^ 4)) * (z 1 ^ 2 - (-1) * z 0 ^ 4) := by ring
    _ = (-4 * ((g₀ z + s) ^ 2 - z 0 ^ 4)) * (z 1 ^ 2 - s ^ 2 * z 0 ^ 4) := by rw [hs]
    _ = (-4 * ((g₀ z + s) ^ 2 - z 0 ^ 4)) * (z 1 + s * z 0 ^ 2) * (z 1 + -s * z 0 ^ 2) := by ring

private lemma ex4_isASingularity_aff (x₀ y₀ : ℂ) (hx0 : x₀ ≠ 0) (hx4 : x₀ ^ 4 = 1)
    (hy2 : y₀ ^ 2 = x₀ ^ 2) :
    IsASingularityAt 3 (affPt x₀ y₀) (arrangementPoly Finset.univ ex4C) := by
  have hf_hom : (arrangementPoly Finset.univ ex4C).IsHomogeneous 8 := by
    simpa using ex4_isTwoArrangement.isHomogeneous
  let pj (j : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j
  let g₁ : (Fin 2 → ℂ) → ℂ := fun z ↦ (z 1 - y₀ * z 0) / (x₀ + z 0)
  have hg₁_an : AnalyticAt ℂ g₁ 0 :=
    ((pj 1).analyticAt 0 |>.sub (analyticAt_const.mul ((pj 0).analyticAt 0))).div
      (analyticAt_const.add ((pj 0).analyticAt 0)) (by simp [hx0])
  have hg₁0 : g₁ 0 = 0 := by simp [g₁]
  have hnum_fd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ z 1 - y₀ * z 0) (pj 1 - y₀ • pj 0) 0 :=
    (pj 1).hasFDerivAt.sub ((pj 0).hasFDerivAt.const_mul y₀)
  have hden_fd : HasFDerivAt (fun z : Fin 2 → ℂ ↦ x₀ + z 0) (pj 0) 0 :=
    (pj 0).hasFDerivAt.const_add x₀
  have hg₁_fd : HasFDerivAt g₁ (x₀⁻¹ • (pj 1 - y₀ • pj 0)) 0 := by
    have hc := (hasDerivAt_inv (by simp [hx0] : x₀ + (0 : Fin 2 → ℂ) 0 ≠ 0)).comp_hasFDerivAt
      (0 : Fin 2 → ℂ) hden_fd
    have hmul := hnum_fd.mul hc
    have hg₁_eq : g₁ = (fun z : Fin 2 → ℂ ↦ z 1 - y₀ * z 0) *
        ((fun y : ℂ ↦ y⁻¹) ∘ fun z : Fin 2 → ℂ ↦ x₀ + z 0) :=
      funext fun z ↦ div_eq_mul_inv _ _
    have hderiv_eq :
        ((0 : Fin 2 → ℂ) 1 - y₀ * (0 : Fin 2 → ℂ) 0) •
            (-((x₀ + (0 : Fin 2 → ℂ) 0) ^ 2)⁻¹ • pj 0) +
          (x₀ + (0 : Fin 2 → ℂ) 0)⁻¹ • (pj 1 - y₀ • pj 0) =
        x₀⁻¹ • (pj 1 - y₀ • pj 0) := by
      ext v
      simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
        sub_zero, zero_mul, zero_add, add_zero]
    rw [hg₁_eq, ← hderiv_eq]
    exact hmul
  let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun z ↦ ![z 0, g₁ z]
  have hg_an : AnalyticAt ℂ g 0 :=
    AnalyticAt.pi fun i ↦ by
      fin_cases i
      · exact (pj 0).analyticAt 0
      · exact hg₁_an
  have hg0 : g 0 = 0 := by ext i; fin_cases i <;> simp [g, hg₁0]
  let L : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi ![pj 0, x₀⁻¹ • (pj 1 - y₀ • pj 0)])
    (ContinuousLinearMap.pi ![pj 0, x₀ • pj 1 + y₀ • pj 0])
    (fun w ↦ by
      ext i; fin_cases i
      · rfl
      · simp [pj, mul_sub, ← mul_assoc, mul_inv_cancel₀ hx0])
    (fun w ↦ by
      ext i; fin_cases i
      · rfl
      · simp [pj, ← mul_assoc, inv_mul_cancel₀ hx0])
  have hg_fd : fderiv ℂ g 0 = L := (hasFDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact (pj 0).hasFDerivAt
    · exact hg₁_fd).fderiv
  have hg : IsLocalBiholomorphismAtZero g := ⟨hg_an, hg0, L, hg_fd⟩
  have hxy0 : x₀ * y₀ ≠ 0 := mul_ne_zero hx0 fun hy ↦ by
    rw [hy, zero_pow two_ne_zero] at hy2
    exact hx0 (eq_zero_of_pow_eq_zero hy2.symm)
  let c_prod : ℂ := x₀ * y₀
  let c_sum : ℂ := (x₀ ^ 2 + y₀ ^ 2) / 2
  have hc_sum2 : 2 * c_sum = x₀ ^ 2 + y₀ ^ 2 := by dsimp [c_sum]; ring
  let b : (Fin 2 → ℂ) → ℂ := fun z ↦ (2 * x₀ + z 0) ^ 2 / (2 * c_prod + z 1)
  have hb : AnalyticAt ℂ b 0 :=
    ((analyticAt_const.add ((pj 0).analyticAt 0)).pow 2).div
      (analyticAt_const.add ((pj 1).analyticAt 0)) (by simp [c_prod, hxy0])
  let u : (Fin 2 → ℂ) → ℂ := fun z ↦
    ((z 1 + 2 * c_prod) * ((x₀ + z 0) ^ 2 + (y₀ + g₁ z) ^ 2 + 2 * c_sum)) *
      ((2 * c_prod + z 1) / (x₀ + z 0) ^ 2)
  have hu : AnalyticAt ℂ u 0 := by
    have hfac1 : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ z 1 + 2 * c_prod) 0 :=
      ((pj 1).analyticAt 0).add analyticAt_const
    have hfac2 :
        AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ (x₀ + z 0) ^ 2 + (y₀ + g₁ z) ^ 2 + 2 * c_sum) 0 :=
      (((analyticAt_const.add ((pj 0).analyticAt 0)).pow 2).add
        ((analyticAt_const.add hg₁_an).pow 2)).add analyticAt_const
    have hfac3 :
        AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ (2 * c_prod + z 1) / (x₀ + z 0) ^ 2) 0 :=
      (analyticAt_const.add ((pj 1).analyticAt 0)).div
        ((analyticAt_const.add ((pj 0).analyticAt 0)).pow 2) (by simp [hx0])
    exact (hfac1.mul hfac2).mul hfac3
  have hu0 : u 0 ≠ 0 := by
    dsimp [u]
    rw [hg₁0]
    simp only [zero_add, add_zero]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hxy0) ?_)
      (div_ne_zero (mul_ne_zero two_ne_zero hxy0) (pow_ne_zero 2 hx0))
    have h4 : x₀ ^ 2 + y₀ ^ 2 + 2 * c_sum = 4 * x₀ ^ 2 := by rw [hc_sum2, hy2]; ring
    rw [h4]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)
  have ha : AnalyticAt ℂ (fun _ : Fin 2 → ℂ ↦ (0 : ℂ)) 0 := analyticAt_const
  have hab0 : (0 : ℂ) ≠ b 0 := by
    dsimp [b]
    simp only [add_zero]
    exact (div_ne_zero (pow_ne_zero 2 (mul_ne_zero two_ne_zero hx0))
      (mul_ne_zero two_ne_zero hxy0)).symm
  refine isASingularityAt_of_pullback_unit_mul_branches (m := 2) (by omega) hf_hom
    (isFrameAt_affPt x₀ y₀) hg hu ha hb hu0 hab0 ?_
  have hx_nhd : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), x₀ + z 0 ≠ 0 :=
    ((analyticAt_const.add ((pj 0).analyticAt 0)).continuousAt).eventually_ne (by simp [hx0])
  have hc_nhd : ∀ᶠ z in 𝓝 (0 : Fin 2 → ℂ), 2 * c_prod + z 1 ≠ 0 :=
    ((analyticAt_const.add ((pj 1).analyticAt 0)).continuousAt).eventually_ne
      (by simp [c_prod, hxy0])
  filter_upwards [hx_nhd, hc_nhd] with z hxz hcz
  have hc_prod_sq : c_prod ^ 2 = 1 := by
    dsimp [c_prod]
    calc (x₀ * y₀) ^ 2 = x₀ ^ 2 * y₀ ^ 2 := by ring
      _ = x₀ ^ 4 := by rw [hy2]; ring
      _ = 1 := hx4
  have hc_sum_sq : c_sum ^ 2 = 1 := by
    dsimp [c_sum]
    calc ((x₀ ^ 2 + y₀ ^ 2) / 2) ^ 2 = x₀ ^ 4 := by rw [hy2]; ring
      _ = 1 := hx4
  let Xv : ℂ := x₀ + z 0
  let Yv : ℂ := y₀ + g₁ z
  have hreord :
      ((Xv * Yv - 1) * ((Xv * Yv + 1) * ((Xv ^ 2 + Yv ^ 2 - 2) * (Xv ^ 2 + Yv ^ 2 + 2)))) =
      ((Xv * Yv - c_prod) * (Xv * Yv + c_prod)) *
        ((Xv ^ 2 + Yv ^ 2 - 2 * c_sum) * (Xv ^ 2 + Yv ^ 2 + 2 * c_sum)) := by
    calc ((Xv * Yv - 1) * ((Xv * Yv + 1) * ((Xv ^ 2 + Yv ^ 2 - 2) * (Xv ^ 2 + Yv ^ 2 + 2))))
        = ((Xv * Yv) ^ 2 - 1) * ((Xv ^ 2 + Yv ^ 2) ^ 2 - 4) := by ring
      _ = ((Xv * Yv) ^ 2 - c_prod ^ 2) * ((Xv ^ 2 + Yv ^ 2) ^ 2 - 4 * c_sum ^ 2) := by
          rw [hc_prod_sq, hc_sum_sq]; ring
      _ = ((Xv * Yv - c_prod) * (Xv * Yv + c_prod)) *
            ((Xv ^ 2 + Yv ^ 2 - 2 * c_sum) * (Xv ^ 2 + Yv ^ 2 + 2 * c_sum)) := by ring
  have hprod_eq : Xv * Yv - c_prod = z 1 := by
    dsimp [Xv, Yv, g₁, c_prod]; field_simp [hxz]; ring
  have hsum_eq' : Xv ^ 2 + Yv ^ 2 - 2 * c_sum =
      ((2 * c_prod + z 1) / (x₀ + z 0) ^ 2) * (z 1 + b z * z 0 ^ 2) := by
    have hy2x2 : x₀ ^ 2 = y₀ ^ 2 := hy2.symm
    have hc2x : 2 * c_sum = 2 * x₀ ^ 2 := by rw [hc_sum2, hy2]; ring
    have hXv : Xv = x₀ + z 0 := rfl
    have hYv : Yv = y₀ + (z 1 - y₀ * z 0) / (x₀ + z 0) := rfl
    have hb_eq : b z = (2 * x₀ + z 0) ^ 2 / (2 * c_prod + z 1) := rfl
    have hpow2 : (y₀ + (z 1 - y₀ * z 0) / (x₀ + z 0)) ^ 2 =
        (y₀ * (x₀ + z 0) + (z 1 - y₀ * z 0)) ^ 2 / (x₀ + z 0) ^ 2 := by
      field_simp [hxz]
    have hsub : (x₀ + z 0) ^ 2 +
          (y₀ * (x₀ + z 0) + (z 1 - y₀ * z 0)) ^ 2 / (x₀ + z 0) ^ 2 - 2 * x₀ ^ 2 =
        ((x₀ + z 0) ^ 4 + (y₀ * (x₀ + z 0) + (z 1 - y₀ * z 0)) ^ 2 -
          2 * x₀ ^ 2 * (x₀ + z 0) ^ 2) / (x₀ + z 0) ^ 2 := by
      field_simp [hxz]
    have hnum : (x₀ + z 0) ^ 4 + (y₀ * (x₀ + z 0) + (z 1 - y₀ * z 0)) ^ 2 -
          2 * x₀ ^ 2 * (x₀ + z 0) ^ 2 =
        z 0 ^ 2 * (2 * x₀ + z 0) ^ 2 + 2 * c_prod * z 1 + z 1 ^ 2 := by
      have hcp : c_prod = x₀ * y₀ := rfl
      rw [hcp]
      calc (x₀ + z 0) ^ 4 + (y₀ * (x₀ + z 0) + (z 1 - y₀ * z 0)) ^ 2 -
            2 * x₀ ^ 2 * (x₀ + z 0) ^ 2
          = ((x₀ + z 0) ^ 2 - x₀ ^ 2) ^ 2 - x₀ ^ 4 + x₀ ^ 2 * y₀ ^ 2 +
              2 * (x₀ * y₀) * z 1 + z 1 ^ 2 := by ring
        _ = z 0 ^ 2 * (2 * x₀ + z 0) ^ 2 + 2 * (x₀ * y₀) * z 1 + z 1 ^ 2 := by
              rw [← hy2x2]; ring
    have hrhs : (2 * c_prod + z 1) / (x₀ + z 0) ^ 2 *
          (z 1 + (2 * x₀ + z 0) ^ 2 / (2 * c_prod + z 1) * z 0 ^ 2) =
        (z 0 ^ 2 * (2 * x₀ + z 0) ^ 2 + 2 * c_prod * z 1 + z 1 ^ 2) / (x₀ + z 0) ^ 2 := by
      field_simp [hxz, hcz]
      ring
    rw [hXv, hYv, hc2x, hb_eq, hpow2, hsub, hnum, hrhs]
  have heval_lhs :
      eval (g z) (chartPoly (translationFrame ![x₀, y₀]) (arrangementPoly Finset.univ ex4C)) =
        ((z 0 + x₀) * (g₁ z + y₀) - 1) * (((z 0 + x₀) * (g₁ z + y₀) + 1) *
          (((z 0 + x₀) ^ 2 + (g₁ z + y₀) ^ 2 - 2) *
            ((z 0 + x₀) ^ 2 + (g₁ z + y₀) ^ 2 + 2))) := by
    rw [arrangementPoly_ex4C_eq]
    simp only [chartPoly_translationFrame, g, map_mul, map_sub, map_add, map_pow, eval_C, eval_X,
      map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, vec3_two_ex4, map_ofNat]
    ring
  rw [heval_lhs]
  have hch :
      (((z 0 + x₀) * (g₁ z + y₀) - 1) *
        (((z 0 + x₀) * (g₁ z + y₀) + 1) *
          (((z 0 + x₀) ^ 2 + (g₁ z + y₀) ^ 2 - 2) *
            ((z 0 + x₀) ^ 2 + (g₁ z + y₀) ^ 2 + 2)))) =
      ((Xv * Yv - 1) * ((Xv * Yv + 1) * ((Xv ^ 2 + Yv ^ 2 - 2) * (Xv ^ 2 + Yv ^ 2 + 2)))) := by
    dsimp [Xv, Yv]; ring
  have hprod_add : Xv * Yv + c_prod = z 1 + 2 * c_prod := by linear_combination hprod_eq
  rw [hch, hreord, hprod_eq, hprod_add, hsum_eq']
  have hu_eq : u z = (z 1 + 2 * c_prod) * (Xv ^ 2 + Yv ^ 2 + 2 * c_sum) *
      ((2 * c_prod + z 1) / (x₀ + z 0) ^ 2) := rfl
  rw [hu_eq]
  ring

private lemma ex4_aSing_at (k : Fin 12) :
    IsASingularityAt 3 (ex4Pt k) (arrangementPoly Finset.univ ex4C) := by
  rcases fin12_cases_ex4 k with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ex4_isASingularity_inf_pair_zero (isFrameAt_frameInfDiag 0) fun z ↦ ?_
    rw [arrangementPoly_ex4C_eq]
    simp [chartPoly_frameInfDiag]
    ring
  · refine ex4_isASingularity_inf_pair_zero isFrameAt_frameInfY fun z ↦ ?_
    rw [arrangementPoly_ex4C_eq]
    simp [chartPoly_frameInfY]
    ring
  · exact ex4_isASingularity_inf_imag Complex.I_sq
  · exact ex4_isASingularity_inf_imag (by rw [neg_sq, Complex.I_sq])
  · exact ex4_isASingularity_aff 1 1 one_ne_zero (by norm_num) rfl
  · exact ex4_isASingularity_aff (-1) (-1) (by norm_num) (by norm_num) rfl
  · exact ex4_isASingularity_aff 1 (-1) one_ne_zero (by norm_num) (by norm_num)
  · exact ex4_isASingularity_aff (-1) 1 (by norm_num) (by norm_num) (by norm_num)
  · exact ex4_isASingularity_aff Complex.I (-Complex.I) Complex.I_ne_zero
      (by rw [show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num)
      (by rw [neg_sq])
  · exact ex4_isASingularity_aff (-Complex.I) Complex.I (neg_ne_zero.mpr Complex.I_ne_zero)
      (by rw [show (-Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num)
      (by rw [neg_sq])
  · exact ex4_isASingularity_aff Complex.I Complex.I Complex.I_ne_zero
      (by rw [show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num) rfl
  · exact ex4_isASingularity_aff (-Complex.I) (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
      (by rw [show (-Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num) rfl

/-- The `4`-conic arrangement `ex4C` has only conic-$A$ singularities (specifically, only
singularities of type `A₃`). -/
theorem ex4_hasOnlyConicASingularities :
    HasOnlyConicASingularities Finset.univ ex4C := by
  classical
  intro p hp
  have hp_fin : p ∈ projSingFinset (arrangementPoly Finset.univ ex4C) :=
    (mem_projSingFinset_iff ex4_isTwoArrangement.isHomogeneous
      (ex4_isTwoArrangement.one_le_sum_deg Finset.univ_nonempty)
      ex4_isTwoArrangement.squarefree).mpr hp
  simp only [ex4_projSingFinset_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hp_fin
  obtain ⟨k, -, rfl⟩ := hp_fin
  exact Or.inr (Or.inr (Or.inr (Or.inl (ex4_aSing_at k))))

/-- Singularity counts for `ex4C`: `n₂ = n₃ = n₄ = 0`, `t₃ = 12`, `t₅ = t₇ = 0`. -/
theorem ex4_counts :
    ordSingCount Finset.univ ex4C 2 = 0 ∧
      ordSingCount Finset.univ ex4C 3 = 0 ∧
      ordSingCount Finset.univ ex4C 4 = 0 ∧
      aSingCount Finset.univ ex4C 3 = 12 ∧
      aSingCount Finset.univ ex4C 5 = 0 ∧
      aSingCount Finset.univ ex4C 7 = 0 := by
  classical
  have hord_false (r : ℕ) (p : ProjPlane)
      (hp : p ∈ projSingFinset (arrangementPoly Finset.univ ex4C)) :
      ¬ IsOrdinarySingularityAt r p (arrangementPoly Finset.univ ex4C) := by
    simp only [ex4_projSingFinset_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    intro hord
    have ha := ex4_aSing_at k
    have hμ3 : localMilnorNumber (ex4Pt k) (arrangementPoly Finset.univ ex4C) = 3 :=
      ha.invariants.2.2
    have hμ_ord : localMilnorNumber (ex4Pt k) (arrangementPoly Finset.univ ex4C) =
        ((r - 1) ^ 2 : ℕ) :=
      analyticMilnorNumber_eq_of_isOrdinarySingularity hord
    -- Ordinary singularity at a 2-branch point has `μ = 1`, whereas `A_3` has `μ = 3`:
    have hmult2 : pointMult Finset.univ ex4C (ex4Pt k) = 2 := by
      rw [pointMult_def, ex4_pointBranchFinset]; fin_cases k <;> decide
    have hr2 : r = 2 :=
      (ex4_isTwoArrangement.eq_pointMult_of_isOrdinarySingularityAt hord).trans hmult2
    subst hr2
    rw [hμ3] at hμ_ord
    norm_num at hμ_ord
  have hord_zero (r : ℕ) : ordSingCount Finset.univ ex4C r = 0 := by
    rw [ordSingCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun p hp ↦ hord_false r p hp
  have ha3 : aSingCount Finset.univ ex4C 3 = 12 := by
    rw [aSingCount_eq_card_filter, ex4_projSingFinset_eq,
      card_map_filter_eq_sum ex4Pt ex4Pt_injective]
    simp [ex4_aSing_at]
  have ha5_zero : aSingCount Finset.univ ex4C 5 = 0 := by
    rw [aSingCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ha5
    simp only [ex4_projSingFinset_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    have h3 : localTjurinaNumber (ex4Pt k) (arrangementPoly Finset.univ ex4C) = (3 : ℕ) :=
      (ex4_aSing_at k).invariants.2.1
    have h5 : localTjurinaNumber (ex4Pt k) (arrangementPoly Finset.univ ex4C) = (5 : ℕ) :=
      ha5.invariants.2.1
    rw [h3] at h5; norm_num at h5
  have ha7_zero : aSingCount Finset.univ ex4C 7 = 0 := by
    rw [aSingCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ha7
    simp only [ex4_projSingFinset_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    have h3 : localTjurinaNumber (ex4Pt k) (arrangementPoly Finset.univ ex4C) = (3 : ℕ) :=
      (ex4_aSing_at k).invariants.2.1
    have h7 : localTjurinaNumber (ex4Pt k) (arrangementPoly Finset.univ ex4C) = (7 : ℕ) :=
      ha7.invariants.2.1
    rw [h3] at h7; norm_num at h7
  exact ⟨hord_zero 2, hord_zero 3, hord_zero 4, ha3, ha5_zero, ha7_zero⟩

/-- Combinatorial Poincaré polynomial `𝔓(𝒞; t) = 1 + 7t + 13t²` for `ex4C`. -/
theorem ex4_poincarePoly :
    conicArrangementPoincarePoly Finset.univ ex4C =
      1 + Polynomial.C 7 * Polynomial.X + Polynomial.C 13 * Polynomial.X ^ 2 := by
  obtain ⟨hn2, hn3, hn4, ht3, ht5, ht7⟩ := ex4_counts
  rw [conicArrangementPoincarePoly_def, hn2, hn3, hn4, ht3, ht5, ht7]
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  rw [hcard]
  norm_num

/-- The combinatorial Poincaré polynomial `1 + 7t + 13t²` of `ex4C` does not split over `ℚ`. -/
theorem ex4_not_splits : ¬ (conicArrangementPoincarePoly Finset.univ ex4C).Splits := by
  rw [ex4_poincarePoly]
  exact not_splits_one_add_quadratic_of_disc_neg (by norm_num) (by norm_num)

/-- The `4`-conic arrangement `ex4C` is not free. -/
theorem ex4_not_free : ¬ IsFreePlaneCurve 8 (arrangementPoly Finset.univ ex4C) := by
  have hk : 2 ≤ (Finset.univ : Finset (Fin 4)).card := by decide
  have hcard : 2 * (Finset.univ : Finset (Fin 4)).card = 8 := by decide
  intro hfree
  exact ex4_not_splits (conicArrangement_aSing_poincare_splits hk ex4_isTwoArrangement
    ex4_hasOnlyConicASingularities (hcard ▸ hfree))

end Example4

end Papers.arxiv_2412_08436
