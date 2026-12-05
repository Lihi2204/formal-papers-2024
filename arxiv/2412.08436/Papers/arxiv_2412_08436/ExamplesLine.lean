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
# Section 3 Line Arrangement Example (Example 3) and Theorem 2.5 Boundary Example

Formalization of:
1. **Example 3** (`source.tex`, lines 269--275): the arrangement `ℒ` of `6` lines
   `x y (x + y + z)(x + y + 2z)(x + 3y + z)(5x + y + z) = 0` with weak combinatorics `(6; 9, 2)`,
   reduced Poincaré polynomial `π₀(ℒ; t) = 𝔓(ℒ; t) = 1 + 5t + 8t²`, non-splitting over `ℚ`, and
   non-freeness via Terao's Factorization Theorem (`lineArrangement_terao_factorization`,
   Theorem 1.3);
2. **Counterexample to unguarded Theorem 2.5 (`\ref{dddp}`)** (`source.tex`, lines 188--196):
   a `7`-line arrangement `x(x - z)y(y - z)(y - 2z)(y - 3z)(y - 4z) = 0` of degree `d = 7` with
   `11` double points and `1` quintuple point, total Tjurina number `τ(C) = 27`, minimal syzygy
   degree `mdr(f) ≤ 2`, and `(7 - 1)² - 3(7 - 1 - 3) = 27 = τ(C)` for `d₁ = 3 ≤ (7 - 1)/2`,
   demonstrating why Theorem 2.5 requires `d₁ = mdr(f)` in its hypothesis (as formalized in
   `duPlessisWall_theorem` and `duPlessisWall_mdr_theorem`).

## Main declarations
- `Papers.«arxiv-2412.08436».ex3C`, `ex3_isLineArrangement`, `ex3_weakCombinatorics`,
  `ex3_reducedPoincarePoly`, `ex3_not_splits`, `ex3_not_free`
- `Papers.«arxiv-2412.08436».dddpCounterexampleC`, `dddpCounterexample_isLineArrangement`,
  `dddpCounterexample_totalTjurinaNumber`, `dddpCounterexample_mdr_le`,
  `dddpCounterexample_not_free`, `dddpCounterexample_duPlessisWall_eq_for_three`

## Source correspondence
- Section 2 (`source.tex`, lines 188--196): `dddpCounterexampleC` and
  `dddpCounterexample_duPlessisWall_eq_for_three`.
- Section 3, Example 3 (`source.tex`, lines 269--275): `ex3C`, `ex3_weakCombinatorics`,
  `ex3_reducedPoincarePoly`, `ex3_not_splits`, `ex3_not_free`.

## Formalization notes
- `dddpCounterexample_duPlessisWall_eq_for_three` provides the sharp counterexample to Theorem
  `\ref{dddp}` (`source.tex`, lines 188--196) when `d₁ = mdr(f)` is omitted from the hypothesis;
  see `Papers/arxiv-2412.08436/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2412_08436

open Finset MvPolynomial
open scoped BigOperators

private lemma vec3_zero' (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 0 = a := rfl
private lemma vec3_one' (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 1 = b := rfl
private lemma vec3_two' (a b c : ℂ) : (![a, b, c] : Fin 3 → ℂ) 2 = c := rfl

private lemma pderiv_X_sq' (i j : Fin 3) :
    pderiv i (X j ^ 2 : PlanePoly) = if i = j then C 2 * X j else 0 := by
  by_cases hij : i = j <;> simp [hij, pderiv_X, map_ofNat]

private lemma fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> decide

private lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> decide

/-! ### 1. Example 3: 6-line arrangement (`source.tex`, lines 269--275) -/

section Example3

/-- The `6` defining linear forms `x, y, x + y + z, x + y + 2z, x + 3y + z, 5x + y + z`. -/
noncomputable def ex3C (i : Fin 6) : PlanePoly :=
  match i.1 with
  | 0 => X 0
  | 1 => X 1
  | 2 => X 0 + X 1 + X 2
  | 3 => X 0 + X 1 + C 2 * X 2
  | 4 => X 0 + C 3 * X 1 + X 2
  | _ => C 5 * X 0 + X 1 + X 2

private lemma ex3C_0 : ex3C 0 = X 0 := rfl
private lemma ex3C_1 : ex3C 1 = X 1 := rfl
private lemma ex3C_2 : ex3C 2 = X 0 + X 1 + X 2 := rfl
private lemma ex3C_3 : ex3C 3 = X 0 + X 1 + C 2 * X 2 := rfl
private lemma ex3C_4 : ex3C 4 = X 0 + C 3 * X 1 + X 2 := rfl
private lemma ex3C_5 : ex3C 5 = C 5 * X 0 + X 1 + X 2 := rfl

private def ex3EvalI (i : Fin 6) (v : Fin 3 → ℤ) : ℤ :=
  match i.1 with
  | 0 => v 0
  | 1 => v 1
  | 2 => v 0 + v 1 + v 2
  | 3 => v 0 + v 1 + 2 * v 2
  | 4 => v 0 + 3 * v 1 + v 2
  | _ => 5 * v 0 + v 1 + v 2

private lemma ex3EvalI_0 (v : Fin 3 → ℤ) : ex3EvalI 0 v = v 0 := rfl
private lemma ex3EvalI_1 (v : Fin 3 → ℤ) : ex3EvalI 1 v = v 1 := rfl
private lemma ex3EvalI_2 (v : Fin 3 → ℤ) : ex3EvalI 2 v = v 0 + v 1 + v 2 := rfl
private lemma ex3EvalI_3 (v : Fin 3 → ℤ) : ex3EvalI 3 v = v 0 + v 1 + 2 * v 2 := rfl
private lemma ex3EvalI_4 (v : Fin 3 → ℤ) : ex3EvalI 4 v = v 0 + 3 * v 1 + v 2 := rfl
private lemma ex3EvalI_5 (v : Fin 3 → ℤ) : ex3EvalI 5 v = 5 * v 0 + v 1 + v 2 := rfl

private lemma ex3C_eval_int (i : Fin 6) (v : Fin 3 → ℤ) :
    eval (fun c ↦ (v c : ℂ)) (ex3C i) = ((ex3EvalI i v : ℤ) : ℂ) := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [ex3C_0, ex3EvalI_0]
  · simp [ex3C_1, ex3EvalI_1]
  · simp [ex3C_2, ex3EvalI_2]
  · simp [ex3C_3, ex3EvalI_3]
  · simp [ex3C_4, ex3EvalI_4]
  · simp [ex3C_5, ex3EvalI_5]

private lemma ex3C_eval_scaled_zero (i : Fin 6) (s : ℤ) (v : Fin 3 → ℤ) :
    eval (fun c ↦ ((v c : ℂ) / (s : ℂ))) (ex3C i) = ((ex3EvalI i v : ℤ) : ℂ) / (s : ℂ) := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [ex3C_0, ex3EvalI_0]
  · simp [ex3C_1, ex3EvalI_1]
  · simp only [ex3C_2, ex3EvalI_2, map_add, eval_X, Int.cast_add]; ring
  · simp only [ex3C_3, ex3EvalI_3, map_add, map_mul, eval_C, eval_X,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
  · simp only [ex3C_4, ex3EvalI_4, map_add, map_mul, eval_C, eval_X,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
  · simp only [ex3C_5, ex3EvalI_5, map_add, map_mul, eval_C, eval_X,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring

private lemma ex3C_isHomogeneous (i : Fin 6) : (ex3C i).IsHomogeneous 1 := by
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex3C_0]; exact isHomogeneous_X_three 0
  · rw [ex3C_1]; exact isHomogeneous_X_three 1
  · rw [ex3C_2]; exact ((isHomogeneous_X_three 0).add (isHomogeneous_X_three 1)).add
      (isHomogeneous_X_three 2)
  · rw [ex3C_3]; exact ((isHomogeneous_X_three 0).add (isHomogeneous_X_three 1)).add
      (isHomogeneous_C_mul_X_three 2 2)
  · rw [ex3C_4]; exact ((isHomogeneous_X_three 0).add (isHomogeneous_C_mul_X_three 3 1)).add
      (isHomogeneous_X_three 2)
  · rw [ex3C_5]; exact ((isHomogeneous_C_mul_X_three 5 0).add (isHomogeneous_X_three 1)).add
      (isHomogeneous_X_three 2)

private lemma ex3C_smooth (i : Fin 6) : IsSmoothPlaneCurve 1 (ex3C i) := by
  have hhom := ex3C_isHomogeneous i
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [ex3C_0] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [ex3C_1] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [ex3C_2, vec3_two'] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [ex3C_3, vec3_two'] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [ex3C_4, vec3_two'] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [ex3C_5, vec3_two'] at h

private lemma ex3C_pairwise_ne :
    ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).Pairwise
      fun i j ↦ projZeroLocus (ex3C i) ≠ projZeroLocus (ex3C j) := by
  have hsymm : Std.Symm (fun i j : Fin 6 ↦ projZeroLocus (ex3C i) ≠ projZeroLocus (ex3C j)) :=
    ⟨fun _ _ h ↦ h.symm⟩
  suffices hlt : ∀ {i j : Fin 6}, i < j → projZeroLocus (ex3C i) ≠ projZeroLocus (ex3C j) by
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt h
    · exact (hij rfl).elim
    · exact hsymm.symm _ _ (hlt h)
  intro i j hij
  have sep (v : Fin 3 → ℤ) (hv : v ≠ 0) (hi : ex3EvalI i v = 0) (hj : ex3EvalI j v ≠ 0) :
      projZeroLocus (ex3C i) ≠ projZeroLocus (ex3C j) :=
    projZeroLocus_ne_of_exists_eval (ex3C_isHomogeneous i) (ex3C_isHomogeneous j)
      (fun c ↦ (v c : ℂ))
      (fun h0 ↦ hv (funext fun c ↦ Int.cast_injective
        (show ((v c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by simpa using congrFun h0 c)))
      (by rw [ex3C_eval_int, hi, Int.cast_zero])
      (by rw [ex3C_eval_int]; exact Int.cast_ne_zero.mpr hj)
  rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hij (by decide)
    | exact sep ![0, 1, 0] (by decide) (by decide) (by decide)
    | exact sep ![1, 0, 0] (by decide) (by decide) (by decide)
    | exact sep ![0, -1, 1] (by decide) (by decide) (by decide)
    | exact sep ![-2, 0, 1] (by decide) (by decide) (by decide)
    | exact sep ![-1, 0, 1] (by decide) (by decide) (by decide)

/-- `ex3C` is a line arrangement of `6` lines. -/
theorem ex3_isLineArrangement : IsLineArrangement Finset.univ ex3C :=
  ⟨fun i _ ↦ ex3C_smooth i, ex3C_pairwise_ne⟩

private def ex3PtNumI (k : Fin 11) : Fin 3 → ℤ :=
  match k.1 with
  | 0 => ![-1, 0, 1]
  | 1 => ![0, -1, 1]
  | 2 => ![1, -1, 0]
  | 3 => ![0, 0, 1]
  | 4 => ![0, -2, 1]
  | 5 => ![0, -1, 3]
  | 6 => ![-2, 0, 1]
  | 7 => ![-1, 0, 5]
  | 8 => ![-5, 1, 2]
  | 9 => ![1, -9, 4]
  | _ => ![-1, -2, 7]

private def ex3PtDenI (k : Fin 11) : ℤ :=
  match k.1 with
  | 5 => 3
  | 7 => 5
  | 8 => 2
  | 9 => 4
  | 10 => 7
  | _ => 1

private noncomputable def ex3PtVec (k : Fin 11) : Fin 3 → ℂ :=
  fun c ↦ ((ex3PtNumI k c : ℂ) / (ex3PtDenI k : ℂ))

private lemma ex3PtDenI_pos (k : Fin 11) : 0 < ex3PtDenI k := by
  fin_cases k <;> decide

private lemma ex3PtVec_ne_zero (k : Fin 11) : ex3PtVec k ≠ 0 := by
  have hden : (ex3PtDenI k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex3PtDenI_pos k))
  have hnum : ex3PtNumI k ≠ 0 := by fin_cases k <;> decide
  intro h0
  apply hnum
  ext c
  have hc := congrFun h0 c
  dsimp [ex3PtVec] at hc
  rw [div_eq_zero_iff] at hc
  exact Int.cast_injective (show ((ex3PtNumI k c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by
    simpa using hc.resolve_right hden)

private noncomputable def ex3Pt (k : Fin 11) : ProjPlane :=
  Projectivization.mk ℂ (ex3PtVec k) (ex3PtVec_ne_zero k)

private lemma ex3Pt_injective : Function.Injective ex3Pt := by
  refine mkProj_injective_of_normalized ex3PtVec ex3PtVec_ne_zero ?_ ?_
  · intro k
    fin_cases k
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inr (Or.inl ⟨by simp [ex3PtVec, ex3PtNumI, ex3PtDenI],
        by simp [ex3PtVec, ex3PtNumI, ex3PtDenI]⟩)
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
    · exact Or.inl (by simp [ex3PtVec, ex3PtNumI, ex3PtDenI])
  · intro k₁ k₂ heq
    have hc (c : Fin 3) :
        ex3PtNumI k₁ c * ex3PtDenI k₂ = ex3PtNumI k₂ c * ex3PtDenI k₁ := by
      have hd1 : (ex3PtDenI k₁ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex3PtDenI_pos k₁))
      have hd2 : (ex3PtDenI k₂ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex3PtDenI_pos k₂))
      have hfc := congrFun heq c
      dsimp [ex3PtVec] at hfc
      rw [div_eq_div_iff hd1 hd2] at hfc
      exact Int.cast_injective
        (show (((ex3PtNumI k₁ c * ex3PtDenI k₂ : ℤ) : ℂ)) =
          (((ex3PtNumI k₂ c * ex3PtDenI k₁ : ℤ) : ℂ)) by
            rw [Int.cast_mul, Int.cast_mul]; exact hfc)
    have hq : ∀ c : Fin 3, ex3PtNumI k₁ c * ex3PtDenI k₂ = ex3PtNumI k₂ c * ex3PtDenI k₁ := hc
    fin_cases k₁ <;> fin_cases k₂
    all_goals first | rfl | exact absurd (hq 0) (by decide) | exact absurd (hq 1) (by decide)

private def ex3Branch (k : Fin 11) : Finset (Fin 6) :=
  match k.1 with
  | 0 => {1, 2, 4}
  | 1 => {0, 2, 5}
  | 2 => {2, 3}
  | 3 => {0, 1}
  | 4 => {0, 3}
  | 5 => {0, 4}
  | 6 => {1, 3}
  | 7 => {1, 5}
  | 8 => {3, 4}
  | 9 => {3, 5}
  | _ => {4, 5}

private def ex3Mult (k : Fin 11) : ℕ :=
  match k.1 with
  | 0 | 1 => 3
  | _ => 2

private lemma ex3Branch_card (k : Fin 11) : (ex3Branch k).card = ex3Mult k := by
  fin_cases k <;> decide

private lemma ex3_pointBranchFinset (k : Fin 11) :
    pointBranchFinset Finset.univ ex3C (ex3Pt k) = ex3Branch k := by
  refine pointBranchFinset_eq_of_iff Finset.univ (ex3Branch k) ex3C (ex3Pt k)
    (Finset.subset_univ _) fun i _ ↦ ?_
  rw [ex3Pt, mem_projZeroLocus_mk (ex3C_isHomogeneous i)]
  change eval (fun c ↦ ((ex3PtNumI k c : ℂ) / (ex3PtDenI k : ℂ))) (ex3C i) = 0 ↔
    i ∈ ex3Branch k
  have hden : (ex3PtDenI k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (ex3PtDenI_pos k))
  rw [ex3C_eval_scaled_zero i (ex3PtDenI k) (ex3PtNumI k),
    div_eq_zero_iff, or_iff_left hden, Int.cast_eq_zero]
  fin_cases k <;> fin_cases i <;> decide

private lemma ex3_pointMult (k : Fin 11) : pointMult Finset.univ ex3C (ex3Pt k) = ex3Mult k := by
  rw [pointMult_def, ex3_pointBranchFinset, ex3Branch_card]

private lemma ex3_projSingFinset_eq :
    projSingFinset (arrangementPoly Finset.univ ex3C) =
      Finset.univ.map ⟨ex3Pt, ex3Pt_injective⟩ := by
  refine projSingFinset_eq_of_iff Finset.univ ex3_isLineArrangement
    Finset.univ_nonempty (Finset.univ.map ⟨ex3Pt, ex3Pt_injective⟩) fun p ↦ ?_
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s₁.card)
    have hip : p ∈ projZeroLocus (ex3C i) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hi)).2
    have hjp : p ∈ projZeroLocus (ex3C j) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hj)).2
    suffices hlt : ∀ {a b : Fin 6}, a < b → p ∈ projZeroLocus (ex3C a) →
        p ∈ projZeroLocus (ex3C b) → p ∈ Finset.univ.map ⟨ex3Pt, ex3Pt_injective⟩ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt h hip hjp
      · exact (hij rfl).elim
      · exact hlt h hjp hip
    rcases eq_affPt_or_z_zero p with ⟨x, y, rfl⟩ | ⟨u, v, huv, rfl⟩
    · intro a b hab ha hb
      rw [mem_projZeroLocus_affPt (ex3C_isHomogeneous a)] at ha
      rw [mem_projZeroLocus_affPt (ex3C_isHomogeneous b)] at hb
      have mem_k (k : Fin 11) (v₀ v₁ : ℂ) (hv : ex3PtVec k = ![v₀, v₁, 1])
          (hx : x = v₀) (hy : y = v₁) : affPt x y ∈ Finset.univ.map ⟨ex3Pt, ex3Pt_injective⟩ := by
        refine Finset.mem_map.mpr ⟨k, Finset.mem_univ _, ?_⟩
        rw [affPt_def]
        dsimp only [Function.Embedding.coeFn_mk, ex3Pt]
        congr 1; exact hv.trans (by simp [hx, hy])
      have hv0 : ex3PtVec 0 = ![-1, 0, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv1 : ex3PtVec 1 = ![0, -1, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv3 : ex3PtVec 3 = ![0, 0, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv4 : ex3PtVec 4 = ![0, -2, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv5 : ex3PtVec 5 = ![0, -1 / 3, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv6 : ex3PtVec 6 = ![-2, 0, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv7 : ex3PtVec 7 = ![-1 / 5, 0, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv8 : ex3PtVec 8 = ![-5 / 2, 1 / 2, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv9 : ex3PtVec 9 = ![1 / 4, -9 / 4, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have hv10 : ex3PtVec 10 = ![-1 / 7, -2 / 7, 1] := by
        ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI]
      have h0_eq : eval ![x, y, 1] (ex3C 0) = x := by rw [ex3C_0]; simp
      have h1_eq : eval ![x, y, 1] (ex3C 1) = y := by rw [ex3C_1]; simp
      have h2_eq : eval ![x, y, 1] (ex3C 2) = x + y + 1 := by rw [ex3C_2]; simp
      have h3_eq : eval ![x, y, 1] (ex3C 3) = x + y + 2 := by rw [ex3C_3]; simp
      have h4_eq : eval ![x, y, 1] (ex3C 4) = x + 3 * y + 1 := by rw [ex3C_4]; simp
      have h5_eq : eval ![x, y, 1] (ex3C 5) = 5 * x + y + 1 := by rw [ex3C_5]; simp
      rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases b with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try exact absurd hab (by decide)
      · rw [h0_eq] at ha; rw [h1_eq] at hb
        exact mem_k 3 0 0 hv3 (by linear_combination ha) (by linear_combination hb)
      · rw [h0_eq] at ha; rw [h2_eq] at hb
        exact mem_k 1 0 (-1) hv1 (by linear_combination ha) (by linear_combination -ha + hb)
      · rw [h0_eq] at ha; rw [h3_eq] at hb
        exact mem_k 4 0 (-2) hv4 (by linear_combination ha) (by linear_combination -ha + hb)
      · rw [h0_eq] at ha; rw [h4_eq] at hb
        exact mem_k 5 0 (-1 / 3) hv5 (by linear_combination ha)
          (by linear_combination (1 / 3 : ℂ) * (-ha + hb))
      · rw [h0_eq] at ha; rw [h5_eq] at hb
        exact mem_k 1 0 (-1) hv1 (by linear_combination ha) (by linear_combination -5 * ha + hb)
      · rw [h1_eq] at ha; rw [h2_eq] at hb
        exact mem_k 0 (-1) 0 hv0 (by linear_combination -ha + hb) (by linear_combination ha)
      · rw [h1_eq] at ha; rw [h3_eq] at hb
        exact mem_k 6 (-2) 0 hv6 (by linear_combination -ha + hb) (by linear_combination ha)
      · rw [h1_eq] at ha; rw [h4_eq] at hb
        exact mem_k 0 (-1) 0 hv0 (by linear_combination -3 * ha + hb) (by linear_combination ha)
      · rw [h1_eq] at ha; rw [h5_eq] at hb
        exact mem_k 7 (-1 / 5) 0 hv7 (by linear_combination (1 / 5 : ℂ) * (-ha + hb))
          (by linear_combination ha)
      · rw [h2_eq] at ha; rw [h3_eq] at hb
        exfalso; have hc : (1 : ℂ) = 0 := by linear_combination -ha + hb
        exact one_ne_zero hc
      · rw [h2_eq] at ha; rw [h4_eq] at hb
        exact mem_k 0 (-1) 0 hv0
          (by linear_combination (3 / 2 : ℂ) * ha - (1 / 2 : ℂ) * hb)
          (by linear_combination -(1 / 2 : ℂ) * ha + (1 / 2 : ℂ) * hb)
      · rw [h2_eq] at ha; rw [h5_eq] at hb
        exact mem_k 1 0 (-1) hv1
          (by linear_combination -(1 / 4 : ℂ) * ha + (1 / 4 : ℂ) * hb)
          (by linear_combination (5 / 4 : ℂ) * ha - (1 / 4 : ℂ) * hb)
      · rw [h3_eq] at ha; rw [h4_eq] at hb
        exact mem_k 8 (-5 / 2) (1 / 2) hv8
          (by linear_combination (3 / 2 : ℂ) * ha - (1 / 2 : ℂ) * hb)
          (by linear_combination -(1 / 2 : ℂ) * ha + (1 / 2 : ℂ) * hb)
      · rw [h3_eq] at ha; rw [h5_eq] at hb
        exact mem_k 9 (1 / 4) (-9 / 4) hv9
          (by linear_combination -(1 / 4 : ℂ) * ha + (1 / 4 : ℂ) * hb)
          (by linear_combination (5 / 4 : ℂ) * ha - (1 / 4 : ℂ) * hb)
      · rw [h4_eq] at ha; rw [h5_eq] at hb
        exact mem_k 10 (-1 / 7) (-2 / 7) hv10
          (by linear_combination -(1 / 14 : ℂ) * ha + (3 / 14 : ℂ) * hb)
          (by linear_combination (5 / 14 : ℂ) * ha - (1 / 14 : ℂ) * hb)
    · intro a b hab ha hb
      rcases eq_infYPt_or_infDiagPt huv with hinf | ⟨m, hinf⟩
      · rw [hinf, mem_projZeroLocus_infYPt (ex3C_isHomogeneous a)] at ha
        rw [hinf, mem_projZeroLocus_infYPt (ex3C_isHomogeneous b)] at hb
        exfalso
        have h1 : eval ![0, 1, 0] (ex3C 1) = 1 := by rw [ex3C_1]; simp
        have h2 : eval ![0, 1, 0] (ex3C 2) = 1 := by rw [ex3C_2]; simp
        have h3 : eval ![0, 1, 0] (ex3C 3) = 1 := by rw [ex3C_3]; simp
        have h4 : eval ![0, 1, 0] (ex3C 4) = 3 := by rw [ex3C_4]; simp
        have h5 : eval ![0, 1, 0] (ex3C 5) = 1 := by rw [ex3C_5]; simp
        rcases fin6_cases b with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hab (Fin.not_lt_zero _)
        · rw [h1] at hb; exact one_ne_zero hb
        · rw [h2] at hb; exact one_ne_zero hb
        · rw [h3] at hb; exact one_ne_zero hb
        · rw [h4] at hb; norm_num at hb
        · rw [h5] at hb; exact one_ne_zero hb
      · rw [hinf, mem_projZeroLocus_infDiagPt (ex3C_isHomogeneous a)] at ha
        rw [hinf, mem_projZeroLocus_infDiagPt (ex3C_isHomogeneous b)] at hb
        have mem2 (hm : m = -1) : infDiagPt m ∈ Finset.univ.map ⟨ex3Pt, ex3Pt_injective⟩ := by
          refine Finset.mem_map.mpr ⟨2, Finset.mem_univ _, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
          ext c; fin_cases c <;> simp [ex3PtVec, ex3PtNumI, ex3PtDenI, hm]
        have h0_eq : eval ![1, m, 0] (ex3C 0) = 1 := by rw [ex3C_0]; simp
        have h1_eq : eval ![1, m, 0] (ex3C 1) = m := by rw [ex3C_1]; simp
        have h2_eq : eval ![1, m, 0] (ex3C 2) = 1 + m := by rw [ex3C_2]; simp
        have h3_eq : eval ![1, m, 0] (ex3C 3) = 1 + m := by rw [ex3C_3]; simp
        have h4_eq : eval ![1, m, 0] (ex3C 4) = 1 + 3 * m := by rw [ex3C_4]; simp
        have h5_eq : eval ![1, m, 0] (ex3C 5) = 5 + m := by rw [ex3C_5]; simp
        rw [hinf]
        rcases fin6_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases fin6_cases b with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try exact absurd hab (by decide)
        · rw [h0_eq] at ha; exact absurd ha one_ne_zero
        · rw [h0_eq] at ha; exact absurd ha one_ne_zero
        · rw [h0_eq] at ha; exact absurd ha one_ne_zero
        · rw [h0_eq] at ha; exact absurd ha one_ne_zero
        · rw [h0_eq] at ha; exact absurd ha one_ne_zero
        · rw [h2_eq] at hb; exact mem2 (by linear_combination hb)
        · rw [h3_eq] at hb; exact mem2 (by linear_combination hb)
        · rw [h1_eq] at ha; rw [h4_eq] at hb
          exfalso; have hc : (1 : ℂ) = 0 := by linear_combination -3 * ha + hb
          exact one_ne_zero hc
        · rw [h1_eq] at ha; rw [h5_eq] at hb
          exfalso; have hc : (5 : ℂ) = 0 := by linear_combination -ha + hb
          norm_num at hc
        · rw [h2_eq] at ha; exact mem2 (by linear_combination ha)
        · rw [h2_eq] at ha; exact mem2 (by linear_combination ha)
        · rw [h2_eq] at ha; exact mem2 (by linear_combination ha)
        · rw [h3_eq] at ha; exact mem2 (by linear_combination ha)
        · rw [h3_eq] at ha; exact mem2 (by linear_combination ha)
        · rw [h4_eq] at ha; rw [h5_eq] at hb
          exfalso; have hc : (14 : ℂ) = 0 := by linear_combination -ha + 3 * hb
          norm_num at hc
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    rw [ex3_pointMult k]
    fin_cases k <;> decide

/-- Weak combinatorics `W(ℒ) = (6; 9, 2)` for the `6`-line arrangement `ex3C`. -/
theorem ex3_weakCombinatorics :
    degCount Finset.univ (fun _ : Fin 6 ↦ 1) 1 = 6 ∧
      singCount Finset.univ ex3C 2 = 9 ∧ singCount Finset.univ ex3C 3 = 2 ∧
      ∀ r ≥ 4, singCount Finset.univ ex3C r = 0 := by
  classical
  have hcnt (r : ℕ) : singCount Finset.univ ex3C r =
      ∑ k : Fin 11, if ex3Mult k = r then 1 else 0 := by
    rw [singCount_eq_card_filter, ex3_projSingFinset_eq,
      card_map_filter_eq_sum ex3Pt ex3Pt_injective]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ex3_pointMult k]
  refine ⟨?_, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [degCount_eq_card_filter]; decide
  · rw [hcnt 2]; decide
  · rw [hcnt 3]; decide
  · rw [singCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp _
    simp only [ex3_projSingFinset_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    have hle : pointMult Finset.univ ex3C (ex3Pt k) ≤ 3 := by
      rw [ex3_pointMult k]; fin_cases k <;> decide
    omega

/-- Reduced Poincaré polynomial `π₀(ℒ; t) = 1 + 5t + 8t²` for `ex3C`. -/
theorem ex3_reducedPoincarePoly :
    reducedPoincarePoly Finset.univ ex3C =
      1 + Polynomial.C 5 * Polynomial.X + Polynomial.C 8 * Polynomial.X ^ 2 := by
  obtain ⟨_, hn2, hn3, hn4⟩ := ex3_weakCombinatorics
  rw [reducedPoincarePoly_def]
  have hcard : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
  rw [hcard]
  have hsum : (∑ r ∈ (Finset.Icc 2 6 : Finset ℕ),
      ((r : ℚ) - 1) * (singCount Finset.univ ex3C r : ℚ)) = 13 := by
    rw [show (Finset.Icc 2 6 : Finset ℕ) = {2, 3, 4, 5, 6} by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hn2, hn3, hn4 4 (by omega), hn4 5 (by omega), hn4 6 (by omega)]
    norm_num
  rw [hsum]
  norm_num

/-- The reduced Poincaré polynomial `1 + 5t + 8t²` of `ex3C` does not split over `ℚ`. -/
theorem ex3_not_splits : ¬ (reducedPoincarePoly Finset.univ ex3C).Splits := by
  rw [ex3_reducedPoincarePoly]
  exact not_splits_one_add_quadratic_of_disc_neg (by norm_num) (by norm_num)

/-- The `6`-line arrangement `ex3C` is not free (via Terao's factorization criterion). -/
theorem ex3_not_free : ¬ IsFreePlaneCurve 6 (arrangementPoly Finset.univ ex3C) := by
  have hcard : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
  intro hfree
  have h := lineArrangement_terao_factorization ex3_isLineArrangement
    (show IsFreePlaneCurve (Finset.univ : Finset (Fin 6)).card
      (arrangementPoly Finset.univ ex3C) by simpa [hcard] using hfree)
  exact ex3_not_splits h.2.2.1

end Example3

/-! ### 2. Boundary counterexample to unguarded Theorem 2.5 (`\ref{dddp}`) -/

section DuPlessisWallCounterexample

/-- A `7`-line arrangement `x(x - z)y(y - z)(y - 2z)(y - 3z)(y - 4z) = 0` of degree `d = 7`
with `11` ordinary double points and `1` quintuple point (`τ = 27`, `mdr ≤ 2`). -/
noncomputable def dddpCounterexampleC (i : Fin 7) : PlanePoly :=
  match i.1 with
  | 0 => X 0
  | 1 => X 0 - X 2
  | 2 => X 1
  | 3 => X 1 - X 2
  | 4 => X 1 - C 2 * X 2
  | 5 => X 1 - C 3 * X 2
  | _ => X 1 - C 4 * X 2

private lemma dddpC_0 : dddpCounterexampleC 0 = X 0 := rfl
private lemma dddpC_1 : dddpCounterexampleC 1 = X 0 - X 2 := rfl
private lemma dddpC_2 : dddpCounterexampleC 2 = X 1 := rfl
private lemma dddpC_3 : dddpCounterexampleC 3 = X 1 - X 2 := rfl
private lemma dddpC_4 : dddpCounterexampleC 4 = X 1 - C 2 * X 2 := rfl
private lemma dddpC_5 : dddpCounterexampleC 5 = X 1 - C 3 * X 2 := rfl
private lemma dddpC_6 : dddpCounterexampleC 6 = X 1 - C 4 * X 2 := rfl

private def dddpEvalI (i : Fin 7) (v : Fin 3 → ℤ) : ℤ :=
  match i.1 with
  | 0 => v 0
  | 1 => v 0 - v 2
  | 2 => v 1
  | 3 => v 1 - v 2
  | 4 => v 1 - 2 * v 2
  | 5 => v 1 - 3 * v 2
  | _ => v 1 - 4 * v 2

private lemma dddpC_eval_int (i : Fin 7) (v : Fin 3 → ℤ) :
    eval (fun c ↦ (v c : ℂ)) (dddpCounterexampleC i) = ((dddpEvalI i v : ℤ) : ℂ) := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [dddpC_0, dddpEvalI]
  · simp [dddpC_1, dddpEvalI]
  · simp [dddpC_2, dddpEvalI]
  · simp [dddpC_3, dddpEvalI]
  · simp [dddpC_4, dddpEvalI]
  · simp [dddpC_5, dddpEvalI]
  · simp [dddpC_6, dddpEvalI]

private lemma dddpCounterexampleC_isHomogeneous (i : Fin 7) :
    (dddpCounterexampleC i).IsHomogeneous 1 := by
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [dddpC_0]; exact isHomogeneous_X_three 0
  · rw [dddpC_1]; exact (isHomogeneous_X_three 0).sub (isHomogeneous_X_three 2)
  · rw [dddpC_2]; exact isHomogeneous_X_three 1
  · rw [dddpC_3]; exact (isHomogeneous_X_three 1).sub (isHomogeneous_X_three 2)
  · rw [dddpC_4]; exact (isHomogeneous_X_three 1).sub (isHomogeneous_C_mul_X_three 2 2)
  · rw [dddpC_5]; exact (isHomogeneous_X_three 1).sub (isHomogeneous_C_mul_X_three 3 2)
  · rw [dddpC_6]; exact (isHomogeneous_X_three 1).sub (isHomogeneous_C_mul_X_three 4 2)

private lemma dddpCounterexampleC_smooth (i : Fin 7) :
    IsSmoothPlaneCurve 1 (dddpCounterexampleC i) := by
  have hhom := dddpCounterexampleC_isHomogeneous i
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [dddpC_0] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![1, 0, 0]) h0; simp [dddpC_1, vec3_two'] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [dddpC_2] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [dddpC_3, vec3_two'] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [dddpC_4, vec3_two'] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [dddpC_5, vec3_two'] at h
  · exact isSmoothPlaneCurve_one_of_isHomogeneous_one hhom fun h0 ↦ by
      have h := congrArg (eval ![0, 1, 0]) h0; simp [dddpC_6, vec3_two'] at h

private lemma dddpCounterexampleC_pairwise_ne :
    ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)).Pairwise
      fun i j ↦ projZeroLocus (dddpCounterexampleC i) ≠
        projZeroLocus (dddpCounterexampleC j) := by
  have hsymm : Std.Symm (fun i j : Fin 7 ↦
      projZeroLocus (dddpCounterexampleC i) ≠ projZeroLocus (dddpCounterexampleC j)) :=
    ⟨fun _ _ h ↦ h.symm⟩
  suffices hlt : ∀ {i j : Fin 7}, i < j →
      projZeroLocus (dddpCounterexampleC i) ≠ projZeroLocus (dddpCounterexampleC j) by
    intro i _ j _ hij
    rcases lt_trichotomy i j with h | rfl | h
    · exact hlt h
    · exact (hij rfl).elim
    · exact hsymm.symm _ _ (hlt h)
  intro i j hij
  have sep (v : Fin 3 → ℤ) (hv : v ≠ 0) (hi : dddpEvalI i v = 0) (hj : dddpEvalI j v ≠ 0) :
      projZeroLocus (dddpCounterexampleC i) ≠ projZeroLocus (dddpCounterexampleC j) :=
    projZeroLocus_ne_of_exists_eval (dddpCounterexampleC_isHomogeneous i)
      (dddpCounterexampleC_isHomogeneous j) (fun c ↦ (v c : ℂ))
      (fun h0 ↦ hv (funext fun c ↦ Int.cast_injective
        (show ((v c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by simpa using congrFun h0 c)))
      (by rw [dddpC_eval_int, hi, Int.cast_zero])
      (by rw [dddpC_eval_int]; exact Int.cast_ne_zero.mpr hj)
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd hij (by decide)
    | exact sep ![0, 1, 0] (by decide) (by decide) (by decide)
    | exact sep ![0, 0, 1] (by decide) (by decide) (by decide)
    | exact sep ![0, 1, 1] (by decide) (by decide) (by decide)
    | exact sep ![0, 2, 1] (by decide) (by decide) (by decide)
    | exact sep ![0, 3, 1] (by decide) (by decide) (by decide)

/-- `dddpCounterexampleC` is a reduced `7`-line arrangement. -/
theorem dddpCounterexample_isLineArrangement : IsLineArrangement Finset.univ dddpCounterexampleC :=
  ⟨fun i _ ↦ dddpCounterexampleC_smooth i, dddpCounterexampleC_pairwise_ne⟩

private def dddpPtVecI (k : Fin 12) : Fin 3 → ℤ :=
  match k.1 with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![0, 1, 1]
  | 4 => ![0, 2, 1]
  | 5 => ![0, 3, 1]
  | 6 => ![0, 4, 1]
  | 7 => ![1, 0, 1]
  | 8 => ![1, 1, 1]
  | 9 => ![1, 2, 1]
  | 10 => ![1, 3, 1]
  | _ => ![1, 4, 1]

private def dddpPtVec (k : Fin 12) : Fin 3 → ℂ := fun c ↦ (dddpPtVecI k c : ℂ)

private lemma dddpPtVec_ne_zero (k : Fin 12) : dddpPtVec k ≠ 0 := by
  have hq : dddpPtVecI k ≠ 0 := by revert k; decide
  exact fun h0 ↦ hq (funext fun c ↦ Int.cast_injective
    (show ((dddpPtVecI k c : ℤ) : ℂ) = ((0 : ℤ) : ℂ) by simpa [dddpPtVec] using congrFun h0 c))

private noncomputable def dddpPt (k : Fin 12) : ProjPlane :=
  Projectivization.mk ℂ (dddpPtVec k) (dddpPtVec_ne_zero k)

private lemma dddpPt_injective : Function.Injective dddpPt := by
  refine mkProj_injective_of_normalized dddpPtVec dddpPtVec_ne_zero ?_ ?_
  · intro k
    have hq : dddpPtVecI k 2 = 1 ∨
        (dddpPtVecI k 0 = 1 ∧ dddpPtVecI k 2 = 0) ∨
        (dddpPtVecI k 0 = 0 ∧ dddpPtVecI k 1 = 1 ∧ dddpPtVecI k 2 = 0) := by
      revert k; decide
    rcases hq with h | ⟨h0, h2⟩ | ⟨h0, h1, h2⟩
    · exact Or.inl (by simp [dddpPtVec, h])
    · exact Or.inr (Or.inl ⟨by simp [dddpPtVec, h0], by simp [dddpPtVec, h2]⟩)
    · exact Or.inr (Or.inr ⟨by simp [dddpPtVec, h0], by simp [dddpPtVec, h1],
        by simp [dddpPtVec, h2]⟩)
  · intro k₁ k₂ heq
    have hc (c : Fin 3) : dddpPtVecI k₁ c = dddpPtVecI k₂ c :=
      Int.cast_injective (show ((dddpPtVecI k₁ c : ℤ) : ℂ) = ((dddpPtVecI k₂ c : ℤ) : ℂ) from
        congrFun heq c)
    fin_cases k₁ <;> fin_cases k₂
    all_goals first | rfl | exact absurd (hc 0) (by decide) | exact absurd (hc 1) (by decide) |
      exact absurd (hc 2) (by decide)

private def dddpBranch (k : Fin 12) : Finset (Fin 7) :=
  match k.1 with
  | 0 => {2, 3, 4, 5, 6}
  | 1 => {0, 1}
  | 2 => {0, 2}
  | 3 => {0, 3}
  | 4 => {0, 4}
  | 5 => {0, 5}
  | 6 => {0, 6}
  | 7 => {1, 2}
  | 8 => {1, 3}
  | 9 => {1, 4}
  | 10 => {1, 5}
  | _ => {1, 6}

private def dddpMult (k : Fin 12) : ℕ :=
  match k.1 with
  | 0 => 5
  | _ => 2

private lemma dddpBranch_card (k : Fin 12) : (dddpBranch k).card = dddpMult k := by
  fin_cases k <;> decide

private lemma dddp_pointBranchFinset (k : Fin 12) :
    pointBranchFinset Finset.univ dddpCounterexampleC (dddpPt k) = dddpBranch k := by
  refine pointBranchFinset_eq_of_iff Finset.univ (dddpBranch k) dddpCounterexampleC (dddpPt k)
    (Finset.subset_univ _) fun i _ ↦ ?_
  rw [dddpPt, mem_projZeroLocus_mk (dddpCounterexampleC_isHomogeneous i)]
  change eval (fun c ↦ (dddpPtVecI k c : ℂ)) (dddpCounterexampleC i) = 0 ↔ i ∈ dddpBranch k
  rw [dddpC_eval_int, Int.cast_eq_zero]
  fin_cases k <;> fin_cases i <;> decide

private lemma dddp_pointMult (k : Fin 12) :
    pointMult Finset.univ dddpCounterexampleC (dddpPt k) = dddpMult k := by
  rw [pointMult_def, dddp_pointBranchFinset, dddpBranch_card]

private lemma dddp_projSingFinset_eq :
    projSingFinset (arrangementPoly Finset.univ dddpCounterexampleC) =
      Finset.univ.map ⟨dddpPt, dddpPt_injective⟩ := by
  refine projSingFinset_eq_of_iff Finset.univ dddpCounterexample_isLineArrangement
    Finset.univ_nonempty (Finset.univ.map ⟨dddpPt, dddpPt_injective⟩) fun p ↦ ?_
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨s₁, hs₁_sub, hs₁_card⟩ := Finset.exists_subset_card_eq hp
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s₁.card)
    have hip : p ∈ projZeroLocus (dddpCounterexampleC i) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hi)).2
    have hjp : p ∈ projZeroLocus (dddpCounterexampleC j) :=
      (mem_pointBranchFinset_iff.mp (hs₁_sub hj)).2
    rcases eq_affPt_or_z_zero p with ⟨x, y, rfl⟩ | ⟨u, v, huv, rfl⟩
    · have mem_k (k : Fin 12) (v₀ v₁ : ℂ) (hv : dddpPtVec k = ![v₀, v₁, 1])
          (hx : x = v₀) (hy : y = v₁) : affPt x y ∈ Finset.univ.map ⟨dddpPt, dddpPt_injective⟩ := by
        refine Finset.mem_map.mpr ⟨k, Finset.mem_univ _, ?_⟩
        rw [affPt_def]
        dsimp only [Function.Embedding.coeFn_mk, dddpPt]
        congr 1; exact hv.trans (by simp [hx, hy])
      have hv (k : Fin 12) (h : dddpPtVecI k 2 = 1) :
          dddpPtVec k = ![(dddpPtVecI k 0 : ℂ), (dddpPtVecI k 1 : ℂ), 1] := by
        ext c; fin_cases c <;> simp [dddpPtVec, h]
      have hx_of_01 {a : Fin 7} (ha : a ∈ ({0, 1} : Finset (Fin 7)))
          (hap : affPt x y ∈ projZeroLocus (dddpCounterexampleC a)) : x = 0 ∨ x = 1 := by
        rw [mem_projZeroLocus_affPt (dddpCounterexampleC_isHomogeneous a)] at hap
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · rw [dddpC_0, eval_X, vec3_zero'] at hap; exact Or.inl hap
        · rw [dddpC_1, map_sub, eval_X, eval_X, vec3_zero', vec3_two'] at hap
          exact Or.inr (sub_eq_zero.mp hap)
      have hy_of_tail {a : Fin 7} (ha : a ∉ ({0, 1} : Finset (Fin 7)))
          (hap : affPt x y ∈ projZeroLocus (dddpCounterexampleC a)) :
          y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
        rw [mem_projZeroLocus_affPt (dddpCounterexampleC_isHomogeneous a)] at hap
        rcases fin7_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by decide : (0 : Fin 7) ∈ ({0, 1} : Finset (Fin 7))) ha
        · exact absurd (by decide : (1 : Fin 7) ∈ ({0, 1} : Finset (Fin 7))) ha
        · rw [dddpC_2, eval_X, vec3_one'] at hap; exact Or.inl hap
        · rw [dddpC_3, map_sub, eval_X, eval_X, vec3_one', vec3_two'] at hap
          exact Or.inr (Or.inl (sub_eq_zero.mp hap))
        · rw [dddpC_4, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
          exact Or.inr (Or.inr (Or.inl (by linear_combination hap)))
        · rw [dddpC_5, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
          exact Or.inr (Or.inr (Or.inr (Or.inl (by linear_combination hap))))
        · rw [dddpC_6, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
          exact Or.inr (Or.inr (Or.inr (Or.inr (by linear_combination hap))))
      by_cases hi01 : i ∈ ({0, 1} : Finset (Fin 7))
      · by_cases hj01 : j ∈ ({0, 1} : Finset (Fin 7))
        · exfalso
          rw [mem_projZeroLocus_affPt (dddpCounterexampleC_isHomogeneous i)] at hip
          rw [mem_projZeroLocus_affPt (dddpCounterexampleC_isHomogeneous j)] at hjp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi01 hj01
          rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
          · exact hij rfl
          · rw [dddpC_0, eval_X, vec3_zero'] at hip
            rw [dddpC_1, map_sub, eval_X, eval_X, vec3_zero', vec3_two'] at hjp
            have hc : (1 : ℂ) = 0 := by linear_combination hip - hjp
            exact one_ne_zero hc
          · rw [dddpC_1, map_sub, eval_X, eval_X, vec3_zero', vec3_two'] at hip
            rw [dddpC_0, eval_X, vec3_zero'] at hjp
            have hc : (1 : ℂ) = 0 := by linear_combination -hip + hjp
            exact one_ne_zero hc
          · exact hij rfl
        · have hx := hx_of_01 hi01 hip
          have hy := hy_of_tail hj01 hjp
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact mem_k 2 0 0 (by simpa [dddpPtVecI] using hv 2 rfl) rfl rfl
          · exact mem_k 3 0 1 (by simpa [dddpPtVecI] using hv 3 rfl) rfl rfl
          · exact mem_k 4 0 2 (by simpa [dddpPtVecI] using hv 4 rfl) rfl rfl
          · exact mem_k 5 0 3 (by simpa [dddpPtVecI] using hv 5 rfl) rfl rfl
          · exact mem_k 6 0 4 (by simpa [dddpPtVecI] using hv 6 rfl) rfl rfl
          · exact mem_k 7 1 0 (by simpa [dddpPtVecI] using hv 7 rfl) rfl rfl
          · exact mem_k 8 1 1 (by simpa [dddpPtVecI] using hv 8 rfl) rfl rfl
          · exact mem_k 9 1 2 (by simpa [dddpPtVecI] using hv 9 rfl) rfl rfl
          · exact mem_k 10 1 3 (by simpa [dddpPtVecI] using hv 10 rfl) rfl rfl
          · exact mem_k 11 1 4 (by simpa [dddpPtVecI] using hv 11 rfl) rfl rfl
      · by_cases hj01 : j ∈ ({0, 1} : Finset (Fin 7))
        · have hx := hx_of_01 hj01 hjp
          have hy := hy_of_tail hi01 hip
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact mem_k 2 0 0 (by simpa [dddpPtVecI] using hv 2 rfl) rfl rfl
          · exact mem_k 3 0 1 (by simpa [dddpPtVecI] using hv 3 rfl) rfl rfl
          · exact mem_k 4 0 2 (by simpa [dddpPtVecI] using hv 4 rfl) rfl rfl
          · exact mem_k 5 0 3 (by simpa [dddpPtVecI] using hv 5 rfl) rfl rfl
          · exact mem_k 6 0 4 (by simpa [dddpPtVecI] using hv 6 rfl) rfl rfl
          · exact mem_k 7 1 0 (by simpa [dddpPtVecI] using hv 7 rfl) rfl rfl
          · exact mem_k 8 1 1 (by simpa [dddpPtVecI] using hv 8 rfl) rfl rfl
          · exact mem_k 9 1 2 (by simpa [dddpPtVecI] using hv 9 rfl) rfl rfl
          · exact mem_k 10 1 3 (by simpa [dddpPtVecI] using hv 10 rfl) rfl rfl
          · exact mem_k 11 1 4 (by simpa [dddpPtVecI] using hv 11 rfl) rfl rfl
        · exfalso
          have hy_i := hy_of_tail hi01 hip
          have hy_j := hy_of_tail hj01 hjp
          rw [mem_projZeroLocus_affPt (dddpCounterexampleC_isHomogeneous i)] at hip
          rw [mem_projZeroLocus_affPt (dddpCounterexampleC_isHomogeneous j)] at hjp
          have tail_eval (a : Fin 7) (ha : a ∉ ({0, 1} : Finset (Fin 7)))
              (hap : eval ![x, y, 1] (dddpCounterexampleC a) = 0) :
              y = (a.1 : ℂ) - 2 := by
            rcases fin7_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd (by decide : (0 : Fin 7) ∈ ({0, 1} : Finset (Fin 7))) ha
            · exact absurd (by decide : (1 : Fin 7) ∈ ({0, 1} : Finset (Fin 7))) ha
            · rw [dddpC_2, eval_X, vec3_one'] at hap; rw [hap]; norm_num
            · rw [dddpC_3, map_sub, eval_X, eval_X, vec3_one', vec3_two'] at hap
              have heq : y = 1 := by linear_combination hap
              rw [heq]; norm_num
            · rw [dddpC_4, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
              have heq : y = 2 := by linear_combination hap
              rw [heq]; norm_num
            · rw [dddpC_5, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
              have heq : y = 3 := by linear_combination hap
              rw [heq]; norm_num
            · rw [dddpC_6, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
              have heq : y = 4 := by linear_combination hap
              rw [heq]; norm_num
          have hyi := tail_eval i hi01 hip
          have hyj := tail_eval j hj01 hjp
          have heq_nat : (i.1 : ℂ) = (j.1 : ℂ) := by linear_combination -hyi + hyj
          have hij_val : i.1 = j.1 := Nat.cast_injective heq_nat
          exact hij (Fin.ext hij_val)
    · rcases eq_infYPt_or_infDiagPt huv with hinf | ⟨m, hinf⟩
      · rw [hinf]; refine Finset.mem_map.mpr ⟨1, Finset.mem_univ _, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]
        refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
        ext c; fin_cases c <;> simp [dddpPtVec, dddpPtVecI]
      · rw [hinf, mem_projZeroLocus_infDiagPt (dddpCounterexampleC_isHomogeneous i)] at hip
        have hm0 (a : Fin 7) (hap : eval ![1, m, 0] (dddpCounterexampleC a) = 0) : m = 0 := by
          rcases fin7_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · rw [dddpC_0, eval_X, vec3_zero'] at hap; exact absurd hap one_ne_zero
          · rw [dddpC_1, map_sub, eval_X, eval_X, vec3_zero', vec3_two'] at hap
            norm_num at hap
          · rw [dddpC_2, eval_X, vec3_one'] at hap; exact hap
          · rw [dddpC_3, map_sub, eval_X, eval_X, vec3_one', vec3_two'] at hap
            exact sub_zero m ▸ hap
          · rw [dddpC_4, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
            linear_combination hap
          · rw [dddpC_5, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
            linear_combination hap
          · rw [dddpC_6, map_sub, map_mul, eval_C, eval_X, eval_X, vec3_one', vec3_two'] at hap
            linear_combination hap
        have hm : m = 0 := hm0 i hip
        refine Finset.mem_map.mpr ⟨0, Finset.mem_univ _, ?_⟩
        dsimp only [Function.Embedding.coeFn_mk]
        rw [dddpPt, hinf, hm]
        refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
        ext c; fin_cases c <;> simp [dddpPtVec, dddpPtVecI]
  · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    rw [dddp_pointMult k]
    fin_cases k <;> decide

/-- Total Tjurina number `τ(C) = 11 · 1² + 1 · 4² = 27` for `dddpCounterexampleC`. -/
theorem dddpCounterexample_totalTjurinaNumber :
    totalTjurinaNumber (arrangementPoly Finset.univ dddpCounterexampleC) = 27 := by
  classical
  have hcnt (r : ℕ) : singCount Finset.univ dddpCounterexampleC r =
      ∑ k : Fin 12, if dddpMult k = r then 1 else 0 := by
    rw [singCount_eq_card_filter, dddp_projSingFinset_eq,
      card_map_filter_eq_sum dddpPt dddpPt_injective]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dddp_pointMult k]
  have hn2 : singCount Finset.univ dddpCounterexampleC 2 = 11 := by rw [hcnt 2]; decide
  have hn3 : singCount Finset.univ dddpCounterexampleC 3 = 0 := by rw [hcnt 3]; decide
  have hn4 : singCount Finset.univ dddpCounterexampleC 4 = 0 := by rw [hcnt 4]; decide
  have hn5 : singCount Finset.univ dddpCounterexampleC 5 = 1 := by rw [hcnt 5]; decide
  have hn6 : ∀ r ≥ 6, singCount Finset.univ dddpCounterexampleC r = 0 := by
    intro r hr
    rw [singCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp _
    simp only [dddp_projSingFinset_eq, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨k, -, rfl⟩ := hp
    have hle : pointMult Finset.univ dddpCounterexampleC (dddpPt k) ≤ 5 := by
      rw [dddp_pointMult k]; fin_cases k <;> decide
    omega
  rw [totalTjurinaNumber_eq_sum_ord dddpCounterexample_isLineArrangement
    dddpCounterexample_isLineArrangement.hasOnlyOrdinaryQuasiHomogeneousSingularities]
  have hcard : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  rw [hcard, show (Finset.Icc 2 7 : Finset ℕ) = {2, 3, 4, 5, 6, 7} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hn2, hn3, hn4, hn5, hn6 6 (by omega), hn6 7 (by omega)]
  norm_num

private noncomputable def dddpCounterexampleSyz (i : Fin 3) : PlanePoly :=
  match i.1 with
  | 0 => C (-5) * X 0 ^ 2 + C 6 * X 0 * X 2
  | 1 => C 2 * X 0 * X 1 - X 1 * X 2
  | _ => C 2 * X 0 * X 2 - X 2 ^ 2

private lemma dddpCounterexampleSyz_isHomogeneous (i : Fin 3) :
    (dddpCounterexampleSyz i).IsHomogeneous 2 := by
  fin_cases i <;> dsimp only [dddpCounterexampleSyz]
  · exact (isHomogeneous_C_mul_X_sq (-5) 0).add (isHomogeneous_C_mul_X_mul_X 6 0 2)
  · exact (isHomogeneous_C_mul_X_mul_X 2 0 1).sub
      ((isHomogeneous_X_three 1).mul (isHomogeneous_X_three 2))
  · exact (isHomogeneous_C_mul_X_mul_X 2 0 2).sub ((isHomogeneous_X_three 2).pow 2)

private lemma dddpCounterexampleSyz_ne_zero : dddpCounterexampleSyz ≠ 0 := by
  intro h0
  have h := congrArg (eval ![1, 0, 0]) (congrFun h0 0)
  simp [dddpCounterexampleSyz, vec3_two'] at h

private lemma arrangementPoly_dddpCounterexampleC_eq :
    arrangementPoly Finset.univ dddpCounterexampleC =
      X 0 * ((X 0 - X 2) * (X 1 * ((X 1 - X 2) *
        ((X 1 - C 2 * X 2) * ((X 1 - C 3 * X 2) * (X 1 - C 4 * X 2)))))) := by
  rw [arrangementPoly_def]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rfl

private lemma dddpCounterexampleSyz_mem :
    dddpCounterexampleSyz ∈
      jacobianSyzygyPiece (arrangementPoly Finset.univ dddpCounterexampleC) 2 := by
  rw [mem_jacobianSyzygyPiece_iff, mem_jacobianSyzygySubmodule_iff]
  refine ⟨dddpCounterexampleSyz_isHomogeneous, ?_⟩
  rw [Fin.sum_univ_three, arrangementPoly_dddpCounterexampleC_eq]
  have hs0 : dddpCounterexampleSyz 0 = C (-5) * X 0 ^ 2 + C 6 * X 0 * X 2 := rfl
  have hs1 : dddpCounterexampleSyz 1 = C 2 * X 0 * X 1 - X 1 * X 2 := rfl
  have hs2 : dddpCounterexampleSyz 2 = C 2 * X 0 * X 2 - X 2 ^ 2 := rfl
  rw [hs0, hs1, hs2]
  simp only [map_sub, pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply,
    Fin.reduceEq, ite_false, ite_true, mul_one, mul_zero, add_zero, sub_zero, zero_mul, zero_add]
  simp only [map_neg, map_ofNat]
  ring

/-- The degree-`2` Jacobian syzygy `(-5x² + 6xz, 2xy - yz, 2xz - z²)` yields `mdr(f) ≤ 2`. -/
theorem dddpCounterexample_mdr_le :
    mdr (arrangementPoly Finset.univ dddpCounterexampleC) ≤ 2 :=
  mdr_le_of_ne_zero dddpCounterexampleSyz_mem dddpCounterexampleSyz_ne_zero

/-- The `7`-line arrangement `dddpCounterexampleC` is not free. -/
theorem dddpCounterexample_not_free :
    ¬ IsFreePlaneCurve 7 (arrangementPoly Finset.univ dddpCounterexampleC) := by
  have hcard : (Finset.univ : Finset (Fin 7)).card = 7 := by simp
  have hf_hom : (arrangementPoly Finset.univ dddpCounterexampleC).IsHomogeneous 7 := by
    simpa [hcard] using dddpCounterexample_isLineArrangement.isHomogeneous
  intro hfree
  have hdp := (duPlessisWall_theorem hf_hom (by omega)
    dddpCounterexample_isLineArrangement.squarefree).1.mpr hfree
  have hmdr := dddpCounterexample_mdr_le
  rw [dddpCounterexample_totalTjurinaNumber] at hdp
  have hcases : mdr (arrangementPoly Finset.univ dddpCounterexampleC) = 0 ∨
      mdr (arrangementPoly Finset.univ dddpCounterexampleC) = 1 ∨
      mdr (arrangementPoly Finset.univ dddpCounterexampleC) = 2 := by omega
  rcases hcases with h | h | h <;> rw [h] at hdp <;> norm_num at hdp

/-- Sharp counterexample to the unguarded du Plessis--Wall criterion without `d₁ = mdr(f)`:
for `d = 7` and `d₁ = 3` (with `2 d₁ ≤ d - 1`), `(d - 1)² - d₁(d - 1 - d₁) = 27 = τ(C)`, yet
`C` is not free and `mdr(f) ≤ 2 < 3`. -/
theorem dddpCounterexample_duPlessisWall_eq_for_three :
    (7 - 1) ^ 2 - 3 * (7 - 1 - 3) =
        totalTjurinaNumber (arrangementPoly Finset.univ dddpCounterexampleC) ∧
      2 * 3 ≤ 7 - 1 ∧
      ¬ IsFreePlaneCurve 7 (arrangementPoly Finset.univ dddpCounterexampleC) ∧
      mdr (arrangementPoly Finset.univ dddpCounterexampleC) ≠ 3 := by
  refine ⟨?_, by omega, dddpCounterexample_not_free, ?_⟩
  · rw [dddpCounterexample_totalTjurinaNumber]; norm_num
  · have h := dddpCounterexample_mdr_le; omega

end DuPlessisWallCounterexample

end Papers.arxiv_2412_08436
