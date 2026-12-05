module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Tyburec, Michal Kočvara, Marouan
   Handa, Jan Zeman, "Global weight optimization of frame structures under free-vibration
   eigenvalue constraints", arXiv:2405.08894, https://arxiv.org/abs/2405.08894, DOI:
   https://doi.org/10.1137/24M1713934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08894.MomentHierarchy

import PaperLib.Optimization.SumOfSquares.MomentCone

/-!
# Moment-Relaxation Upper Bounds and Global Optimality Certificates

This module continues Section 3.3 of Marek Tyburec, Michal Kočvara, Marouan Handa, and Jan Zeman,
*Global weight optimization of frame structures under free-vibration eigenvalue constraints*
(`arXiv:2405.08894`), proving the degree bounds on `framePolyG`, degree-3 inertia and span
preservation, relaxed admissibility, feasible upper-bound extraction, and the sufficient
condition for global
`ε`-optimality.

## Main declarations

- Degree bounds and degree-3 inertia:
  `FrameProblem.matrixHalfDegree_framePolyG_le_two`,
  `FrameProblem.matrixHalfDegree_framePolyG_le_one_of_K3_eq_zero`,
  `FrameProblem.box_sq_add_one_nonneg_of_momentFeasible`,
  `FrameProblem.relaxedArea3_nonneg`, `FrameProblem.relaxedArea3_nonneg_of_momentFeasible`,
  `FrameProblem.relaxedArea1_eq_zero_of_relaxedArea2_eq_zero`,
  `FrameProblem.relaxedArea_eq_zero_of_relaxedArea3_eq_zero`.
- Lifted kernel/range relations and admissibility:
  `FrameProblem.ker_polyStiffness_le_ker_liftedStiffness`,
  `FrameProblem.range_liftedStiffness_le_range_polyStiffness`,
  `FrameProblem.range_liftedStiffness_eq_range_polyStiffness`,
  `FrameProblem.rel_cond1_of_momentFeasible`,
  `FrameProblem.range_vibM_le_vibK_of_momentFeasible`,
  `FrameProblem.force_mem_range_staticK_of_momentFeasible`.
- Feasible upper bounds and global `ε`-optimality:
  `FrameProblem.exists_scaling_fv_of_momentFeasible`,
  `FrameProblem.exists_scaling_feasible_of_momentFeasible`,
  `FrameProblem.eps_optimal_of_relaxation_scaling`,
  `sampleTwoElemFrame_momentUB_witness`.
-/

public section

open Filter MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Matrix

namespace Papers.arxiv_2405_08894

namespace FrameProblem

/-! ### Degree Bounds for `framePolyG` and Degree-3 Inertia -/

section DegreeBoundsAndInertia

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  (P : FrameProblem Elem Ls Lfv DofS DofV)

private lemma totalDegree_scalePoly_le_one (wBar : ℝ) (e : Elem) :
    (P.scalePoly wBar e).totalDegree ≤ 1 := by
  rw [scalePoly_def]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_X e).le) (by simp))

private lemma totalDegree_polyStiffnessPoly_le_three [Fintype Elem] {n : Type*}
    (K1 K2 K3 : Elem → Matrix n n ℝ) (wBar : ℝ) (p q : n) :
    ((P.polyStiffnessPoly K1 K2 K3 wBar) p q).totalDegree ≤ 3 := by
  rw [polyStiffnessPoly_def, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun e _ ↦ ?_)
  have h1 : (P.scalePoly wBar e).totalDegree ≤ 1 := P.totalDegree_scalePoly_le_one wBar e
  have h2 : (P.scalePoly wBar e ^ 2).totalDegree ≤ 2 :=
    (totalDegree_pow _ 2).trans (by omega)
  have h3 : (P.scalePoly wBar e ^ 3).totalDegree ≤ 3 :=
    (totalDegree_pow _ 3).trans (by omega)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, add_zero]; omega)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, add_zero]; omega)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, add_zero]; omega)

private lemma totalDegree_polyStiffnessPoly_le_two_of_K3_eq_zero [Fintype Elem] {n : Type*}
    (K1 K2 K3 : Elem → Matrix n n ℝ) (hK3 : ∀ e, K3 e = 0) (wBar : ℝ) (p q : n) :
    ((P.polyStiffnessPoly K1 K2 K3 wBar) p q).totalDegree ≤ 2 := by
  rw [polyStiffnessPoly_def, Matrix.sum_apply]
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun e _ ↦ ?_)
  have h1 : (P.scalePoly wBar e).totalDegree ≤ 1 := P.totalDegree_scalePoly_le_one wBar e
  have h2 : (P.scalePoly wBar e ^ 2).totalDegree ≤ 2 :=
    (totalDegree_pow _ 2).trans (by omega)
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hK3 e,
    Matrix.zero_apply, map_zero, mul_zero, add_zero]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, add_zero]; omega)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, add_zero]; omega)

private lemma totalDegree_affineMassPoly_le_one [Fintype Elem] {n : Type*}
    (M0 : Matrix n n ℝ) (M1 : Elem → Matrix n n ℝ) (wBar : ℝ) (p q : n) :
    ((P.affineMassPoly M0 M1 wBar) p q).totalDegree ≤ 1 := by
  rw [affineMassPoly_def, Matrix.add_apply, Matrix.sum_apply, Matrix.map_apply]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun e _ ↦ ?_)
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact (totalDegree_mul _ _).trans <| by
    rw [totalDegree_C, add_zero]
    exact P.totalDegree_scalePoly_le_one wBar e

private lemma totalDegree_weightPoly_le_one [Fintype Elem] :
    (weightPoly Elem).totalDegree ≤ 1 := by
  rw [weightPoly_def, sub_eq_add_neg]
  refine (totalDegree_add _ _).trans
    (max_le ((totalDegree_C _).le.trans (by norm_num)) ?_)
  rw [show -(∑ e : Elem, X e : MvPolynomial Elem ℝ) = (-1 : ℝ) • ∑ e : Elem, X e by
    rw [neg_one_smul]]
  refine (totalDegree_smul_le _ _).trans ?_
  exact (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans
    (Finset.sup_le fun e _ ↦ (totalDegree_X e).le)

/-- Every entry of `P.framePolyG wBar` has half-degree at most `2` (since stiffness blocks have
total degree at most `3 ≤ 2 * 2`). -/
theorem matrixHalfDegree_framePolyG_le_two [Fintype Elem] [Fintype Ls] [Fintype Lfv]
    [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] (wBar : ℝ) :
    matrixHalfDegree (P.framePolyG wBar) ≤ 2 := by
  classical
  rw [matrixHalfDegree_def]
  refine Finset.sup_le fun ⟨p, q⟩ _ ↦ polyHalfDegree_le_iff.mpr ?_
  have h4 : ∀ d : ℕ, d ≤ 3 → d ≤ 2 * 2 := fun _ hd ↦ by omega
  rcases P.framePolyG_apply_eq_zero_or wBar p q with
    h | ⟨j, r, s, _, _, h⟩ | ⟨j, r, s, _, _, h⟩ | h | ⟨e, h⟩
  · rw [h, totalDegree_zero]; exact Nat.zero_le _
  · rw [h, vibBlockPoly_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact h4 _ (P.totalDegree_polyStiffnessPoly_le_three _ _ _ wBar r s)
    · rw [show -(C (P.lambdaBar j) *
            P.affineMassPoly (P.mass0 j) (P.mass1 j) wBar r s) =
          (-1 : ℝ) • (C (P.lambdaBar j) *
            P.affineMassPoly (P.mass0 j) (P.mass1 j) wBar r s) by rw [neg_one_smul]]
      refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
      rw [totalDegree_C, zero_add]
      exact (P.totalDegree_affineMassPoly_le_one _ _ wBar r s).trans (by omega)
  · rw [h, staticBlockPoly_def]
    rcases r with r | r <;> rcases s with s | s
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, totalDegree_C, Nat.zero_le]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, totalDegree_C, Nat.zero_le]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, totalDegree_C, Nat.zero_le]
    · simpa only [Matrix.fromBlocks_apply₂₂] using
        h4 _ (P.totalDegree_polyStiffnessPoly_le_three _ _ _ wBar r s)
  · rw [h]
    exact totalDegree_weightPoly_le_one.trans (by omega)
  · rw [h, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [show -(X e ^ 2 : MvPolynomial Elem ℝ) = (-1 : ℝ) • (X e ^ 2) by rw [neg_one_smul]]
    exact (totalDegree_smul_le _ _).trans
      ((totalDegree_pow _ 2).trans (by rw [totalDegree_X]; omega))

/-- When all cubic element stiffness matrices vanish, every entry of `P.framePolyG wBar` has
half-degree at most `1` (`totalDegree ≤ 2`). -/
theorem matrixHalfDegree_framePolyG_le_one_of_K3_eq_zero [Fintype Elem] [Fintype Ls] [Fintype Lfv]
    [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
    (hS3 : ∀ j e, P.staticK3 j e = 0) (hV3 : ∀ j e, P.vibK3 j e = 0) (wBar : ℝ) :
    matrixHalfDegree (P.framePolyG wBar) ≤ 1 := by
  classical
  rw [matrixHalfDegree_def]
  refine Finset.sup_le fun ⟨p, q⟩ _ ↦ polyHalfDegree_le_iff.mpr ?_
  rcases P.framePolyG_apply_eq_zero_or wBar p q with
    h | ⟨j, r, s, _, _, h⟩ | ⟨j, r, s, _, _, h⟩ | h | ⟨e, h⟩
  · rw [h, totalDegree_zero]; exact Nat.zero_le _
  · rw [h, vibBlockPoly_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact P.totalDegree_polyStiffnessPoly_le_two_of_K3_eq_zero _ _ _ (hV3 j) wBar r s
    · rw [show -(C (P.lambdaBar j) *
            P.affineMassPoly (P.mass0 j) (P.mass1 j) wBar r s) =
          (-1 : ℝ) • (C (P.lambdaBar j) *
            P.affineMassPoly (P.mass0 j) (P.mass1 j) wBar r s) by rw [neg_one_smul]]
      refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
      rw [totalDegree_C, zero_add]
      exact (P.totalDegree_affineMassPoly_le_one _ _ wBar r s).trans (by omega)
  · rw [h, staticBlockPoly_def]
    rcases r with r | r <;> rcases s with s | s
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply, totalDegree_C, Nat.zero_le]
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, totalDegree_C, Nat.zero_le]
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, totalDegree_C, Nat.zero_le]
    · simpa only [Matrix.fromBlocks_apply₂₂] using
        P.totalDegree_polyStiffnessPoly_le_two_of_K3_eq_zero _ _ _ (hS3 j) wBar r s
  · rw [h]
    exact totalDegree_weightPoly_le_one.trans (by omega)
  · rw [h, sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [show -(X e ^ 2 : MvPolynomial Elem ℝ) = (-1 : ℝ) • (X e ^ 2) by rw [neg_one_smul]]
    exact (totalDegree_smul_le _ _).trans ((totalDegree_pow _ 2).trans (by rw [totalDegree_X]))

/-- From `IsMatrixMomentFeasible r (P.framePolyG wBar) L` with `3 ≤ r` (or `2 ≤ r` when all `K3`
vanish), the degree-1 weighted box constraint `0 ≤ L ((X e + 1) ^ 2 * (1 - X e ^ 2))` holds. -/
theorem box_sq_add_one_nonneg_of_momentFeasible [Fintype Elem] [Fintype Ls] [Fintype Lfv]
    [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
    {r : ℕ} (hr : 3 ≤ r ∨ ((∀ j e, P.staticK3 j e = 0) ∧ (∀ j e, P.vibK3 j e = 0) ∧ 2 ≤ r))
    {wBar : ℝ} {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L) (e : Elem) :
    0 ≤ L ((X e + 1) ^ 2 * (1 - X e ^ 2)) := by
  classical
  have hsub : 1 ≤ r - matrixHalfDegree (P.framePolyG wBar) := by
    rcases hr with hr3 | ⟨hS3, hV3, hr2⟩
    · have := P.matrixHalfDegree_framePolyG_le_two wBar; omega
    · have := P.matrixHalfDegree_framePolyG_le_one_of_K3_eq_zero hS3 hV3 wBar; omega
  let q : FrameGIdx Elem Ls Lfv DofS DofV → MvPolynomial Elem ℝ := fun p ↦
    if p = Sum.inr (Sum.inr (Sum.inr e)) then X e + 1 else 0
  have hS : IsMatrixSOS (r - matrixHalfDegree (P.framePolyG wBar)) (Matrix.vecMulVec q q) :=
    isMatrixSOS_vecMulVec fun p ↦ by
      dsimp [q]; split_ifs
      · exact ((totalDegree_add _ _).trans (max_le (totalDegree_X e).le (by simp))).trans hsub
      · simp
  have hnn := (posSemidef_matrixLocalizingMatrix_iff (P.framePolyG_isSymm wBar)).mp
    hL.2.2 _ hS
  rw [matrixFrobInner_vecMulVec_left] at hnn
  have heq : dotProduct q ((P.framePolyG wBar).mulVec q) = (X e + 1) ^ 2 * (1 - X e ^ 2) := by
    simp only [dotProduct, Matrix.mulVec, q]
    rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr e)))]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr e)))]
      · simp only [↓reduceIte, P.framePolyG_apply_box]; ring
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [heq] at hnn

/-- Nonnegativity of `relaxedArea3` whenever `2 ≤ r`, `(momentMatrix r L).PosSemidef`,
`0 ≤ wBar`, and `0 ≤ L ((X e + 1) ^ 2 * (1 - X e ^ 2))`. -/
theorem relaxedArea3_nonneg [Finite Elem] {r : ℕ} (hr2 : 2 ≤ r) {wBar : ℝ} (hw : 0 ≤ wBar)
    {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1) (hM : (momentMatrix r L).PosSemidef)
    {e : Elem} (hbox : 0 ≤ L ((X e + 1) ^ 2 * (1 - X e ^ 2))) :
    0 ≤ P.relaxedArea3 wBar L e := by
  have h4 : 0 ≤ L (((X e + 1) ^ 2) ^ 2) := by
    refine (posSemidef_momentMatrix_iff.mp hM) _ (isBoundedDegreeSOS_sq ?_)
    have h1 : (X e + 1 : MvPolynomial Elem ℝ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (totalDegree_X e).le (by simp))
    exact ((totalDegree_pow _ 2).trans (by omega)).trans hr2
  have hid : (2 : MvPolynomial Elem ℝ) * (X e + 1) ^ 3 =
      (X e + 1) ^ 2 * (1 - X e ^ 2) + ((X e + 1) ^ 2) ^ 2 := by ring
  have hL3 : 0 ≤ L ((X e + 1) ^ 3) := by
    have h2 : L ((2 : MvPolynomial Elem ℝ) * (X e + 1) ^ 3) =
        L ((X e + 1) ^ 2 * (1 - X e ^ 2) + ((X e + 1) ^ 2) ^ 2) := congrArg L hid
    rw [show (2 : MvPolynomial Elem ℝ) = C (2 : ℝ) from (map_ofNat C 2).symm,
      ← smul_eq_C_mul, map_smul, smul_eq_mul, map_add] at h2
    linarith
  have hpow3 : (X e + 1 : MvPolynomial Elem ℝ) ^ 3 = X e ^ 3 + C 3 * X e ^ 2 + C 3 * X e + 1 := by
    simp only [map_ofNat]; ring
  have hL_exp : L ((X e + 1) ^ 3) = L (X e ^ 3) + 3 * L (X e ^ 2) + 3 * L (X e) + 1 := by
    rw [hpow3, map_add, map_add, map_add, ← smul_eq_C_mul, map_smul, ← smul_eq_C_mul, map_smul,
      hL1, smul_eq_mul, smul_eq_mul]
  rw [relaxedArea3_def, ← hL_exp]
  exact mul_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (pow_nonneg hw 3) (by positivity [P.densityPos e, P.lenPos e]))) hL3

/-- Nonnegativity of `relaxedArea3` for any `IsMatrixMomentFeasible r (P.framePolyG wBar) L` with
`3 ≤ r` (or `2 ≤ r` when all `K3` vanish). -/
theorem relaxedArea3_nonneg_of_momentFeasible [Fintype Elem] [Fintype Ls] [Fintype Lfv]
    [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
    {r : ℕ} (hr : 3 ≤ r ∨ ((∀ j e, P.staticK3 j e = 0) ∧ (∀ j e, P.vibK3 j e = 0) ∧ 2 ≤ r))
    {wBar : ℝ} (hw : 0 ≤ wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L) (e : Elem) :
    0 ≤ P.relaxedArea3 wBar L e := by
  have hr2 : 2 ≤ r := by rcases hr with hr3 | ⟨_, _, hr2⟩ <;> omega
  exact P.relaxedArea3_nonneg hr2 hw hL.1 hL.2.1
    (P.box_sq_add_one_nonneg_of_momentFeasible hr hL e)

/-- Converse inertia for degree 2: for `1 ≤ r` and `0 < wBar`, `relaxedArea2 = 0` implies
`relaxedArea1 = 0`. -/
theorem relaxedArea1_eq_zero_of_relaxedArea2_eq_zero [Finite Elem] {r : ℕ} (hr1 : 1 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) {e : Elem}
    (h2_zero : P.relaxedArea2 wBar L e = 0) :
    P.relaxedArea1 wBar L e = 0 := by
  have hc2 : 0 < (1 / 4 : ℝ) * (wBar ^ 2 / (P.density e * P.len e) ^ 2) := by
    positivity [hw, P.densityPos e, P.lenPos e]
  rw [relaxedArea2_def] at h2_zero
  have h2_sum : L (X e ^ 2) + 2 * L (X e) + 1 = 0 :=
    (mul_eq_zero.mp h2_zero).resolve_left hc2.ne'
  have hXp1_sq : L ((X e + 1) ^ 2) = 0 := by
    have hsq : (X e + 1 : MvPolynomial Elem ℝ) ^ 2 = X e ^ 2 + C 2 * X e + 1 := by
      simp only [map_ofNat]; ring
    rw [hsq, map_add, map_add, ← smul_eq_C_mul, map_smul, hL1, smul_eq_mul]
    exact h2_sum
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 - 2 * t * (L (X e) + 1) := fun t ↦ by
    have hdeg : (C t - (X e + 1) : MvPolynomial Elem ℝ).totalDegree ≤ r := by
      rw [sub_eq_add_neg]
      refine ((totalDegree_add _ _).trans (max_le (by simp) ?_)).trans hr1
      rw [show -(X e + 1 : MvPolynomial Elem ℝ) = (-1 : ℝ) • (X e + 1) by rw [neg_one_smul]]
      exact (totalDegree_smul_le _ _).trans
        ((totalDegree_add _ _).trans (max_le (totalDegree_X e).le (by simp)))
    have hnn := (posSemidef_momentMatrix_iff.mp hM) _ (isBoundedDegreeSOS_sq hdeg)
    have hsq : (C t - (X e + 1) : MvPolynomial Elem ℝ) ^ 2 =
        C (t ^ 2) - C (2 * t) * (X e + 1) + (X e + 1) ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hsq, map_add, map_sub, ← mul_one (C (t ^ 2)), ← smul_eq_C_mul, map_smul, hL1,
      ← smul_eq_C_mul, map_smul, hXp1_sq, smul_eq_mul, smul_eq_mul, mul_one, add_zero,
      map_add, hL1] at hnn
    exact hnn
  have hLXp1 : L (X e) + 1 = 0 := by
    by_contra hne
    have hbad := hquad ((L (X e) + 1) / 2)
    have hval : ((L (X e) + 1) / 2) ^ 2 - 2 * ((L (X e) + 1) / 2) * (L (X e) + 1) =
        -(3 / 4 : ℝ) * (L (X e) + 1) ^ 2 := by ring
    have hpos : 0 < (L (X e) + 1) ^ 2 := sq_pos_of_ne_zero hne
    linarith
  rw [relaxedArea1_def, hLXp1, mul_zero]

/-- Converse inertia for degree 3: for `2 ≤ r`, `0 < wBar`, and
`0 ≤ L ((X e + 1) ^ 2 * (1 - X e ^ 2))`, `relaxedArea3 = 0` implies both `relaxedArea1 = 0`
and `relaxedArea2 = 0`. -/
theorem relaxedArea_eq_zero_of_relaxedArea3_eq_zero [Finite Elem] {r : ℕ} (hr2 : 2 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) {e : Elem}
    (hbox : 0 ≤ L ((X e + 1) ^ 2 * (1 - X e ^ 2)))
    (h3_zero : P.relaxedArea3 wBar L e = 0) :
    P.relaxedArea1 wBar L e = 0 ∧ P.relaxedArea2 wBar L e = 0 := by
  have hc3 : 0 < (1 / 8 : ℝ) * (wBar ^ 3 / (P.density e * P.len e) ^ 3) := by
    positivity [hw, P.densityPos e, P.lenPos e]
  rw [relaxedArea3_def] at h3_zero
  have h3_sum : L (X e ^ 3) + 3 * L (X e ^ 2) + 3 * L (X e) + 1 = 0 :=
    (mul_eq_zero.mp h3_zero).resolve_left hc3.ne'
  have hL3 : L ((X e + 1) ^ 3) = 0 := by
    have hpow3 : (X e + 1 : MvPolynomial Elem ℝ) ^ 3 =
        X e ^ 3 + C 3 * X e ^ 2 + C 3 * X e + 1 := by
      simp only [map_ofNat]; ring
    rw [hpow3, map_add, map_add, map_add, ← smul_eq_C_mul, map_smul, ← smul_eq_C_mul, map_smul,
      hL1, smul_eq_mul, smul_eq_mul]
    exact h3_sum
  have h4 : 0 ≤ L (((X e + 1) ^ 2) ^ 2) := by
    refine (posSemidef_momentMatrix_iff.mp hM) _ (isBoundedDegreeSOS_sq ?_)
    have h1 : (X e + 1 : MvPolynomial Elem ℝ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (totalDegree_X e).le (by simp))
    exact ((totalDegree_pow _ 2).trans (by omega)).trans hr2
  have hid : (2 : MvPolynomial Elem ℝ) * (X e + 1) ^ 3 =
      (X e + 1) ^ 2 * (1 - X e ^ 2) + ((X e + 1) ^ 2) ^ 2 := by ring
  have hL4_zero : L (((X e + 1) ^ 2) ^ 2) = 0 := by
    have h2 : L ((2 : MvPolynomial Elem ℝ) * (X e + 1) ^ 3) =
        L ((X e + 1) ^ 2 * (1 - X e ^ 2) + ((X e + 1) ^ 2) ^ 2) := congrArg L hid
    rw [show (2 : MvPolynomial Elem ℝ) = C (2 : ℝ) from (map_ofNat C 2).symm,
      ← smul_eq_C_mul, map_smul, smul_eq_mul, hL3, mul_zero, map_add] at h2
    linarith
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 - 2 * t * L ((X e + 1) ^ 2) := fun t ↦ by
    have hdeg : (C t - (X e + 1) ^ 2 : MvPolynomial Elem ℝ).totalDegree ≤ r := by
      rw [sub_eq_add_neg]
      refine ((totalDegree_add _ _).trans (max_le (by simp) ?_)).trans hr2
      rw [show -((X e + 1) ^ 2 : MvPolynomial Elem ℝ) = (-1 : ℝ) • (X e + 1) ^ 2 by
        rw [neg_one_smul]]
      refine (totalDegree_smul_le _ _).trans ((totalDegree_pow _ 2).trans ?_)
      have h1 : (X e + 1 : MvPolynomial Elem ℝ).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (totalDegree_X e).le (by simp))
      omega
    have hnn := (posSemidef_momentMatrix_iff.mp hM) _ (isBoundedDegreeSOS_sq hdeg)
    have hsq : (C t - (X e + 1) ^ 2 : MvPolynomial Elem ℝ) ^ 2 =
        C (t ^ 2) - C (2 * t) * (X e + 1) ^ 2 + ((X e + 1) ^ 2) ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]; ring
    rw [hsq, map_add, map_sub, ← mul_one (C (t ^ 2)), ← smul_eq_C_mul, map_smul, hL1,
      ← smul_eq_C_mul, map_smul, hL4_zero, smul_eq_mul, smul_eq_mul, mul_one, add_zero] at hnn
    exact hnn
  have hXp1_sq : L ((X e + 1) ^ 2) = 0 := by
    by_contra hne
    have hbad := hquad (L ((X e + 1) ^ 2) / 2)
    have hval : (L ((X e + 1) ^ 2) / 2) ^ 2 - 2 * (L ((X e + 1) ^ 2) / 2) * L ((X e + 1) ^ 2) =
        -(3 / 4 : ℝ) * L ((X e + 1) ^ 2) ^ 2 := by ring
    have hpos : 0 < L ((X e + 1) ^ 2) ^ 2 := sq_pos_of_ne_zero hne
    linarith
  have h2_zero : P.relaxedArea2 wBar L e = 0 := by
    have hsq : (X e + 1 : MvPolynomial Elem ℝ) ^ 2 = X e ^ 2 + C 2 * X e + 1 := by
      simp only [map_ofNat]; ring
    rw [hsq, map_add, map_add, ← smul_eq_C_mul, map_smul, hL1, smul_eq_mul] at hXp1_sq
    rw [relaxedArea2_def, hXp1_sq, mul_zero]
  exact ⟨P.relaxedArea1_eq_zero_of_relaxedArea2_eq_zero (by omega) hw hL1 hM h2_zero, h2_zero⟩

end DegreeBoundsAndInertia

/-! ### Lifted Kernel/Range Relations and Admissibility -/

section LiftedSpansAndAdmissibility

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  (P : FrameProblem Elem Ls Lfv DofS DofV)

private lemma range_le_of_ker_le_isHermitian {n : Type*} [Fintype n]
    {K M : Matrix n n ℝ} (hK : K.IsHermitian) (hM : M.IsHermitian)
    (hker : LinearMap.ker K.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    LinearMap.range M.mulVecLin ≤ LinearMap.range K.mulVecLin := by
  classical
  have hkerE :
      LinearMap.ker (Matrix.toEuclideanLin K) ≤ LinearMap.ker (Matrix.toEuclideanLin M) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hv' : v.ofLp ∈ LinearMap.ker K.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero] using congrArg WithLp.ofLp hv
    have hMv := hker hv'
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hMv
    exact (WithLp.ofLp_injective 2)
      (by simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero] using hMv)
  have hrangeE :
      LinearMap.range (Matrix.toEuclideanLin M) ≤ LinearMap.range (Matrix.toEuclideanLin K) := by
    rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hK).adjoint_eq, ← LinearMap.orthogonal_ker,
      ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).adjoint_eq, ← LinearMap.orthogonal_ker]
    exact Submodule.orthogonal_le hkerE
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hrangeE ⟨WithLp.toLp 2 x, rfl⟩
  exact ⟨z.ofLp, by
    simpa only [Matrix.mulVecLin_apply, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hz⟩

private lemma liftedStiffness_isHermitian [Fintype Elem] {n : Type*}
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) (a1 a2 a3 : Elem → ℝ) :
    (liftedStiffness K1 K2 K3 a1 a2 a3).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext p q
  simp only [liftedStiffness_def, Matrix.transpose_apply, Matrix.sum_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl; intro e _
  have s1 := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (hK1 e).isHermitian) p) q
  have s2 := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (hK2 e).isHermitian) p) q
  have s3 := congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp (hK3 e).isHermitian) p) q
  simp only [Matrix.transpose_apply] at s1 s2 s3
  rw [s1, s2, s3]

/-- Kernel inclusion `Ker(K(a1)) ⊆ Ker(liftedStiffness)`: holds whenever `2 ≤ r` (or all `K3 e = 0`
with `1 ≤ r`), without requiring nonnegativity of `relaxedArea3`. -/
theorem ker_polyStiffness_le_ker_liftedStiffness [Fintype Elem] {n : Type*} [Fintype n]
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 ≤ r ∨ ∀ e, K3 e = 0)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) (hbox : ∀ e, 0 ≤ L (1 - X e ^ 2)) :
    LinearMap.ker (polyStiffness K1 K2 K3 (P.relaxedArea1 wBar L)).mulVecLin ≤
      LinearMap.ker (liftedStiffness K1 K2 K3
        (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L)).mulVecLin := by
  let a1 := P.relaxedArea1 wBar L
  let a2 := P.relaxedArea2 wBar L
  let a3 := P.relaxedArea3 wBar L
  have ha1 : ∀ e, 0 ≤ a1 e := fun e ↦ P.relaxedArea1_nonneg hr1 hw.le hL1 hM (hbox e)
  have h1 := posSemidef_hatStiffTerm hK1 1 ha1
  have h2 := posSemidef_hatStiffTerm hK2 2 ha1
  have h3 := posSemidef_hatStiffTerm hK3 3 ha1
  intro v hv
  rw [polyStiffness_eq_hatStiff_add, (h1.add h2).ker_add_eq_inf h3, h1.ker_add_eq_inf h2] at hv
  rcases hv with ⟨⟨hv1, hv2⟩, hv3⟩
  have h1q : ∑ e : Elem, a1 e * dotProduct v ((K1 e).mulVec v) = 0 := by
    have hq := (h1.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hv1
    simpa only [hatStiffTerm_def, pow_one, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul] using hq
  have h2q : ∑ e : Elem, a1 e ^ 2 * dotProduct v ((K2 e).mulVec v) = 0 := by
    have hq := (h2.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hv2
    simpa only [hatStiffTerm_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul] using hq
  have h3q : ∑ e : Elem, a1 e ^ 3 * dotProduct v ((K3 e).mulVec v) = 0 := by
    have hq := (h3.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hv3
    simpa only [hatStiffTerm_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul] using hq
  have h1_zero : ∀ e ∈ (Finset.univ : Finset Elem), a1 e * dotProduct v ((K1 e).mulVec v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (ha1 e) (by simpa only [star_trivial] using (hK1 e).dotProduct_mulVec_nonneg v)).mp
      h1q
  have h2_zero : ∀ e ∈ (Finset.univ : Finset Elem),
      a1 e ^ 2 * dotProduct v ((K2 e).mulVec v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (sq_nonneg (a1 e))
        (by simpa only [star_trivial] using (hK2 e).dotProduct_mulVec_nonneg v)).mp h2q
  have h3_zero : ∀ e ∈ (Finset.univ : Finset Elem),
      a1 e ^ 3 * dotProduct v ((K3 e).mulVec v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
      mul_nonneg (pow_nonneg (ha1 e) 3)
        (by simpa only [star_trivial] using (hK3 e).dotProduct_mulVec_nonneg v)).mp h3q
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, liftedStiffness_def, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec]
  by_cases ha1_0 : a1 e = 0
  · obtain ⟨ha2_0, ha3_imp⟩ :=
      P.relaxedArea_eq_zero_of_relaxedArea1_eq_zero hr1 hw hL1 hM (hbox e) ha1_0
    have ha1_eq : P.relaxedArea1 wBar L e = 0 := ha1_0
    have ht3 : P.relaxedArea3 wBar L e • (K3 e).mulVec v = 0 := by
      rcases hr2 with hr2 | hK3_0
      · rw [ha3_imp hr2, zero_smul]
      · simp [hK3_0 e]
    rw [ha1_eq, ha2_0, zero_smul, zero_smul, ht3, add_zero, add_zero]
  · have hk1 : (K1 e).mulVec v = 0 := LinearMap.mem_ker.mp
      (((hK1 e).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr
        ((mul_eq_zero.mp (h1_zero e (Finset.mem_univ e))).resolve_left ha1_0))
    have hk2 : (K2 e).mulVec v = 0 := LinearMap.mem_ker.mp
      (((hK2 e).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr
        ((mul_eq_zero.mp (h2_zero e (Finset.mem_univ e))).resolve_left (pow_ne_zero 2 ha1_0)))
    have hk3 : (K3 e).mulVec v = 0 := LinearMap.mem_ker.mp
      (((hK3 e).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr
        ((mul_eq_zero.mp (h3_zero e (Finset.mem_univ e))).resolve_left (pow_ne_zero 3 ha1_0)))
    rw [hk1, hk2, hk3, smul_zero, smul_zero, smul_zero, add_zero, add_zero]

/-- Range inclusion `Im(liftedStiffness) ⊆ Im(K(a1))` for `2 ≤ r` (or `1 ≤ r` when all `K3 = 0`).
-/
theorem range_liftedStiffness_le_range_polyStiffness [Fintype Elem] {n : Type*} [Fintype n]
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 ≤ r ∨ ∀ e, K3 e = 0)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) (hbox : ∀ e, 0 ≤ L (1 - X e ^ 2)) :
    LinearMap.range (liftedStiffness K1 K2 K3
        (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L)).mulVecLin ≤
      LinearMap.range (polyStiffness K1 K2 K3 (P.relaxedArea1 wBar L)).mulVecLin := by
  have ha1 : ∀ e, 0 ≤ P.relaxedArea1 wBar L e :=
    fun e ↦ P.relaxedArea1_nonneg hr1 hw.le hL1 hM (hbox e)
  exact range_le_of_ker_le_isHermitian (posSemidef_polyStiffness hK1 hK2 hK3 ha1).isHermitian
    (liftedStiffness_isHermitian hK1 hK2 hK3 _ _ _)
    (P.ker_polyStiffness_le_ker_liftedStiffness hK1 hK2 hK3 hr1 hr2 hw hL1 hM hbox)

/-- Full range equality `\label{eq:spans}` when all three lifted coefficients are nonnegative and
satisfy converse inertia (`2 ≤ r` with `0 ≤ L ((X e + 1) ^ 2 * (1 - X e ^ 2))`, or `1 ≤ r` when
all `K3 e = 0`). -/
theorem range_liftedStiffness_eq_range_polyStiffness [Fintype Elem] {n : Type*} [Fintype n]
    {K1 K2 K3 : Elem → Matrix n n ℝ}
    (hK1 : ∀ e, (K1 e).PosSemidef) (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {r : ℕ} (hr1 : 1 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) (hbox : ∀ e, 0 ≤ L (1 - X e ^ 2))
    (hr3 : (2 ≤ r ∧ ∀ e, 0 ≤ L ((X e + 1) ^ 2 * (1 - X e ^ 2))) ∨ ∀ e, K3 e = 0) :
    LinearMap.range (liftedStiffness K1 K2 K3
        (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L)).mulVecLin =
      LinearMap.range (polyStiffness K1 K2 K3 (P.relaxedArea1 wBar L)).mulVecLin := by
  have hr2 : 2 ≤ r ∨ ∀ e, K3 e = 0 := by
    rcases hr3 with ⟨hr2, _⟩ | h0
    · exact Or.inl hr2
    · exact Or.inr h0
  refine le_antisymm
    (P.range_liftedStiffness_le_range_polyStiffness hK1 hK2 hK3 hr1 hr2 hw hL1 hM hbox) ?_
  let a1 := P.relaxedArea1 wBar L
  let a2 := P.relaxedArea2 wBar L
  let a3 := P.relaxedArea3 wBar L
  have ha1 : ∀ e, 0 ≤ a1 e := fun e ↦ P.relaxedArea1_nonneg hr1 hw.le hL1 hM (hbox e)
  have ha2 : ∀ e, 0 ≤ a2 e := fun e ↦ P.relaxedArea2_nonneg hr1 wBar hL1 hM e
  have hK_herm := (posSemidef_polyStiffness hK1 hK2 hK3 ha1).isHermitian
  have hL_herm := liftedStiffness_isHermitian hK1 hK2 hK3 a1 a2 a3
  refine range_le_of_ker_le_isHermitian hL_herm hK_herm fun v hv ↦ ?_
  have hL_psd : (liftedStiffness K1 K2 K3 a1 a2 a3).PosSemidef := by
    rw [liftedStiffness_def]
    refine Finset.sum_induction _ (fun M : Matrix n n ℝ ↦ M.PosSemidef)
      (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun e _ ↦ ?_
    have ht1 := (hK1 e).smul (ha1 e)
    have ht2 := (hK2 e).smul (ha2 e)
    have ht3 : (a3 e • K3 e).PosSemidef := by
      rcases hr3 with ⟨hr2', hbox3⟩ | hK3_0
      · exact (hK3 e).smul (P.relaxedArea3_nonneg hr2' hw.le hL1 hM (hbox3 e))
      · simp [hK3_0 e, Matrix.PosSemidef.zero]
    exact (ht1.add ht2).add ht3
  have hv_q := (hL_psd.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hv
  have hsum_q : ∑ e : Elem, (a1 e * dotProduct v ((K1 e).mulVec v) +
      a2 e * dotProduct v ((K2 e).mulVec v) + a3 e * dotProduct v ((K3 e).mulVec v)) = 0 := by
    simpa only [liftedStiffness_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hv_q
  have hterm_nn : ∀ e ∈ (Finset.univ : Finset Elem),
      0 ≤ a1 e * dotProduct v ((K1 e).mulVec v) +
        a2 e * dotProduct v ((K2 e).mulVec v) + a3 e * dotProduct v ((K3 e).mulVec v) := by
    intro e _
    have hq1 := mul_nonneg (ha1 e)
      (by simpa only [star_trivial] using (hK1 e).dotProduct_mulVec_nonneg v)
    have hq2 := mul_nonneg (ha2 e)
      (by simpa only [star_trivial] using (hK2 e).dotProduct_mulVec_nonneg v)
    have hq3 : 0 ≤ a3 e * dotProduct v ((K3 e).mulVec v) := by
      rcases hr3 with ⟨hr2', hbox3⟩ | hK3_0
      · exact mul_nonneg (P.relaxedArea3_nonneg hr2' hw.le hL1 hM (hbox3 e))
          (by simpa only [star_trivial] using (hK3 e).dotProduct_mulVec_nonneg v)
      · simp [hK3_0 e]
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_q
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, polyStiffness_def, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have he := hall e (Finset.mem_univ e)
  have hq1_nn := mul_nonneg (ha1 e)
    (by simpa only [star_trivial] using (hK1 e).dotProduct_mulVec_nonneg v)
  have hq2_nn := mul_nonneg (ha2 e)
    (by simpa only [star_trivial] using (hK2 e).dotProduct_mulVec_nonneg v)
  have hq3_nn : 0 ≤ a3 e * dotProduct v ((K3 e).mulVec v) := by
    rcases hr3 with ⟨hr2', hbox3⟩ | hK3_0
    · exact mul_nonneg (P.relaxedArea3_nonneg hr2' hw.le hL1 hM (hbox3 e))
        (by simpa only [star_trivial] using (hK3 e).dotProduct_mulVec_nonneg v)
    · simp [hK3_0 e]
  have hz1 : a1 e * dotProduct v ((K1 e).mulVec v) = 0 := by linarith
  have hz2 : a2 e * dotProduct v ((K2 e).mulVec v) = 0 := by linarith
  have hz3 : a3 e * dotProduct v ((K3 e).mulVec v) = 0 := by linarith
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec]
  have ht1 : a1 e • (K1 e).mulVec v = 0 := by
    rcases mul_eq_zero.mp hz1 with h0 | hq
    · rw [h0, zero_smul]
    · have hk : (K1 e).mulVec v = 0 :=
        LinearMap.mem_ker.mp (((hK1 e).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hq)
      rw [hk, smul_zero]
  have ht2 : a1 e ^ 2 • (K2 e).mulVec v = 0 := by
    rcases mul_eq_zero.mp hz2 with h0 | hq
    · have h0' : P.relaxedArea2 wBar L e = 0 := h0
      have ha1_0 : a1 e = 0 :=
        P.relaxedArea1_eq_zero_of_relaxedArea2_eq_zero hr1 hw hL1 hM h0'
      rw [ha1_0, sq, zero_mul, zero_smul]
    · have hk : (K2 e).mulVec v = 0 :=
        LinearMap.mem_ker.mp (((hK2 e).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hq)
      rw [hk, smul_zero]
  have ht3 : a1 e ^ 3 • (K3 e).mulVec v = 0 := by
    rcases hr3 with ⟨hr2', hbox3⟩ | hK3_0
    · rcases mul_eq_zero.mp hz3 with h0 | hq
      · have h0' : P.relaxedArea3 wBar L e = 0 := h0
        have ha1_0 : a1 e = 0 :=
          (P.relaxedArea_eq_zero_of_relaxedArea3_eq_zero hr2' hw hL1 hM (hbox3 e) h0').1
        rw [ha1_0, zero_pow (by norm_num), zero_smul]
      · have hk : (K3 e).mulVec v = 0 :=
          LinearMap.mem_ker.mp (((hK3 e).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hq)
        rw [hk, smul_zero]
    · simp [hK3_0 e]
  rw [ht1, ht2, ht3, add_zero, add_zero]

private lemma lifted_bending_ker_zero [Fintype Elem] {n : Type*} [Fintype n]
    {K2 K3 : Elem → Matrix n n ℝ} (hK2 : ∀ e, (K2 e).PosSemidef)
    (hK3 : ∀ e, (K3 e).PosSemidef) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : 2 ≤ r ∨ ∀ e, K3 e = 0)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ} (hL1 : L 1 = 1)
    (hM : (momentMatrix r L).PosSemidef) (hbox : ∀ e, 0 ≤ L (1 - X e ^ 2)) {w : n → ℝ}
    (hwK : w ∈ LinearMap.ker (hatStiffTerm K2 2 (P.relaxedArea1 wBar L) +
      hatStiffTerm K3 3 (P.relaxedArea1 wBar L)).mulVecLin) :
    (∑ e : Elem, P.relaxedArea2 wBar L e • K2 e).mulVec w = 0 ∧
      (∑ e : Elem, P.relaxedArea3 wBar L e • K3 e).mulVec w = 0 := by
  let a1 := P.relaxedArea1 wBar L
  have ha1 : ∀ e, 0 ≤ a1 e := fun e ↦ P.relaxedArea1_nonneg hr1 hw.le hL1 hM (hbox e)
  have h2 := posSemidef_hatStiffTerm hK2 2 ha1
  have h3 := posSemidef_hatStiffTerm hK3 3 ha1
  rw [h2.ker_add_eq_inf h3] at hwK
  have h2q : ∑ e : Elem, a1 e ^ 2 * dotProduct w ((K2 e).mulVec w) = 0 := by
    have hq := (h2.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hwK.1
    simpa only [hatStiffTerm_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul] using hq
  have h3q : ∑ e : Elem, a1 e ^ 3 * dotProduct w ((K3 e).mulVec w) = 0 := by
    have hq := (h3.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mp hwK.2
    simpa only [hatStiffTerm_def, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul] using hq
  have h2_zero := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_nonneg (sq_nonneg (a1 e))
    (by simpa only [star_trivial] using (hK2 e).dotProduct_mulVec_nonneg w)).mp h2q
  have h3_zero := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_nonneg (pow_nonneg (ha1 e) 3)
    (by simpa only [star_trivial] using (hK3 e).dotProduct_mulVec_nonneg w)).mp h3q
  refine ⟨?_, ?_⟩
  · rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Matrix.smul_mulVec]
    by_cases ha1_0 : a1 e = 0
    · rw [(P.relaxedArea_eq_zero_of_relaxedArea1_eq_zero hr1 hw hL1 hM (hbox e) ha1_0).1,
        zero_smul]
    · have hk2 : (K2 e).mulVec w = 0 := LinearMap.mem_ker.mp
        (((hK2 e).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr
          ((mul_eq_zero.mp (h2_zero e (Finset.mem_univ e))).resolve_left (pow_ne_zero 2 ha1_0)))
      rw [hk2, smul_zero]
  · rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Matrix.smul_mulVec]
    by_cases ha1_0 : a1 e = 0
    · rcases hr2 with hr2 | hK3_0
      · rw [(P.relaxedArea_eq_zero_of_relaxedArea1_eq_zero hr1 hw hL1 hM (hbox e) ha1_0).2 hr2,
          zero_smul]
      · simp [hK3_0 e]
    · have hk3 : (K3 e).mulVec w = 0 := LinearMap.mem_ker.mp
        (((hK3 e).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr
          ((mul_eq_zero.mp (h3_zero e (Finset.mem_univ e))).resolve_left (pow_ne_zero 3 ha1_0)))
      rw [hk3, smul_zero]

section WithFiniteLoadcases

variable [Fintype Elem] [Fintype Ls] [Fintype Lfv] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]

/-- Condition `\label{eq:rel_cond1}` and kernel nullification from `fv_relaxed_posSemidef`:
for `w ∈ Ker(hatK2(a1) + hatK3(a1))`, we have
`0 ≤ P.lambdaBar j * wᵀ M0 w ≤ wᵀ (hatK1(a1) - λ_j hatM1(a1)) w`, and any `w` achieving equality
`≤ 0` vanishes identically under both `hatK1(a1) - λ_j hatM1(a1)` and `M0`. -/
theorem rel_cond1_of_momentFeasible {r : ℕ} (hr1 : 1 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L)
    (j : Lfv) (hr2 : 2 ≤ r ∨ ∀ e, P.vibK3 j e = 0) {w : DofV j → ℝ}
    (hwK : w ∈ LinearMap.ker (hatStiffTerm (P.vibK2 j) 2 (P.relaxedArea1 wBar L) +
      hatStiffTerm (P.vibK3 j) 3 (P.relaxedArea1 wBar L)).mulVecLin) :
    P.lambdaBar j * dotProduct w ((P.mass0 j).mulVec w) ≤
      dotProduct w ((hatStiffTerm (P.vibK1 j) 1 (P.relaxedArea1 wBar L) -
        P.lambdaBar j • hatMass1 (P.mass1 j) (P.relaxedArea1 wBar L)).mulVec w) ∧
    (dotProduct w ((hatStiffTerm (P.vibK1 j) 1 (P.relaxedArea1 wBar L) -
        P.lambdaBar j • hatMass1 (P.mass1 j) (P.relaxedArea1 wBar L)).mulVec w) ≤ 0 →
      (hatStiffTerm (P.vibK1 j) 1 (P.relaxedArea1 wBar L) -
        P.lambdaBar j • hatMass1 (P.mass1 j) (P.relaxedArea1 wBar L)).mulVec w = 0 ∧
        (P.mass0 j).mulVec w = 0) := by
  let a1 := P.relaxedArea1 wBar L
  let a2 := P.relaxedArea2 wBar L
  let a3 := P.relaxedArea3 wBar L
  let B := liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a1 a2 a3 -
    P.lambdaBar j • P.vibM j a1
  have hB_psd : B.PosSemidef := P.fv_relaxed_posSemidef_of_momentFeasible hL j
  have hbox : ∀ e, 0 ≤ L (1 - X e ^ 2) := P.box_nonneg_of_momentFeasible hL
  obtain ⟨hw2, hw3⟩ := P.lifted_bending_ker_zero (P.vibK2PSD j) (P.vibK3PSD j) hr1 hr2 hw
    hL.1 hL.2.1 hbox hwK
  have hB_vec : B.mulVec w =
      (hatStiffTerm (P.vibK1 j) 1 a1 - P.lambdaBar j • hatMass1 (P.mass1 j) a1).mulVec w -
        P.lambdaBar j • (P.mass0 j).mulVec w := by
    have hL_eq : liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a1 a2 a3 =
        hatStiffTerm (P.vibK1 j) 1 a1 + (∑ e : Elem, a2 e • P.vibK2 j e) +
          (∑ e : Elem, a3 e • P.vibK3 j e) := by
      rw [liftedStiffness_def, hatStiffTerm_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp_rw [pow_one]
    have hM_eq : P.vibM j a1 = P.mass0 j + hatMass1 (P.mass1 j) a1 := by
      rw [vibM_def, affineMass_def, hatMass1_def]
    have hL_sum : (liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a1 a2 a3).mulVec w =
        (hatStiffTerm (P.vibK1 j) 1 a1).mulVec w := by
      rw [hL_eq, Matrix.add_mulVec, Matrix.add_mulVec, hw2, hw3, add_zero, add_zero]
    rw [show B = liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a1 a2 a3 -
          P.lambdaBar j • P.vibM j a1 from rfl,
      Matrix.sub_mulVec, Matrix.smul_mulVec, hL_sum, hM_eq, Matrix.add_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hB_q : dotProduct w (B.mulVec w) =
      dotProduct w ((hatStiffTerm (P.vibK1 j) 1 a1 -
        P.lambdaBar j • hatMass1 (P.mass1 j) a1).mulVec w) -
        P.lambdaBar j * dotProduct w ((P.mass0 j).mulVec w) := by
    rw [hB_vec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hB_nn : 0 ≤ dotProduct w (B.mulVec w) := by
    simpa only [star_trivial] using hB_psd.dotProduct_mulVec_nonneg w
  refine ⟨by linarith, fun hle ↦ ?_⟩
  have hm0_nn : 0 ≤ dotProduct w ((P.mass0 j).mulVec w) := by
    simpa only [star_trivial] using (P.mass0PSD j).dotProduct_mulVec_nonneg w
  have hm0_mul_nn : 0 ≤ P.lambdaBar j * dotProduct w ((P.mass0 j).mulVec w) :=
    mul_nonneg (P.lambdaBarPos j).le hm0_nn
  have hB0 : dotProduct w (B.mulVec w) = 0 := by linarith
  have hm0_0 : dotProduct w ((P.mass0 j).mulVec w) = 0 := by
    have : P.lambdaBar j * dotProduct w ((P.mass0 j).mulVec w) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (P.lambdaBarPos j).ne'
  have hBw_vec : B.mulVec w = 0 :=
    LinearMap.mem_ker.mp ((hB_psd.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hB0)
  have hM0w_vec : (P.mass0 j).mulVec w = 0 :=
    LinearMap.mem_ker.mp (((P.mass0PSD j).mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr hm0_0)
  rw [hBw_vec, hM0w_vec, smul_zero, sub_zero] at hB_vec
  exact ⟨hB_vec.symm, hM0w_vec⟩

/-- Dynamic admissibility of first-order relaxed areas:
`Im(M_j(a1)) ⊆ Im(K_j(a1))` for `1 ≤ r` and `2 ≤ r ∨ ∀ e, P.vibK3 j e = 0`. -/
theorem range_vibM_le_vibK_of_momentFeasible {r : ℕ} (hr1 : 1 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L)
    (j : Lfv) (hr2 : 2 ≤ r ∨ ∀ e, P.vibK3 j e = 0) :
    LinearMap.range (P.vibM j (P.relaxedArea1 wBar L)).mulVecLin ≤
      LinearMap.range (P.vibK j (P.relaxedArea1 wBar L)).mulVecLin := by
  let a1 := P.relaxedArea1 wBar L
  let a2 := P.relaxedArea2 wBar L
  let a3 := P.relaxedArea3 wBar L
  have hbox : ∀ e, 0 ≤ L (1 - X e ^ 2) := P.box_nonneg_of_momentFeasible hL
  have ha1 : ∀ e, 0 ≤ a1 e := fun e ↦ P.relaxedArea1_nonneg hr1 hw.le hL.1 hL.2.1 (hbox e)
  have hB_psd := P.fv_relaxed_posSemidef_of_momentFeasible hL j
  have hM_psd := P.posSemidef_vibM j ha1
  have hL_psd : (liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a1 a2 a3).PosSemidef := by
    have hEq : liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a1 a2 a3 =
        (liftedStiffness (P.vibK1 j) (P.vibK2 j) (P.vibK3 j) a1 a2 a3 -
          P.lambdaBar j • P.vibM j a1) + P.lambdaBar j • P.vibM j a1 := by abel
    rw [hEq]
    exact hB_psd.add (hM_psd.smul (P.lambdaBarPos j).le)
  have h1 := (Matrix.PosSemidef.range_le_iff_exists_pos_sub_posSemidef hL_psd hM_psd).mpr
    ⟨P.lambdaBar j, P.lambdaBarPos j, hB_psd⟩
  have h2 := P.range_liftedStiffness_le_range_polyStiffness (P.vibK1PSD j) (P.vibK2PSD j)
    (P.vibK3PSD j) hr1 hr2 hw hL.1 hL.2.1 hbox
  exact h1.trans h2

/-- Static admissibility of first-order relaxed areas: `f_j ∈ Im(K_j(a1))` for `1 ≤ r` and
`2 ≤ r ∨ ∀ e, P.staticK3 j e = 0`. -/
theorem force_mem_range_staticK_of_momentFeasible {r : ℕ} (hr1 : 1 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L)
    (j : Ls) (hr2 : 2 ≤ r ∨ ∀ e, P.staticK3 j e = 0) :
    P.force j ∈ LinearMap.range (P.staticK j (P.relaxedArea1 wBar L)).mulVecLin := by
  have hbox : ∀ e, 0 ≤ L (1 - X e ^ 2) := P.box_nonneg_of_momentFeasible hL
  have hst := P.static_relaxed_posSemidef_of_momentFeasible hL j
  have hL_herm := liftedStiffness_isHermitian (P.staticK1PSD j) (P.staticK2PSD j)
    (P.staticK3PSD j) (P.relaxedArea1 wBar L) (P.relaxedArea2 wBar L) (P.relaxedArea3 wBar L)
  have hf_lifted := mem_range_of_complianceBlock_posSemidef hL_herm hst
  exact P.range_liftedStiffness_le_range_polyStiffness (P.staticK1PSD j) (P.staticK2PSD j)
    (P.staticK3PSD j) hr1 hr2 hw hL.1 hL.2.1 hbox hf_lifted

end WithFiniteLoadcases

end LiftedSpansAndAdmissibility

/-! ### Feasible Upper Bounds and `ε`-Optimality -/

section UpperBoundsAndEpsOptimality

variable {Elem Ls Lfv : Type*} {DofS : Ls → Type*} {DofV : Lfv → Type*}
  [Fintype Elem] [Fintype Ls] [Fintype Lfv] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)]
  (P : FrameProblem Elem Ls Lfv DofS DofV)

private lemma continuous_quadForm_local {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    Continuous (fun v : n → ℝ ↦ dotProduct v (A.mulVec v)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  refine (continuous_apply i).mul (continuous_finsetSum _ fun j _ ↦ ?_)
  exact continuous_const.mul (continuous_apply j)

/-- **Proposition `\label{th:ub}`**: for any order-`r` feasible moment functional `L` with
`1 ≤ r` and `2 ≤ r ∨ ∀ e, P.vibK3 j e = 0`, the relaxed areas `a1 := P.relaxedArea1 wBar L`
admit a positive scaling `δ₀ > 0` such that `(P.vibK j (δ • a1) - λ_j P.vibM j (δ • a1)).PosSemidef`
for all `δ ≥ δ₀`. -/
theorem exists_scaling_fv_of_momentFeasible {r : ℕ} (hr1 : 1 ≤ r)
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L)
    (j : Lfv) (hr2 : 2 ≤ r ∨ ∀ e, P.vibK3 j e = 0) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀,
      (P.vibK j (fun e ↦ δ * P.relaxedArea1 wBar L e) -
        P.lambdaBar j • P.vibM j (fun e ↦ δ * P.relaxedArea1 wBar L e)).PosSemidef := by
  classical
  let a1 := P.relaxedArea1 wBar L
  have hbox : ∀ e, 0 ≤ L (1 - X e ^ 2) := P.box_nonneg_of_momentFeasible hL
  have ha1 : ∀ e, 0 ≤ a1 e := fun e ↦ P.relaxedArea1_nonneg hr1 hw.le hL.1 hL.2.1 (hbox e)
  let K1 := P.vibK1 j
  let K2 := P.vibK2 j
  let K3 := P.vibK3 j
  let M0 := P.mass0 j
  let M1 := P.mass1 j
  let lam := P.lambdaBar j
  let hatK1 := hatStiffTerm K1 1 a1
  let hatK2 := hatStiffTerm K2 2 a1
  let hatK3 := hatStiffTerm K3 3 a1
  let hatM1 := hatMass1 M1 a1
  have hhatK2 := posSemidef_hatStiffTerm (P.vibK2PSD j) 2 ha1
  have hhatK3 := posSemidef_hatStiffTerm (P.vibK3PSD j) 3 ha1
  let A : Matrix (DofV j) (DofV j) ℝ := hatK1 - lam • hatM1
  let B : Matrix (DofV j) (DofV j) ℝ := hatK2 + hatK3
  have hB_psd : B.PosSemidef := hhatK2.add hhatK3
  let W₀ : Submodule ℝ (DofV j → ℝ) :=
    LinearMap.ker B.mulVecLin ⊓ LinearMap.ker A.mulVecLin ⊓ LinearMap.ker M0.mulVecLin
  let toEuc := (WithLp.linearEquiv 2 ℝ (DofV j → ℝ)).symm.toLinearMap
  let fromEuc := (WithLp.linearEquiv 2 ℝ (DofV j → ℝ)).toLinearMap
  let W₀E : Submodule ℝ (EuclideanSpace ℝ (DofV j)) := Submodule.map toEuc W₀
  let UE : Submodule ℝ (EuclideanSpace ℝ (DofV j)) := W₀Eᗮ
  let U : Submodule ℝ (DofV j → ℝ) := Submodule.map fromEuc UE
  have hU_disj : ∀ u : DofV j → ℝ, u ∈ U → u ∈ W₀ → u = 0 := fun u huU huW ↦ by
    rcases huU with ⟨uE, huE, rfl⟩
    have huE_mem : uE ∈ W₀E := ⟨fromEuc uE, huW, rfl⟩
    have huE_0 : uE = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ uE).mp huE uE huE_mem)
    simp [fromEuc, huE_0]
  have hsplit : ∀ v : DofV j → ℝ, ∃ u ∈ U, ∃ w₀ ∈ W₀, v = u + w₀ := fun v ↦ by
    obtain ⟨w₀E, hw₀E, uE, huE, hsumE⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := W₀E) (toEuc v)
    obtain ⟨w₀, hw₀W, hw₀_eq⟩ := Submodule.mem_map.mp hw₀E
    refine ⟨fromEuc uE, ⟨uE, huE, rfl⟩, w₀, hw₀W, ?_⟩
    have hfun : v = fromEuc (toEuc v) := rfl
    rw [hfun, hsumE, map_add, ← hw₀_eq]
    dsimp only [fromEuc, toEuc]
    exact add_comm _ _
  have hW₀_ker : ∀ w₀ ∈ W₀, ∀ δ : ℝ,
      (P.vibK j (fun e ↦ δ * a1 e) - lam • P.vibM j (fun e ↦ δ * a1 e)).mulVec w₀ = 0 := by
    intro w₀ ⟨⟨hwB, hwA⟩, hwM0⟩ δ
    rw [hhatK2.ker_add_eq_inf hhatK3] at hwB
    have hK2w : hatK2.mulVec w₀ = 0 := LinearMap.mem_ker.mp hwB.1
    have hK3w : hatK3.mulVec w₀ = 0 := LinearMap.mem_ker.mp hwB.2
    have hAw : A.mulVec w₀ = 0 := LinearMap.mem_ker.mp hwA
    have hM0w : M0.mulVec w₀ = 0 := LinearMap.mem_ker.mp hwM0
    rw [vibK_def, vibM_def, polyStiffness_smul_eq_hatStiff, affineMass_smul_eq_hatMass]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hK2w, hK3w, hM0w, smul_zero, smul_zero, add_zero, add_zero, zero_add]
    rw [smul_comm lam δ, ← smul_sub, ← Matrix.smul_mulVec, ← Matrix.sub_mulVec]
    change δ • A.mulVec w₀ = 0
    rw [hAw, smul_zero]
  let fA : (DofV j → ℝ) → ℝ := fun v ↦ dotProduct v (A.mulVec v)
  let fB : (DofV j → ℝ) → ℝ := fun v ↦ dotProduct v (B.mulVec v)
  let fM0 : (DofV j → ℝ) → ℝ := fun v ↦ dotProduct v (M0.mulVec v)
  let S : Set (DofV j → ℝ) := Metric.sphere (0 : DofV j → ℝ) 1 ∩ (U : Set (DofV j → ℝ))
  have hS_comp : IsCompact S :=
    (isCompact_sphere (0 : DofV j → ℝ) 1).inter_right U.isClosed_of_finiteDimensional
  have hunit_imp : ∀ δ₀ : ℝ, 1 ≤ δ₀ →
      (∀ δ ≥ δ₀, ∀ u ∈ S,
        0 ≤ fA u + δ * fB u - δ⁻¹ * (max lam 0 * fM0 u)) →
      ∀ δ ≥ δ₀, (P.vibK j (fun e ↦ δ * a1 e) - lam • P.vibM j (fun e ↦ δ * a1 e)).PosSemidef := by
    intro δ₀ hδ₀ hS δ hδ
    have hδ1 : 1 ≤ δ := hδ₀.trans hδ
    have hδ_pos : 0 < δ := zero_lt_one.trans_le hδ1
    have hHerm : (P.vibK j (fun e ↦ δ * a1 e) - lam • P.vibM j (fun e ↦ δ * a1 e)).IsHermitian :=
      (P.posSemidef_vibK j (fun e ↦ mul_nonneg hδ_pos.le (ha1 e))).isHermitian.sub
        ((P.posSemidef_vibM j (fun e ↦ mul_nonneg hδ_pos.le (ha1 e))).isHermitian.smul
          (IsSelfAdjoint.all lam))
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
    rw [star_trivial]
    obtain ⟨u, huU, w₀, hw₀W, rfl⟩ := hsplit v
    let D := P.vibK j (fun e ↦ δ * a1 e) - lam • P.vibM j (fun e ↦ δ * a1 e)
    have hDw₀ : D.mulVec w₀ = 0 := hW₀_ker w₀ hw₀W δ
    have hw₀Du : dotProduct w₀ (D.mulVec u) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.isHermitian_iff_isSymm.mp hHerm, hDw₀, zero_dotProduct]
    have hv_eq : dotProduct (u + w₀) (D.mulVec (u + w₀)) = dotProduct u (D.mulVec u) := by
      rw [Matrix.mulVec_add, hDw₀, add_zero, add_dotProduct, hw₀Du, add_zero]
    rw [hv_eq]
    have hquad_u : dotProduct u (D.mulVec u) =
        δ * fA u + δ ^ 2 * dotProduct u (hatK2.mulVec u) +
          δ ^ 3 * dotProduct u (hatK3.mulVec u) - lam * fM0 u := by
      dsimp only [D]
      rw [vibK_def, vibM_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, dotProduct_polyStiffness_smul,
        dotProduct_affineMass_smul]
      simp only [fA, A, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, fM0]
      ring
    rw [hquad_u]
    by_cases hu0 : u = 0
    · subst hu0; simp [fA, fM0]
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let uHat : DofV j → ℝ := ‖u‖⁻¹ • u
      have huHat_S : uHat ∈ S := by
        refine ⟨mem_sphere_zero_iff_norm.mpr ?_, Submodule.smul_mem _ _ huU⟩
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
      have hscale : ∀ Q : Matrix (DofV j) (DofV j) ℝ,
          dotProduct u (Q.mulVec u) = ‖u‖ ^ 2 * dotProduct uHat (Q.mulVec uHat) := fun Q ↦ by
        simp only [uHat, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        field_simp [hnorm_pos.ne']
      have hS_u := hS δ hδ uHat huHat_S
      have h3_nn : 0 ≤ dotProduct uHat (hatK3.mulVec uHat) := by
        simpa only [star_trivial] using hhatK3.dotProduct_mulVec_nonneg uHat
      have hsq : δ ≤ δ ^ 2 := by nlinarith
      have hB_bound : δ * fB uHat ≤
          δ * dotProduct uHat (hatK2.mulVec uHat) +
            δ ^ 2 * dotProduct uHat (hatK3.mulVec uHat) := by
        have hB_eq : fB uHat =
            dotProduct uHat (hatK2.mulVec uHat) + dotProduct uHat (hatK3.mulVec uHat) := by
          simp only [fB, B, Matrix.add_mulVec, dotProduct_add]
        rw [hB_eq]
        nlinarith
      have hm0_nn : 0 ≤ fM0 uHat := by
        simpa only [fM0, star_trivial] using (P.mass0PSD j).dotProduct_mulVec_nonneg uHat
      have hlam_bound : lam * fM0 uHat ≤ max lam 0 * fM0 uHat :=
        mul_le_mul_of_nonneg_right (le_max_left lam 0) hm0_nn
      have hcomb : 0 ≤ fA uHat + δ * dotProduct uHat (hatK2.mulVec uHat) +
          δ ^ 2 * dotProduct uHat (hatK3.mulVec uHat) - δ⁻¹ * (lam * fM0 uHat) := by
        have := mul_le_mul_of_nonneg_left hlam_bound (inv_nonneg.mpr hδ_pos.le)
        linarith
      have hrew_prod : δ * fA u + δ ^ 2 * dotProduct u (hatK2.mulVec u) +
            δ ^ 3 * dotProduct u (hatK3.mulVec u) - lam * fM0 u =
          ‖u‖ ^ 2 * (δ * (fA uHat + δ * dotProduct uHat (hatK2.mulVec uHat) +
            δ ^ 2 * dotProduct uHat (hatK3.mulVec uHat) - δ⁻¹ * (lam * fM0 uHat))) := by
        rw [show fA u = dotProduct u (A.mulVec u) from rfl, hscale A, hscale hatK2, hscale hatK3,
          show fM0 u = dotProduct u (M0.mulVec u) from rfl, hscale M0]
        simp only [fA, fM0]
        rw [mul_sub, ← mul_assoc δ (δ⁻¹), mul_inv_cancel₀ hδ_pos.ne', one_mul]
        ring
      rw [hrew_prod]
      exact mul_nonneg (sq_nonneg ‖u‖) (mul_nonneg hδ_pos.le hcomb)
  by_cases hS_ne : S.Nonempty
  · obtain ⟨uM0, _, hmaxM0⟩ :=
      hS_comp.exists_isMaxOn hS_ne (continuous_quadForm_local M0).continuousOn
    obtain ⟨uAmin, _, hminA⟩ :=
      hS_comp.exists_isMinOn hS_ne (continuous_quadForm_local A).continuousOn
    let CM : ℝ := max (max lam 0 * fM0 uM0) 0
    have hCM_bound : ∀ u ∈ S, max lam 0 * fM0 u ≤ CM := fun u hu ↦
      (mul_le_mul_of_nonneg_left (hmaxM0 hu) (le_max_right lam 0)).trans (le_max_left _ _)
    let CA : ℝ := max (-fA uAmin) 0
    have hCA_bound : ∀ u ∈ S, -CA ≤ fA u := fun u hu ↦ by
      have : -fA uAmin ≤ CA := le_max_left _ _
      linarith [show fA uAmin ≤ fA u from hminA hu]
    let Z : Set (DofV j → ℝ) := S ∩ fB ⁻¹' {0}
    have hZ_comp : IsCompact Z :=
      hS_comp.inter_right (isClosed_singleton.preimage (continuous_quadForm_local B))
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Z, 2 * ε ≤ fA u := by
      by_cases hZ_ne : Z.Nonempty
      · obtain ⟨uZ, huZ, hminZ⟩ :=
          hZ_comp.exists_isMinOn hZ_ne (continuous_quadForm_local A).continuousOn
        have huZ_S : uZ ∈ S := huZ.1
        have huZ_ne : uZ ≠ 0 := fun h0 ↦ by
          have hs := mem_sphere_zero_iff_norm.mp huZ_S.1
          rw [h0, norm_zero] at hs
          linarith
        have huZ_B : uZ ∈ LinearMap.ker B.mulVecLin :=
          (hB_psd.mem_ker_mulVecLin_iff_dotProduct_eq_zero).mpr huZ.2
        have huZ_pos : 0 < fA uZ := by
          by_contra hle
          obtain ⟨hAw, hMw⟩ := (P.rel_cond1_of_momentFeasible hr1 hw hL j hr2 huZ_B).2
            (not_lt.mp hle)
          exact huZ_ne (hU_disj uZ huZ_S.2
            ⟨⟨huZ_B, LinearMap.mem_ker.mpr hAw⟩, LinearMap.mem_ker.mpr hMw⟩)
        refine ⟨fA uZ / 2, half_pos huZ_pos, fun u hu ↦ ?_⟩
        linarith [show fA uZ ≤ fA u from hminZ hu]
      · exact ⟨1, zero_lt_one, fun u hu ↦ False.elim (hZ_ne ⟨u, hu⟩)⟩
    obtain ⟨ε, hε_pos, hε_Z⟩ := hε_ex
    let Sbad : Set (DofV j → ℝ) := S ∩ fA ⁻¹' Set.Iic ε
    have hSbad_comp : IsCompact Sbad :=
      hS_comp.inter_right (isClosed_Iic.preimage (continuous_quadForm_local A))
    have hδbad_ex : ∃ δbad : ℝ, 1 ≤ δbad ∧ ∀ δ ≥ δbad, ∀ u ∈ Sbad,
        0 ≤ fA u + δ * fB u - δ⁻¹ * (max lam 0 * fM0 u) := by
      by_cases hbad_ne : Sbad.Nonempty
      · obtain ⟨uB, huB, hminB⟩ :=
          hSbad_comp.exists_isMinOn hbad_ne (continuous_quadForm_local B).continuousOn
        have huB_B_nn : 0 ≤ fB uB := by
          simpa only [fB, star_trivial] using hB_psd.dotProduct_mulVec_nonneg uB
        have huB_not_Z : uB ∉ Z := fun hZ ↦ by
          have hle : fA uB ≤ ε := huB.2
          have hge : 2 * ε ≤ fA uB := hε_Z uB hZ
          linarith
        have huB_B_pos : 0 < fB uB :=
          lt_of_le_of_ne huB_B_nn fun h0 ↦ huB_not_Z ⟨huB.1, h0.symm⟩
        let δbad : ℝ := max 1 ((CA + CM) / fB uB + 1)
        refine ⟨δbad, le_max_left _ _, fun δ hδ u hu ↦ ?_⟩
        have hδ1 : 1 ≤ δ := (le_max_left _ _).trans hδ
        have hδ_pos : 0 < δ := zero_lt_one.trans_le hδ1
        have hδ_le_inv : δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hδ1
        have hm0_le : max lam 0 * fM0 u ≤ CM := hCM_bound u hu.1
        have hm0_nn : 0 ≤ max lam 0 * fM0 u := mul_nonneg (le_max_right lam 0)
          (by simpa only [fM0, star_trivial] using (P.mass0PSD j).dotProduct_mulVec_nonneg u)
        have hinv_CM : δ⁻¹ * (max lam 0 * fM0 u) ≤ CM := by nlinarith
        have hfB_ge : fB uB ≤ fB u := hminB hu
        have hδ_CA_CM : CA + CM ≤ δ * fB uB := by
          have hdiv : (CA + CM) / fB uB ≤ δ :=
            le_trans (by linarith) ((le_max_right 1 ((CA + CM) / fB uB + 1)).trans hδ)
          exact (div_le_iff₀ huB_B_pos).mp hdiv
        have hδB : CA + CM ≤ δ * fB u := hδ_CA_CM.trans (mul_le_mul_of_nonneg_left hfB_ge hδ_pos.le)
        linarith [hCA_bound u hu.1]
      · exact ⟨1, le_rfl, fun _ _ u hu ↦ False.elim (hbad_ne ⟨u, hu⟩)⟩
    obtain ⟨δbad, hδbad1, hδbad⟩ := hδbad_ex
    let δ₀ : ℝ := max δbad (CM / ε + 1)
    have hδ₀1 : 1 ≤ δ₀ := hδbad1.trans (le_max_left _ _)
    refine ⟨δ₀, zero_lt_one.trans_le hδ₀1, hunit_imp δ₀ hδ₀1 fun δ hδ u hu ↦ ?_⟩
    by_cases hu_bad : u ∈ Sbad
    · exact hδbad δ ((le_max_left _ _).trans hδ) u hu_bad
    · have hA_gt : ε < fA u := by
        by_contra hle
        exact hu_bad ⟨hu, not_lt.mp hle⟩
      have hfB_nn : 0 ≤ fB u := by
        simpa only [fB, star_trivial] using hB_psd.dotProduct_mulVec_nonneg u
      have hδ_pos : 0 < δ := zero_lt_one.trans_le (hδ₀1.trans hδ)
      have hCM_le : max lam 0 * fM0 u ≤ CM := hCM_bound u hu
      have hδ_CM : CM ≤ δ * ε := by
        have hdiv : CM / ε ≤ δ := le_trans (by linarith) ((le_max_right δbad _).trans hδ)
        exact (div_le_iff₀ hε_pos).mp hdiv
      have hinv_le : δ⁻¹ * (max lam 0 * fM0 u) ≤ ε :=
        (mul_le_mul_of_nonneg_left hCM_le (inv_nonneg.mpr hδ_pos.le)).trans
          ((inv_mul_le_iff₀ hδ_pos).mpr hδ_CM)
      nlinarith
  · refine ⟨1, zero_lt_one, hunit_imp 1 le_rfl fun _ _ u hu ↦ False.elim (hS_ne ⟨u, hu⟩)⟩

private lemma one_le_fold_max_ub {α : Type*} (s : Finset α) (f : α → ℝ) :
    (1 : ℝ) ≤ s.fold max 1 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

private lemma le_fold_max_mem_ub {α : Type*} {s : Finset α} (f : α → ℝ) {a : α} (ha : a ∈ s) :
    f a ≤ s.fold max 1 f := by
  classical
  induction s using Finset.induction_on with
  | empty => cases ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact (ih has).trans (le_max_right _ _)

/-- **Proposition `\label{prop:feasibleub}`**: for any order-`r` feasible moment functional `L`
with `1 ≤ r` and `2 ≤ r ∨ ((∀ j e, P.staticK3 j e = 0) ∧ (∀ j e, P.vibK3 j e = 0))`, the
first-order relaxed areas `a1 := P.relaxedArea1 wBar L` yield feasible lower-level and original
SDP upper-bound designs `δ • a1` for all sufficiently large `δ`, and `{δ | P.IsLowerFeasible a1 δ}`
has nonempty interior. -/
theorem exists_scaling_feasible_of_momentFeasible {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : 2 ≤ r ∨ ((∀ j e, P.staticK3 j e = 0) ∧ (∀ j e, P.vibK3 j e = 0)))
    {wBar : ℝ} (hw : 0 < wBar) {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL : IsMatrixMomentFeasible r (P.framePolyG wBar) L) :
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀,
      P.IsLowerFeasible (P.relaxedArea1 wBar L) δ ∧
        P.IsSdpFeasible (fun e ↦ δ * P.relaxedArea1 wBar L e)) ∧
    (interior {δ : ℝ | P.IsLowerFeasible (P.relaxedArea1 wBar L) δ}).Nonempty := by
  let a1 := P.relaxedArea1 wBar L
  have hbox : ∀ e, 0 ≤ L (1 - X e ^ 2) := P.box_nonneg_of_momentFeasible hL
  have ha1 : ∀ e, 0 ≤ a1 e := fun e ↦ P.relaxedArea1_nonneg hr1 hw.le hL.1 hL.2.1 (hbox e)
  have hsc_c : ∀ j : Ls, ∃ δc : ℝ, 0 < δc ∧ ∀ δ ≥ δc,
      (P.staticBlock j (fun e ↦ δ * a1 e)).PosSemidef := fun j ↦ by
    have hrS : 2 ≤ r ∨ ∀ e, P.staticK3 j e = 0 := hr2.imp_right fun h ↦ h.1 j
    exact exists_pos_scaling_compliance_of_mem_range (P.staticK1PSD j) (P.staticK2PSD j)
      (P.staticK3PSD j) ha1 (P.cBarPos j)
      (P.force_mem_range_staticK_of_momentFeasible hr1 hw hL j hrS)
  have hsc_fv : ∀ j : Lfv, ∃ δv : ℝ, 0 < δv ∧ ∀ δ ≥ δv,
      (P.vibK j (fun e ↦ δ * a1 e) - P.lambdaBar j • P.vibM j (fun e ↦ δ * a1 e)).PosSemidef :=
    fun j ↦ by
      have hrV : 2 ≤ r ∨ ∀ e, P.vibK3 j e = 0 := hr2.imp_right fun h ↦ h.2 j
      exact P.exists_scaling_fv_of_momentFeasible hr1 hw hL j hrV
  choose δc _ hδc_blk using hsc_c
  choose δv _ hδv_psd using hsc_fv
  let scMax : ℝ := Finset.univ.fold max 1 δc
  let fvMax : ℝ := Finset.univ.fold max 1 δv
  let δM : ℝ := max scMax fvMax
  have hsc_le : ∀ j : Ls, δc j ≤ scMax := fun j ↦ le_fold_max_mem_ub δc (Finset.mem_univ j)
  have hfv_le : ∀ j : Lfv, δv j ≤ fvMax := fun j ↦ le_fold_max_mem_ub δv (Finset.mem_univ j)
  have hδM_pos : 0 < δM :=
    lt_of_lt_of_le zero_lt_one ((one_le_fold_max_ub Finset.univ δc).trans (le_max_left _ _))
  have hlow_ge : ∀ δ ≥ δM, P.IsLowerFeasible a1 δ := fun δ hδ ↦ by
    have hδ_pos : 0 < δ := hδM_pos.trans_le hδ
    refine ⟨hδ_pos.le, fun j ↦ hδc_blk j δ ?_, fun j ↦ hδv_psd j δ ?_⟩
    · exact (hsc_le j).trans ((le_max_left scMax fvMax).trans hδ)
    · exact (hfv_le j).trans ((le_max_right scMax fvMax).trans hδ)
  have hsub : Set.Ioi δM ⊆ {δ : ℝ | P.IsLowerFeasible a1 δ} := fun δ hδ ↦ hlow_ge δ hδ.le
  refine ⟨⟨δM + 1, by positivity, fun δ hδ ↦ ?_⟩, ⟨δM + 1, ?_⟩⟩
  · have hlow := hlow_ge δ (by linarith)
    exact ⟨hlow, ((P.bilevel_feasible_iff ha1).mpr hlow).2⟩
  · exact isOpen_Ioi.subset_interior_iff.mpr hsub (by simp)

omit [Fintype Ls] [Fintype Lfv] [∀ j, Fintype (DofS j)] [∀ j, Fintype (DofV j)] in
/-- **Proposition at L759 (sufficient condition for global `ε`-optimality)**: if `L 1 = 1`,
`L (scaledWeightPoly Elem wBar) ≤ P.sdpOptVal` (e.g. for an optimal relaxation functional), and
`δStar • P.relaxedArea1 wBar L` is feasible for `\label{eq:opt}`, then
`P.weight (δStar • a1) - P.sdpOptVal ≤ (δStar - 1) * (wBar / 2 * (n_e + ∑ e, L (X e)))`;
hence `(δStar - 1) * (wBar / 2 * (n_e + ∑ e, L (X e))) ≤ eps` certifies global
`eps`-optimality. -/
theorem eps_optimal_of_relaxation_scaling {wBar : ℝ} {L : MvPolynomial Elem ℝ →ₗ[ℝ] ℝ}
    (hL1 : L 1 = 1) (hL_lb : L (scaledWeightPoly Elem wBar) ≤ P.sdpOptVal)
    {δStar eps : ℝ} (hfeas : P.IsSdpFeasible (fun e ↦ δStar * P.relaxedArea1 wBar L e))
    (hgap : (δStar - 1) * (wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, L (X e))) ≤ eps) :
    P.sdpOptVal ≤ P.weight (fun e ↦ δStar * P.relaxedArea1 wBar L e) ∧
      P.weight (fun e ↦ δStar * P.relaxedArea1 wBar L e) - P.sdpOptVal ≤ eps := by
  have hbdd : BddBelow {w : ℝ | ∃ a : Elem → ℝ, P.IsSdpFeasible a ∧ w = P.weight a} :=
    ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact P.weight_nonneg ha.1⟩
  have hopt_le : P.sdpOptVal ≤ P.weight (fun e ↦ δStar * P.relaxedArea1 wBar L e) :=
    csInf_le hbdd ⟨fun e ↦ δStar * P.relaxedArea1 wBar L e, hfeas, rfl⟩
  have hw_eq : P.weight (P.relaxedArea1 wBar L) =
      wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, L (X e)) := by
    rw [P.weight_relaxedArea1_eq wBar L hL1, scaledWeightPoly_def, ← smul_eq_C_mul, map_smul,
      map_add, ← mul_one (C (Fintype.card Elem : ℝ)), ← smul_eq_C_mul, map_smul, hL1, map_sum,
      smul_eq_mul, smul_eq_mul, mul_one]
  have hdiff : P.weight (fun e ↦ δStar * P.relaxedArea1 wBar L e) - L (scaledWeightPoly Elem wBar) =
      (δStar - 1) * (wBar / 2 * ((Fintype.card Elem : ℝ) + ∑ e : Elem, L (X e))) := by
    rw [P.weight_smul, ← P.weight_relaxedArea1_eq wBar L hL1, hw_eq]
    ring
  exact ⟨hopt_le, by linarith⟩

end UpperBoundsAndEpsOptimality

/-! ### Joint Non-Vacuity Witness on `sampleTwoElemFrame` -/

section SampleUBWitness

/-- Joint non-vacuity witness on `sampleTwoElemFrame` for `\label{th:ub}` and
`\label{prop:feasibleub}`: evaluating at `sampleTwoElemFrame.unscaleVar 3 ![2, 1]` yields an
order-2 feasible moment functional with `relaxedArea1 = ![2, 1]` and nonempty lower-level
interior. -/
theorem sampleTwoElemFrame_momentUB_witness :
    let wBar : ℝ := 3
    let a_s : Fin 2 → ℝ := sampleTwoElemFrame.unscaleVar wBar ![2, 1]
    let L : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      (aeval a_s : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] ℝ).toLinearMap
    IsMatrixMomentFeasible 2 (sampleTwoElemFrame.framePolyG wBar) L ∧
      sampleTwoElemFrame.relaxedArea1 wBar L = ![2, 1] ∧
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≥ δ₀,
        sampleTwoElemFrame.IsLowerFeasible (sampleTwoElemFrame.relaxedArea1 wBar L) δ ∧
          sampleTwoElemFrame.IsSdpFeasible
            (fun e ↦ δ * sampleTwoElemFrame.relaxedArea1 wBar L e)) ∧
      (interior {δ : ℝ |
        sampleTwoElemFrame.IsLowerFeasible
          (sampleTwoElemFrame.relaxedArea1 wBar L) δ}).Nonempty := by
  intro wBar a_s L
  obtain ⟨_, hsdp, hw3⟩ := sampleTwoElemFrame_feasible
  have hw0 : sampleTwoElemFrame.weight ![2, 1] ≤ wBar := hw3.le
  have hscaled := sampleTwoElemFrame.isScaledOptFeasible_unscaleVar_of_sdpFeasible (wBar := wBar)
    (by norm_num) hsdp hw0
  have hG := (sampleTwoElemFrame.posSemidef_framePolyG_eval_iff wBar a_s).mpr hscaled
  have hL : IsMatrixMomentFeasible 2 (sampleTwoElemFrame.framePolyG wBar) L :=
    isMatrixMomentFeasible_eval 2 hG
  have ha1 : sampleTwoElemFrame.relaxedArea1 wBar L = ![2, 1] := by
    ext e
    rw [FrameProblem.relaxedArea1_def]
    simp only [L, AlgHom.toLinearMap_apply, aeval_eq_eval, eval_X]
    have hs := congrFun
      (sampleTwoElemFrame.scaleVar_unscaleVar (wBar := wBar) (by norm_num) ![2, 1]) e
    simpa only [FrameProblem.scaleVar_def] using hs
  obtain ⟨hscale, hint⟩ := sampleTwoElemFrame.exists_scaling_feasible_of_momentFeasible (r := 2)
    (by norm_num) (Or.inl le_rfl) (by norm_num) hL
  exact ⟨hL, ha1, hscale, hint⟩

end SampleUBWitness

end FrameProblem

end Papers.arxiv_2405_08894
