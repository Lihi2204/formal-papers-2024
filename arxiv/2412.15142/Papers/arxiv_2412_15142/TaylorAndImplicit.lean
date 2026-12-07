module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.TaylorExplicit

/-!
# Optimal 3s4p Families, Order Barrier, and Implicit SSP Methods (Sections 3.2–3.3)

Formalization of the remainder of Section 3.2 and all of Section 3.3 of `arXiv:2412.15142v1`
under standard Lean axioms.

## Main declarations

- Optimal 3-stage 4th-order families and order barrier (`p ≤ 6`, Section 3.2):
  `method3s4pLarge`, `method3s4pLarge_isExplicit`, `method3s4pLarge_isOrderFour`,
  `method3s4pLarge_satisfiesTSMatrixConds`, `method3s4pSmall`, `method3s4pSmall_isExplicit`,
  `method3s4pSmall_isOrderFour`, `method3s4pSmall_satisfiesTSMatrixConds`,
  `not_hasBSeriesOrder_seven_of_ts`.
- Section 3.3 negative derivative separation, Theorem 4, Remark 3, and implicit SSP methods:
  `cube_satisfiesImplicitNegDeriv`, `not_satisfiesExplicitNegDeriv_cube`,
  `implicitMDRK_unconditional_ssp`, `not_isOrderTwo_of_nonneg_implicitMDRK`, `implicit2p`,
  `implicit2p_isValidCoeffs`, `implicit2p_isOrderTwo`, `implicit3p`,
  `implicit3p_isValidCoeffs`, `implicit3p_isOrderThree`, `implicit5s4p`,
  `implicit5s4p_rVec_eq`, `implicit5s4p_isValidCoeffs`, `maxOrderFourResidual`,
  `isOrderFour_iff_maxOrderFourResidual_eq_zero`, `implicit5s4p_maxOrderFourResidual_lt`,
  `ImplicitMDRKMethod.exists_isStageSolution_linear`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`):
  - Section 3.2: optimal 3s4p families (`method3s4pLarge`,
    `method3s4pSmall`), Theorem 3 (`not_hasBSeriesOrder_seven_of_ts`).
  - Section 3.3: Remark 2 (`cube_satisfiesImplicitNegDeriv`,
    `not_satisfiesExplicitNegDeriv_cube`), Theorem 4 (lines 1024–1036:
    `implicitMDRK_unconditional_ssp`), Remark 3 (`not_isOrderTwo_of_nonneg_implicitMDRK`),
    and implicit orders 2–4 methods (`implicit2p`, `implicit3p`, `implicit5s4p`).

## Formalization Notes

- **Section 3.2, Theorem 3 (`SSP_MDRKreview.tex`, lines 861–864)**: Theorem 3 (citing
  Grant, Gottlieb, and Seal (2019)) is stated in the theorem display for methods of form Eq. (8)
  without explicitly writing the section's standing explicitness restriction. Without
  `M.IsExplicit`, the order-7 barrier fails: `implicit7Order7TSWitness`
  (`not_ts_order_barrier_without_explicit` in `TaylorOrderBarrierCounterexample`) is a 7-stage
  implicit `MDRKMethod 7` satisfying both `HasBSeriesOrder 7` and
  `SatisfiesTSMatrixConds _ 1 (1 / 1000000)`. Requiring `M.IsExplicit` in
  `not_hasBSeriesOrder_seven_of_ts` matches Section 3.2's explicit context and Grant, Gottlieb,
  and Seal (2019).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

/-! ### Part 1: Optimal `3s4p` Families and Order Barrier (`p ≤ 6`) -/

section Optimal3s4pAndBarrier

/-- Optimal 3-stage 4th-order method for `κ ≥ 1` (`r = 1`, lines 822–830). -/
noncomputable def method3s4pLarge : MDRKMethod 3 where
  A := !![0, 0, 0; 1, 0, 0; (14 / 27 : ℝ), (4 / 27 : ℝ), 0]
  Adot := !![0, 0, 0; (1 / 2 : ℝ), 0, 0; (2 / 27 : ℝ), 0, 0]
  b := ![(17 / 48 : ℝ), (4 / 48 : ℝ), (27 / 48 : ℝ)]
  bdot := ![(1 / 24 : ℝ), 0, 0]

theorem method3s4pLarge_isExplicit : method3s4pLarge.IsExplicit :=
  MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [method3s4pLarge]

theorem method3s4pLarge_isOrderFour : method3s4pLarge.IsOrderFour := by
  have hc : method3s4pLarge.c = ![0, 1, (18 / 27 : ℝ)] := by
    ext i
    fin_cases i
    · simp [MDRKMethod.c_apply, Fin.sum_univ_three, method3s4pLarge]
    · simp [MDRKMethod.c_apply, Fin.sum_univ_three, method3s4pLarge]
    · simp [MDRKMethod.c_apply, Fin.sum_univ_three, method3s4pLarge]; norm_num
  have hcd : method3s4pLarge.cdot = ![0, (1 / 2 : ℝ), (2 / 27 : ℝ)] := by
    ext i; fin_cases i <;> simp [MDRKMethod.cdot_apply, Fin.sum_univ_three, method3s4pLarge]
  rw [MDRKMethod.isOrderFour_iff, MDRKMethod.isOrderThree_iff, MDRKMethod.isOrderTwo_iff,
    MDRKMethod.isOrderOne_iff, hc, hcd]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, method3s4pLarge] <;> norm_num

private lemma method3s4pLarge_augS_entries :
    method3s4pLarge.augS =
      !![0, 0, 0, 0; 1, 0, 0, 0; (14 / 27 : ℝ), (4 / 27 : ℝ), 0, 0;
         (17 / 48 : ℝ), (4 / 48 : ℝ), (27 / 48 : ℝ), 0] ∧
    method3s4pLarge.augSdot =
      !![0, 0, 0, 0; (1 / 2 : ℝ), 0, 0, 0; (2 / 27 : ℝ), 0, 0, 0; (1 / 24 : ℝ), 0, 0, 0] := by
  constructor <;> ext i j <;> (try rw [MDRKMethod.augS_def]) <;>
    (try rw [MDRKMethod.augSdot_def]) <;> fin_cases i <;> fin_cases j <;> rfl

/-- `method3s4pLarge` satisfies Theorem 2 (`SatisfiesTSMatrixConds`) with `r = 1` for `κ ≥ 1`. -/
theorem method3s4pLarge_satisfiesTSMatrixConds {κ : ℝ} (hκ : 1 ≤ κ) :
    SatisfiesTSMatrixConds method3s4pLarge κ 1 := by
  have hκpos : 0 < κ := by linarith
  have hκne : κ ≠ 0 := hκpos.ne'
  obtain ⟨hS_mat, hSd_mat⟩ := method3s4pLarge_augS_entries
  let L := (1 : ℝ) • method3s4pLarge.augS +
    ((2 * (1 : ℝ) ^ 2 / κ ^ 2) * (1 - κ)) • method3s4pLarge.augSdot
  have hL_str : L.IsStrictlyLower := Matrix.isStrictlyLower_iff.mpr fun i j hij ↦ by
    obtain ⟨hS, hSd⟩ := method3s4pLarge.augS_eq_zero_of_le method3s4pLarge_isExplicit hij
    simp [L, hS, hSd]
  let T0 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       (-1 + 1 / κ - 1 / κ ^ 2 : ℝ), 1, 0, 0;
       (-10 / 27 : ℝ), (-4 / 27 : ℝ), 1, 0;
       (-1 / 16 : ℝ), 0, (-9 / 16 : ℝ), 1]
  let P0 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, 0, 0;
       (1 - 1 / κ : ℝ), 0, 0, 0;
       (10 / 27 : ℝ), (4 / 27 : ℝ), 0, 0;
       (1 / 16 : ℝ), 0, (9 / 16 : ℝ), 0]
  let Q0 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![0, 0, 0, 0;
       (1 / κ ^ 2 : ℝ), 0, 0, 0;
       0, 0, 0, 0;
       0, 0, 0, 0]
  have hT_eq : (1 + L)⁻¹ = T0 := by
    have hcancel := one_add_inv_mul_cancel hL_str
    have h1 : (1 + L) * T0 = 1 := by
      dsimp [L]; rw [hS_mat, hSd_mat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [-mul_eq_zero, -div_eq_zero_iff, T0, Matrix.mul_apply, Fin.sum_univ_four] <;>
        field_simp <;> ring
    calc (1 + L)⁻¹ = (1 + L)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 + L)⁻¹ * ((1 + L) * T0) := by rw [h1]
      _ = ((1 + L)⁻¹ * (1 + L)) * T0 := (Matrix.mul_assoc _ _ _).symm
      _ = T0 := by rw [hcancel.1, Matrix.one_mul]
  have hT_rew : (1 + (1 : ℝ) • method3s4pLarge.augS +
      ((2 * (1 : ℝ) ^ 2 / κ ^ 2) * (1 - κ)) • method3s4pLarge.augSdot)⁻¹ = T0 := by
    simpa [L, add_assoc] using hT_eq
  have hP0 :
      (1 : ℝ) • (T0 * (method3s4pLarge.augS - (2 * (1 : ℝ) / κ) • method3s4pLarge.augSdot)) =
        P0 := by
    rw [hS_mat, hSd_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_zero, -div_eq_zero_iff, T0, P0] <;> field_simp <;> ring
  have hQ0 : (2 * (1 : ℝ) ^ 2 / κ ^ 2) • (T0 * method3s4pLarge.augSdot) = Q0 := by
    rw [hSd_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_zero, -div_eq_zero_iff, T0, Q0] <;> ring
  have ht1 : (κ ^ 2)⁻¹ ≤ κ⁻¹ := by
    rw [← one_div, ← one_div]
    exact div_le_div_of_nonneg_left (by norm_num) hκpos (by nlinarith)
  have hp10 : κ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hκ
  have hq10 : 0 ≤ κ ^ 2 := sq_nonneg κ
  rw [satisfiesTSMatrixConds_iff]
  refine ⟨hκpos, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · simpa only [add_assoc] using method3s4pLarge.isUnit_one_add_augS_add_augSdot
      method3s4pLarge_isExplicit 1 ((2 * (1 : ℝ) ^ 2 / κ ^ 2) * (1 - κ))
  · intro i
    rw [hT_rew]
    fin_cases i <;> simp [T0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith
  · intro i j
    rw [hT_rew, hP0]
    fin_cases i <;> fin_cases j <;> simp [P0] <;> linarith
  · intro i j
    rw [hT_rew, hQ0]
    fin_cases i <;> fin_cases j <;> simp [Q0]
    linarith

/-- Optimal 3-stage 4th-order family for `0 < κ ≤ 1` (`r = 2 κ / (κ + 1)`, lines 833–854). -/
noncomputable def method3s4pSmall (κ : ℝ) : MDRKMethod 3 where
  A := !![0, 0, 0;
          (κ + 1) / 2, 0, 0;
          ((κ + 1) * (-κ ^ 3 - 2 * κ ^ 2 + 14 * κ + 3)) / (2 * (κ + 2) ^ 3),
            ((κ + 1) * (κ - 3) ^ 2) / (2 * (κ + 2) ^ 3), 0]
  Adot := !![0, 0, 0;
             (κ + 1) ^ 2 / 8, 0, 0;
             (κ * (-κ ^ 2 + 2 * κ + 3) ^ 2) / (8 * (κ + 2) ^ 3), 0, 0]
  b := ![(3 * κ ^ 5 - 9 * κ ^ 4 - 22 * κ ^ 3 + 30 * κ ^ 2 + 21 * κ + 11) /
           (3 * (κ - 3) ^ 2 * (κ + 1) ^ 3),
         (2 * κ) / (3 * (κ + 1) ^ 3),
         (2 * (κ + 2) ^ 3) / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 3)]
  bdot := ![-( -3 * κ ^ 3 + 3 * κ ^ 2 + κ + 1) / (6 * (κ - 3) * (κ + 1) ^ 2), 0, 0]

theorem method3s4pSmall_isExplicit (κ : ℝ) : (method3s4pSmall κ).IsExplicit :=
  MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [method3s4pSmall]

theorem method3s4pSmall_isOrderFour {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    (method3s4pSmall κ).IsOrderFour := by
  have hk1 : κ + 1 ≠ 0 := by linarith
  have hk2 : κ + 2 ≠ 0 := by linarith
  have hk3 : κ - 3 ≠ 0 := by linarith
  have hc : (method3s4pSmall κ).c =
      ![0, (κ + 1) / 2, (κ + 1) * (-κ ^ 3 - κ ^ 2 + 8 * κ + 12) / (2 * (κ + 2) ^ 3)] := by
    ext i
    fin_cases i <;> simp [MDRKMethod.c_apply, Fin.sum_univ_three, method3s4pSmall]
    field_simp; ring
  have hcd : (method3s4pSmall κ).cdot =
      ![0, (κ + 1) ^ 2 / 8, κ * (-κ ^ 2 + 2 * κ + 3) ^ 2 / (8 * (κ + 2) ^ 3)] := by
    ext i
    fin_cases i <;> simp [MDRKMethod.cdot_apply, Fin.sum_univ_three, method3s4pSmall]
  rw [MDRKMethod.isOrderFour_iff, MDRKMethod.isOrderThree_iff, MDRKMethod.isOrderTwo_iff,
    MDRKMethod.isOrderOne_iff, hc, hcd]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, method3s4pSmall] <;>
    field_simp <;> ring

private lemma method3s4pSmall_augS_entries (κ : ℝ) :
    (method3s4pSmall κ).augS =
      !![0, 0, 0, 0;
         (κ + 1) / 2, 0, 0, 0;
         ((κ + 1) * (-κ ^ 3 - 2 * κ ^ 2 + 14 * κ + 3)) / (2 * (κ + 2) ^ 3),
           ((κ + 1) * (κ - 3) ^ 2) / (2 * (κ + 2) ^ 3), 0, 0;
         (3 * κ ^ 5 - 9 * κ ^ 4 - 22 * κ ^ 3 + 30 * κ ^ 2 + 21 * κ + 11) /
             (3 * (κ - 3) ^ 2 * (κ + 1) ^ 3),
           (2 * κ) / (3 * (κ + 1) ^ 3),
           (2 * (κ + 2) ^ 3) / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 3), 0] ∧
    (method3s4pSmall κ).augSdot =
      !![0, 0, 0, 0;
         (κ + 1) ^ 2 / 8, 0, 0, 0;
         (κ * (-κ ^ 2 + 2 * κ + 3) ^ 2) / (8 * (κ + 2) ^ 3), 0, 0, 0;
         -(-3 * κ ^ 3 + 3 * κ ^ 2 + κ + 1) / (6 * (κ - 3) * (κ + 1) ^ 2), 0, 0, 0] := by
  constructor <;> ext i j <;> (try rw [MDRKMethod.augS_def]) <;>
    (try rw [MDRKMethod.augSdot_def]) <;> fin_cases i <;> fin_cases j <;> rfl

private noncomputable def smallP (κ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     (κ * (-2 * κ ^ 3 + 4 * κ ^ 2 + 5 * κ + 3)) / (κ + 2) ^ 3,
       (κ * (κ - 3) ^ 2) / (κ + 2) ^ 3, 0, 0;
     (κ * (6 * κ ^ 5 - 22 * κ ^ 4 - 12 * κ ^ 3 + 8 * κ ^ 2 + 22 * κ + 10)) /
         (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4),
       0, (4 * κ * (κ + 2) ^ 3) / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4), 0]

private noncomputable def smallQ (κ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, 0;
     (4 * (2 * κ ^ 4 - 6 * κ ^ 3 - κ ^ 2 + 2 * κ + 3)) /
         (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4),
       0, 0, 0]

private lemma method3s4pSmall_ts_matrices {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    let r := 2 * κ / (κ + 1)
    let T_mat := 1 - smallP κ - smallQ κ
    (1 + r • (method3s4pSmall κ).augS +
        ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • (method3s4pSmall κ).augSdot)⁻¹ = T_mat ∧
      r • (T_mat * ((method3s4pSmall κ).augS - (2 * r / κ) • (method3s4pSmall κ).augSdot)) =
        smallP κ ∧
      (2 * r ^ 2 / κ ^ 2) • (T_mat * (method3s4pSmall κ).augSdot) = smallQ κ := by
  have hk1 : κ + 1 ≠ 0 := by linarith
  have hk2 : κ + 2 ≠ 0 := by linarith
  have hk3 : κ - 3 ≠ 0 := by linarith
  have hk_ne : κ ≠ 0 := hκ0.ne'
  obtain ⟨hS_mat, hSd_mat⟩ := method3s4pSmall_augS_entries κ
  intro r T_mat
  let L := r • (method3s4pSmall κ).augS +
    ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • (method3s4pSmall κ).augSdot
  have hL_str : L.IsStrictlyLower := Matrix.isStrictlyLower_iff.mpr fun i j hij ↦ by
    obtain ⟨hS, hSd⟩ := (method3s4pSmall κ).augS_eq_zero_of_le (method3s4pSmall_isExplicit κ) hij
    simp [L, hS, hSd]
  have hQ_eq : (2 * r ^ 2 / κ ^ 2) • (T_mat * (method3s4pSmall κ).augSdot) = smallQ κ := by
    rw [hSd_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_zero, -div_eq_zero_iff, T_mat, smallP, smallQ, r,
        Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp <;> ring
  have hS_prod : r • (T_mat * (method3s4pSmall κ).augS) = smallP κ + κ • smallQ κ := by
    rw [hS_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-mul_eq_zero, -div_eq_zero_iff, T_mat, smallP, smallQ, r,
        Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp <;> ring
  have h_inv_T : T_mat * (1 + L) = 1 := by
    have hL_split : T_mat * (1 + L) =
        T_mat + r • (T_mat * (method3s4pSmall κ).augS) +
          (1 - κ) • ((2 * r ^ 2 / κ ^ 2) • (T_mat * (method3s4pSmall κ).augSdot)) := by
      dsimp [L]
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, smul_smul, add_assoc]
      congr 2; ring_nf
    rw [hL_split, hS_prod, hQ_eq]
    ext i j
    simp only [T_mat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hT_eq : (1 + L)⁻¹ = T_mat := by
    have hcancel := one_add_inv_mul_cancel hL_str
    calc (1 + L)⁻¹ = 1 * (1 + L)⁻¹ := (Matrix.one_mul _).symm
      _ = (T_mat * (1 + L)) * (1 + L)⁻¹ := by rw [h_inv_T]
      _ = T_mat * ((1 + L) * (1 + L)⁻¹) := Matrix.mul_assoc _ _ _
      _ = T_mat := by rw [hcancel.2, Matrix.mul_one]
  have hP_eq :
      r • (T_mat * ((method3s4pSmall κ).augS - (2 * r / κ) • (method3s4pSmall κ).augSdot)) =
        smallP κ := by
    have hsub : r • (T_mat *
        ((method3s4pSmall κ).augS - (2 * r / κ) • (method3s4pSmall κ).augSdot)) =
        r • (T_mat * (method3s4pSmall κ).augS) -
          κ • ((2 * r ^ 2 / κ ^ 2) • (T_mat * (method3s4pSmall κ).augSdot)) := by
      simp only [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul]
      congr 2; field_simp
    rw [hsub, hS_prod, hQ_eq, add_sub_cancel_right]
  exact ⟨by simpa [L, add_assoc] using hT_eq, hP_eq, hQ_eq⟩

/-- `method3s4pSmall κ` satisfies `SatisfiesTSMatrixConds` with `r = 2 κ / (κ + 1)`
for `0 < κ ≤ 1`. -/
theorem method3s4pSmall_satisfiesTSMatrixConds {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    SatisfiesTSMatrixConds (method3s4pSmall κ) κ (2 * κ / (κ + 1)) := by
  have hk1 : κ + 1 ≠ 0 := by linarith
  have hk2 : κ + 2 ≠ 0 := by linarith
  have hk3 : κ - 3 ≠ 0 := by linarith
  obtain ⟨hT_rew, hP_eq, hQ_eq⟩ := method3s4pSmall_ts_matrices hκ0 hκ1
  have hrpos : 0 < 2 * κ / (κ + 1) := by positivity
  have hm : 0 ≤ 1 - κ := sub_nonneg.mpr hκ1
  have hd2 : 0 < (κ + 2) ^ 3 := by positivity
  have hd3 : 0 < 3 * (κ - 3) ^ 2 * (κ + 1) ^ 4 := by
    have : 0 < (κ - 3) ^ 2 := sq_pos_of_ne_zero hk3; positivity
  have ht2 : κ * (-(2 * κ ^ 3) + 4 * κ ^ 2 + 5 * κ + 3) / (κ + 2) ^ 3 +
      κ * (κ - 3) ^ 2 / (κ + 2) ^ 3 ≤ 1 := by
    have hpos : 0 ≤ (8 * (1 - κ) ^ 4 + 32 * κ * (1 - κ) ^ 3 + 55 * κ ^ 2 * (1 - κ) ^ 2 +
        42 * κ ^ 3 * (1 - κ) + 13 * κ ^ 4) / (κ + 2) ^ 3 := by positivity
    have hid : 1 - (κ * (-(2 * κ ^ 3) + 4 * κ ^ 2 + 5 * κ + 3) / (κ + 2) ^ 3 +
        κ * (κ - 3) ^ 2 / (κ + 2) ^ 3) =
        (8 * (1 - κ) ^ 4 + 32 * κ * (1 - κ) ^ 3 + 55 * κ ^ 2 * (1 - κ) ^ 2 +
          42 * κ ^ 3 * (1 - κ) + 13 * κ ^ 4) / (κ + 2) ^ 3 := by field_simp; ring
    linarith
  have ht3 : 4 * (2 * κ ^ 4 - 6 * κ ^ 3 - κ ^ 2 + 2 * κ + 3) /
      (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) ≤
      1 - (κ * (6 * κ ^ 5 - 22 * κ ^ 4 - 12 * κ ^ 3 + 8 * κ ^ 2 + 22 * κ + 10) /
          (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) +
        4 * κ * (κ + 2) ^ 3 / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4)) := by
    have hpos : 0 ≤ (15 * (1 - κ) ^ 6 + 130 * κ * (1 - κ) ^ 5 + 452 * κ ^ 2 * (1 - κ) ^ 4 +
        812 * κ ^ 3 * (1 - κ) ^ 3 + 772 * κ ^ 4 * (1 - κ) ^ 2 + 372 * κ ^ 5 * (1 - κ) +
        72 * κ ^ 6) / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) := by positivity
    have hid : 1 - (κ * (6 * κ ^ 5 - 22 * κ ^ 4 - 12 * κ ^ 3 + 8 * κ ^ 2 + 22 * κ + 10) /
        (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) +
        4 * κ * (κ + 2) ^ 3 / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4)) -
        4 * (2 * κ ^ 4 - 6 * κ ^ 3 - κ ^ 2 + 2 * κ + 3) / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) =
        (15 * (1 - κ) ^ 6 + 130 * κ * (1 - κ) ^ 5 + 452 * κ ^ 2 * (1 - κ) ^ 4 +
          812 * κ ^ 3 * (1 - κ) ^ 3 + 772 * κ ^ 4 * (1 - κ) ^ 2 + 372 * κ ^ 5 * (1 - κ) +
          72 * κ ^ 6) / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) := by field_simp; ring
    linarith
  have hp20 : 0 ≤ κ * (-(2 * κ ^ 3) + 4 * κ ^ 2 + 5 * κ + 3) / (κ + 2) ^ 3 := by
    have hpos : 0 ≤ -(2 * κ ^ 3) + 4 * κ ^ 2 + 5 * κ + 3 := by
      have hbern : -(2 * κ ^ 3) + 4 * κ ^ 2 + 5 * κ + 3 =
          3 * (1 - κ) ^ 3 + 14 * κ * (1 - κ) ^ 2 + 23 * κ ^ 2 * (1 - κ) + 10 * κ ^ 3 := by ring
      rw [hbern]; positivity
    exact div_nonneg (mul_nonneg hκ0.le hpos) hd2.le
  have hp21 : 0 ≤ κ * (κ - 3) ^ 2 / (κ + 2) ^ 3 := by positivity
  have hp30 : 0 ≤ κ * (6 * κ ^ 5 - 22 * κ ^ 4 - 12 * κ ^ 3 + 8 * κ ^ 2 + 22 * κ + 10) /
      (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) := by
    have hpos : 0 ≤ 6 * κ ^ 5 - 22 * κ ^ 4 - 12 * κ ^ 3 + 8 * κ ^ 2 + 22 * κ + 10 := by
      have hbern : 6 * κ ^ 5 - 22 * κ ^ 4 - 12 * κ ^ 3 + 8 * κ ^ 2 + 22 * κ + 10 =
          10 * (1 - κ) ^ 5 + 72 * κ * (1 - κ) ^ 4 + 196 * κ ^ 2 * (1 - κ) ^ 3 +
            244 * κ ^ 3 * (1 - κ) ^ 2 + 116 * κ ^ 4 * (1 - κ) + 12 * κ ^ 5 := by ring
      rw [hbern]; positivity
    exact div_nonneg (mul_nonneg hκ0.le hpos) hd3.le
  have hp32 : 0 ≤ 4 * κ * (κ + 2) ^ 3 / (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) := by positivity
  have hq30 : 0 ≤ 4 * (2 * κ ^ 4 - 6 * κ ^ 3 - κ ^ 2 + 2 * κ + 3) /
      (3 * (κ - 3) ^ 2 * (κ + 1) ^ 4) := by
    have hpos : 0 ≤ 2 * κ ^ 4 - 6 * κ ^ 3 - κ ^ 2 + 2 * κ + 3 := by
      have hbern : 2 * κ ^ 4 - 6 * κ ^ 3 - κ ^ 2 + 2 * κ + 3 =
          3 * (1 - κ) ^ 4 + 14 * κ * (1 - κ) ^ 3 + 23 * κ ^ 2 * (1 - κ) ^ 2 +
            10 * κ ^ 3 * (1 - κ) := by ring
      rw [hbern]; positivity
    exact div_nonneg (mul_nonneg (by norm_num) hpos) hd3.le
  rw [satisfiesTSMatrixConds_iff]
  refine ⟨hκ0, hrpos, ?_, ?_, ?_, ?_⟩
  · simpa only [add_assoc] using (method3s4pSmall κ).isUnit_one_add_augS_add_augSdot
      (method3s4pSmall_isExplicit κ) (2 * κ / (κ + 1))
      ((2 * (2 * κ / (κ + 1)) ^ 2 / κ ^ 2) * (1 - κ))
  · intro i
    rw [hT_rew]
    fin_cases i <;> simp [smallP, smallQ, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      linarith
  · intro i j
    rw [hT_rew, hP_eq]
    fin_cases i <;> fin_cases j <;> simp [smallP] <;> linarith
  · intro i j
    rw [hT_rew, hQ_eq]
    fin_cases i <;> fin_cases j <;> simp [smallQ]
    linarith

private def tree7AA : ButcherTree := .node [MDRKMethod.t3_1, MDRKMethod.t3_1]
private def tree7AC : ButcherTree :=
  .node [MDRKMethod.t1, MDRKMethod.t1, MDRKMethod.t1, MDRKMethod.t3_1]
private def tree7CC : ButcherTree := ButcherTreeOps.bushyTree 6

private lemma order_tree7 :
    tree7AA.order = 7 ∧ tree7AC.order = 7 ∧ tree7CC.order = 7 := by
  simp [tree7AA, tree7AC, tree7CC]

private lemma density_tree7 :
    tree7AA.density = 63 ∧ tree7AC.density = 21 ∧ tree7CC.density = 7 := by
  simp [tree7AA, tree7AC, tree7CC]

private lemma tree7_square_identity {s : ℕ} (M : MDRKMethod s) :
    M.treeWeight tree7AA - (2 / 3 : ℝ) * M.treeWeight tree7AC +
        (1 / 9 : ℝ) * M.treeWeight tree7CC =
      M.b ⬝ᵥ ((M.stageTreeWeight MDRKMethod.t3_1 - (1 / 3 : ℝ) • (M.c ^ 3)) ^ 2) := by
  have hAA : M.treeWeight tree7AA =
      M.b ⬝ᵥ (M.stageTreeWeight MDRKMethod.t3_1 ^ 2) +
        2 * (M.bdot ⬝ᵥ (M.c ^ 2 * M.stageTreeWeight MDRKMethod.t3_1)) := by
    rw [tree7AA, MDRKMethod.treeWeight_node]
    have h1 : (fun j : Fin s ↦ ([MDRKMethod.t3_1, MDRKMethod.t3_1].map
        (fun c ↦ M.stageTreeWeight c j)).prod) = M.stageTreeWeight MDRKMethod.t3_1 ^ 2 := by
      ext j; simp [sq]
    have h2 : (fun j : Fin s ↦ ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j)
        [MDRKMethod.t3_1, MDRKMethod.t3_1]) =
        (2 : ℝ) • (M.c ^ 2 * M.stageTreeWeight MDRKMethod.t3_1) := by
      ext j; simp; ring
    rw [h1, h2, dotProduct_smul, smul_eq_mul]
  have hAC : M.treeWeight tree7AC =
      M.b ⬝ᵥ (M.c ^ 3 * M.stageTreeWeight MDRKMethod.t3_1) +
        3 * (M.bdot ⬝ᵥ (M.c ^ 2 * M.stageTreeWeight MDRKMethod.t3_1)) +
        M.bdot ⬝ᵥ (M.c ^ 5) := by
    rw [tree7AC, MDRKMethod.treeWeight_node]
    have h1 : (fun j : Fin s ↦ ([MDRKMethod.t1, MDRKMethod.t1, MDRKMethod.t1, MDRKMethod.t3_1].map
        (fun c ↦ M.stageTreeWeight c j)).prod) = M.c ^ 3 * M.stageTreeWeight MDRKMethod.t3_1 := by
      ext j; simp; ring
    have h2 : (fun j : Fin s ↦ ButcherTreeOps.derivProdSum (fun d ↦ M.stageTreeWeight d j)
        [MDRKMethod.t1, MDRKMethod.t1, MDRKMethod.t1, MDRKMethod.t3_1]) =
        (3 : ℝ) • (M.c ^ 2 * M.stageTreeWeight MDRKMethod.t3_1) + M.c ^ 5 := by
      ext j; simp; ring
    rw [h1, h2, dotProduct_add, dotProduct_smul, smul_eq_mul, add_assoc]
  have hCC : M.treeWeight tree7CC =
      M.b ⬝ᵥ (M.c ^ 6) + 6 * (M.bdot ⬝ᵥ (M.c ^ 5)) := by
    simpa [tree7CC] using M.treeWeight_bushyTree 6
  rw [hAA, hAC, hCC]
  simp only [dotProduct, Pi.pow_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma tsMatrix_nonneg_powers {s : ℕ} {M : MDRKMethod s} (hExp : M.IsExplicit)
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hTS : SatisfiesTSMatrixConds M κ r) :
    (∀ i j : Fin s, 0 ≤ M.A i j ∧ 0 ≤ M.Adot i j) ∧
      (∀ j : Fin s, 0 ≤ M.b j ∧ 0 ≤ M.bdot j) ∧
      (∀ j : Fin s, (2 * r / κ) * M.bdot j ≤ M.b j) ∧
      (∀ j : Fin s, M.b j = 0 →
        (∀ i : Fin s, M.b i * M.A i j = 0) ∧ (∀ i : Fin s, M.b i * M.Adot i j = 0)) := by
  rcases satisfiesTSMatrixConds_iff.mp hTS with ⟨_, _, hUnit, _, hPnn, hQnn⟩
  let T := (1 + r • M.augS + ((2 * r ^ 2 / κ ^ 2) * (1 - κ)) • M.augSdot)⁻¹
  let P := r • (T * (M.augS - (2 * r / κ) • M.augSdot))
  let Q := (2 * r ^ 2 / κ ^ 2) • (T * M.augSdot)
  have hdec := tsMatrix_decomp hκ.ne' hr.ne' hUnit
  have hPQ_str := tsMatrix_PQ_strictLower hExp κ r
  let D : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := P + Q
  have hD_str : D.IsStrictlyLower := Matrix.isStrictlyLower_iff.mpr fun i j hij ↦ by
    obtain ⟨hp, hq⟩ := hPQ_str i j hij
    have hp' : P i j = 0 := hp
    have hq' : Q i j = 0 := hq
    simp [D, hp', hq']
  have hD_nn : ∀ i j : Fin (s + 1), 0 ≤ D i j := fun i j ↦ add_nonneg (hPnn i j) (hQnn i j)
  have hT_eq : T = 1 - D := eq_sub_of_add_eq (by
    change T + (P + Q) = 1
    rw [← add_assoc]
    exact hdec.1)
  let K : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := (1 - D)⁻¹
  have hK_nn : ∀ i j : Fin (s + 1), 0 ≤ K i j := inv_one_sub_nonneg_of_isStrictlyLower hD_str hD_nn
  have hK_cancel := one_sub_inv_mul_cancel hD_str
  have hKT : K * T = 1 := by simpa [K, hT_eq] using hK_cancel.1
  have hS_eq : M.augS = (1 / r) • (K * (P + κ • Q)) := by
    have h2 : K * (P + κ • Q) = r • M.augS := by
      calc K * (P + κ • Q) = K * (r • (T * M.augS)) := by rw [hdec.2]
        _ = r • ((K * T) * M.augS) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
        _ = r • M.augS := by rw [hKT, Matrix.one_mul]
    rw [h2, smul_smul, show (1 / r) * r = 1 by have := hr.ne'; field_simp, one_smul]
  have hSd_eq : M.augSdot = (κ ^ 2 / (2 * r ^ 2)) • (K * Q) := by
    have h2 : K * Q = (2 * r ^ 2 / κ ^ 2) • M.augSdot := by
      calc K * Q = K * ((2 * r ^ 2 / κ ^ 2) • (T * M.augSdot)) := rfl
        _ = (2 * r ^ 2 / κ ^ 2) • ((K * T) * M.augSdot) := by
            rw [Matrix.mul_smul, Matrix.mul_assoc]
        _ = (2 * r ^ 2 / κ ^ 2) • M.augSdot := by rw [hKT, Matrix.one_mul]
    have hκne := hκ.ne'; have hrne := hr.ne'
    rw [h2, smul_smul, show (κ ^ 2 / (2 * r ^ 2)) * (2 * r ^ 2 / κ ^ 2) = 1 by field_simp,
      one_smul]
  have hS_nn : ∀ i j : Fin (s + 1), 0 ≤ M.augS i j := fun i j ↦ by
    rw [hS_eq]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hK_nn i m) ?_)
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_nonneg (hPnn m j) (mul_nonneg hκ.le (hQnn m j))
  have hSd_nn : ∀ i j : Fin (s + 1), 0 ≤ M.augSdot i j := fun i j ↦ by
    rw [hSd_eq]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hK_nn i m) (hQnn m j))
  have hS_ge_Sd : ∀ i j : Fin (s + 1), (2 * r / κ) * M.augSdot i j ≤ M.augS i j := fun i j ↦ by
    rw [hS_eq, hSd_eq]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.add_apply]
    have hκne := hκ.ne'; have hrne := hr.ne'
    rw [← mul_assoc, show (2 * r / κ) * (κ ^ 2 / (2 * r ^ 2)) = (1 / r) * κ by field_simp,
      mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
    calc κ * (K i m * Q m j) = K i m * (κ * Q m j) := by ring
      _ ≤ K i m * (P m j + κ * Q m j) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hPnn m j)) (hK_nn i m)
  have hKD : K * D = K - 1 := by
    calc K * D = K - K * (1 - D) := by simp [Matrix.mul_sub]
      _ = K - 1 := by rw [hK_cancel.1]
  let cLo : ℝ := min 1 κ
  let cHi : ℝ := max 1 κ
  have hcLo_pos : 0 < cLo := lt_min one_pos hκ
  have hcHi_pos : 0 < cHi := lt_max_of_lt_left one_pos
  have hS_lo : ∀ i j : Fin (s + 1), (cLo / r) * (K - 1) i j ≤ M.augS i j := fun i j ↦ by
    rw [← hKD, hS_eq]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.add_apply]
    rw [div_eq_mul_one_div, mul_comm cLo _, mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
    have hle : cLo * D m j ≤ P m j + κ * Q m j := by
      dsimp [D, cLo]
      calc min 1 κ * (P m j + Q m j) = min 1 κ * P m j + min 1 κ * Q m j := by ring
        _ ≤ 1 * P m j + κ * Q m j := add_le_add
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (hPnn m j))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (hQnn m j))
        _ = P m j + κ * Q m j := by ring
    calc cLo * (K i m * D m j) = K i m * (cLo * D m j) := by ring
      _ ≤ K i m * (P m j + κ * Q m j) := mul_le_mul_of_nonneg_left hle (hK_nn i m)
  have hS_hi : ∀ i j : Fin (s + 1), M.augS i j ≤ (cHi / r) * (K - 1) i j := fun i j ↦ by
    rw [← hKD, hS_eq]
    have hlhs : ((1 / r) • (K * (P + κ • Q))) i j =
        (1 / r) * ∑ m : Fin (s + 1), K i m * (P m j + κ * Q m j) := by
      simp [Matrix.mul_apply]
    have hrhs : (cHi / r) * (K * D) i j =
        (1 / r) * ∑ m : Fin (s + 1), cHi * (K i m * D m j) := by
      rw [Matrix.mul_apply, show cHi / r = (1 / r) * cHi by ring, mul_assoc, Finset.mul_sum]
    rw [hlhs, hrhs]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (one_div_nonneg.mpr hr.le)
    have hle : P m j + κ * Q m j ≤ cHi * D m j := by
      dsimp [D, cHi]
      calc P m j + κ * Q m j = 1 * P m j + κ * Q m j := by ring
        _ ≤ max 1 κ * P m j + max 1 κ * Q m j := add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hPnn m j))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (hQnn m j))
        _ = max 1 κ * (P m j + Q m j) := by ring
    calc K i m * (P m j + κ * Q m j) ≤ K i m * (cHi * D m j) :=
        mul_le_mul_of_nonneg_left hle (hK_nn i m)
      _ = cHi * (K i m * D m j) := by ring
  have hSd_hi : ∀ i j : Fin (s + 1), M.augSdot i j ≤ (κ ^ 2 / (2 * r ^ 2)) * (K - 1) i j :=
    fun i j ↦ by
      rw [← hKD, hSd_eq]; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hPnn m j)) (hK_nn i m)
  have hDpow_nn : ∀ k : ℕ, ∀ i j : Fin (s + 1), 0 ≤ (D ^ k) i j := fun k ↦ by
    induction k with
    | zero => intro i j; by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      intro i j; rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hD_nn i m) (ih m j)
  have hK1_sum : K - 1 = ∑ k ∈ Finset.Ico 1 (s + 1), D ^ k := by
    have h0 : Finset.range (s + 1) = insert 0 (Finset.Ico 1 (s + 1)) := by ext k; simp; omega
    rw [show K = ∑ k ∈ Finset.range (s + 1), D ^ k from
        Matrix.inv_one_sub_eq_sum_pow_of_isStrictlyLower hD_str,
      h0, Finset.sum_insert (by simp), pow_zero]
    abel
  have hDpow_le_K1 : ∀ k : ℕ, 1 ≤ k → ∀ i j : Fin (s + 1), (D ^ k) i j ≤ (K - 1) i j := by
    intro k hk i j
    by_cases hklt : k < s + 1
    · rw [hK1_sum, Matrix.sum_apply]
      exact Finset.single_le_sum (fun m _ ↦ hDpow_nn m i j) (Finset.mem_Ico.mpr ⟨hk, hklt⟩)
    · have hnil : D ^ k = 0 := by
        ext a b; exact Matrix.pow_apply_eq_zero_of_isStrictlyLower hD_str (by omega)
      rw [hnil, Matrix.zero_apply, hK1_sum, Matrix.sum_apply]
      exact Finset.sum_nonneg fun m _ ↦ hDpow_nn m i j
  have hK1_sq : ∀ i j : Fin (s + 1), ((K - 1) * (K - 1)) i j ≤ ((s : ℝ) ^ 2) * (K - 1) i j := by
    intro i j
    have hlhs : ((K - 1) * (K - 1)) i j =
        ∑ x ∈ Finset.Ico 1 (s + 1), ∑ y ∈ Finset.Ico 1 (s + 1), (D ^ x * D ^ y) i j := by
      rw [Matrix.mul_apply]
      simp_rw [hK1_sum, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [Matrix.mul_apply]
    rw [hlhs]
    have hterm : ∑ x ∈ Finset.Ico 1 (s + 1), ∑ y ∈ Finset.Ico 1 (s + 1), (D ^ x * D ^ y) i j ≤
        ∑ _x ∈ Finset.Ico 1 (s + 1), ∑ _y ∈ Finset.Ico 1 (s + 1), (K - 1) i j := by
      refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ ?_
      rw [← pow_add]
      exact hDpow_le_K1 (x + y) (by
        have hx1 : 1 ≤ x := (Finset.mem_Ico.mp hx).1
        have hy1 : 1 ≤ y := (Finset.mem_Ico.mp hy).1
        omega) i j
    have hcard : (Finset.Ico 1 (s + 1)).card = s := by simp
    calc ∑ x ∈ Finset.Ico 1 (s + 1), ∑ y ∈ Finset.Ico 1 (s + 1), (D ^ x * D ^ y) i j
        ≤ ∑ _x ∈ Finset.Ico 1 (s + 1), ∑ _y ∈ Finset.Ico 1 (s + 1), (K - 1) i j := hterm
      _ = ((s : ℝ) ^ 2) * (K - 1) i j := by simp [hcard, sq]; ring
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [← M.augS_castSucc_castSucc i j, ← M.augSdot_castSucc_castSucc i j]
    exact ⟨hS_nn _ _, hSd_nn _ _⟩
  · rw [← M.augS_last_castSucc j, ← M.augSdot_last_castSucc j]; exact ⟨hS_nn _ _, hSd_nn _ _⟩
  · rw [← M.augS_last_castSucc j, ← M.augSdot_last_castSucc j]; exact hS_ge_Sd _ _
  · have hK1_nn : ∀ a b : Fin (s + 1), 0 ≤ (K - 1) a b := fun a b ↦ by
      rw [hK1_sum, Matrix.sum_apply]; exact Finset.sum_nonneg fun m _ ↦ hDpow_nn m a b
    have hK1_zero : (K - 1) (Fin.last s) (Fin.castSucc j) = 0 := by
      have hlo := hS_lo (Fin.last s) (Fin.castSucc j)
      rw [M.augS_last_castSucc, hj] at hlo
      exact le_antisymm (nonpos_of_mul_nonpos_right hlo (div_pos hcLo_pos hr)) (hK1_nn _ _)
    have hSS_zero : (M.augS * M.augS) (Fin.last s) (Fin.castSucc j) = 0 := by
      have hnn : 0 ≤ (M.augS * M.augS) (Fin.last s) (Fin.castSucc j) := by
        rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hS_nn _ m) (hS_nn m _)
      have hup : (M.augS * M.augS) (Fin.last s) (Fin.castSucc j) ≤ 0 := by
        rw [Matrix.mul_apply]
        calc ∑ m : Fin (s + 1), M.augS (Fin.last s) m * M.augS m (Fin.castSucc j)
            ≤ ∑ m : Fin (s + 1), ((cHi / r) * (K - 1) (Fin.last s) m) *
                ((cHi / r) * (K - 1) m (Fin.castSucc j)) :=
              Finset.sum_le_sum fun m _ ↦ mul_le_mul (hS_hi _ m) (hS_hi m _)
                (hS_nn m _) (mul_nonneg (by positivity) (hK1_nn _ m))
          _ = (cHi / r) ^ 2 * ((K - 1) * (K - 1)) (Fin.last s) (Fin.castSucc j) := by
              rw [Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ (cHi / r) ^ 2 * ((s : ℝ) ^ 2 * (K - 1) (Fin.last s) (Fin.castSucc j)) :=
              mul_le_mul_of_nonneg_left (hK1_sq _ _) (by positivity)
          _ = 0 := by rw [hK1_zero, mul_zero, mul_zero]
      exact le_antisymm hup hnn
    have hSSd_zero : (M.augS * M.augSdot) (Fin.last s) (Fin.castSucc j) = 0 := by
      have hnn : 0 ≤ (M.augS * M.augSdot) (Fin.last s) (Fin.castSucc j) := by
        rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hS_nn _ m) (hSd_nn m _)
      have hup : (M.augS * M.augSdot) (Fin.last s) (Fin.castSucc j) ≤ 0 := by
        rw [Matrix.mul_apply]
        calc ∑ m : Fin (s + 1), M.augS (Fin.last s) m * M.augSdot m (Fin.castSucc j)
            ≤ ∑ m : Fin (s + 1), ((cHi / r) * (K - 1) (Fin.last s) m) *
                ((κ ^ 2 / (2 * r ^ 2)) * (K - 1) m (Fin.castSucc j)) :=
              Finset.sum_le_sum fun m _ ↦ mul_le_mul (hS_hi _ m) (hSd_hi m _)
                (hSd_nn m _) (mul_nonneg (by positivity) (hK1_nn _ m))
          _ = (cHi / r) * (κ ^ 2 / (2 * r ^ 2)) *
                ((K - 1) * (K - 1)) (Fin.last s) (Fin.castSucc j) := by
              rw [Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
          _ ≤ (cHi / r) * (κ ^ 2 / (2 * r ^ 2)) *
                ((s : ℝ) ^ 2 * (K - 1) (Fin.last s) (Fin.castSucc j)) :=
              mul_le_mul_of_nonneg_left (hK1_sq _ _) (by positivity)
          _ = 0 := by rw [hK1_zero, mul_zero, mul_zero]
      exact le_antisymm hup hnn
    have hSS_sum : (∑ i : Fin s, M.b i * M.A i j) =
        (M.augS * M.augS) (Fin.last s) (Fin.castSucc j) := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, M.augS_last_right]
      simp only [zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [M.augS_last_castSucc, M.augS_castSucc_castSucc]
    have hSSd_sum : (∑ i : Fin s, M.b i * M.Adot i j) =
        (M.augS * M.augSdot) (Fin.last s) (Fin.castSucc j) := by
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, M.augS_last_right]
      simp only [zero_mul, add_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [M.augS_last_castSucc, M.augSdot_castSucc_castSucc]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hterm_nn : ∀ i' : Fin s, 0 ≤ M.b i' * M.A i' j := fun i' ↦
        mul_nonneg (by rw [← M.augS_last_castSucc i']; exact hS_nn _ _)
          (by rw [← M.augS_castSucc_castSucc i' j]; exact hS_nn _ _)
      rw [hSS_zero] at hSS_sum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hterm_nn i').mp hSS_sum i
        (Finset.mem_univ _)
    · have hterm_nn : ∀ i' : Fin s, 0 ≤ M.b i' * M.Adot i' j := fun i' ↦
        mul_nonneg (by rw [← M.augS_last_castSucc i']; exact hS_nn _ _)
          (by rw [← M.augSdot_castSucc_castSucc i' j]; exact hSd_nn _ _)
      rw [hSSd_zero] at hSSd_sum
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hterm_nn i').mp hSSd_sum i
        (Finset.mem_univ _)

/-- **Theorem 3 (Order barrier `p ≤ 6`)**: An explicit `MDRKMethod s` satisfying the Theorem 2
matrix conditions for any `κ > 0, r > 0` cannot have B-series order `7`. -/
theorem not_hasBSeriesOrder_seven_of_ts {s : ℕ} {M : MDRKMethod s} (hExp : M.IsExplicit)
    {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hTS : SatisfiesTSMatrixConds M κ r) :
    ¬ M.HasBSeriesOrder 7 := by
  intro h7
  have hord := order_tree7
  have hden := density_tree7
  have hAA := (MDRKMethod.hasBSeriesOrder_iff.mp h7) tree7AA (by rw [hord.1])
  have hAC := (MDRKMethod.hasBSeriesOrder_iff.mp h7) tree7AC (by rw [hord.2.1])
  have hCC := (MDRKMethod.hasBSeriesOrder_iff.mp h7) tree7CC (by rw [hord.2.2])
  rw [hden.1] at hAA; rw [hden.2.1] at hAC; rw [hden.2.2] at hCC
  have hsq_zero : M.b ⬝ᵥ ((M.stageTreeWeight MDRKMethod.t3_1 - (1 / 3 : ℝ) • (M.c ^ 3)) ^ 2) =
      0 := by rw [← tree7_square_identity, hAA, hAC, hCC]; norm_num
  have hpow := tsMatrix_nonneg_powers hExp hκ hr hTS
  rcases hpow with ⟨hAAd_nn, hbb_nn, hbd_le, hzero_prop⟩
  have h3 := (MDRKMethod.isOrderThree_iff.mp
    (M.hasBSeriesOrder_three_iff.mp (h7.mono (by decide : 3 ≤ 7)))).2.1
  have hex : ∃ i : Fin s, 0 < M.b i ∧ M.c i ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hbc2 : M.b ⬝ᵥ (M.c ^ 2) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases lt_or_eq_of_le (hbb_nn i).1 with hbpos | hbz
      · simp only [Pi.pow_apply, hnone i hbpos]; ring
      · rw [← hbz]; ring
    have hbdc : M.bdot ⬝ᵥ M.c = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rcases lt_or_eq_of_le (hbb_nn i).1 with hbpos | hbz
      · rw [hnone i hbpos]; ring
      · have hbd0 : M.bdot i = 0 := by
          have hle := hbd_le i; rw [← hbz] at hle
          exact le_antisymm (nonpos_of_mul_nonpos_right hle (by positivity)) (hbb_nn i).2
        rw [hbd0]; ring
    rw [hbc2, hbdc] at h3; norm_num at h3
  have hex_nat : ∃ k : ℕ, ∃ hk : k < s, 0 < M.b ⟨k, hk⟩ ∧ M.c ⟨k, hk⟩ ≠ 0 := by
    rcases hex with ⟨⟨k, hk⟩, hbk, hck⟩; exact ⟨k, hk, hbk, hck⟩
  let k0 := Nat.find hex_nat
  rcases Nat.find_spec hex_nat with ⟨hk0, hb0, hc0⟩
  let i0 : Fin s := ⟨k0, hk0⟩
  have hmin : ∀ j : Fin s, j < i0 → M.b j = 0 ∨ M.c j = 0 := fun j hj ↦ by
    by_cases hbj : 0 < M.b j
    · right; by_contra hcj; exact Nat.find_min hex_nat hj ⟨j.2, hbj, hcj⟩
    · left; exact le_antisymm (not_lt.mp hbj) (hbb_nn j).1
  have hterm_sq : M.b i0 * (M.stageTreeWeight MDRKMethod.t3_1 i0 - (1 / 3 : ℝ) * M.c i0 ^ 3) ^ 2 =
      0 := by
    have hnn : ∀ i : Fin s,
        0 ≤ M.b i * (M.stageTreeWeight MDRKMethod.t3_1 i - (1 / 3 : ℝ) * M.c i ^ 3) ^ 2 :=
      fun i ↦ mul_nonneg (hbb_nn i).1 (sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hsq_zero i0 (Finset.mem_univ _)
  have hst_eq : M.stageTreeWeight MDRKMethod.t3_1 i0 = (1 / 3 : ℝ) * M.c i0 ^ 3 := by
    rcases mul_eq_zero.mp hterm_sq with hbz | hdiff
    · exact absurd hbz hb0.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)
  have hst_zero : M.stageTreeWeight MDRKMethod.t3_1 i0 = 0 := by
    rw [MDRKMethod.stageTreeWeight_t3_1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.pow_apply]
    have hA_zero : ∑ j : Fin s, M.A i0 j * M.c j ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hji : j < i0
      · rcases hmin j hji with hbj0 | hcj0
        · rcases mul_eq_zero.mp ((hzero_prop j hbj0).1 i0) with hbi | hAij
          · exact absurd hbi hb0.ne'
          · rw [hAij, zero_mul]
        · rw [hcj0]; ring
      · rw [(MDRKMethod.isExplicit_iff.mp hExp i0 j (not_lt.mp hji)).1, zero_mul]
    have hAd_zero : ∑ j : Fin s, M.Adot i0 j * M.c j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hji : j < i0
      · rcases hmin j hji with hbj0 | hcj0
        · rcases mul_eq_zero.mp ((hzero_prop j hbj0).2 i0) with hbi | hAdij
          · exact absurd hbi hb0.ne'
          · rw [hAdij, zero_mul]
        · rw [hcj0, mul_zero]
      · rw [(MDRKMethod.isExplicit_iff.mp hExp i0 j (not_lt.mp hji)).2, zero_mul]
    rw [hA_zero, hAd_zero]; ring
  rw [hst_zero] at hst_eq
  have hc_pow : M.c i0 ^ 3 = 0 := by linarith
  exact hc0 (eq_zero_of_pow_eq_zero hc_pow)

end Optimal3s4pAndBarrier

/-! ### Part 2: Section 3.3 Negative Derivative Condition (`sec:ND`) -/

section SectionND

/-- Remark 2 (strictness separation): on `ℝ` with `abs`, `fun x ↦ x ^ 3` satisfies the
unconditional implicit negative derivative condition (`SatisfiesImplicitNegDeriv`). -/
theorem cube_satisfiesImplicitNegDeriv :
    SatisfiesImplicitNegDeriv abs (fun x : ℝ ↦ x ^ 3) := by
  rw [satisfiesImplicitNegDeriv_iff]
  intro dt hdt u y hy
  have hsq : u = y * (1 + dt ^ 2 * y ^ 2) := by
    calc u = y + dt ^ 2 • y ^ 3 := by linarith [show dt ^ 2 • y ^ 3 = dt ^ 2 * y ^ 3 by rfl]
      _ = y * (1 + dt ^ 2 * y ^ 2) := by simp [smul_eq_mul]; ring
  have h1 : 1 ≤ 1 + dt ^ 2 * y ^ 2 := by nlinarith [sq_nonneg dt, sq_nonneg y]
  have habs : |1 + dt ^ 2 * y ^ 2| = 1 + dt ^ 2 * y ^ 2 := abs_of_pos (by linarith)
  calc |y| = |y| * 1 := (mul_one _).symm
    _ ≤ |y| * (1 + dt ^ 2 * y ^ 2) := mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
    _ = |y| * |1 + dt ^ 2 * y ^ 2| := by rw [habs]
    _ = |y * (1 + dt ^ 2 * y ^ 2)| := (abs_mul _ _).symm
    _ = |u| := by rw [← hsq]

/-- Remark 2 (strictness separation): `fun x ↦ x ^ 3` fails `SatisfiesExplicitNegDeriv` on `ℝ`
with `abs` for every `dtND > 0`. -/
theorem not_satisfiesExplicitNegDeriv_cube {dtND : ℝ} (hdt : 0 < dtND) :
    ¬ SatisfiesExplicitNegDeriv abs (fun x : ℝ ↦ x ^ 3) dtND := by
  intro hND
  rw [satisfiesExplicitNegDeriv_iff] at hND
  let u : ℝ := 2 / dtND
  have hu := hND dtND ⟨hdt.le, le_rfl⟩ u
  have hdtne : dtND ≠ 0 := hdt.ne'
  have heq : u - dtND ^ 2 • u ^ 3 = -(6 / dtND) := by
    simp only [smul_eq_mul, u]; field_simp; ring
  rw [heq, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity : 0 < u)] at hu
  have hcontra : 2 / dtND < 6 / dtND := div_lt_div_of_pos_right (by norm_num) hdt
  linarith

private lemma implicit_stage_combo_le {E : Type*} [AddCommGroup E] [Module ℝ E] {J : E → ℝ}
    (hJ : ConvexOn ℝ Set.univ J) {s : ℕ} (M : ImplicitMDRKMethod s)
    (hr_nn : ∀ i : Fin s, 0 ≤ M.rVec i) (hP_nn : ∀ i j : Fin s, 0 ≤ M.P i j)
    {u0 : E} {y : Fin s → E} (i : Fin s) (ih : ∀ j : Fin s, j < i → J (y j) ≤ J u0) :
    J (M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j) ≤ J u0 := by
  let S_lt := Finset.univ.filter (· < i)
  have hsum_P : ∑ j : Fin s, M.P i j • y j = ∑ j ∈ S_lt, M.P i j • y j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hij : i ≤ j :=
      le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    rw [M.P_strictLower i j hij, zero_smul]
  have hsum_w : M.rVec i + ∑ j ∈ S_lt, M.P i j = 1 := by
    have hP_sub : ∑ j ∈ S_lt, M.P i j = ∑ j : Fin s, M.P i j := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      exact M.P_strictLower i j
        (le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    rw [hP_sub, M.rVec_apply]; ring
  let ι := Unit ⊕ Fin s
  let s1 : Finset ι := {Sum.inl ()}
  let s2 : Finset ι := S_lt.image Sum.inr
  let t_idx : Finset ι := s1 ∪ s2
  let w : ι → ℝ := fun x ↦ match x with
    | Sum.inl _ => M.rVec i
    | Sum.inr j => M.P i j
  let p : ι → E := fun x ↦ match x with
    | Sum.inl _ => u0
    | Sum.inr j => y j
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]; intro x hx hm
    simp only [s1, s2, Finset.mem_singleton, Finset.mem_image] at hx hm
    subst hx; rcases hm with ⟨j, _, hj⟩; cases hj
  have hsum_t : ∑ x ∈ t_idx, w x = 1 := by
    change ∑ x ∈ s1 ∪ s2, w x = 1
    rw [Finset.sum_union hdisj]
    simp only [s1, s2, Finset.sum_singleton]
    rw [Finset.sum_image (fun a _ b _ h ↦ Sum.inr.inj h)]
    exact hsum_w
  have hcomb : M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j = ∑ x ∈ t_idx, w x • p x := by
    change M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j = ∑ x ∈ s1 ∪ s2, w x • p x
    rw [Finset.sum_union hdisj]
    simp only [s1, s2, Finset.sum_singleton]
    rw [Finset.sum_image (fun a _ b _ h ↦ Sum.inr.inj h)]
    dsimp [w, p]; rw [hsum_P]
  have hw_nn : ∀ x ∈ t_idx, 0 ≤ w x := fun x _ ↦ by
    rcases x with ⟨⟩ | j
    · exact hr_nn i
    · exact hP_nn i j
  have hjens := hJ.map_sum_le (p := p) hw_nn hsum_t (fun _ _ ↦ Set.mem_univ _)
  rw [← hcomb] at hjens
  have hJ_bd : ∀ x ∈ t_idx, J (p x) ≤ J u0 := fun x hx ↦ by
    simp only [t_idx, s1, s2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx
    rcases x with ⟨⟩ | j
    · exact le_rfl
    · have hjlt : j < i := by
        rcases hx with h | ⟨a, ha, h⟩
        · cases h
        · obtain rfl := Sum.inr.inj h
          exact (Finset.mem_filter.mp ha).2
      exact ih j hjlt
  calc J (M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j)
      ≤ ∑ x ∈ t_idx, w x * J (p x) := by simpa [smul_eq_mul] using hjens
    _ ≤ ∑ x ∈ t_idx, w x * J u0 :=
        Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hJ_bd x hx) (hw_nn x hx)
    _ = (∑ x ∈ t_idx, w x) * J u0 := by rw [← Finset.sum_mul]
    _ = J u0 := by rw [hsum_t, one_mul]

/-- **Theorem 4**: If `J` is convex on `E`, `G` satisfies the forward
Euler condition with `dtFE > 0`, `Gdot` satisfies the unconditional implicit negative derivative
condition, and `M : ImplicitMDRKMethod s` (`[NeZero s]`) has valid Shu–Osher signs
(`R e ≥ 0, P ≥ 0, d ≥ 0, ddot ≤ 0`), then for EVERY `dt ≥ 0` and every stage solution
`M.IsStageSolution G Gdot dt u0 y u1`, one has `J u1 ≤ J u0`. -/
theorem implicitMDRK_unconditional_ssp {s : ℕ} [NeZero s] {E : Type*} [AddCommGroup E]
    [Module ℝ E] {J : E → ℝ} (hJ : ConvexOn ℝ Set.univ J)
    {G Gdot : E → E} {dtFE : ℝ} (hdtFE : 0 < dtFE)
    (hFE : SatisfiesForwardEuler J G dtFE)
    (hND : SatisfiesImplicitNegDeriv J Gdot)
    {M : ImplicitMDRKMethod s} (hValid : M.isValidCoeffs)
    {dt : ℝ} (hdt : 0 ≤ dt) {u0 : E} {y : Fin s → E} {u1 : E}
    (hSol : M.IsStageSolution G Gdot dt u0 y u1) :
    J u1 ≤ J u0 := by
  rcases ImplicitMDRKMethod.isValidCoeffs_iff.mp hValid with ⟨hr_nn, hP_nn, hd_nn, hdd_np⟩
  rcases ImplicitMDRKMethod.isStageSolution_iff.mp hSol with ⟨hstage, hu1⟩
  have hJ_stage : ∀ i : Fin s, J (y i) ≤ J u0 := by
    intro i
    obtain ⟨k, hk⟩ := i
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      let i : Fin s := ⟨k, hk⟩
      let x_i : E := M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j
      have hJ_x : J x_i ≤ J u0 :=
        implicit_stage_combo_le hJ M hr_nn hP_nn i fun j hj ↦ ih j.1 hj j.2
      let α : ℝ := dt * M.d i
      let β : ℝ := -(dt ^ 2 * M.ddot i)
      have hα : 0 ≤ α := mul_nonneg hdt (hd_nn i)
      have hβ : 0 ≤ β := by
        have hle : dt ^ 2 * M.ddot i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg dt) (hdd_np i)
        linarith
      let r : ℝ := α / dtFE + 1
      have hr_pos : 0 < r := by positivity
      have hr1_pos : 0 < r + 1 := by positivity
      let s_fe : ℝ := α / r
      have hs_mem : s_fe ∈ Set.Icc 0 dtFE := by
        refine ⟨div_nonneg hα hr_pos.le, (div_le_iff₀ hr_pos).mpr ?_⟩
        have hle : α / dtFE ≤ r := by simp [r]
        have hdt_ne := hdtFE.ne'
        calc α = dtFE * (α / dtFE) := by field_simp
          _ ≤ dtFE * r := mul_le_mul_of_nonneg_left hle hdtFE.le
      let w : E := y i + s_fe • G (y i)
      have hJw : J w ≤ J (y i) := satisfiesForwardEuler_iff.mp hFE s_fe hs_mem (y i)
      let u_rhs : E := (1 / (r + 1)) • x_i + (r / (r + 1)) • w
      have hy_eq : y i = x_i + α • G (y i) - β • Gdot (y i) := by
        have hs := hstage i
        change y i = x_i + α • G (y i) + (dt ^ 2 * M.ddot i) • Gdot (y i) at hs
        have hneg : -(β • Gdot (y i)) = (dt ^ 2 * M.ddot i) • Gdot (y i) := by
          dsimp [β]; rw [neg_smul, neg_neg]
        rw [sub_eq_add_neg, hneg, ← hs]
      have hy_comb : y i = u_rhs - (β / (r + 1)) • Gdot (y i) := by
        have hr_ne := hr_pos.ne'
        have hr1_ne := hr1_pos.ne'
        have hscal : r / (r + 1) * s_fe = (1 / (r + 1)) * α := by dsimp [s_fe]; field_simp
        have hsum : 1 / (r + 1) + r / (r + 1) = 1 := by field_simp; ring
        have hdiv : (1 / (r + 1)) * β = β / (r + 1) := by ring
        have hy' : u_rhs - (β / (r + 1)) • Gdot (y i) = y i := by
          calc u_rhs - (β / (r + 1)) • Gdot (y i)
              = (1 / (r + 1)) • (x_i + α • G (y i) - β • Gdot (y i)) +
                  (r / (r + 1)) • y i := by
                  simp only [u_rhs, w, smul_add, smul_sub, smul_smul, hscal, hdiv]
                  module
            _ = (1 / (r + 1)) • y i + (r / (r + 1)) • y i := by rw [← hy_eq]
            _ = (1 / (r + 1) + r / (r + 1)) • y i := by rw [← add_smul]
            _ = y i := by rw [hsum, one_smul]
        exact hy'.symm
      have hJu : J u_rhs ≤ 1 / (r + 1) * J x_i + r / (r + 1) * J (y i) := by
        have hsum : 1 / (r + 1) + r / (r + 1) = 1 := by
          have := hr1_pos.ne'; field_simp; ring
        have hj := hJ.2 (Set.mem_univ x_i) (Set.mem_univ w)
          (by positivity : 0 ≤ 1 / (r + 1)) (by positivity : 0 ≤ r / (r + 1)) hsum
        rw [← show u_rhs = (1 / (r + 1)) • x_i + (r / (r + 1)) • w from rfl] at hj
        simp only [smul_eq_mul] at hj
        exact hj.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hJw (by positivity)))
      have hJyi_x : J (y i) ≤ J u_rhs := by
        rcases eq_or_lt_of_le hβ with hβ0 | hβpos
        · rw [← hβ0, zero_div, zero_smul, sub_zero] at hy_comb; rw [hy_comb]
        · let dt' : ℝ := Real.sqrt (β / (r + 1))
          have hdt'_pos : 0 < dt' := Real.sqrt_pos.mpr (div_pos hβpos hr1_pos)
          have hdt'_sq : dt' ^ 2 = β / (r + 1) := Real.sq_sqrt (div_nonneg hβ hr1_pos.le)
          rw [← hdt'_sq] at hy_comb
          exact satisfiesImplicitNegDeriv_iff.mp hND dt' hdt'_pos u_rhs (y i) hy_comb
      have hfin : J (y i) ≤ 1 / (r + 1) * J x_i + r / (r + 1) * J (y i) := hJyi_x.trans hJu
      have hmul := mul_le_mul_of_nonneg_left hfin hr1_pos.le
      have hr1_ne := hr1_pos.ne'
      have hsimp : (r + 1) * (1 / (r + 1) * J x_i + r / (r + 1) * J (y i)) =
          J x_i + r * J (y i) := by field_simp
      have hJyi_le_x : J (y i) ≤ J x_i := by linarith
      exact hJyi_le_x.trans hJ_x
  rw [hu1]
  exact hJ_stage (lastIdx s)

/-- **Remark 3 (Order barrier for nonnegative second-derivative implicit MDRK)**: No implicit
MDRK method `M : ImplicitMDRKMethod s` (`[NeZero s]`) with `rVec ≥ 0, P ≥ 0, ddot ≥ 0`
can have order `p ≥ 2` (`¬ M.toMDRKMethod.IsOrderTwo`). -/
theorem not_isOrderTwo_of_nonneg_implicitMDRK {s : ℕ} [NeZero s] (M : ImplicitMDRKMethod s)
    (hr : ∀ i : Fin s, 0 ≤ M.rVec i)
    (hP : ∀ i j : Fin s, 0 ≤ M.P i j)
    (hdd : ∀ i : Fin s, 0 ≤ M.ddot i) :
    ¬ M.toMDRKMethod.IsOrderTwo := by
  intro hOrd2
  obtain ⟨h1, h2⟩ := MDRKMethod.isOrderTwo_iff.mp hOrd2
  let K : Matrix (Fin s) (Fin s) ℝ := (1 - M.P)⁻¹
  let v : Fin s → ℝ := fun j ↦ K (lastIdx s) j
  let b : Fin s → ℝ := M.toMDRKMethod.b
  let bdot : Fin s → ℝ := M.toMDRKMethod.bdot
  let c : Fin s → ℝ := M.toMDRKMethod.c
  have hK_nn : ∀ i j : Fin s, 0 ≤ K i j :=
    inv_one_sub_nonneg_of_isStrictlyLower (Matrix.isStrictlyLower_iff.mpr M.P_strictLower) hP
  have hv_nn : ∀ j : Fin s, 0 ≤ v j := fun j ↦ hK_nn (lastIdx s) j
  have hcancel := one_sub_inv_mul_cancel (Matrix.isStrictlyLower_iff.mpr M.P_strictLower)
  have hK_left : K * (1 - M.P) = 1 := hcancel.1
  have hK_right : (1 - M.P) * K = 1 := hcancel.2
  have hb_eq : ∀ j : Fin s, b j = v j * M.d j := fun j ↦ by
    change M.toMDRKMethod.b j = K (lastIdx s) j * M.d j
    rw [M.toMDRKMethod_b]
    simp [Matrix.mul_diagonal, K]
  have hbd_eq : ∀ j : Fin s, bdot j = v j * M.ddot j := fun j ↦ by
    change M.toMDRKMethod.bdot j = K (lastIdx s) j * M.ddot j
    rw [M.toMDRKMethod_bdot]
    simp [Matrix.mul_diagonal, K]
  have hc_rel : ∀ j : Fin s, c j - ∑ k : Fin s, M.P j k * c k = M.d j := by
    have hc_vec : c = K *ᵥ M.d := by
      ext j
      simp only [c, MDRKMethod.c_apply, M.toMDRKMethod_A, Matrix.mulVec, dotProduct,
        Matrix.mul_diagonal]
      rfl
    have hmul : (1 - M.P) *ᵥ c = M.d := by
      rw [hc_vec, Matrix.mulVec_mulVec, hK_right, Matrix.one_mulVec]
    intro j
    have hj := congrFun hmul j
    change ((1 - M.P) *ᵥ c) j = M.d j at hj
    rw [Matrix.mulVec] at hj
    simp only [dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul,
      ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at hj
    exact hj
  have hv_rel : ∀ k : Fin s, v k - ∑ j : Fin s, v j * M.P j k =
      if lastIdx s = k then 1 else 0 := fun k ↦ by
    have hkj := congrFun (congrFun hK_left (lastIdx s)) k
    change (K * (1 - M.P)) (lastIdx s) k = (1 : Matrix (Fin s) (Fin s) ℝ) (lastIdx s) k at hkj
    rw [Matrix.mul_apply, Matrix.one_apply] at hkj
    simp only [Matrix.sub_apply, Matrix.one_apply, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hkj
    exact hkj
  have hc_last : c (lastIdx s) = 1 := by
    have h1' : ∑ j : Fin s, b j = 1 := by simpa [b, MDRKMethod.isOrderOne_iff, dotProduct] using h1
    calc c (lastIdx s)
        = ∑ k : Fin s, (if lastIdx s = k then (1 : ℝ) else 0) * c k := by simp
      _ = ∑ k : Fin s, (v k - ∑ j : Fin s, v j * M.P j k) * c k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hv_rel k]
      _ = (∑ j : Fin s, v j * c j) - ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c k := by
          simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]
      _ = ∑ j : Fin s, v j * (c j - ∑ k : Fin s, M.P j k * c k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ j : Fin s, b j := Finset.sum_congr rfl fun j _ ↦ by rw [hc_rel j, ← hb_eq j]
      _ = 1 := h1'
  have hid : 2 * (b ⬝ᵥ c) - c (lastIdx s) ^ 2 =
      (∑ j : Fin s, v j * M.rVec j * c j ^ 2) +
        ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * (c j - c k) ^ 2 := by
    have hsum_P_c : ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c k ^ 2 =
        ∑ k : Fin s, v k * c k ^ 2 - c (lastIdx s) ^ 2 := by
      calc ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c k ^ 2
          = ∑ k : Fin s, (∑ j : Fin s, v j * M.P j k) * c k ^ 2 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
        _ = ∑ k : Fin s, (v k - if lastIdx s = k then 1 else 0) * c k ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hk := hv_rel k
              have hk' : ∑ j : Fin s, v j * M.P j k = v k - if lastIdx s = k then 1 else 0 := by
                linarith
              rw [hk']
        _ = ∑ k : Fin s, v k * c k ^ 2 - c (lastIdx s) ^ 2 := by
            simp [sub_mul, Finset.sum_sub_distrib]
    have hbc_expand : 2 * (b ⬝ᵥ c) = 2 * (∑ j : Fin s, v j * c j ^ 2) -
        2 * ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c j * c k := by
      have hdot : b ⬝ᵥ c = (∑ j : Fin s, v j * c j ^ 2) -
          ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c j * c k := by
        calc b ⬝ᵥ c = ∑ j : Fin s, v j * (c j - ∑ k : Fin s, M.P j k * c k) * c j := by
              simp only [dotProduct]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hb_eq j, hc_rel j]
          _ = (∑ j : Fin s, v j * c j ^ 2) -
                ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c j * c k := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
              congr 1
              · ring
              · exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdot]; ring
    have hr1 : ∑ j : Fin s, v j * M.rVec j * c j ^ 2 = (∑ j : Fin s, v j * c j ^ 2) -
        ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c j ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [M.rVec_apply, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
    have hp1 : ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * (c j - c k) ^ 2 =
        (∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c j ^ 2) -
          2 * (∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c j * c k) +
          ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c k ^ 2 := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hr1, hp1, hsum_P_c, hbc_expand]; ring
  have hr_sum_nn : 0 ≤ ∑ j : Fin s, v j * M.rVec j * c j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hv_nn j) (hr j)) (sq_nonneg _)
  have hP_sum_nn : 0 ≤ ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * (c j - c k) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hv_nn j) (hP j k)) (sq_nonneg _)
  have hbc_ge : 1 / 2 ≤ b ⬝ᵥ c := by rw [hc_last] at hid; linarith
  have hbd_nn : 0 ≤ bdot ⬝ᵥ 1 := by
    simp only [dotProduct, Pi.one_apply, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ by rw [hbd_eq j]; exact mul_nonneg (hv_nn j) (hdd j)
  have hsum_gt : 1 / 2 < b ⬝ᵥ c := by
    by_contra hle
    have hbc_eq : b ⬝ᵥ c = 1 / 2 := le_antisymm (not_lt.mp hle) hbc_ge
    rw [hc_last, hbc_eq] at hid
    have hr_sum_z : ∑ j : Fin s, v j * M.rVec j * c j ^ 2 = 0 := by linarith
    have hP_sum_z : ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * (c j - c k) ^ 2 = 0 := by linarith
    have hr_each : ∀ j : Fin s, v j * M.rVec j * c j = 0 := fun j ↦ by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (hv_nn j') (hr j')) (sq_nonneg _)).mp hr_sum_z j
          (Finset.mem_univ _)
      rcases mul_eq_zero.mp hterm with hv0 | hc2
      · rw [hv0, zero_mul]
      · rw [sq_eq_zero_iff.mp hc2, mul_zero]
    have hP_each : ∀ j k : Fin s, v j * M.P j k * (c j - c k) = 0 := fun j k ↦ by
      have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        Finset.sum_nonneg fun k' _ ↦
          mul_nonneg (mul_nonneg (hv_nn j') (hP j' k')) (sq_nonneg _)).mp hP_sum_z j
            (Finset.mem_univ _)
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
        mul_nonneg (mul_nonneg (hv_nn j) (hP j k')) (sq_nonneg _)).mp hrow k
          (Finset.mem_univ _)
      rcases mul_eq_zero.mp hterm with hv0 | hdiff
      · rw [hv0, zero_mul]
      · rw [sq_eq_zero_iff.mp hdiff, mul_zero]
    have h1' : ∑ j : Fin s, v j * M.rVec j * c j =
        (∑ j : Fin s, v j * c j) - ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [M.rVec_apply, mul_sub, sub_mul, mul_one, Finset.mul_sum, Finset.sum_mul]
    have h2' : ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * (c j - c k) =
        (∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * c j) -
          ∑ k : Fin s, (∑ j : Fin s, v j * M.P j k) * c k := by
      rw [Finset.sum_comm]; simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    have hsub : (∑ j : Fin s, v j * c j) - ∑ k : Fin s, (∑ j : Fin s, v j * M.P j k) * c k =
        1 := by
      rw [← Finset.sum_sub_distrib]
      have heq : ∑ k : Fin s, (v k * c k - (∑ j : Fin s, v j * M.P j k) * c k) =
          ∑ k : Fin s, (if lastIdx s = k then (1 : ℝ) else 0) * c k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, hv_rel k]
      rw [heq]; simp [hc_last]
    have hzero : (∑ j : Fin s, v j * M.rVec j * c j) +
        ∑ j : Fin s, ∑ k : Fin s, v j * M.P j k * (c j - c k) = 0 := by
      rw [Finset.sum_eq_zero (fun j _ ↦ hr_each j),
        Finset.sum_eq_zero (fun j _ ↦ Finset.sum_eq_zero (fun k _ ↦ hP_each j k)), add_zero]
    linarith
  linarith

/-- One-stage second-order implicit Taylor method (`implicit2p`). -/
noncomputable def implicit2p : ImplicitMDRKMethod 1 where
  P := 0
  P_strictLower := fun _ _ _ ↦ rfl
  d := ![1]
  ddot := ![(-1 / 2 : ℝ)]

/-- `implicit2p` satisfies the Theorem 4 Shu–Osher coefficient sign conditions. -/
theorem implicit2p_isValidCoeffs : implicit2p.isValidCoeffs := by
  rw [ImplicitMDRKMethod.isValidCoeffs_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> (try fin_cases j) <;> simp [implicit2p]
  norm_num

/-- `implicit2p.toMDRKMethod` has order 2 (`IsOrderTwo`). -/
theorem implicit2p_isOrderTwo : implicit2p.toMDRKMethod.IsOrderTwo := by
  have hK : (1 - implicit2p.P)⁻¹ = 1 := by
    have h1 : 1 - implicit2p.P = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [implicit2p]
    rw [h1, inv_one]
  have hA : implicit2p.toMDRKMethod.A = !![1] := by
    rw [ImplicitMDRKMethod.toMDRKMethod_A, hK, Matrix.one_mul]
    ext i j; fin_cases i; fin_cases j; simp [implicit2p]
  have hAd : implicit2p.toMDRKMethod.Adot = !![(-1 / 2 : ℝ)] := by
    rw [ImplicitMDRKMethod.toMDRKMethod_Adot, hK, Matrix.one_mul]
    ext i j; fin_cases i; fin_cases j; simp [implicit2p]
  have hb : implicit2p.toMDRKMethod.b = ![1] := by
    ext j; fin_cases j
    rw [ImplicitMDRKMethod.toMDRKMethod_b, hK]; simp [implicit2p]
  have hbd : implicit2p.toMDRKMethod.bdot = ![(-1 / 2 : ℝ)] := by
    ext j; fin_cases j
    rw [ImplicitMDRKMethod.toMDRKMethod_bdot, hK]; simp [implicit2p]
  have hc : implicit2p.toMDRKMethod.c = ![1] := by
    ext i; fin_cases i; rw [MDRKMethod.c_apply, hA]; simp
  rw [MDRKMethod.isOrderTwo_iff, MDRKMethod.isOrderOne_iff, hb, hbd, hc]
  constructor
  · simp [dotProduct]
  · simp [dotProduct]; norm_num

/-- Two-stage third-order unconditionally SSP implicit MDRK method (`implicit3p`). -/
noncomputable def implicit3p : ImplicitMDRKMethod 2 where
  P := !![0, 0; 1, 0]
  P_strictLower := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  d := ![0, 1]
  ddot := ![(-1 / 6 : ℝ), (-1 / 3 : ℝ)]

/-- `implicit3p` satisfies the Theorem 4 Shu–Osher coefficient sign conditions. -/
theorem implicit3p_isValidCoeffs : implicit3p.isValidCoeffs := by
  rw [ImplicitMDRKMethod.isValidCoeffs_iff]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> (try fin_cases j) <;> simp [implicit3p, Fin.sum_univ_two] <;> norm_num

/-- `implicit3p.toMDRKMethod` has order 3 (`IsOrderThree`). -/
theorem implicit3p_isOrderThree : implicit3p.toMDRKMethod.IsOrderThree := by
  have hK : (1 - implicit3p.P)⁻¹ = !![1, 0; 1, 1] := by
    have hcancel := one_sub_inv_mul_cancel (Matrix.isStrictlyLower_iff.mpr implicit3p.P_strictLower)
    have h1 : (1 - implicit3p.P) * !![1, 0; 1, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, implicit3p]
    calc (1 - implicit3p.P)⁻¹ = (1 - implicit3p.P)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 - implicit3p.P)⁻¹ * ((1 - implicit3p.P) * !![1, 0; 1, 1]) := by rw [h1]
      _ = ((1 - implicit3p.P)⁻¹ * (1 - implicit3p.P)) * !![1, 0; 1, 1] :=
          (Matrix.mul_assoc _ _ _).symm
      _ = !![1, 0; 1, 1] := by rw [hcancel.1, Matrix.one_mul]
  have hA : implicit3p.toMDRKMethod.A = !![0, 0; 0, 1] := by
    rw [ImplicitMDRKMethod.toMDRKMethod_A, hK]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal, implicit3p]
  have hAd : implicit3p.toMDRKMethod.Adot = !![(-1 / 6 : ℝ), 0; (-1 / 6 : ℝ), (-1 / 3 : ℝ)] := by
    rw [ImplicitMDRKMethod.toMDRKMethod_Adot, hK]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal, implicit3p]
  have hb : implicit3p.toMDRKMethod.b = ![0, 1] := by
    ext j; rw [ImplicitMDRKMethod.toMDRKMethod_b, hK]
    fin_cases j <;> simp [implicit3p]
  have hbd : implicit3p.toMDRKMethod.bdot = ![(-1 / 6 : ℝ), (-1 / 3 : ℝ)] := by
    ext j; rw [ImplicitMDRKMethod.toMDRKMethod_bdot, hK]
    fin_cases j <;> simp [implicit3p]
  have hc : implicit3p.toMDRKMethod.c = ![0, 1] := by
    ext i; fin_cases i <;> (rw [MDRKMethod.c_apply, hA]; simp [Fin.sum_univ_two])
  have hcd : implicit3p.toMDRKMethod.cdot = ![(-1 / 6 : ℝ), (-1 / 2 : ℝ)] := by
    ext i
    fin_cases i
    · rw [MDRKMethod.cdot_apply, hAd]; simp [Fin.sum_univ_two]
    · rw [MDRKMethod.cdot_apply, hAd]; simp [Fin.sum_univ_two]; norm_num
  rw [MDRKMethod.isOrderThree_iff, MDRKMethod.isOrderTwo_iff, MDRKMethod.isOrderOne_iff,
    hA, hb, hbd, hc, hcd]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> norm_num

/-- Five-stage fourth-order unconditionally SSP implicit MDRK method (`implicit5s4p`). -/
noncomputable def implicit5s4p : ImplicitMDRKMethod 5 where
  P :=
    !![0, 0, 0, 0, 0;
       1, 0, 0, 0, 0;
       (0.084036809261019 : ℝ), (0.915963190738981 : ℝ), 0, 0, 0;
       (0.001511648458457 : ℝ), 0, (0.090254853867587 : ℝ), 0, 0;
       0, 0, 0, 1, 0]
  P_strictLower := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  d :=
    ![(0.660949255604937 : ℝ),
      (0.242201390400848 : ℝ),
      (1.137542996287740 : ℝ),
      (0.191388711018110 : ℝ),
      (0.625266691721946 : ℝ)]
  ddot :=
    ![(-0.177750705279127 : ℝ),
      (-0.354733903778084 : ℝ),
      (-0.403963513682271 : ℝ),
      (-0.161628266349058 : ℝ),
      (-0.218859021269943 : ℝ)]

/-- Explicit Shu–Osher prior-step weights `implicit5s4p.rVec`. -/
theorem implicit5s4p_rVec_eq :
    implicit5s4p.rVec = ![1, 0, 0, (0.908233497673956 : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [ImplicitMDRKMethod.rVec_apply, Fin.sum_univ_five, implicit5s4p] <;> norm_num

/-- `implicit5s4p` satisfies the Theorem 4 Shu–Osher coefficient sign conditions. -/
theorem implicit5s4p_isValidCoeffs : implicit5s4p.isValidCoeffs := by
  rw [ImplicitMDRKMethod.isValidCoeffs_iff, implicit5s4p_rVec_eq]
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    fin_cases i <;> (try fin_cases j) <;> simp [implicit5s4p] <;> norm_num

/-- Maximum absolute residual over all 8 algebraic order-4 conditions (`IsOrderOne` through
`IsOrderFour`) for an `MDRKMethod s`. -/
noncomputable def maxOrderFourResidual {s : ℕ} (M : MDRKMethod s) : ℝ :=
  let r1 := |M.b ⬝ᵥ 1 - 1|
  let r2 := |M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 - 1 / 2|
  let r3a := |M.b ⬝ᵥ (M.c ^ 2) + 2 * (M.bdot ⬝ᵥ M.c) - 1 / 3|
  let r3b := |M.b ⬝ᵥ (M.A *ᵥ M.c) + M.b ⬝ᵥ M.cdot + M.bdot ⬝ᵥ M.c - 1 / 6|
  let r4a := |M.b ⬝ᵥ (M.c ^ 3) + 3 * (M.bdot ⬝ᵥ (M.c ^ 2)) - 1 / 4|
  let r4b := |(M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.c ^ 2) +
    M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) - 1 / 8|
  let r4c := |(M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) + 2 * (M.b ⬝ᵥ (M.Adot *ᵥ M.c)) +
    M.bdot ⬝ᵥ (M.c ^ 2)) - 1 / 12|
  let r4d := |(M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.A *ᵥ M.cdot) + M.b ⬝ᵥ (M.Adot *ᵥ M.c) +
    M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) - 1 / 24|
  max r1 (max r2 (max r3a (max r3b (max r4a (max r4b (max r4c r4d))))))

lemma maxOrderFourResidual_def {s : ℕ} (M : MDRKMethod s) :
    maxOrderFourResidual M =
      let r1 := |M.b ⬝ᵥ 1 - 1|
      let r2 := |M.b ⬝ᵥ M.c + M.bdot ⬝ᵥ 1 - 1 / 2|
      let r3a := |M.b ⬝ᵥ (M.c ^ 2) + 2 * (M.bdot ⬝ᵥ M.c) - 1 / 3|
      let r3b := |M.b ⬝ᵥ (M.A *ᵥ M.c) + M.b ⬝ᵥ M.cdot + M.bdot ⬝ᵥ M.c - 1 / 6|
      let r4a := |M.b ⬝ᵥ (M.c ^ 3) + 3 * (M.bdot ⬝ᵥ (M.c ^ 2)) - 1 / 4|
      let r4b := |(M.b ⬝ᵥ (M.c * (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.c * M.cdot) + M.bdot ⬝ᵥ (M.c ^ 2) +
        M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) - 1 / 8|
      let r4c := |(M.b ⬝ᵥ (M.A *ᵥ (M.c ^ 2)) + 2 * (M.b ⬝ᵥ (M.Adot *ᵥ M.c)) +
        M.bdot ⬝ᵥ (M.c ^ 2)) - 1 / 12|
      let r4d := |(M.b ⬝ᵥ (M.A *ᵥ (M.A *ᵥ M.c)) + M.b ⬝ᵥ (M.A *ᵥ M.cdot) +
        M.b ⬝ᵥ (M.Adot *ᵥ M.c) + M.bdot ⬝ᵥ (M.A *ᵥ M.c) + M.bdot ⬝ᵥ M.cdot) - 1 / 24|
      max r1 (max r2 (max r3a (max r3b (max r4a (max r4b (max r4c r4d)))))) := by rfl

private lemma maxOrderFourResidual_nonneg {s : ℕ} (M : MDRKMethod s) :
    0 ≤ maxOrderFourResidual M := by
  exact le_trans (abs_nonneg _) (le_max_left _ _)

/-- Equivalence between `MDRKMethod.IsOrderFour` and vanishing `maxOrderFourResidual`. -/
theorem isOrderFour_iff_maxOrderFourResidual_eq_zero {s : ℕ} (M : MDRKMethod s) :
    M.IsOrderFour ↔ maxOrderFourResidual M = 0 := by
  have hle : maxOrderFourResidual M = 0 ↔ maxOrderFourResidual M ≤ 0 :=
    ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (maxOrderFourResidual_nonneg M)⟩
  rw [hle, maxOrderFourResidual_def]
  simp only [max_le_iff, abs_nonpos_iff, sub_eq_zero, MDRKMethod.isOrderFour_iff,
    MDRKMethod.isOrderThree_iff, MDRKMethod.isOrderTwo_iff, MDRKMethod.isOrderOne_iff, and_assoc]

attribute [irreducible] maxOrderFourResidual

/-- `implicit5s4p` satisfies all fourth-order conditions within `10⁻¹⁴`. -/
theorem implicit5s4p_maxOrderFourResidual_lt :
    maxOrderFourResidual implicit5s4p.toMDRKMethod < 1e-14 := by
  let p10 : ℝ := (1 : ℝ)
  let p20 : ℝ := (0.084036809261019 : ℝ)
  let p21 : ℝ := (0.915963190738981 : ℝ)
  let p30 : ℝ := (0.001511648458457 : ℝ)
  let p32 : ℝ := (0.090254853867587 : ℝ)
  let p43 : ℝ := (1 : ℝ)
  let k20 : ℝ := p20 + p21 * p10
  let k30 : ℝ := p30 + p32 * k20
  let k31 : ℝ := p32 * p21
  let K0 : Matrix (Fin 5) (Fin 5) ℝ :=
    !![1, 0, 0, 0, 0;
       p10, 1, 0, 0, 0;
       k20, p21, 1, 0, 0;
       k30, k31, p32, 1, 0;
       k30, k31, p32, p43, 1]
  have hK : (1 - implicit5s4p.P)⁻¹ = K0 := by
    have hcancel :=
      one_sub_inv_mul_cancel (Matrix.isStrictlyLower_iff.mpr implicit5s4p.P_strictLower)
    have h1 : (1 - implicit5s4p.P) * K0 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [K0, p10, p20, p21, p30, p32, p43, k20, k30, k31, Matrix.mul_apply,
          Fin.sum_univ_five, implicit5s4p] <;> ring
    calc (1 - implicit5s4p.P)⁻¹ = (1 - implicit5s4p.P)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 - implicit5s4p.P)⁻¹ * ((1 - implicit5s4p.P) * K0) := by rw [h1]
      _ = ((1 - implicit5s4p.P)⁻¹ * (1 - implicit5s4p.P)) * K0 := (Matrix.mul_assoc _ _ _).symm
      _ = K0 := by rw [hcancel.1, Matrix.one_mul]
  have hA : implicit5s4p.toMDRKMethod.A = K0 * Matrix.diagonal implicit5s4p.d := by
    rw [ImplicitMDRKMethod.toMDRKMethod_A, hK]
  have hAd : implicit5s4p.toMDRKMethod.Adot = K0 * Matrix.diagonal implicit5s4p.ddot := by
    rw [ImplicitMDRKMethod.toMDRKMethod_Adot, hK]
  have hb : implicit5s4p.toMDRKMethod.b = fun j ↦ K0 (lastIdx 5) j * implicit5s4p.d j := by
    ext j; rw [ImplicitMDRKMethod.toMDRKMethod_b, hK]; simp [Matrix.mul_diagonal]
  have hbd : implicit5s4p.toMDRKMethod.bdot = fun j ↦ K0 (lastIdx 5) j * implicit5s4p.ddot j := by
    ext j; rw [ImplicitMDRKMethod.toMDRKMethod_bdot, hK]; simp [Matrix.mul_diagonal]
  let c0 : Fin 5 → ℝ := fun i ↦ ∑ j : Fin 5, K0 i j * implicit5s4p.d j
  let cd0 : Fin 5 → ℝ := fun i ↦ ∑ j : Fin 5, K0 i j * implicit5s4p.ddot j
  have hc : implicit5s4p.toMDRKMethod.c = c0 := by
    ext i; rw [MDRKMethod.c_apply, hA]
    simp [c0, Matrix.mul_diagonal]
  have hcd : implicit5s4p.toMDRKMethod.cdot = cd0 := by
    ext i; rw [MDRKMethod.cdot_apply, hAd]
    simp [cd0, Matrix.mul_diagonal]
  rw [maxOrderFourResidual_def]
  simp only [hA, hAd, hb, hbd, hc, hcd]
  simp only [c0, cd0, dotProduct, Matrix.mulVec, Matrix.mul_diagonal, Fin.sum_univ_five,
    Pi.pow_apply, Pi.mul_apply, Pi.one_apply, lastIdx_def, implicit5s4p, K0, p10, p20, p21, p30,
    p32, p43, k20, k30, k31]
  norm_num

/-- Non-vacuity stage-solvability for linear stiff decay `G(u) = -(1 / ε) • u` and
`Gdot(u) = (1 / ε ^ 2) • u`: any valid `ImplicitMDRKMethod s` (`[NeZero s]`) admits explicit
closed-form stage solutions for all `ε > 0` and `dt ≥ 0`. -/
theorem ImplicitMDRKMethod.exists_isStageSolution_linear {s : ℕ} [NeZero s] {E : Type*}
    [AddCommGroup E] [Module ℝ E] (M : ImplicitMDRKMethod s) (hValid : M.isValidCoeffs)
    {ε dt : ℝ} (hε : 0 < ε) (hdt : 0 ≤ dt) (u0 : E) :
    ∃ (y : Fin s → E) (u1 : E),
      M.IsStageSolution (fun u : E ↦ -(1 / ε) • u) (fun u : E ↦ (1 / ε ^ 2) • u) dt u0 y u1 := by
  obtain ⟨_, _, hd, hddot⟩ := ImplicitMDRKMethod.isValidCoeffs_iff.mp hValid
  classical
  let stageFn : ℕ → E := Nat.strongRec fun n prev ↦
    if hn : n < s then
      let i : Fin s := ⟨n, hn⟩
      let rhs : E := M.rVec i • u0 + ∑ j : Fin s, M.P i j •
        (if hj : j.1 < n then prev j.1 hj else 0)
      (1 / (1 + dt * M.d i / ε - dt ^ 2 * M.ddot i / ε ^ 2)) • rhs
    else 0
  have hstage_eq : ∀ (n : ℕ) (hn : n < s),
      let i : Fin s := ⟨n, hn⟩
      let rhs : E := M.rVec i • u0 + ∑ j : Fin s, M.P i j •
        (if j.1 < n then stageFn j.1 else 0)
      stageFn n = (1 / (1 + dt * M.d i / ε - dt ^ 2 * M.ddot i / ε ^ 2)) • rhs := fun n hn ↦ by
    dsimp only [stageFn]
    rw [Nat.strongRec_eq]
    exact dite_eq_left hn
  let y : Fin s → E := fun i ↦ stageFn i.1
  refine ⟨y, y (lastIdx s), ?_⟩
  rw [ImplicitMDRKMethod.isStageSolution_iff]
  refine ⟨fun i ↦ ?_, rfl⟩
  have hden : 0 < 1 + dt * M.d i / ε - dt ^ 2 * M.ddot i / ε ^ 2 := by
    have h1 : 0 ≤ dt * M.d i / ε := div_nonneg (mul_nonneg hdt (hd i)) hε.le
    have h2 : 0 ≤ -(dt ^ 2 * M.ddot i / ε ^ 2) := by
      have : dt ^ 2 * M.ddot i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg dt) (hddot i)
      exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg this (sq_nonneg ε))
    linarith
  have hPsum : ∑ j : Fin s, M.P i j • (if j.1 < i.1 then stageFn j.1 else 0) =
      ∑ j : Fin s, M.P i j • y j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj, y]
    · have hij : i ≤ j := Fin.le_def.mpr (not_lt.mp hj)
      rw [M.P_strictLower i j hij, zero_smul, zero_smul]
  have hyi : (1 + dt * M.d i / ε - dt ^ 2 * M.ddot i / ε ^ 2) • y i =
      M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j := by
    dsimp only [y]
    rw [hstage_eq i.1 i.2, smul_smul, mul_one_div_cancel hden.ne', one_smul, hPsum]
  have hy_expand : (1 + dt * M.d i / ε - dt ^ 2 * M.ddot i / ε ^ 2) • y i =
      y i - (dt * M.d i) • (-(1 / ε) • y i) - (dt ^ 2 * M.ddot i) • ((1 / ε ^ 2) • y i) := by
    have h1 : dt * M.d i / ε = dt * M.d i * (1 / ε) := by ring
    have h2 : dt ^ 2 * M.ddot i / ε ^ 2 = dt ^ 2 * M.ddot i * (1 / ε ^ 2) := by ring
    rw [h1, h2]
    module
  rw [hy_expand] at hyi
  have hsub1 : y i - (dt * M.d i) • (-(1 / ε) • y i) =
      M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
        (dt ^ 2 * M.ddot i) • ((1 / ε ^ 2) • y i) := eq_add_of_sub_eq hyi
  calc y i = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
        (dt ^ 2 * M.ddot i) • ((1 / ε ^ 2) • y i) +
        (dt * M.d i) • (-(1 / ε) • y i) := eq_add_of_sub_eq hsub1
    _ = M.rVec i • u0 + ∑ j : Fin s, M.P i j • y j +
        (dt * M.d i) • (-(1 / ε) • y i) +
        (dt ^ 2 * M.ddot i) • ((1 / ε ^ 2) • y i) := by abel

end SectionND

end Papers.arxiv_2412_15142
