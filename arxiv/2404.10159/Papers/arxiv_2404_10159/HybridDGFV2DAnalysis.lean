module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.HybridDGFV2D

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# 2D Hybrid DG/FV Uniqueness Witness and Appendix B Discrepancies

Formalizes the $2 \times 2$ $P_1$ unique-solvability witness for `IsHybrid2DSolution` and the
formal Appendix B discrepancy theorems (`appendix.tex:420,457,466,474,481`) of
`arXiv:2404.10159v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`existsUnique_hybrid2D_twoByTwo`**: explicit nonzero $2 \times 2$ periodic $P_1$ solution
   and sum-of-squares uniqueness proof with `ε = 1/2`, `σ_t = 2`, `σ_a = 1`.
2. **Appendix B Discrepancies**: non-positive-definiteness of $|\mathbf{B}^{(1)}|$ (in $P_1$) and
   $|\mathbf{B}^{(3)}|$ (for all $N$), discrepancy between $\mathbf{B}^{(3)}$ and
   $\mathbf{B}^{(2)}$, discrepancy between $|\mathbf{B}^{(1)}|$ and $|\mathbf{B}^{(3)}|$
   (requiring $\mathbf{D}^{(3)}$), and failure of scalar extraction on
   $(\mathbf{B}^{(3)} \mathbf{u}^h)_{0,0}$.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Real

namespace Papers.arxiv_2404_10159

section TwoByTwoWitness

private lemma coeffF_one_one_eq : coeffF 1 1 = Real.sqrt (2 / 3) := by
  rw [coeffF_def]
  simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, Int.cast_one]
  congr 1; norm_num

private lemma coeffC_zero_zero_eq : coeffC 0 0 = Real.sqrt (2 / 3) := by
  rw [coeffC_def]
  simp only [Nat.cast_zero, Int.cast_zero]
  congr 1; norm_num

private lemma coeffA_zero_zero_eq : coeffA 0 0 = (Real.sqrt 3)⁻¹ := by
  rw [coeffA_def]; simp [one_div]

private lemma coeffB_one_zero_eq : coeffB 1 0 = (Real.sqrt 3)⁻¹ := by
  rw [coeffB_succ, coeffA_zero_zero_eq]

private lemma fin2_pred_eq_succ (k : Fin 2) : k - 1 = k + 1 := by fin_cases k <;> decide
private lemma fin2_succ_succ_eq (k : Fin 2) : k + 1 + 1 = k := by fin_cases k <;> decide
private lemma fin2_add_two_eq (k : Fin 2) : k + 2 = k := by fin_cases k <;> decide
private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

private lemma eq_zero_of_add_sq_eq_zero {a b c d : ℝ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  have hb : 0 ≤ b ^ 2 := sq_nonneg b
  have hc : 0 ≤ c ^ 2 := sq_nonneg c
  have hd : 0 ≤ d ^ 2 := sq_nonneg d
  exact ⟨sq_eq_zero_iff.mp (by linarith only [h, ha, hb, hc, hd]),
    sq_eq_zero_iff.mp (by linarith only [h, ha, hb, hc, hd]),
    sq_eq_zero_iff.mp (by linarith only [h, ha, hb, hc, hd]),
    sq_eq_zero_iff.mp (by linarith only [h, ha, hb, hc, hd])⟩

private lemma twoByTwo_fluxes (u : Hybrid2DState 2 2 1) (i j : Fin 2) :
    let p0 : ReducedModeIdx 1 := ⟨(0, 0), by decide, by decide⟩
    let p1 : ReducedModeIdx 1 := ⟨(1, 0), by decide, by decide⟩
    let p2 : ReducedModeIdx 1 := ⟨(1, 1), by decide, by decide⟩
    let r : ℝ := (Real.sqrt 3)⁻¹
    let c : ℝ := Real.sqrt (2 / 3)
    (∀ z, xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 =
      -(c / 2) * (u.uBar i j p2 + u.uBar (i + 1) j p2) -
        (r / 2) * (u.uBar (i + 1) j p0 - u.uHat (i + 1) j - u.uBar i j p0 - u.uHat i j) -
        (r / 2) * (u.uCheck (i + 1) j - u.uTilde (i + 1) j - u.uCheck i j - u.uTilde i j) *
          eta2D 2 0 1 j z) ∧
    (∀ z, xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p1 = 0) ∧
    (∀ z, xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p2 =
      -(c / 4) * (u.uBar (i + 1) j p0 - u.uHat (i + 1) j + u.uBar i j p0 + u.uHat i j +
          (u.uCheck (i + 1) j - u.uTilde (i + 1) j + u.uCheck i j + u.uTilde i j) *
            eta2D 2 0 1 j z) -
        (r / 2) * (u.uBar (i + 1) j p2 - u.uBar i j p2)) ∧
    (∀ x, zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 =
      (r / 2) * (u.uBar i j p1 + u.uBar i (j + 1) p1) -
        (r / 2) * (u.uBar i (j + 1) p0 - u.uCheck i (j + 1) - u.uBar i j p0 - u.uCheck i j) -
        (r / 2) * (u.uHat i (j + 1) - u.uTilde i (j + 1) - u.uHat i j - u.uTilde i j) *
          xi2D 2 0 1 i x) ∧
    (∀ x, zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p1 =
      (r / 2) * (u.uBar i (j + 1) p0 + u.uBar i j p0 - u.uCheck i (j + 1) + u.uCheck i j +
          (u.uHat i (j + 1) + u.uHat i j - u.uTilde i (j + 1) + u.uTilde i j) * xi2D 2 0 1 i x) -
        (r / 2) * (u.uBar i (j + 1) p1 - u.uBar i j p1)) ∧
    (∀ x, zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p2 = 0) := by
  intro p0 p1 p2 r c
  have hp0_eq : p0 = reducedZeroIdx 1 := (reducedZeroIdx_def 1).symm
  have hp1_ne : p1 ≠ reducedZeroIdx 1 := by rw [← hp0_eq]; decide
  have hp2_ne : p2 ≠ reducedZeroIdx 1 := by rw [← hp0_eq]; decide
  have hB1 : ∀ a b : ReducedModeIdx 1, reducedMatB1 1 a b =
      if a = p0 ∧ b = p2 then -c else if a = p2 ∧ b = p0 then -(c / 2) else 0 := by
    intro a b
    rcases reducedMode1_cases a with rfl | rfl | rfl <;>
      rcases reducedMode1_cases b with rfl | rfl | rfl <;>
      simp [reducedMatB1_apply, p0, p2, c, coeffF_one_one_eq, coeffC_zero_zero_eq]
    ring
  have hB3 : ∀ a b : ReducedModeIdx 1, reducedMatB3 1 a b =
      if (a = p0 ∧ b = p1) ∨ (a = p1 ∧ b = p0) then r else 0 := by
    intro a b
    rcases reducedMode1_cases a with rfl | rfl | rfl <;>
      rcases reducedMode1_cases b with rfl | rfl | rfl <;>
      simp [reducedMatB3_apply, p0, p1, r, coeffA_zero_zero_eq, coeffB_one_zero_eq]
  have hax (z : ℝ) (p : ReducedModeIdx 1) : hybrid2DAvgXRight 0 1 u i j z p =
      if p = p0 then
        ((u.uBar (i + 1) j p0 - u.uHat (i + 1) j + u.uBar i j p0 + u.uHat i j) +
          (u.uCheck (i + 1) j - u.uTilde (i + 1) j + u.uCheck i j + u.uTilde i j) *
            eta2D 2 0 1 j z) / 2
      else (u.uBar (i + 1) j p + u.uBar i j p) / 2 := by
    rcases reducedMode1_cases p with rfl | rfl | rfl
    · simp [hybrid2DAvgXRight_apply, hybrid2DTracePlusXRight_def,
        hybrid2DTraceMinusXRight_def, reducedZeroIdx_def, p0]; ring
    · simp only [ite_eq_right (by decide : ¬(p1 = p0)), hybrid2DAvgXRight_apply,
        hybrid2DTracePlusXRight_def, hybrid2DTraceMinusXRight_def, hp1_ne, ↓reduceIte,
        frommXPlus2D_def, frommXMinus2D_def, fin2_pred_eq_succ, fin2_add_two_eq, sub_self,
        zero_div, zero_mul, add_zero, sub_zero, p1]
    · simp only [ite_eq_right (by decide : ¬(p2 = p0)), hybrid2DAvgXRight_apply,
        hybrid2DTracePlusXRight_def, hybrid2DTraceMinusXRight_def, hp2_ne, ↓reduceIte,
        frommXPlus2D_def, frommXMinus2D_def, fin2_pred_eq_succ, fin2_add_two_eq, sub_self,
        zero_div, zero_mul, add_zero, sub_zero, p2]
  have hjx (z : ℝ) (p : ReducedModeIdx 1) : hybrid2DJumpXRight 0 1 u i j z p =
      if p = p0 then
        (u.uBar (i + 1) j p0 - u.uHat (i + 1) j - u.uBar i j p0 - u.uHat i j) +
          (u.uCheck (i + 1) j - u.uTilde (i + 1) j - u.uCheck i j - u.uTilde i j) *
            eta2D 2 0 1 j z
      else u.uBar (i + 1) j p - u.uBar i j p := by
    rcases reducedMode1_cases p with rfl | rfl | rfl
    · simp [hybrid2DJumpXRight_apply, hybrid2DTracePlusXRight_def,
        hybrid2DTraceMinusXRight_def, reducedZeroIdx_def, p0]; ring
    · simp only [ite_eq_right (by decide : ¬(p1 = p0)), hybrid2DJumpXRight_apply,
        hybrid2DTracePlusXRight_def, hybrid2DTraceMinusXRight_def, hp1_ne, ↓reduceIte,
        frommXPlus2D_def, frommXMinus2D_def, fin2_pred_eq_succ, fin2_add_two_eq, sub_self,
        zero_div, zero_mul, add_zero, sub_zero, p1]
    · simp only [ite_eq_right (by decide : ¬(p2 = p0)), hybrid2DJumpXRight_apply,
        hybrid2DTracePlusXRight_def, hybrid2DTraceMinusXRight_def, hp2_ne, ↓reduceIte,
        frommXPlus2D_def, frommXMinus2D_def, fin2_pred_eq_succ, fin2_add_two_eq, sub_self,
        zero_div, zero_mul, add_zero, sub_zero, p2]
  have haz (x : ℝ) (p : ReducedModeIdx 1) : hybrid2DAvgZRight 0 1 u i j x p =
      if p = p0 then
        ((u.uBar i (j + 1) p0 + u.uBar i j p0 - u.uCheck i (j + 1) + u.uCheck i j) +
          (u.uHat i (j + 1) + u.uHat i j - u.uTilde i (j + 1) + u.uTilde i j) *
            xi2D 2 0 1 i x) / 2
      else (u.uBar i (j + 1) p + u.uBar i j p) / 2 := by
    rcases reducedMode1_cases p with rfl | rfl | rfl
    · simp [hybrid2DAvgZRight_apply, hybrid2DTracePlusZRight_def,
        hybrid2DTraceMinusZRight_def, reducedZeroIdx_def, p0]; ring
    · simp only [ite_eq_right (by decide : ¬(p1 = p0)), hybrid2DAvgZRight_apply,
        hybrid2DTracePlusZRight_def, hybrid2DTraceMinusZRight_def, hp1_ne, ↓reduceIte,
        frommZPlus2D_def, frommZMinus2D_def, fin2_pred_eq_succ, fin2_add_two_eq, sub_self,
        zero_div, zero_mul, add_zero, sub_zero, p1]
    · simp only [ite_eq_right (by decide : ¬(p2 = p0)), hybrid2DAvgZRight_apply,
        hybrid2DTracePlusZRight_def, hybrid2DTraceMinusZRight_def, hp2_ne, ↓reduceIte,
        frommZPlus2D_def, frommZMinus2D_def, fin2_pred_eq_succ, fin2_add_two_eq, sub_self,
        zero_div, zero_mul, add_zero, sub_zero, p2]
  have hjz (x : ℝ) (p : ReducedModeIdx 1) : hybrid2DJumpZRight 0 1 u i j x p =
      if p = p0 then
        (u.uBar i (j + 1) p0 - u.uCheck i (j + 1) - u.uBar i j p0 - u.uCheck i j) +
          (u.uHat i (j + 1) - u.uTilde i (j + 1) - u.uHat i j - u.uTilde i j) *
            xi2D 2 0 1 i x
      else u.uBar i (j + 1) p - u.uBar i j p := by
    rcases reducedMode1_cases p with rfl | rfl | rfl
    · simp [hybrid2DJumpZRight_apply, hybrid2DTracePlusZRight_def,
        hybrid2DTraceMinusZRight_def, reducedZeroIdx_def, p0]; ring
    · simp only [ite_eq_right (by decide : ¬(p1 = p0)), hybrid2DJumpZRight_apply,
        hybrid2DTracePlusZRight_def, hybrid2DTraceMinusZRight_def, hp1_ne, ↓reduceIte,
        frommZPlus2D_def, frommZMinus2D_def, fin2_pred_eq_succ, fin2_add_two_eq, sub_self,
        zero_div, zero_mul, add_zero, sub_zero, p1]
    · simp only [ite_eq_right (by decide : ¬(p2 = p0)), hybrid2DJumpZRight_apply,
        hybrid2DTracePlusZRight_def, hybrid2DTraceMinusZRight_def, hp2_ne, ↓reduceIte,
        frommZPlus2D_def, frommZMinus2D_def, fin2_pred_eq_succ, fin2_add_two_eq, sub_self,
        zero_div, zero_mul, add_zero, sub_zero, p2]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [xRightFlux2D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, sum_reducedMode1, absReducedMatB1_one_eq, Matrix.diagonal_apply, hB1]
    simp only [p0, p2, r, hax, hjx]
    norm_num; ring
  · simp only [xRightFlux2D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, sum_reducedMode1, absReducedMatB1_one_eq, Matrix.diagonal_apply, hB1]
    simp [p0, p1, p2]
  · simp only [xRightFlux2D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, sum_reducedMode1, absReducedMatB1_one_eq, Matrix.diagonal_apply, hB1]
    simp only [p0, p2, r, hax, hjx]
    norm_num; ring
  · simp only [zRightFlux2D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, sum_reducedMode1, absReducedMatB3_one_eq, Matrix.diagonal_apply, hB3]
    simp only [p0, p1, r, haz, hjz]
    norm_num; ring
  · simp only [zRightFlux2D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, sum_reducedMode1, absReducedMatB3_one_eq, Matrix.diagonal_apply, hB3]
    simp only [p0, p1, r, haz, hjz]
    norm_num; ring
  · simp only [zRightFlux2D_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, sum_reducedMode1, absReducedMatB3_one_eq, Matrix.diagonal_apply, hB3]
    simp [p0, p1, p2]

/-- Explicit non-degenerate unique-solution witness on a $2 \times 2$ periodic mesh for $P_1$
(`N = 1, M_x = M_z = 2, ε = 1/2, σ_t = 2, σ_a = 1`) solving `IsHybrid2DSolution` uniquely with
nonzero solution and nontrivial spatial source. -/
theorem existsUnique_hybrid2D_twoByTwo :
    let fBar : Fin 2 → Fin 2 → ReducedModeIdx 1 → ℝ :=
      fun i _ p ↦ if p = reducedZeroIdx 1 ∧ i = 0 then 1 else 0
    let fHat : Fin 2 → Fin 2 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
    ∃! u : Hybrid2DState 2 2 1,
      IsHybrid2DSolution 0 1 0 1 (1 / 2) 2 1 (absReducedMatB1 1) (absReducedMatB3 1)
        fBar fHat 0 0 u ∧ u ≠ 0 := by
  intro fBar fHat
  let p0 : ReducedModeIdx 1 := ⟨(0, 0), by decide, by decide⟩
  let p1 : ReducedModeIdx 1 := ⟨(1, 0), by decide, by decide⟩
  let p2 : ReducedModeIdx 1 := ⟨(1, 1), by decide, by decide⟩
  set r3 : ℝ := Real.sqrt 3
  set r : ℝ := (Real.sqrt 3)⁻¹
  set c : ℝ := Real.sqrt (2 / 3)
  have hr3_pos : 0 < r3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : r3 * r3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr_pos : 0 < r := inv_pos.mpr hr3_pos
  have hc_sq : c * c = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have hr_eq : r = r3 / 3 := by
    dsimp [r]; rw [inv_eq_one_div, div_eq_div_iff hr3_pos.ne' (by norm_num)]; linarith
  have hx2 : hxStep 2 0 1 = 1 / 2 := by rw [hxStep_def]; norm_num
  have hz2 : hzStep 2 0 1 = 1 / 2 := by rw [hzStep_def]; norm_num
  have hint_J (j : Fin 2) (A B : ℝ) :
      (∫ z in zLeft2D 2 0 1 j..zRight2D 2 0 1 j, A + B * eta2D 2 0 1 j z) = (1 / 2) * A := by
    rw [integral_const_add_mul_eta (by norm_num) zero_lt_one, hz2]
  have hint_eta_J (j : Fin 2) (A B : ℝ) :
      (∫ z in zLeft2D 2 0 1 j..zRight2D 2 0 1 j,
        eta2D 2 0 1 j z * (A + B * eta2D 2 0 1 j z)) = (1 / 6) * B := by
    have hrew : (fun z ↦ eta2D 2 0 1 j z * (A + B * eta2D 2 0 1 j z)) =
        fun z ↦ A * eta2D 2 0 1 j z + B * eta2D 2 0 1 j z ^ 2 := by ext z; ring
    rw [hrew, integral_eta_add_sq_eta (by norm_num) zero_lt_one, hz2]; ring
  have hint_I (i : Fin 2) (A B : ℝ) :
      (∫ x in xLeft2D 2 0 1 i..xRight2D 2 0 1 i, A + B * xi2D 2 0 1 i x) = (1 / 2) * A := by
    rw [integral_const_add_mul_xi (by norm_num) zero_lt_one, hx2]
  have hint_xi_I (i : Fin 2) (A B : ℝ) :
      (∫ x in xLeft2D 2 0 1 i..xRight2D 2 0 1 i,
        xi2D 2 0 1 i x * (A + B * xi2D 2 0 1 i x)) = (1 / 6) * B := by
    have hrew : (fun x ↦ xi2D 2 0 1 i x * (A + B * xi2D 2 0 1 i x)) =
        fun x ↦ A * xi2D 2 0 1 i x + B * xi2D 2 0 1 i x ^ 2 := by ext x; ring
    rw [hrew, integral_xi_add_sq_xi (by norm_num) zero_lt_one, hx2]; ring
  have hsol_iff (u : Hybrid2DState 2 2 1) :
      IsHybrid2DSolution 0 1 0 1 (1 / 2) 2 1 (absReducedMatB1 1) (absReducedMatB3 1)
        fBar fHat 0 0 u ↔
      ∀ i j : Fin 2,
        (2 * r * (u.uBar i j p0 - u.uBar (i + 1) j p0) +
          2 * r * (u.uBar i j p0 - u.uBar i (j + 1) p0) +
          (1 / 2 : ℝ) * u.uBar i j p0 = (1 / 2) * fBar i j p0) ∧
        (2 * r * (u.uCheck i j - u.uCheck i (j + 1)) +
          2 * r * (u.uBar i j p1 - u.uBar i (j + 1) p1) + 4 * u.uBar i j p1 = 0) ∧
        (-c * (u.uHat i j - u.uHat (i + 1) j) +
          2 * r * (u.uBar i j p2 - u.uBar (i + 1) j p2) + 4 * u.uBar i j p2 = 0) ∧
        (6 * c * (u.uBar i j p2 - u.uBar (i + 1) j p2) +
          6 * r * (u.uHat i j + u.uHat (i + 1) j) +
          2 * r * (u.uHat i j - u.uHat i (j + 1)) + (1 / 2 : ℝ) * u.uHat i j =
          (1 / 2) * fHat i j) ∧
        (-6 * r * (u.uBar i j p1 - u.uBar i (j + 1) p1) +
          2 * r * (u.uCheck i j - u.uCheck (i + 1) j) +
          6 * r * (u.uCheck i j + u.uCheck i (j + 1)) + (1 / 2 : ℝ) * u.uCheck i j = 0) ∧
        (6 * r * (u.uTilde i j + u.uTilde (i + 1) j) +
          6 * r * (u.uTilde i j + u.uTilde i (j + 1)) + (1 / 2 : ℝ) * u.uTilde i j = 0) := by
    rw [isHybrid2DSolution_iff_simplified zero_lt_one zero_lt_one]
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    obtain ⟨hxr0, hxr1, hxr2, hzr0, hzr1, hzr2⟩ := twoByTwo_fluxes u i j
    obtain ⟨hxl0, hxl1, hxl2, _, _, _⟩ := twoByTwo_fluxes u (i + 1) j
    obtain ⟨_, _, _, hzl0, hzl1, hzl2⟩ := twoByTwo_fluxes u i (j + 1)
    have hx_sub0 : (∫ z in zLeft2D 2 0 1 j..zRight2D 2 0 1 j,
        xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 -
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p0) =
        (r / 2) * (u.uBar i j p0 - u.uBar (i + 1) j p0) := by
      have hf : (fun z ↦ xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 -
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p0) =
          fun z ↦ r * (u.uBar i j p0 - u.uBar (i + 1) j p0) +
            (r * (u.uCheck i j - u.uCheck (i + 1) j)) * eta2D 2 0 1 j z := by
        ext z
        rw [xLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hxr0, hxl0, fin2_succ_succ_eq]
        ring
      rw [hf, hint_J]; ring
    have hx_add0 : (∫ z in zLeft2D 2 0 1 j..zRight2D 2 0 1 j,
        xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 +
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p0) =
        (1 / 2) * (-c * (u.uBar i j p2 + u.uBar (i + 1) j p2) +
          r * (u.uHat i j + u.uHat (i + 1) j)) := by
      have hf : (fun z ↦ xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 +
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p0) =
          fun z ↦ (-c * (u.uBar i j p2 + u.uBar (i + 1) j p2) +
              r * (u.uHat i j + u.uHat (i + 1) j)) +
            (r * (u.uTilde i j + u.uTilde (i + 1) j)) * eta2D 2 0 1 j z := by
        ext z
        rw [xLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hxr0, hxl0, fin2_succ_succ_eq]
        ring
      rw [hf, hint_J]
    have hx_eta_sub0 : (∫ z in zLeft2D 2 0 1 j..zRight2D 2 0 1 j, eta2D 2 0 1 j z *
        (xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 -
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p0)) =
        (1 / 6) * (r * (u.uCheck i j - u.uCheck (i + 1) j)) := by
      have hf : (fun z ↦ eta2D 2 0 1 j z *
          (xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 -
            xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p0)) =
          fun z ↦ eta2D 2 0 1 j z * (r * (u.uBar i j p0 - u.uBar (i + 1) j p0) +
            (r * (u.uCheck i j - u.uCheck (i + 1) j)) * eta2D 2 0 1 j z) := by
        ext z
        rw [xLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hxr0, hxl0, fin2_succ_succ_eq]
        ring
      rw [hf, hint_eta_J]
    have hx_eta_add0 : (∫ z in zLeft2D 2 0 1 j..zRight2D 2 0 1 j, eta2D 2 0 1 j z *
        (xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 +
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p0)) =
        (1 / 6) * (r * (u.uTilde i j + u.uTilde (i + 1) j)) := by
      have hf : (fun z ↦ eta2D 2 0 1 j z *
          (xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p0 +
            xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p0)) =
          fun z ↦ eta2D 2 0 1 j z * ((-c * (u.uBar i j p2 + u.uBar (i + 1) j p2) +
              r * (u.uHat i j + u.uHat (i + 1) j)) +
            (r * (u.uTilde i j + u.uTilde (i + 1) j)) * eta2D 2 0 1 j z) := by
        ext z
        rw [xLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hxr0, hxl0, fin2_succ_succ_eq]
        ring
      rw [hf, hint_eta_J]
    have hz_sub0 : (∫ x in xLeft2D 2 0 1 i..xRight2D 2 0 1 i,
        zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 -
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p0) =
        (r / 2) * (u.uBar i j p0 - u.uBar i (j + 1) p0) := by
      have hf : (fun x ↦ zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 -
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p0) =
          fun x ↦ r * (u.uBar i j p0 - u.uBar i (j + 1) p0) +
            (r * (u.uHat i j - u.uHat i (j + 1))) * xi2D 2 0 1 i x := by
        ext x
        rw [zLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hzr0, hzl0, fin2_succ_succ_eq]
        ring
      rw [hf, hint_I]; ring
    have hz_add0 : (∫ x in xLeft2D 2 0 1 i..xRight2D 2 0 1 i,
        zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 +
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p0) =
        (1 / 2) * (r * (u.uBar i j p1 + u.uBar i (j + 1) p1) +
          r * (u.uCheck i j + u.uCheck i (j + 1))) := by
      have hf : (fun x ↦ zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 +
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p0) =
          fun x ↦ (r * (u.uBar i j p1 + u.uBar i (j + 1) p1) +
              r * (u.uCheck i j + u.uCheck i (j + 1))) +
            (r * (u.uTilde i j + u.uTilde i (j + 1))) * xi2D 2 0 1 i x := by
        ext x
        rw [zLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hzr0, hzl0, fin2_succ_succ_eq]
        ring
      rw [hf, hint_I]
    have hz_xi_sub0 : (∫ x in xLeft2D 2 0 1 i..xRight2D 2 0 1 i, xi2D 2 0 1 i x *
        (zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 -
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p0)) =
        (1 / 6) * (r * (u.uHat i j - u.uHat i (j + 1))) := by
      have hf : (fun x ↦ xi2D 2 0 1 i x *
          (zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 -
            zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p0)) =
          fun x ↦ xi2D 2 0 1 i x * (r * (u.uBar i j p0 - u.uBar i (j + 1) p0) +
            (r * (u.uHat i j - u.uHat i (j + 1))) * xi2D 2 0 1 i x) := by
        ext x
        rw [zLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hzr0, hzl0, fin2_succ_succ_eq]
        ring
      rw [hf, hint_xi_I]
    have hz_xi_add0 : (∫ x in xLeft2D 2 0 1 i..xRight2D 2 0 1 i, xi2D 2 0 1 i x *
        (zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 +
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p0)) =
        (1 / 6) * (r * (u.uTilde i j + u.uTilde i (j + 1))) := by
      have hf : (fun x ↦ xi2D 2 0 1 i x *
          (zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p0 +
            zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p0)) =
          fun x ↦ xi2D 2 0 1 i x * ((r * (u.uBar i j p1 + u.uBar i (j + 1) p1) +
              r * (u.uCheck i j + u.uCheck i (j + 1))) +
            (r * (u.uTilde i j + u.uTilde i (j + 1))) * xi2D 2 0 1 i x) := by
        ext x
        rw [zLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hzr0, hzl0, fin2_succ_succ_eq]
        ring
      rw [hf, hint_xi_I]
    have hx_sub1 : (∫ z in zLeft2D 2 0 1 j..zRight2D 2 0 1 j,
        xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p1 -
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p1) = 0 := by
      have hf : (fun z ↦ xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p1 -
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p1) = fun _ ↦ 0 := by
        ext z; rw [xLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hxr1, hxl1, sub_zero]
      rw [hf, intervalIntegral.integral_zero]
    have hx_sub2 : (∫ z in zLeft2D 2 0 1 j..zRight2D 2 0 1 j,
        xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p2 -
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p2) =
        (1 / 2) * (-(c / 2) * (u.uHat i j - u.uHat (i + 1) j) +
          r * (u.uBar i j p2 - u.uBar (i + 1) j p2)) := by
      have hf : (fun z ↦ xRightFlux2D 0 1 (absReducedMatB1 1) u i j z p2 -
          xLeftFlux2D 0 1 (absReducedMatB1 1) u i j z p2) =
          fun z ↦ (-(c / 2) * (u.uHat i j - u.uHat (i + 1) j) +
              r * (u.uBar i j p2 - u.uBar (i + 1) j p2)) +
            (-(c / 2) * (u.uTilde i j - u.uTilde (i + 1) j)) * eta2D 2 0 1 j z := by
        ext z
        rw [xLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hxr2, hxl2, fin2_succ_succ_eq]
        ring
      rw [hf, hint_J]
    have hz_sub1 : (∫ x in xLeft2D 2 0 1 i..xRight2D 2 0 1 i,
        zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p1 -
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p1) =
        (1 / 2) * (r * (u.uCheck i j - u.uCheck i (j + 1)) +
          r * (u.uBar i j p1 - u.uBar i (j + 1) p1)) := by
      have hf : (fun x ↦ zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p1 -
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p1) =
          fun x ↦ (r * (u.uCheck i j - u.uCheck i (j + 1)) +
              r * (u.uBar i j p1 - u.uBar i (j + 1) p1)) +
            (r * (u.uTilde i j - u.uTilde i (j + 1))) * xi2D 2 0 1 i x := by
        ext x
        rw [zLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hzr1, hzl1, fin2_succ_succ_eq]
        ring
      rw [hf, hint_I]
    have hz_sub2 : (∫ x in xLeft2D 2 0 1 i..xRight2D 2 0 1 i,
        zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p2 -
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p2) = 0 := by
      have hf : (fun x ↦ zRightFlux2D 0 1 (absReducedMatB3 1) u i j x p2 -
          zLeftFlux2D 0 1 (absReducedMatB3 1) u i j x p2) = fun _ ↦ 0 := by
        ext x; rw [zLeftFlux2D_eq_right_pred, fin2_pred_eq_succ, hzr2, hzl2, sub_zero]
      rw [hf, intervalIntegral.integral_zero]
    have hB1_bar : ((reducedMatB1 1).mulVec (u.uBar i j)) p0 = -c * u.uBar i j p2 := by
      simp only [Matrix.mulVec, dotProduct, sum_reducedMode1]
      have ha : reducedMatB1 1 p0 p0 = 0 := by simp [reducedMatB1_apply, p0]
      have hb : reducedMatB1 1 p0 p1 = 0 := by simp [reducedMatB1_apply, p0, p1]
      have hc0 : reducedMatB1 1 p0 p2 = -c := by
        simp [reducedMatB1_apply, p0, p2, c, coeffF_one_one_eq]
      rw [ha, hb, hc0]; ring
    have hB3_bar : ((reducedMatB3 1).mulVec (u.uBar i j)) p0 = r * u.uBar i j p1 := by
      simp only [Matrix.mulVec, dotProduct, sum_reducedMode1]
      have ha : reducedMatB3 1 p0 p0 = 0 := by simp [reducedMatB3_apply, p0]
      have hb : reducedMatB3 1 p0 p1 = r := by
        simp [reducedMatB3_apply, p0, p1, r, coeffB_one_zero_eq]
      have hc0 : reducedMatB3 1 p0 p2 = 0 := by simp [reducedMatB3_apply, p0, p2]
      rw [ha, hb, hc0]; ring
    have hvec : ∀ F G : ReducedModeIdx 1 → ℝ, (F = G) ↔ (F p0 = G p0 ∧ F p1 = G p1 ∧ F p2 = G p2) :=
      fun F G ↦ ⟨fun h ↦ ⟨congrFun h p0, congrFun h p1, congrFun h p2⟩, fun ⟨h0, h1, h2⟩ ↦ by
        ext p; rcases reducedMode1_cases p with rfl | rfl | rfl <;> assumption⟩
    have hp1_ne_zero : p1 ≠ reducedZeroIdx 1 := by
      rw [show reducedZeroIdx 1 = p0 from reducedZeroIdx_def 1]; decide
    have hp2_ne_zero : p2 ≠ reducedZeroIdx 1 := by
      rw [show reducedZeroIdx 1 = p0 from reducedZeroIdx_def 1]; decide
    have hRp0 : (reducedMatR 1).mulVec (u.uBar i j) p0 = 0 := by
      rw [show p0 = reducedZeroIdx 1 from (reducedZeroIdx_def 1).symm]
      exact reducedMatR_mulVec_zeroIdx 1 _
    have hRp1 : (reducedMatR 1).mulVec (u.uBar i j) p1 = u.uBar i j p1 := by
      simp [Matrix.mulVec, dotProduct, p1]
    have hRp2 : (reducedMatR 1).mulVec (u.uBar i j) p2 = u.uBar i j p2 := by
      simp [Matrix.mulVec, dotProduct, p2]
    have hf1 : fBar i j p1 = 0 := by simp [fBar, hp1_ne_zero]
    have hf2 : fBar i j p2 = 0 := by simp [fBar, hp2_ne_zero]
    rw [hvec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx2, hz2,
      show (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num,
      show reducedZeroIdx 1 = p0 from reducedZeroIdx_def 1,
      hx_sub0, hx_sub1, hx_sub2, hz_sub0, hz_sub1, hz_sub2, hx_add0, hx_eta_sub0, hx_eta_add0,
      hz_add0, hz_xi_sub0, hz_xi_add0, hB1_bar, hB3_bar]
    rw [hRp0, hRp1, hRp2, hf1, hf2]
    norm_num
    have h0_eq :
        4 * (r / 2 * (u.uBar i j p0 - u.uBar (i + 1) j p0)) +
            4 * (r / 2 * (u.uBar i j p0 - u.uBar i (j + 1) p0)) +
            1 / 2 * u.uBar i j p0 =
          2 * r * (u.uBar i j p0 - u.uBar (i + 1) j p0) +
            2 * r * (u.uBar i j p0 - u.uBar i (j + 1) p0) + 1 / 2 * u.uBar i j p0 := by ring
    have h1_eq :
        4 * (1 / 2 * (r * (u.uCheck i j - u.uCheck i (j + 1)) +
              r * (u.uBar i j p1 - u.uBar i (j + 1) p1))) +
            1 / 2 * u.uBar i j p1 + 7 / 2 * u.uBar i j p1 =
          2 * r * (u.uCheck i j - u.uCheck i (j + 1)) +
            2 * r * (u.uBar i j p1 - u.uBar i (j + 1) p1) + 4 * u.uBar i j p1 := by ring
    have h2_eq :
        4 * (1 / 2 * (-(c / 2 * (u.uHat i j - u.uHat (i + 1) j)) +
              r * (u.uBar i j p2 - u.uBar (i + 1) j p2))) +
            1 / 2 * u.uBar i j p2 + 7 / 2 * u.uBar i j p2 =
          -(c * (u.uHat i j - u.uHat (i + 1) j)) +
            2 * r * (u.uBar i j p2 - u.uBar (i + 1) j p2) + 4 * u.uBar i j p2 := by ring
    have hs_eq' :
        12 * (1 / 2 * (-(c * (u.uBar i j p2 + u.uBar (i + 1) j p2)) +
              r * (u.uHat i j + u.uHat (i + 1) j))) +
            12 * (c * u.uBar i j p2) + 12 * (1 / 6 * (r * (u.uHat i j - u.uHat i (j + 1)))) +
            1 / 2 * u.uHat i j =
          6 * c * (u.uBar i j p2 - u.uBar (i + 1) j p2) + 6 * r * (u.uHat i j + u.uHat (i + 1) j) +
            2 * r * (u.uHat i j - u.uHat i (j + 1)) + 1 / 2 * u.uHat i j := by ring
    have hk_eq :
        12 * (1 / 6 * (r * (u.uCheck i j - u.uCheck (i + 1) j))) - 12 * (r * u.uBar i j p1) +
            12 * (1 / 2 * (r * (u.uBar i j p1 + u.uBar i (j + 1) p1) +
              r * (u.uCheck i j + u.uCheck i (j + 1)))) + 1 / 2 * u.uCheck i j =
          -(6 * r * (u.uBar i j p1 - u.uBar i (j + 1) p1)) +
            2 * r * (u.uCheck i j - u.uCheck (i + 1) j) +
            6 * r * (u.uCheck i j + u.uCheck i (j + 1)) + 1 / 2 * u.uCheck i j := by ring
    have ht_eq :
        36 * (1 / 6 * (r * (u.uTilde i j + u.uTilde (i + 1) j))) +
            36 * (1 / 6 * (r * (u.uTilde i j + u.uTilde i (j + 1)))) +
            1 / 2 * u.uTilde i j =
          6 * r * (u.uTilde i j + u.uTilde (i + 1) j) +
            6 * r * (u.uTilde i j + u.uTilde i (j + 1)) + 1 / 2 * u.uTilde i j := by ring
    rw [h0_eq, h1_eq, h2_eq, hs_eq', hk_eq, ht_eq]
    exact ⟨fun ⟨⟨a, b, c'⟩, d, e, f⟩ ↦ ⟨a, b, c', d, e, f⟩,
      fun ⟨a, b, c', d, e, f⟩ ↦ ⟨⟨a, b, c'⟩, d, e, f⟩⟩
  have hden1 : 8 * r3 + 3 ≠ 0 := by positivity
  have hden2 : r3 + 27 ≠ 0 := by positivity
  let a0 : ℝ := (4 * r3 + 3) / (8 * r3 + 3)
  let a1 : ℝ := (4 * r3) / (8 * r3 + 3)
  let b0 : ℝ := (3 * c) / (2 * (r3 + 27))
  let s0 : ℝ := (r3 + 3) / (r3 + 27)
  let u0 : Hybrid2DState 2 2 1 :=
    { uBar := fun i _ p ↦
        if p = p0 then (if i = 0 then a0 else a1)
        else if p = p2 then (if i = 0 then b0 else -b0)
        else 0
      uHat := fun i _ ↦ if i = 0 then s0 else -s0
      uCheck := 0
      uTilde := 0 }
  have hu0_sol : IsHybrid2DSolution 0 1 0 1 (1 / 2) 2 1 (absReducedMatB1 1) (absReducedMatB3 1)
      fBar fHat 0 0 u0 := by
    rw [hsol_iff]; intro i j
    have ha_sum : a0 + a1 = 1 := by dsimp [a0, a1]; field_simp [hden1]; ring
    have ha_eq : 2 * r * (a0 - a1) + (1 / 2 : ℝ) * a0 = 1 / 2 := by
      rw [hr_eq]; dsimp [a0, a1]; field_simp [hden1]; ring
    have hb_eq : -c * (2 * s0) + 2 * r * (2 * b0) + 4 * b0 = 0 := by
      rw [hr_eq]; dsimp [b0, s0]; field_simp [hden2]; ring
    have hs_eq : 6 * c * (2 * b0) + (1 / 2 : ℝ) * s0 = 1 / 2 := by
      dsimp [b0, s0]; field_simp [hden2]; rw [sq, hc_sq]; ring
    have hp01 : p1 ≠ p0 := by decide
    have hp02 : p2 ≠ p0 := by decide
    have hp12 : p1 ≠ p2 := by decide
    have h0_1 : (0 : Fin 2) + 1 = 1 := by decide
    have h1_1 : (1 : Fin 2) + 1 = 0 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hp0_eq' : reducedZeroIdx 1 = p0 := reducedZeroIdx_def 1
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp only [u0, fBar, fHat, hp0_eq', h0_1, h1_1, h10, hp01, hp02, hp12,
        and_true, and_false, ↓reduceIte, Pi.zero_apply, sub_zero, add_zero, mul_zero]
    · exact ⟨by linarith only [ha_eq], trivial, by linarith only [hb_eq], by linarith only [hs_eq]⟩
    · exact ⟨by linarith only [ha_eq], trivial, by linarith only [hb_eq], by linarith only [hs_eq]⟩
    · exact ⟨by linarith only [ha_eq, ha_sum], trivial, by linarith only [hb_eq],
        by linarith only [hs_eq]⟩
    · exact ⟨by linarith only [ha_eq, ha_sum], trivial, by linarith only [hb_eq],
        by linarith only [hs_eq]⟩
  have hu0_ne : u0 ≠ 0 := by
    intro h
    have ha0 := congrArg (fun s : Hybrid2DState 2 2 1 ↦ s.uBar 0 0 p0) h
    have hpos : 0 < a0 := by positivity
    simp [u0] at ha0; linarith only [ha0, hpos]
  refine ⟨u0, ⟨hu0_sol, hu0_ne⟩, fun u ⟨hsol, _⟩ ↦ ?_⟩
  have h1 := (hsol_iff u).mp hsol
  have h0 := (hsol_iff u0).mp hu0_sol
  let d0 : Fin 2 → Fin 2 → ℝ := fun i j ↦ u.uBar i j p0 - u0.uBar i j p0
  let d1 : Fin 2 → Fin 2 → ℝ := fun i j ↦ u.uBar i j p1 - u0.uBar i j p1
  let d2 : Fin 2 → Fin 2 → ℝ := fun i j ↦ u.uBar i j p2 - u0.uBar i j p2
  let ds : Fin 2 → Fin 2 → ℝ := fun i j ↦ u.uHat i j - u0.uHat i j
  let dk : Fin 2 → Fin 2 → ℝ := fun i j ↦ u.uCheck i j - u0.uCheck i j
  let dt : Fin 2 → Fin 2 → ℝ := fun i j ↦ u.uTilde i j - u0.uTilde i j
  have heq0 (i j : Fin 2) :
      2 * r * (d0 i j - d0 (i + 1) j) + 2 * r * (d0 i j - d0 i (j + 1)) +
        (1 / 2 : ℝ) * d0 i j = 0 := by
    linear_combination (h1 i j).1 - (h0 i j).1
  have heq1 (i j : Fin 2) :
      2 * r * (dk i j - dk i (j + 1)) + 2 * r * (d1 i j - d1 i (j + 1)) + 4 * d1 i j = 0 := by
    linear_combination (h1 i j).2.1 - (h0 i j).2.1
  have heq2 (i j : Fin 2) :
      -c * (ds i j - ds (i + 1) j) + 2 * r * (d2 i j - d2 (i + 1) j) + 4 * d2 i j = 0 := by
    linear_combination (h1 i j).2.2.1 - (h0 i j).2.2.1
  have heqs (i j : Fin 2) :
      6 * c * (d2 i j - d2 (i + 1) j) + 6 * r * (ds i j + ds (i + 1) j) +
        2 * r * (ds i j - ds i (j + 1)) + (1 / 2 : ℝ) * ds i j = 0 := by
    linear_combination (h1 i j).2.2.2.1 - (h0 i j).2.2.2.1
  have heqk (i j : Fin 2) :
      -6 * r * (d1 i j - d1 i (j + 1)) + 2 * r * (dk i j - dk (i + 1) j) +
        6 * r * (dk i j + dk i (j + 1)) + (1 / 2 : ℝ) * dk i j = 0 := by
    linear_combination (h1 i j).2.2.2.2.1 - (h0 i j).2.2.2.2.1
  have heqt (i j : Fin 2) :
      6 * r * (dt i j + dt (i + 1) j) + 6 * r * (dt i j + dt i (j + 1)) +
        (1 / 2 : ℝ) * dt i j = 0 := by
    linear_combination (h1 i j).2.2.2.2.2 - (h0 i j).2.2.2.2.2
  have hdt_sos :
      6 * r * ((dt 0 0 + dt 1 0) ^ 2 + (dt 0 1 + dt 1 1) ^ 2) +
        6 * r * ((dt 0 0 + dt 0 1) ^ 2 + (dt 1 0 + dt 1 1) ^ 2) +
        (1 / 2 : ℝ) * (dt 0 0 ^ 2 + dt 0 1 ^ 2 + dt 1 0 ^ 2 + dt 1 1 ^ 2) = 0 := by
    have ht00 := heqt 0 0; have ht01 := heqt 0 1
    have ht10 := heqt 1 0; have ht11 := heqt 1 1
    simp only [Fin.reduceAdd] at ht00 ht01 ht10 ht11
    linear_combination dt 0 0 * ht00 + dt 0 1 * ht01 + dt 1 0 * ht10 + dt 1 1 * ht11
  have hd0_sos :
      2 * r * ((d0 0 0 - d0 1 0) ^ 2 + (d0 0 1 - d0 1 1) ^ 2) +
        2 * r * ((d0 0 0 - d0 0 1) ^ 2 + (d0 1 0 - d0 1 1) ^ 2) +
        (1 / 2 : ℝ) * (d0 0 0 ^ 2 + d0 0 1 ^ 2 + d0 1 0 ^ 2 + d0 1 1 ^ 2) = 0 := by
    have h00 := heq0 0 0; have h01 := heq0 0 1
    have h10 := heq0 1 0; have h11 := heq0 1 1
    simp only [Fin.reduceAdd] at h00 h01 h10 h11
    linear_combination d0 0 0 * h00 + d0 0 1 * h01 + d0 1 0 * h10 + d0 1 1 * h11
  have hd2s_sos :
      12 * r * ((d2 0 0 - d2 1 0) ^ 2 + (d2 0 1 - d2 1 1) ^ 2) +
        24 * (d2 0 0 ^ 2 + d2 0 1 ^ 2 + d2 1 0 ^ 2 + d2 1 1 ^ 2) +
        6 * r * ((ds 0 0 + ds 1 0) ^ 2 + (ds 0 1 + ds 1 1) ^ 2) +
        2 * r * ((ds 0 0 - ds 0 1) ^ 2 + (ds 1 0 - ds 1 1) ^ 2) +
        (1 / 2 : ℝ) * (ds 0 0 ^ 2 + ds 0 1 ^ 2 + ds 1 0 ^ 2 + ds 1 1 ^ 2) = 0 := by
    have ha00 := heq2 0 0; have ha01 := heq2 0 1
    have ha10 := heq2 1 0; have ha11 := heq2 1 1
    have hs00 := heqs 0 0; have hs01 := heqs 0 1
    have hs10 := heqs 1 0; have hs11 := heqs 1 1
    simp only [Fin.reduceAdd] at ha00 ha01 ha10 ha11 hs00 hs01 hs10 hs11
    linear_combination 6 * d2 0 0 * ha00 + 6 * d2 0 1 * ha01 + 6 * d2 1 0 * ha10 +
      6 * d2 1 1 * ha11 + ds 0 0 * hs00 + ds 0 1 * hs01 + ds 1 0 * hs10 + ds 1 1 * hs11
  have hd1k_sos :
      6 * r * ((d1 0 0 - d1 0 1) ^ 2 + (d1 1 0 - d1 1 1) ^ 2) +
        12 * (d1 0 0 ^ 2 + d1 0 1 ^ 2 + d1 1 0 ^ 2 + d1 1 1 ^ 2) +
        2 * r * ((dk 0 0 - dk 1 0) ^ 2 + (dk 0 1 - dk 1 1) ^ 2) +
        6 * r * ((dk 0 0 + dk 0 1) ^ 2 + (dk 1 0 + dk 1 1) ^ 2) +
        (1 / 2 : ℝ) * (dk 0 0 ^ 2 + dk 0 1 ^ 2 + dk 1 0 ^ 2 + dk 1 1 ^ 2) = 0 := by
    have ha00 := heq1 0 0; have ha01 := heq1 0 1
    have ha10 := heq1 1 0; have ha11 := heq1 1 1
    have hk00 := heqk 0 0; have hk01 := heqk 0 1
    have hk10 := heqk 1 0; have hk11 := heqk 1 1
    simp only [Fin.reduceAdd] at ha00 ha01 ha10 ha11 hk00 hk01 hk10 hk11
    linear_combination 3 * d1 0 0 * ha00 + 3 * d1 0 1 * ha01 + 3 * d1 1 0 * ha10 +
      3 * d1 1 1 * ha11 + dk 0 0 * hk00 + dk 0 1 * hk01 + dk 1 0 * hk10 + dk 1 1 * hk11
  have hdt0 (i j : Fin 2) : dt i j = 0 := by
    have ha : 0 ≤ 6 * r * ((dt 0 0 + dt 1 0) ^ 2 + (dt 0 1 + dt 1 1) ^ 2) := by positivity
    have hb : 0 ≤ 6 * r * ((dt 0 0 + dt 0 1) ^ 2 + (dt 1 0 + dt 1 1) ^ 2) := by positivity
    have hsum : dt 0 0 ^ 2 + dt 0 1 ^ 2 + dt 1 0 ^ 2 + dt 1 1 ^ 2 = 0 := by
      linarith only [hdt_sos, ha, hb, sq_nonneg (dt 0 0), sq_nonneg (dt 0 1),
        sq_nonneg (dt 1 0), sq_nonneg (dt 1 1)]
    obtain ⟨h00, h01, h10, h11⟩ := eq_zero_of_add_sq_eq_zero hsum
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;> assumption
  have hd00 (i j : Fin 2) : d0 i j = 0 := by
    have ha : 0 ≤ 2 * r * ((d0 0 0 - d0 1 0) ^ 2 + (d0 0 1 - d0 1 1) ^ 2) := by positivity
    have hb : 0 ≤ 2 * r * ((d0 0 0 - d0 0 1) ^ 2 + (d0 1 0 - d0 1 1) ^ 2) := by positivity
    have hsum : d0 0 0 ^ 2 + d0 0 1 ^ 2 + d0 1 0 ^ 2 + d0 1 1 ^ 2 = 0 := by
      linarith only [hd0_sos, ha, hb, sq_nonneg (d0 0 0), sq_nonneg (d0 0 1),
        sq_nonneg (d0 1 0), sq_nonneg (d0 1 1)]
    obtain ⟨h00, h01, h10, h11⟩ := eq_zero_of_add_sq_eq_zero hsum
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;> assumption
  have hd2s_nonneg1 : 0 ≤ 12 * r * ((d2 0 0 - d2 1 0) ^ 2 + (d2 0 1 - d2 1 1) ^ 2) := by positivity
  have hd2s_nonneg2 : 0 ≤ 6 * r * ((ds 0 0 + ds 1 0) ^ 2 + (ds 0 1 + ds 1 1) ^ 2) := by positivity
  have hd2s_nonneg3 : 0 ≤ 2 * r * ((ds 0 0 - ds 0 1) ^ 2 + (ds 1 0 - ds 1 1) ^ 2) := by positivity
  have hd2_sq_nonneg : 0 ≤ d2 0 0 ^ 2 + d2 0 1 ^ 2 + d2 1 0 ^ 2 + d2 1 1 ^ 2 := by positivity
  have hds_sq_nonneg : 0 ≤ ds 0 0 ^ 2 + ds 0 1 ^ 2 + ds 1 0 ^ 2 + ds 1 1 ^ 2 := by positivity
  have hd2_sum : d2 0 0 ^ 2 + d2 0 1 ^ 2 + d2 1 0 ^ 2 + d2 1 1 ^ 2 = 0 := by
    linarith only [hd2s_sos, hd2s_nonneg1, hd2s_nonneg2, hd2s_nonneg3, hd2_sq_nonneg, hds_sq_nonneg]
  have hds_sum : ds 0 0 ^ 2 + ds 0 1 ^ 2 + ds 1 0 ^ 2 + ds 1 1 ^ 2 = 0 := by
    linarith only [hd2s_sos, hd2s_nonneg1, hd2s_nonneg2, hd2s_nonneg3, hd2_sq_nonneg, hds_sq_nonneg]
  have hd20 (i j : Fin 2) : d2 i j = 0 := by
    obtain ⟨h00, h01, h10, h11⟩ := eq_zero_of_add_sq_eq_zero hd2_sum
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;> assumption
  have hds0 (i j : Fin 2) : ds i j = 0 := by
    obtain ⟨h00, h01, h10, h11⟩ := eq_zero_of_add_sq_eq_zero hds_sum
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;> assumption
  have hd1k_nonneg1 : 0 ≤ 6 * r * ((d1 0 0 - d1 0 1) ^ 2 + (d1 1 0 - d1 1 1) ^ 2) := by positivity
  have hd1k_nonneg2 : 0 ≤ 2 * r * ((dk 0 0 - dk 1 0) ^ 2 + (dk 0 1 - dk 1 1) ^ 2) := by positivity
  have hd1k_nonneg3 : 0 ≤ 6 * r * ((dk 0 0 + dk 0 1) ^ 2 + (dk 1 0 + dk 1 1) ^ 2) := by positivity
  have hd1_sq_nonneg : 0 ≤ d1 0 0 ^ 2 + d1 0 1 ^ 2 + d1 1 0 ^ 2 + d1 1 1 ^ 2 := by positivity
  have hdk_sq_nonneg : 0 ≤ dk 0 0 ^ 2 + dk 0 1 ^ 2 + dk 1 0 ^ 2 + dk 1 1 ^ 2 := by positivity
  have hd1_sum : d1 0 0 ^ 2 + d1 0 1 ^ 2 + d1 1 0 ^ 2 + d1 1 1 ^ 2 = 0 := by
    linarith only [hd1k_sos, hd1k_nonneg1, hd1k_nonneg2, hd1k_nonneg3, hd1_sq_nonneg, hdk_sq_nonneg]
  have hdk_sum : dk 0 0 ^ 2 + dk 0 1 ^ 2 + dk 1 0 ^ 2 + dk 1 1 ^ 2 = 0 := by
    linarith only [hd1k_sos, hd1k_nonneg1, hd1k_nonneg2, hd1k_nonneg3, hd1_sq_nonneg, hdk_sq_nonneg]
  have hd10 (i j : Fin 2) : d1 i j = 0 := by
    obtain ⟨h00, h01, h10, h11⟩ := eq_zero_of_add_sq_eq_zero hd1_sum
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;> assumption
  have hdk0 (i j : Fin 2) : dk i j = 0 := by
    obtain ⟨h00, h01, h10, h11⟩ := eq_zero_of_add_sq_eq_zero hdk_sum
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;> assumption
  ext i j p
  · rcases reducedMode1_cases p with rfl | rfl | rfl
    · exact sub_eq_zero.mp (hd00 i j)
    · exact sub_eq_zero.mp (hd10 i j)
    · exact sub_eq_zero.mp (hd20 i j)
  · exact sub_eq_zero.mp (hds0 i j)
  · exact sub_eq_zero.mp (hdk0 i j)
  · exact sub_eq_zero.mp (hdt0 i j)

end TwoByTwoWitness

section AppendixBDiscrepancies

private lemma reducedMode2_cases (p : ReducedModeIdx 2) :
    p = ⟨(0, 0), by decide, by decide⟩ ∨ p = ⟨(1, 0), by decide, by decide⟩ ∨
      p = ⟨(1, 1), by decide, by decide⟩ ∨ p = ⟨(2, 0), by decide, by decide⟩ ∨
      p = ⟨(2, 1), by decide, by decide⟩ ∨ p = ⟨(2, 2), by decide, by decide⟩ := by
  rcases p with ⟨⟨ℓ, κ⟩, h1, h2⟩
  interval_cases ℓ <;> interval_cases κ <;> simp

private lemma sum_reducedMode2 (f : ReducedModeIdx 2 → ℝ) :
    ∑ p : ReducedModeIdx 2, f p =
      f ⟨(0, 0), by decide, by decide⟩ + f ⟨(1, 0), by decide, by decide⟩ +
        f ⟨(1, 1), by decide, by decide⟩ + f ⟨(2, 0), by decide, by decide⟩ +
        f ⟨(2, 1), by decide, by decide⟩ + f ⟨(2, 2), by decide, by decide⟩ := by
  have hs : (Finset.univ : Finset (ReducedModeIdx 2)) =
      {⟨(0, 0), by decide, by decide⟩, ⟨(1, 0), by decide, by decide⟩,
        ⟨(1, 1), by decide, by decide⟩, ⟨(2, 0), by decide, by decide⟩,
        ⟨(2, 1), by decide, by decide⟩, ⟨(2, 2), by decide, by decide⟩} := by
    ext p; rcases reducedMode2_cases p with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Counterexample refuting strict positive definiteness (`appendix.tex:420`):
$|\mathbf{B}^{(1)}|$ is singular (not positive definite) for $N = 1$, and $|\mathbf{B}^{(3)}|$
is singular (not positive definite) for every $N \in \mathbb{N}$ since $(N, N)$ lies in its kernel.
-/
theorem not_posDef_absReducedMatB1_one_and_B3 :
    ¬ (absReducedMatB1 1).PosDef ∧ ∀ N : ℕ, ¬ (absReducedMatB3 N).PosDef := by
  constructor
  · intro hpd
    let p1 : ReducedModeIdx 1 := ⟨(1, 0), by decide, by decide⟩
    let v : ReducedModeIdx 1 → ℝ := Pi.single p1 1
    have hv : v ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 p1; simp [v] at h1
    have hpos := hpd.dotProduct_mulVec_pos hv
    have hmul : (absReducedMatB1 1).mulVec v = 0 := by
      ext i
      rw [absReducedMatB1_one_eq, Matrix.mulVec_diagonal]
      by_cases hi : i = p1
      · subst hi; simp [v, p1]
      · simp [v, hi]
    rw [hmul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro N hpd
    let pNN : ReducedModeIdx N := ⟨(N, N), le_rfl, le_rfl⟩
    let v : ReducedModeIdx N → ℝ := Pi.single pNN 1
    have hv : v ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 pNN; simp [v] at h1
    have hpos := hpd.dotProduct_mulVec_pos hv
    have hB3_ker : (reducedMatB3 N).mulVec v = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, v, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, reducedMatB3_apply, pNN]
      by_cases hκ : i.1.2 = N
      · have hℓ_le : i.1.1 ≤ N := i.2.2
        have hκ_le : i.1.2 ≤ i.1.1 := i.2.1
        simp only [hκ, ↓reduceIte, show ¬(N + 1 = i.1.1) by omega,
          show ¬(N = i.1.1 + 1) by omega, add_zero]
      · simp [hκ]
    have hmul : (absReducedMatB3 N).mulVec v = 0 := by
      rw [absReducedMatB3_def]
      exact symmMatrixAbs_mulVec_eq_zero (isSymm_reducedMatB3 N) hB3_ker
    rw [hmul, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Discrepancy witness (`appendix.tex:457,466`): the paper writes $\mathbf{B}^{(2)}$ (multiplying
$\partial_y$, which vanishes identically in the azimuthally reduced 2D model) where the $z$-flux
matrix $\mathbf{B}^{(3)}$ is required; $(\mathbf{B}^{(3)} \mathbf{e}_{1,0})_{0,0} \neq 0$ for
all $N \ge 1$. -/
theorem literalAppendixB_B2_discrepancy {N : ℕ} (hN : 1 ≤ N) :
    let v : ReducedModeIdx N → ℝ := Pi.single ⟨(1, 0), by decide, hN⟩ 1
    ((reducedMatB3 N).mulVec v) (reducedZeroIdx N) = (Real.sqrt 3)⁻¹ ∧
      ((reducedMatB3 N).mulVec v) (reducedZeroIdx N) ≠ 0 := by
  intro v
  have hval : ((reducedMatB3 N).mulVec v) (reducedZeroIdx N) = (Real.sqrt 3)⁻¹ := by
    simp only [Matrix.mulVec, dotProduct, v, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, reducedMatB3_apply, reducedZeroIdx_fst]
    simp [coeffB_one_zero_eq]
  refine ⟨hval, ?_⟩
  rw [hval]; positivity

/-- Discrepancy witness (`appendix.tex:474`): the paper writes $\mathbf{D}^{(1)}$ in the
$z$-direction numerical flux where $\mathbf{D}^{(3)} = |\mathbf{B}^{(3)}|$ is required; at
$N = 2$, $(|\mathbf{B}^{(1)}| \mathbf{e}_{2,2})_{0,0} = \sqrt{2} / 3 \neq 0 =
(|\mathbf{B}^{(3)}| \mathbf{e}_{2,2})_{0,0}$. -/
theorem literalAppendixB_D1_discrepancy :
    let e22 : ReducedModeIdx 2 → ℝ := Pi.single ⟨(2, 2), by decide, by decide⟩ 1
    ((absReducedMatB1 2).mulVec e22) (reducedZeroIdx 2) = Real.sqrt 2 / 3 ∧
      ((absReducedMatB3 2).mulVec e22) (reducedZeroIdx 2) = 0 ∧
      ((absReducedMatB1 2).mulVec e22) (reducedZeroIdx 2) ≠
        ((absReducedMatB3 2).mulVec e22) (reducedZeroIdx 2) := by
  intro e22
  let e00 : ReducedModeIdx 2 := ⟨(0, 0), by decide, by decide⟩
  let e10 : ReducedModeIdx 2 := ⟨(1, 0), by decide, by decide⟩
  let e11 : ReducedModeIdx 2 := ⟨(1, 1), by decide, by decide⟩
  let e20 : ReducedModeIdx 2 := ⟨(2, 0), by decide, by decide⟩
  let e21 : ReducedModeIdx 2 := ⟨(2, 1), by decide, by decide⟩
  let p22 : ReducedModeIdx 2 := ⟨(2, 2), by decide, by decide⟩
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  have hs5 : Real.sqrt 5 ≠ 0 := by positivity
  have hsq2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq5' : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq15' : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hs15 : Real.sqrt 15 ≠ 0 := by positivity
  have hM_e11_e00 : symmReducedMatB1 2 e11 e00 = -(Real.sqrt 3)⁻¹ := by
    rw [symmReducedMatB1_def, reducedWeightDiag_def, reducedWeightDiagInv_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul, reducedMatB1_apply]
    simp [e11, e00, coeffC_zero_zero_eq]
    field_simp [hs3]; rw [hsq2']
  have hM_e11_e20 : symmReducedMatB1 2 e11 e20 = (Real.sqrt 15)⁻¹ := by
    rw [symmReducedMatB1_def, reducedWeightDiag_def, reducedWeightDiagInv_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul, reducedMatB1_apply]
    simp [e11, e20, coeffD_def]
    norm_num
    field_simp [hs15]; rw [hsq2']
  have hM_e11_e22 : symmReducedMatB1 2 e11 p22 = -(Real.sqrt 5)⁻¹ := by
    rw [symmReducedMatB1_def, reducedWeightDiag_def, reducedWeightDiagInv_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul, reducedMatB1_apply]
    simp only [one_ne_zero, ↓reduceIte, Nat.reduceAdd, OfNat.ofNat_ne_one, Nat.cast_ofNat,
      coeffF_def, OfNat.ofNat_ne_zero, Int.cast_ofNat, zero_sub, zero_add, e11, p22]
    norm_num
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]; field_simp [hs2, hs5]
  have hM_symm : ∀ a b : ReducedModeIdx 2, symmReducedMatB1 2 a b = symmReducedMatB1 2 b a :=
    fun a b ↦ (congrArg (fun M ↦ M a b) (isSymm_symmReducedMatB1 2).eq).symm
  have hM_entry (a b : ReducedModeIdx 2) (hb : b ≠ e10 ∧ b ≠ e21) :
      symmReducedMatB1 2 a b =
        if (a = e11 ∧ b = e00) ∨ (a = e00 ∧ b = e11) then -(Real.sqrt 3)⁻¹
        else if (a = e11 ∧ b = e20) ∨ (a = e20 ∧ b = e11) then (Real.sqrt 15)⁻¹
        else if (a = e11 ∧ b = p22) ∨ (a = p22 ∧ b = e11) then -(Real.sqrt 5)⁻¹
        else 0 := by
    rcases reducedMode2_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases reducedMode2_cases b with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hb.1
      | exact absurd rfl hb.2
      | exact hM_e11_e00
      | exact (hM_symm _ _).trans hM_e11_e00
      | exact hM_e11_e20
      | exact (hM_symm _ _).trans hM_e11_e20
      | exact hM_e11_e22
      | exact (hM_symm _ _).trans hM_e11_e22
      | (simp only [e00, e11, e20, p22, symmReducedMatB1_def, reducedWeightDiag_def,
          reducedWeightDiagInv_def, Matrix.mul_diagonal, Matrix.diagonal_mul, reducedMatB1_apply];
          simp)
  let u : ReducedModeIdx 2 → ℝ := fun i ↦
    if i = e00 then -(Real.sqrt 3)⁻¹
    else if i = e20 then (Real.sqrt 15)⁻¹
    else if i = p22 then -(Real.sqrt 5)⁻¹
    else 0
  have hM_e00_col (a : ReducedModeIdx 2) :
      symmReducedMatB1 2 a ⟨(0, 0), by decide, by decide⟩ =
        if a = e11 then -(Real.sqrt 3)⁻¹ else 0 := by
    simpa [e00, e11, e20, p22] using hM_entry a e00 (by decide)
  have hM_e11_col (a : ReducedModeIdx 2) : symmReducedMatB1 2 a e11 = u a := by
    simpa [e00, e11, e20, p22, u] using hM_entry a e11 (by decide)
  have hM_e20_col (a : ReducedModeIdx 2) :
      symmReducedMatB1 2 a ⟨(2, 0), by decide, by decide⟩ =
        if a = e11 then (Real.sqrt 15)⁻¹ else 0 := by
    simpa [e00, e11, e20, p22] using hM_entry a e20 (by decide)
  have hM_p22_col (a : ReducedModeIdx 2) :
      symmReducedMatB1 2 a ⟨(2, 2), by decide, by decide⟩ =
        if a = e11 then -(Real.sqrt 5)⁻¹ else 0 := by
    simpa [e00, e11, e20, p22] using hM_entry a p22 (by decide)
  let lam : ℝ := Real.sqrt (3 / 5)
  have hlam_sq : lam * lam = 3 / 5 := Real.mul_self_sqrt (by norm_num)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by norm_num)
  have hM_e11 : (symmReducedMatB1 2).mulVec (Pi.single e11 1) = u := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hM_e11_col]
  have hu_e00 : u ⟨(0, 0), by decide, by decide⟩ = -(Real.sqrt 3)⁻¹ := by simp [u, e00]
  have hu_e10 : u ⟨(1, 0), by decide, by decide⟩ = 0 := by simp [u, e00, e20, p22]
  have hu_e11 : u ⟨(1, 1), by decide, by decide⟩ = 0 := by simp [u, e00, e20, p22]
  have hu_e20 : u ⟨(2, 0), by decide, by decide⟩ = (Real.sqrt 15)⁻¹ := by simp [u, e20, e00]
  have hu_e21 : u ⟨(2, 1), by decide, by decide⟩ = 0 := by simp [u, e00, e20, p22]
  have hu_p22 : u ⟨(2, 2), by decide, by decide⟩ = -(Real.sqrt 5)⁻¹ := by simp [u, p22, e00, e20]
  have hM_u : (symmReducedMatB1 2).mulVec u = (3 / 5 : ℝ) • Pi.single e11 1 := by
    ext i
    rw [Matrix.mulVec, dotProduct, sum_reducedMode2]
    simp only [hu_e10, hu_e11, hu_e21, mul_zero, add_zero, hM_e00_col, hM_e20_col, hM_p22_col,
      hu_e00, hu_e20, hu_p22]
    rcases reducedMode2_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [e11]
    · simp [e11]
    · simp only [e11, Pi.smul_apply, Pi.single_apply, smul_eq_mul, ↓reduceIte, mul_one]
      field_simp [hs3, hs15, hs5]
      rw [hsq3', hsq5', hsq15']; ring
    · simp [e11]
    · simp [e11]
    · simp [e11]
  let wp : ReducedModeIdx 2 → ℝ := lam • Pi.single e11 1 + u
  let wm : ReducedModeIdx 2 → ℝ := lam • Pi.single e11 1 - u
  have hwp : (symmReducedMatB1 2).mulVec wp = lam • wp := by
    dsimp [wp]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hM_e11, hM_u, ← hlam_sq]
    ext i; simp; ring
  have hwm : (symmReducedMatB1 2).mulVec wm = (-lam) • wm := by
    dsimp [wm]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hM_e11, hM_u, ← hlam_sq]
    ext i; simp; ring
  have habs_wp : (symmMatrixAbs (symmReducedMatB1 2) (isSymm_symmReducedMatB1 2)).mulVec wp =
      lam • wp := by
    rw [symmMatrixAbs_mulVec_eigenvector (isSymm_symmReducedMatB1 2) hwp, abs_of_pos hlam_pos]
  have habs_wm : (symmMatrixAbs (symmReducedMatB1 2) (isSymm_symmReducedMatB1 2)).mulVec wm =
      lam • wm := by
    rw [symmMatrixAbs_mulVec_eigenvector (isSymm_symmReducedMatB1 2) hwm, abs_neg,
      abs_of_pos hlam_pos]
  have hu_eq : u = (1 / 2 : ℝ) • (wp - wm) := by
    dsimp [wp, wm]; ext i; simp; ring
  have habs_u : (symmMatrixAbs (symmReducedMatB1 2) (isSymm_symmReducedMatB1 2)).mulVec u =
      lam • u := by
    rw [hu_eq, Matrix.mulVec_smul, Matrix.mulVec_sub, habs_wp, habs_wm, ← smul_sub, smul_comm]
  let z : ReducedModeIdx 2 → ℝ := e22 + (Real.sqrt 5 / 3) • u
  have hz_e00 : z ⟨(0, 0), by decide, by decide⟩ = (Real.sqrt 5 / 3) * -(Real.sqrt 3)⁻¹ := by
    simp [z, e22, u, e00]
  have hz_e10 : z ⟨(1, 0), by decide, by decide⟩ = 0 := by simp [z, e22, u, e00, e20, p22]
  have hz_e11 : z ⟨(1, 1), by decide, by decide⟩ = 0 := by simp [z, e22, u, e00, e20, p22]
  have hz_e20 : z ⟨(2, 0), by decide, by decide⟩ = (Real.sqrt 5 / 3) * (Real.sqrt 15)⁻¹ := by
    simp [z, e22, u, e20, e00]
  have hz_e21 : z ⟨(2, 1), by decide, by decide⟩ = 0 := by simp [z, e22, u, e00, e20, p22]
  have hz_p22 : z ⟨(2, 2), by decide, by decide⟩ = 1 + (Real.sqrt 5 / 3) * -(Real.sqrt 5)⁻¹ := by
    simp [z, e22, u, p22, e00, e20]
  have hM_z : (symmReducedMatB1 2).mulVec z = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, sum_reducedMode2]
    simp only [hz_e10, hz_e11, hz_e21, mul_zero, add_zero, hM_e00_col, hM_e20_col, hM_p22_col,
      hz_e00, hz_e20, hz_p22]
    rcases reducedMode2_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e11]
    field_simp [hs3, hs5, hs15]
    rw [hsq3', hsq5', hsq15']; ring
  have habs_z : (symmMatrixAbs (symmReducedMatB1 2) (isSymm_symmReducedMatB1 2)).mulVec z = 0 :=
    symmMatrixAbs_mulVec_eq_zero (isSymm_symmReducedMatB1 2) hM_z
  have he22_decomp : e22 = z - (Real.sqrt 5 / 3) • u := by
    dsimp [z]; ext i; simp
  have habs_e22 : (symmMatrixAbs (symmReducedMatB1 2) (isSymm_symmReducedMatB1 2)).mulVec e22 =
      (-(Real.sqrt 5 / 3) * lam) • u := by
    rw [he22_decomp, Matrix.mulVec_sub, Matrix.mulVec_smul, habs_z, habs_u, zero_sub, ← neg_smul,
      smul_smul]
  have hB1_val : ((absReducedMatB1 2).mulVec e22) (reducedZeroIdx 2) = Real.sqrt 2 / 3 := by
    have hW_e22 : (reducedWeightDiag 2).mulVec e22 = Real.sqrt 2 • e22 := by
      ext i
      rw [reducedWeightDiag_def, Matrix.mulVec_diagonal]
      by_cases hi : i = p22
      · subst hi; simp [e22, p22]
      · simp [e22, p22, hi]
    rw [absReducedMatB1_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, hW_e22, Matrix.mulVec_smul, habs_e22, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    have hWinv : (reducedWeightDiagInv 2).mulVec u (reducedZeroIdx 2) = -(Real.sqrt 3)⁻¹ := by
      rw [reducedWeightDiagInv_def, Matrix.mulVec_diagonal, reducedZeroIdx_def]
      simp [u, e00]
    simp only [Pi.smul_apply, smul_eq_mul, hWinv]
    have hlam_eq : lam = Real.sqrt 3 * (Real.sqrt 5)⁻¹ := by
      dsimp [lam]; rw [Real.sqrt_div (by norm_num), div_eq_mul_inv]
    rw [hlam_eq]
    field_simp [hs3, hs5]
  have hB3_val : ((absReducedMatB3 2).mulVec e22) (reducedZeroIdx 2) = 0 := by
    have hB3_ker : (reducedMatB3 2).mulVec e22 = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, e22, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply, reducedMatB3_apply]
      rcases reducedMode2_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [absReducedMatB3_def, symmMatrixAbs_mulVec_eq_zero (isSymm_reducedMatB3 2) hB3_ker]
    rfl
  refine ⟨hB1_val, hB3_val, ?_⟩
  rw [hB1_val, hB3_val]; positivity

/-- Discrepancy witness (`appendix.tex:481`): scalar extraction on the $(0, 0)$ row of
$\mathbf{B}^{(3)} \mathbf{u}^h$ fails because $\mathbf{B}^{(3)}$ couples the $(0, 0)$ mode to the
$(1, 0)$ mode; for $\mathbf{v} = \mathbf{e}_{1,0}$ with $v_{0,0} = 0$,
$(\mathbf{B}^{(3)}\mathbf{v})_{0,0} = 1 / \sqrt{3} \neq 0$. -/
theorem literalAppendixB_B3_zero_extract_false :
    let v : ReducedModeIdx 1 → ℝ := Pi.single ⟨(1, 0), by decide, by decide⟩ 1
    v (reducedZeroIdx 1) = 0 ∧
      ((reducedMatB3 1).mulVec v) (reducedZeroIdx 1) = (Real.sqrt 3)⁻¹ ∧
      ((reducedMatB3 1).mulVec v) (reducedZeroIdx 1) ≠
        reducedMatB3 1 (reducedZeroIdx 1) (reducedZeroIdx 1) * v (reducedZeroIdx 1) := by
  intro v
  have hv0 : v (reducedZeroIdx 1) = 0 := by simp [v, reducedZeroIdx_def]
  have hmul : ((reducedMatB3 1).mulVec v) (reducedZeroIdx 1) = (Real.sqrt 3)⁻¹ := by
    simp only [Matrix.mulVec, dotProduct, v, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, reducedMatB3_apply, reducedZeroIdx_fst]
    simp [coeffB_one_zero_eq]
  refine ⟨hv0, hmul, ?_⟩
  rw [hv0, hmul, mul_zero]; positivity

end AppendixBDiscrepancies

end Papers.arxiv_2404_10159
