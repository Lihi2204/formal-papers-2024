module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golrokh Nouri, Paul Tupper, "Optimal Dosing
   Schedules for Substances Inducing Tolerance", arXiv:2403.10709,
   https://arxiv.org/abs/2403.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2403_10709.Optimization
public import «Papers».arxiv_2403_10709.CaffeineOptimization

/-!
# Weekly-Budget Dosing Schedule Optimization (Conditions 3 and 4)

This module completes Section 4 and Table 2 of Nouri and Tupper (`arXiv:2403.10709v1`) for the
weekly-budget constraint (`weeklyConstraintSet 10`, at most 10 cups per week):

* **Condition 3 (`caffeineNoToleranceParams`, `weeklyConstraintSet 10`)**:
  - `sum_eq_of_isMaxOn_weeklyConstraintSet_caffeineNoToleranceParams`: any global maximizer uses
    the full 10-cup weekly budget.
  - `exists_sunday_pos_gt_of_monThu_caffeineNoToleranceParams`: splitting equally between Monday
    and Thursday (`![5, 0, 0, 5, 0, 0, 0]`) is strictly improved by allocating `1 / 1000` cup to
    Sunday (`![5 - 1 / 1000, 0, 0, 5, 0, 0, 1 / 1000]`), matching Section 4 line 437.
* **Condition 4 (`caffeineParams`, `weeklyConstraintSet 10`)**:
  - `monThuSchedule`: two-day Monday/Thursday weekly-budget schedule `![a, 0, 0, 10 - a, 0, 0, 0]`.
  - `exists_unique_isMaxOn_weeklyConstraintSet_caffeineParams`: existence and uniqueness of the
    global maximizer `dStar` on `weeklyConstraintSet 10`, showing that all off-days receive zero
    doses (`dStar 1 = dStar 2 = dStar 4 = dStar 5 = dStar 6 = 0`), the full budget is spent
    (`dStar 0 + dStar 3 = 10`), both Monday and Thursday doses are strictly positive, and Thursday
    receives strictly more caffeine than Monday (`dStar 0 < dStar 3`, Table 2: `4.9180` vs
    `5.0820`).
  - `unique_isMaxOn_monThuSchedule_caffeineParams`: characterization of the unique global
    maximizer in terms of `monThuSchedule`.
-/

namespace Papers.arxiv_2403_10709

open Set

public section

/-! ### 1. Condition 3: Weekly-budget optimization without tolerance -/

/-- **Condition 3 (budget saturation)**: Any global maximizer of `scheduleObjective` under
`caffeineNoToleranceParams` on `weeklyConstraintSet 10` consumes the full 10-cup weekly budget. -/
theorem sum_eq_of_isMaxOn_weeklyConstraintSet_caffeineNoToleranceParams {dStar : Fin 7 → ℝ}
    (hd : dStar ∈ weeklyConstraintSet 10)
    (hmax : IsMaxOn (scheduleObjective caffeineNoToleranceParams caffeineWeights)
      (weeklyConstraintSet 10) dStar) :
    ∑ i : Fin 7, dStar i = 10 := by
  by_contra hne
  have hlt : ∑ i : Fin 7, dStar i < 10 := lt_of_le_of_ne hd.2 hne
  let δ : ℝ := 10 - ∑ i : Fin 7, dStar i
  have hδ : 0 < δ := sub_pos.mpr hlt
  let d' : Fin 7 → ℝ := Function.update dStar 0 (dStar 0 + δ)
  have hd'_mem : d' ∈ weeklyConstraintSet 10 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp [d']; linarith [hd.1 0]
      · simp [d', hi, hd.1 i]
    · have hsum_split := Finset.add_sum_erase Finset.univ dStar (Finset.mem_univ (0 : Fin 7))
      simp only [d', Finset.sum_update_of_mem (Finset.mem_univ (0 : Fin 7)),
        Finset.sdiff_singleton_eq_erase]
      dsimp [δ]; linarith
  have hR_nn : ∀ i j : Fin 7, 0 ≤ responseMatrix caffeineNoToleranceParams i j := fun i j ↦
    responseMatrix_nonneg_of_hasNoTolerance caffeineNoToleranceParams_baseline₀
      hasNoTolerance_caffeineNoToleranceParams (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num) i j
  have he_eq : ∀ i : Fin 7,
      week3Alertness caffeineNoToleranceParams d' i =
        week3Alertness caffeineNoToleranceParams dStar i +
          responseMatrix caffeineNoToleranceParams i 0 * δ := fun i ↦ by
    simp only [week3Alertness_eq_sum caffeineNoToleranceParams_baseline₀
      caffeineNoToleranceParams_cHalf, d']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 7)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 7))]
    simp only [Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin 7),
        responseMatrix caffeineNoToleranceParams i j * Function.update dStar 0 (dStar 0 + δ) j =
        ∑ j ∈ Finset.univ.erase (0 : Fin 7),
          responseMatrix caffeineNoToleranceParams i j * dStar j :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest]; ring
  have he_nn : ∀ i : Fin 7, 0 ≤ week3Alertness caffeineNoToleranceParams dStar i := fun i ↦ by
    rw [week3Alertness_eq_sum caffeineNoToleranceParams_baseline₀
      caffeineNoToleranceParams_cHalf]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hR_nn i j) (hd.1 j)
  have he'_nn : ∀ i : Fin 7, 0 ≤ week3Alertness caffeineNoToleranceParams d' i := fun i ↦ by
    rw [he_eq i]; exact add_nonneg (he_nn i) (mul_nonneg (hR_nn i 0) hδ.le)
  have h0_lt : week3Alertness caffeineNoToleranceParams dStar 0 <
      week3Alertness caffeineNoToleranceParams d' 0 := by
    rw [he_eq 0]; linarith [mul_pos (by linarith [responseMatrix_nt_bounds.1.1] :
      0 < responseMatrix caffeineNoToleranceParams 0 0) hδ]
  have hobj_lt : scheduleObjective caffeineNoToleranceParams caffeineWeights dStar <
      scheduleObjective caffeineNoToleranceParams caffeineWeights d' := by
    simp only [scheduleObjective_def, dosingObjective_of_nonneg _ he_nn,
      dosingObjective_of_nonneg _ he'_nn]
    exact Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by rw [he_eq i]; linarith [mul_nonneg (hR_nn i 0) hδ.le]))
        (caffeineWeights_pos i).le)
      ⟨0, Finset.mem_univ 0,
        mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (he_nn 0) h0_lt) (caffeineWeights_pos 0)⟩
  exact absurd (hmax hd'_mem) (not_le_of_gt hobj_lt)

/-- **Condition 3 (Sunday residual-effect allocation)**: Under `caffeineNoToleranceParams` with
weekly budget `10`, splitting all 10 cups equally between Monday and Thursday
(`![5, 0, 0, 5, 0, 0, 0]`) is strictly improved by shifting `1 / 1000` cup from Monday to Sunday
(`![5 - 1 / 1000, 0, 0, 5, 0, 0, 1 / 1000]`). -/
theorem exists_sunday_pos_gt_of_monThu_caffeineNoToleranceParams :
    let d₀ : Fin 7 → ℝ := ![5, 0, 0, 5, 0, 0, 0]
    let d₁ : Fin 7 → ℝ := ![5 - 1 / 1000, 0, 0, 5, 0, 0, 1 / 1000]
    d₀ ∈ weeklyConstraintSet 10 ∧ d₁ ∈ weeklyConstraintSet 10 ∧ 0 < d₁ 6 ∧
      scheduleObjective caffeineNoToleranceParams caffeineWeights d₀ <
        scheduleObjective caffeineNoToleranceParams caffeineWeights d₁ := by
  dsimp only
  let d₀ : Fin 7 → ℝ := ![5, 0, 0, 5, 0, 0, 0]
  let d₁ : Fin 7 → ℝ := ![5 - 1 / 1000, 0, 0, 5, 0, 0, 1 / 1000]
  have hd₀_mem : d₀ ∈ weeklyConstraintSet 10 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [d₀], by simp [Fin.sum_univ_seven, d₀]; norm_num⟩
  have hd₁_mem : d₁ ∈ weeklyConstraintSet 10 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [d₁], by simp [Fin.sum_univ_seven, d₁]; norm_num⟩
  have h6_pos : 0 < d₁ 6 := by norm_num [d₁]
  have hR := responseMatrix_nt_bounds
  have hR_nn : ∀ i j : Fin 7, 0 ≤ responseMatrix caffeineNoToleranceParams i j := fun i j ↦
    responseMatrix_nonneg_of_hasNoTolerance caffeineNoToleranceParams_baseline₀
      hasNoTolerance_caffeineNoToleranceParams (by simp; norm_num) (by simp; norm_num)
      (by simp; norm_num) (by simp; norm_num) i j
  have hR33 : 0.72257 ≤ responseMatrix caffeineNoToleranceParams 3 3 ∧
      responseMatrix caffeineNoToleranceParams 3 3 ≤ 0.72303 := by
    rw [responseMatrix_diag_eq caffeineNoToleranceParams_baseline₀ 3]; exact hR.1
  have hR66 : 0.72257 ≤ responseMatrix caffeineNoToleranceParams 6 6 ∧
      responseMatrix caffeineNoToleranceParams 6 6 ≤ 0.72303 := by
    rw [responseMatrix_diag_eq caffeineNoToleranceParams_baseline₀ 6]; exact hR.1
  have he₀_eq : ∀ i : Fin 7, week3Alertness caffeineNoToleranceParams d₀ i =
      5 * responseMatrix caffeineNoToleranceParams i 0 +
        5 * responseMatrix caffeineNoToleranceParams i 3 := fun i ↦ by
    rw [week3Alertness_eq_sum caffeineNoToleranceParams_baseline₀
      caffeineNoToleranceParams_cHalf, Fin.sum_univ_seven]
    simp only [d₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero]
    ring
  have he₁_eq : ∀ i : Fin 7, week3Alertness caffeineNoToleranceParams d₁ i =
      week3Alertness caffeineNoToleranceParams d₀ i +
        (1 / 1000 : ℝ) * (responseMatrix caffeineNoToleranceParams i 6 -
          responseMatrix caffeineNoToleranceParams i 0) := fun i ↦ by
    rw [he₀_eq i, week3Alertness_eq_sum caffeineNoToleranceParams_baseline₀
      caffeineNoToleranceParams_cHalf, Fin.sum_univ_seven]
    simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero]
    ring
  have he₀_nn : ∀ i : Fin 7, 0 ≤ week3Alertness caffeineNoToleranceParams d₀ i := fun i ↦ by
    rw [he₀_eq i]; linarith [hR_nn i 0, hR_nn i 3]
  have he₁_nn : ∀ i : Fin 7, 0 ≤ week3Alertness caffeineNoToleranceParams d₁ i := fun i ↦ by
    rw [week3Alertness_eq_sum caffeineNoToleranceParams_baseline₀
      caffeineNoToleranceParams_cHalf]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hR_nn i j) (hd₁_mem.1 j)
  have h_secant_ge : ∀ {a b s : ℝ}, 0 ≤ a → 0 ≤ b → b ≤ a → 0 < s →
      s ≤ Real.sqrt a + Real.sqrt b → (b - a) / s ≤ Real.sqrt b - Real.sqrt a :=
    fun {a b s} ha hb hba hs hsum ↦ by
      have hdiff : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) := by
        nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
      have hsub : Real.sqrt b - Real.sqrt a ≤ 0 := sub_nonpos.mpr (Real.sqrt_le_sqrt hba)
      rw [div_le_iff₀ hs, hdiff]
      nlinarith
  have h_secant_le : ∀ {a b s : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ b → 0 < s →
      Real.sqrt a + Real.sqrt b ≤ s → (b - a) / s ≤ Real.sqrt b - Real.sqrt a :=
    fun {a b s} ha hb hab hs hsum ↦ by
      have hdiff : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) := by
        nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
      have hsub : 0 ≤ Real.sqrt b - Real.sqrt a := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
      rw [div_le_iff₀ hs, hdiff]
      nlinarith
  have h0_diff : -0.000191 ≤
      Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 0) -
        Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 0) := by
    by_cases hba : week3Alertness caffeineNoToleranceParams d₁ 0 ≤
        week3Alertness caffeineNoToleranceParams d₀ 0
    · have ha : 3.61285 ≤ week3Alertness caffeineNoToleranceParams d₀ 0 := by
        rw [he₀_eq 0]; linarith [hR.1.1, hR_nn 0 3]
      have hb : 3.61212 ≤ week3Alertness caffeineNoToleranceParams d₁ 0 := by
        rw [he₁_eq 0]; linarith [hR.1.2, hR_nn 0 6]
      have hba_diff : -0.00072303 ≤
          week3Alertness caffeineNoToleranceParams d₁ 0 -
            week3Alertness caffeineNoToleranceParams d₀ 0 := by
        rw [he₁_eq 0]; linarith [hR.1.2, hR_nn 0 6]
      have hsqa : 1.90 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 0) :=
        (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt ha)
      have hsqb : 1.90 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 0) :=
        (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt hb)
      have hsec := h_secant_ge (he₀_nn 0) (he₁_nn 0) hba (by norm_num : (0 : ℝ) < 3.80)
        (by linarith)
      have hdiv : (-0.00072303 : ℝ) / 3.80 ≤
          (week3Alertness caffeineNoToleranceParams d₁ 0 -
            week3Alertness caffeineNoToleranceParams d₀ 0) / 3.80 :=
        div_le_div_of_nonneg_right hba_diff (by norm_num)
      linarith
    · push Not at hba
      have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 0) -
          Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 0) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt hba.le)
      linarith
  have h6_diff : 0.01072 ≤
      Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 6) -
        Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 6) := by
    have ha_hi : week3Alertness caffeineNoToleranceParams d₀ 6 ≤ 0.0008 := by
      rw [he₀_eq 6]; linarith [hR.2.1, hR.2.2.1]
    have hb_ge : week3Alertness caffeineNoToleranceParams d₀ 6 + 0.00072255 ≤
        week3Alertness caffeineNoToleranceParams d₁ 6 := by
      rw [he₁_eq 6]; linarith [hR66.1, hR.2.1]
    have hb_hi : week3Alertness caffeineNoToleranceParams d₁ 6 ≤ 0.00152303 := by
      rw [he₁_eq 6]; linarith [hR66.2, hR_nn 6 0]
    have hsqa : Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 6) ≤ 0.028285 :=
      (Real.sqrt_le_sqrt ha_hi).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    have hb_lo : 0.00072255 ≤ week3Alertness caffeineNoToleranceParams d₁ 6 := by
      linarith [he₀_nn 6]
    have hsqb_lo : 0.02688 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 6) :=
      (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt hb_lo)
    by_cases ha_small : week3Alertness caffeineNoToleranceParams d₀ 6 ≤ 0.00025
    · have hsqa_s : Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 6) ≤ 0.01582 :=
        (Real.sqrt_le_sqrt ha_small).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      linarith
    · push Not at ha_small
      have hsqb_hi : Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 6) ≤ 0.03903 :=
        (Real.sqrt_le_sqrt hb_hi).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
      have hsec := h_secant_le (he₀_nn 6) (he₁_nn 6) (by linarith) (by norm_num : (0 : ℝ) < 0.0674)
        (by linarith)
      have hdiv : (0.00072255 : ℝ) / 0.0674 ≤
          (week3Alertness caffeineNoToleranceParams d₁ 6 -
            week3Alertness caffeineNoToleranceParams d₀ 6) / 0.0674 :=
        div_le_div_of_nonneg_right (by linarith) (by norm_num)
      linarith
  have h1_diff : -0.000091 ≤
      Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 1) -
        Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 1) := by
    by_cases hba : week3Alertness caffeineNoToleranceParams d₁ 1 ≤
        week3Alertness caffeineNoToleranceParams d₀ 1
    · have ha : 0.2025 ≤ week3Alertness caffeineNoToleranceParams d₀ 1 := by
        rw [he₀_eq 1]; linarith [hR.2.2.2.2.1, hR_nn 1 3]
      have hsqa : 0.45 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 1) :=
        (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt ha)
      have hba_diff : -0.0000408 ≤
          week3Alertness caffeineNoToleranceParams d₁ 1 -
            week3Alertness caffeineNoToleranceParams d₀ 1 := by
        rw [he₁_eq 1]; linarith [hR_nn 1 6, hR.2.2.2.2.2.2.2.2.2 1 0 (by decide)]
      have hsec := h_secant_ge (he₀_nn 1) (he₁_nn 1) hba (by norm_num : (0 : ℝ) < 0.45)
        (by linarith [Real.sqrt_nonneg (week3Alertness caffeineNoToleranceParams d₁ 1)])
      have hdiv : (-0.0000408 : ℝ) / 0.45 ≤
          (week3Alertness caffeineNoToleranceParams d₁ 1 -
            week3Alertness caffeineNoToleranceParams d₀ 1) / 0.45 :=
        div_le_div_of_nonneg_right hba_diff (by norm_num)
      linarith
    · push Not at hba
      have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 1) -
          Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 1) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt hba.le)
      linarith
  have h2_diff : -0.000384 ≤
      Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 2) -
        Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 2) := by
    by_cases hba : week3Alertness caffeineNoToleranceParams d₁ 2 ≤
        week3Alertness caffeineNoToleranceParams d₀ 2
    · have ha : 0.01135 ≤ week3Alertness caffeineNoToleranceParams d₀ 2 := by
        rw [he₀_eq 2]; linarith [hR.2.2.2.2.2.1, hR_nn 2 3]
      have hsqa : 0.1065 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 2) :=
        (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt ha)
      have hba_diff : -0.0000408 ≤
          week3Alertness caffeineNoToleranceParams d₁ 2 -
            week3Alertness caffeineNoToleranceParams d₀ 2 := by
        rw [he₁_eq 2]; linarith [hR_nn 2 6, hR.2.2.2.2.2.2.2.2.2 2 0 (by decide)]
      have hsec := h_secant_ge (he₀_nn 2) (he₁_nn 2) hba (by norm_num : (0 : ℝ) < 0.1065)
        (by linarith [Real.sqrt_nonneg (week3Alertness caffeineNoToleranceParams d₁ 2)])
      have hdiv : (-0.0000408 : ℝ) / 0.1065 ≤
          (week3Alertness caffeineNoToleranceParams d₁ 2 -
            week3Alertness caffeineNoToleranceParams d₀ 2) / 0.1065 :=
        div_le_div_of_nonneg_right hba_diff (by norm_num)
      linarith
    · push Not at hba
      have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 2) -
          Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 2) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt hba.le)
      linarith
  have h3_diff : -0.00000008 ≤
      Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 3) -
        Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 3) := by
    by_cases hba : week3Alertness caffeineNoToleranceParams d₁ 3 ≤
        week3Alertness caffeineNoToleranceParams d₀ 3
    · have ha : 3.61285 ≤ week3Alertness caffeineNoToleranceParams d₀ 3 := by
        rw [he₀_eq 3]; linarith [hR33.1, hR_nn 3 0]
      have hsqa : 1.90 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 3) :=
        (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt ha)
      have hba_diff : -0.00000014 ≤
          week3Alertness caffeineNoToleranceParams d₁ 3 -
            week3Alertness caffeineNoToleranceParams d₀ 3 := by
        rw [he₁_eq 3]; linarith [hR_nn 3 6, hR.2.2.2.1]
      have hsec := h_secant_ge (he₀_nn 3) (he₁_nn 3) hba (by norm_num : (0 : ℝ) < 1.90)
        (by linarith [Real.sqrt_nonneg (week3Alertness caffeineNoToleranceParams d₁ 3)])
      have hdiv : (-0.00000014 : ℝ) / 1.90 ≤
          (week3Alertness caffeineNoToleranceParams d₁ 3 -
            week3Alertness caffeineNoToleranceParams d₀ 3) / 1.90 :=
        div_le_div_of_nonneg_right hba_diff (by norm_num)
      linarith
    · push Not at hba
      have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 3) -
          Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 3) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt hba.le)
      linarith
  have h4_diff : -0.000091 ≤
      Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 4) -
        Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 4) := by
    by_cases hba : week3Alertness caffeineNoToleranceParams d₁ 4 ≤
        week3Alertness caffeineNoToleranceParams d₀ 4
    · have ha : 0.2025 ≤ week3Alertness caffeineNoToleranceParams d₀ 4 := by
        rw [he₀_eq 4]; linarith [hR.2.2.2.2.2.2.1, hR_nn 4 0]
      have hsqa : 0.45 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 4) :=
        (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt ha)
      have hba_diff : -0.0000408 ≤
          week3Alertness caffeineNoToleranceParams d₁ 4 -
            week3Alertness caffeineNoToleranceParams d₀ 4 := by
        rw [he₁_eq 4]; linarith [hR_nn 4 6, hR.2.2.2.2.2.2.2.2.2 4 0 (by decide)]
      have hsec := h_secant_ge (he₀_nn 4) (he₁_nn 4) hba (by norm_num : (0 : ℝ) < 0.45)
        (by linarith [Real.sqrt_nonneg (week3Alertness caffeineNoToleranceParams d₁ 4)])
      have hdiv : (-0.0000408 : ℝ) / 0.45 ≤
          (week3Alertness caffeineNoToleranceParams d₁ 4 -
            week3Alertness caffeineNoToleranceParams d₀ 4) / 0.45 :=
        div_le_div_of_nonneg_right hba_diff (by norm_num)
      linarith
    · push Not at hba
      have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 4) -
          Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 4) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt hba.le)
      linarith
  have h5_diff : -0.000384 ≤
      Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 5) -
        Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 5) := by
    by_cases hba : week3Alertness caffeineNoToleranceParams d₁ 5 ≤
        week3Alertness caffeineNoToleranceParams d₀ 5
    · have ha : 0.01135 ≤ week3Alertness caffeineNoToleranceParams d₀ 5 := by
        rw [he₀_eq 5]; linarith [hR.2.2.2.2.2.2.2.1, hR_nn 5 0]
      have hsqa : 0.1065 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 5) :=
        (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt ha)
      have hba_diff : -0.0000408 ≤
          week3Alertness caffeineNoToleranceParams d₁ 5 -
            week3Alertness caffeineNoToleranceParams d₀ 5 := by
        rw [he₁_eq 5]; linarith [hR_nn 5 6, hR.2.2.2.2.2.2.2.2.2 5 0 (by decide)]
      have hsec := h_secant_ge (he₀_nn 5) (he₁_nn 5) hba (by norm_num : (0 : ℝ) < 0.1065)
        (by linarith [Real.sqrt_nonneg (week3Alertness caffeineNoToleranceParams d₁ 5)])
      have hdiv : (-0.0000408 : ℝ) / 0.1065 ≤
          (week3Alertness caffeineNoToleranceParams d₁ 5 -
            week3Alertness caffeineNoToleranceParams d₀ 5) / 0.1065 :=
        div_le_div_of_nonneg_right hba_diff (by norm_num)
      linarith
    · push Not at hba
      have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineNoToleranceParams d₁ 5) -
          Real.sqrt (week3Alertness caffeineNoToleranceParams d₀ 5) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt hba.le)
      linarith
  refine ⟨hd₀_mem, hd₁_mem, h6_pos, ?_⟩
  simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
    caffeineWeights_apply]
  rw [max_eq_left (he₀_nn 0), max_eq_left (he₀_nn 1), max_eq_left (he₀_nn 2),
    max_eq_left (he₀_nn 3), max_eq_left (he₀_nn 4), max_eq_left (he₀_nn 5),
    max_eq_left (he₀_nn 6), max_eq_left (he₁_nn 0), max_eq_left (he₁_nn 1),
    max_eq_left (he₁_nn 2), max_eq_left (he₁_nn 3), max_eq_left (he₁_nn 4),
    max_eq_left (he₁_nn 5), max_eq_left (he₁_nn 6)]
  norm_num
  linarith [h0_diff, h1_diff, h2_diff, h3_diff, h4_diff, h5_diff, h6_diff]

/-! ### 2. Condition 4: Weekly-budget optimization with long-term tolerance -/

/-- Two-day Monday/Thursday weekly-budget dosing schedule `![a, 0, 0, 10 - a, 0, 0, 0]` spending
`a` cups on Monday (`0`) and `10 - a` cups on Thursday (`3`). -/
noncomputable def monThuSchedule (a : ℝ) : Fin 7 → ℝ :=
  ![a, 0, 0, 10 - a, 0, 0, 0]

private lemma monThuSchedule_zero (a : ℝ) : monThuSchedule a 0 = a := rfl
private lemma monThuSchedule_one (a : ℝ) : monThuSchedule a 1 = 0 := rfl
private lemma monThuSchedule_two (a : ℝ) : monThuSchedule a 2 = 0 := rfl
private lemma monThuSchedule_three (a : ℝ) : monThuSchedule a 3 = 10 - a := rfl
private lemma monThuSchedule_four (a : ℝ) : monThuSchedule a 4 = 0 := rfl
private lemma monThuSchedule_five (a : ℝ) : monThuSchedule a 5 = 0 := rfl
private lemma monThuSchedule_six (a : ℝ) : monThuSchedule a 6 = 0 := rfl

lemma monThuSchedule_mem_weeklyConstraintSet {a : ℝ} (ha0 : 0 ≤ a) (ha10 : a ≤ 10) :
    monThuSchedule a ∈ weeklyConstraintSet 10 :=
  ⟨fun i ↦ by fin_cases i <;> simp [monThuSchedule] <;> linarith,
    by simp [Fin.sum_univ_seven, monThuSchedule]⟩

private lemma week3Alertness_caffeineParams_monThuSchedule (a : ℝ) (i : Fin 7) :
    week3Alertness caffeineParams (monThuSchedule a) i =
      responseMatrix caffeineParams i 0 * a + responseMatrix caffeineParams i 3 * (10 - a) := by
  rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, Fin.sum_univ_seven]
  simp only [monThuSchedule_zero, monThuSchedule_one, monThuSchedule_two,
    monThuSchedule_three, monThuSchedule_four, monThuSchedule_five, monThuSchedule_six,
    mul_zero, add_zero]

private lemma scheduleObjective_monThu_five_gt :
    35.8 ≤ scheduleObjective caffeineParams caffeineWeights (monThuSchedule 5) := by
  obtain ⟨R, hR_eq⟩ : ∃ R : Fin 7 → Fin 7 → ℝ, R = responseMatrix caffeineParams := ⟨_, rfl⟩
  have hR := hR_eq ▸ responseMatrix_caffeineParams_entry_bounds
  have he_eq : ∀ i : Fin 7, week3Alertness caffeineParams (monThuSchedule 5) i =
      5 * R i 0 + 5 * R i 3 := fun i ↦ by
    rw [week3Alertness_caffeineParams_monThuSchedule, ← hR_eq]; ring
  have he0 : 3.31 ≤ week3Alertness caffeineParams (monThuSchedule 5) 0 := by
    rw [he_eq 0]; linarith [(hR.1 0).1, hR.2.2.1.2]
  have he3 : 3.1035 ≤ week3Alertness caffeineParams (monThuSchedule 5) 3 := by
    rw [he_eq 3]; linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1]
  have hsq331 : 1.819 ≤ Real.sqrt 3.31 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsq310 : 1.7616 ≤ Real.sqrt 3.1035 := Real.le_sqrt_of_sq_le (by norm_num)
  simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
    caffeineWeights_apply]
  norm_num
  have h0 : 1.819 ≤ Real.sqrt (max (week3Alertness caffeineParams (monThuSchedule 5) 0) 0) :=
    hsq331.trans (Real.sqrt_le_sqrt (le_max_of_le_left he0))
  have h3 : 1.7616 ≤ Real.sqrt (max (week3Alertness caffeineParams (monThuSchedule 5) 3) 0) :=
    hsq310.trans (Real.sqrt_le_sqrt (le_max_of_le_left he3))
  have hnn : ∀ i : Fin 7,
      0 ≤ Real.sqrt (max (week3Alertness caffeineParams (monThuSchedule 5) i) 0) :=
    fun _ ↦ Real.sqrt_nonneg _
  linarith [hnn 1, hnn 2, hnn 4, hnn 5, hnn 6]

private lemma alert_le_of_weeklyConstraintSet {d : Fin 7 → ℝ}
    (hd : d ∈ weeklyConstraintSet 10) (i : Fin 7) :
    week3Alertness caffeineParams d i ≤ 0.7072 * d i ∧
      week3Alertness caffeineParams d i ≤ 7.072 := by
  obtain ⟨R, hR_eq⟩ : ∃ R : Fin 7 → Fin 7 → ℝ, R = responseMatrix caffeineParams := ⟨_, rfl⟩
  have hR := hR_eq ▸ responseMatrix_caffeineParams_entry_bounds
  have hdi_le : d i ≤ 10 :=
    (Finset.single_le_sum (fun j _ ↦ hd.1 j) (Finset.mem_univ i)).trans hd.2
  have hle : week3Alertness caffeineParams d i ≤ 0.7072 * d i := by
    rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, ← hR_eq]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j ↦ R i j * d j) (Finset.mem_univ i)
    have hoff : ∑ j ∈ Finset.univ.erase i, R i j * d j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
        ((hR.2.1 i j (Finset.ne_of_mem_erase hj).symm).2.trans (by norm_num)) (hd.1 j)
    have hdiag : R i i * d i ≤ 0.7072 * d i := mul_le_mul_of_nonneg_right (hR.1 i).2 (hd.1 i)
    linarith
  exact ⟨hle, by linarith⟩

private lemma maxOn_weeklyConstraintSet_caffeineParams_monThu_lb {d : Fin 7 → ℝ}
    (hd : d ∈ weeklyConstraintSet 10)
    (hmax : IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
      (weeklyConstraintSet 10) d) :
    0.55 ≤ d 0 ∧ 0.55 ≤ d 3 ∧
      0.40 ≤ week3Alertness caffeineParams d 0 ∧ 0.40 ≤ week3Alertness caffeineParams d 3 := by
  have h5_mem : monThuSchedule 5 ∈ weeklyConstraintSet 10 :=
    monThuSchedule_mem_weeklyConstraintSet (by norm_num) (by norm_num)
  have hobj_ge : 35.8 ≤ scheduleObjective caffeineParams caffeineWeights d :=
    scheduleObjective_monThu_five_gt.trans (hmax h5_mem)
  have hsq7072 : Real.sqrt 7.072 ≤ 2.66 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq_bound : ∀ i : Fin 7,
      Real.sqrt (max (week3Alertness caffeineParams d i) 0) ≤ 2.66 := fun i ↦
    (Real.sqrt_le_sqrt
      (max_le (alert_le_of_weeklyConstraintSet hd i).2 (by norm_num))).trans hsq7072
  have hd0_ge : 0.55 ≤ d 0 := by
    by_contra hlt; push Not at hlt
    have he0 : week3Alertness caffeineParams d 0 ≤ 0.39 := by
      linarith [(alert_le_of_weeklyConstraintSet hd 0).1]
    have hsq0 : Real.sqrt (max (week3Alertness caffeineParams d 0) 0) ≤ 0.625 :=
      (Real.sqrt_le_sqrt (max_le he0 (by norm_num))).trans
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
      caffeineWeights_apply] at hobj_ge
    norm_num at hobj_ge
    linarith [hsq_bound 1, hsq_bound 2, hsq_bound 3, hsq_bound 4, hsq_bound 5, hsq_bound 6]
  have hd3_ge : 0.55 ≤ d 3 := by
    by_contra hlt; push Not at hlt
    have he3 : week3Alertness caffeineParams d 3 ≤ 0.39 := by
      linarith [(alert_le_of_weeklyConstraintSet hd 3).1]
    have hsq3 : Real.sqrt (max (week3Alertness caffeineParams d 3) 0) ≤ 0.625 :=
      (Real.sqrt_le_sqrt (max_le he3 (by norm_num))).trans
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
      caffeineWeights_apply] at hobj_ge
    norm_num at hobj_ge
    linarith [hsq_bound 0, hsq_bound 1, hsq_bound 2, hsq_bound 4, hsq_bound 5, hsq_bound 6]
  have he0_ge : 0.40 ≤ week3Alertness caffeineParams d 0 := by
    by_contra hlt; push Not at hlt
    have hsq0 : Real.sqrt (max (week3Alertness caffeineParams d 0) 0) ≤ 0.633 :=
      (Real.sqrt_le_sqrt (max_le hlt.le (by norm_num))).trans
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
      caffeineWeights_apply] at hobj_ge
    norm_num at hobj_ge
    linarith [hsq_bound 1, hsq_bound 2, hsq_bound 3, hsq_bound 4, hsq_bound 5, hsq_bound 6]
  have he3_ge : 0.40 ≤ week3Alertness caffeineParams d 3 := by
    by_contra hlt; push Not at hlt
    have hsq3 : Real.sqrt (max (week3Alertness caffeineParams d 3) 0) ≤ 0.633 :=
      (Real.sqrt_le_sqrt (max_le hlt.le (by norm_num))).trans
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
      caffeineWeights_apply] at hobj_ge
    norm_num at hobj_ge
    linarith [hsq_bound 0, hsq_bound 1, hsq_bound 2, hsq_bound 4, hsq_bound 5, hsq_bound 6]
  exact ⟨hd0_ge, hd3_ge, he0_ge, he3_ge⟩

private noncomputable def shiftToMonThu (d : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![d 0 + (d 1 + d 2 + d 4 + d 5 + d 6) / 2, 0, 0,
    d 3 + (d 1 + d 2 + d 4 + d 5 + d 6) / 2, 0, 0, 0]

private lemma shiftToMonThu_zero (d : Fin 7 → ℝ) :
    shiftToMonThu d 0 = d 0 + (d 1 + d 2 + d 4 + d 5 + d 6) / 2 := rfl
private lemma shiftToMonThu_one (d : Fin 7 → ℝ) : shiftToMonThu d 1 = 0 := rfl
private lemma shiftToMonThu_two (d : Fin 7 → ℝ) : shiftToMonThu d 2 = 0 := rfl
private lemma shiftToMonThu_three (d : Fin 7 → ℝ) :
    shiftToMonThu d 3 = d 3 + (d 1 + d 2 + d 4 + d 5 + d 6) / 2 := rfl
private lemma shiftToMonThu_four (d : Fin 7 → ℝ) : shiftToMonThu d 4 = 0 := rfl
private lemma shiftToMonThu_five (d : Fin 7 → ℝ) : shiftToMonThu d 5 = 0 := rfl
private lemma shiftToMonThu_six (d : Fin 7 → ℝ) : shiftToMonThu d 6 = 0 := rfl

private lemma week3Alertness_caffeineParams_eq (d : Fin 7 → ℝ) (i : Fin 7) :
    week3Alertness caffeineParams d i =
      responseMatrix caffeineParams i 0 * d 0 + responseMatrix caffeineParams i 1 * d 1 +
      responseMatrix caffeineParams i 2 * d 2 + responseMatrix caffeineParams i 3 * d 3 +
      responseMatrix caffeineParams i 4 * d 4 + responseMatrix caffeineParams i 5 * d 5 +
      responseMatrix caffeineParams i 6 * d 6 := by
  rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, Fin.sum_univ_seven]

private lemma sqrt_linear_dom {x : ℝ} (hx : 0.021 ≤ x) :
    0.2 * Real.sqrt (0.7072 * x) ≤ 1.17 * x := by
  have hx0 : 0 ≤ 0.7072 * x := by linarith
  have hsq : (0.2 * Real.sqrt (0.7072 * x)) ^ 2 ≤ (1.17 * x) ^ 2 := by
    calc (0.2 * Real.sqrt (0.7072 * x)) ^ 2
        = 0.04 * (Real.sqrt (0.7072 * x) * Real.sqrt (0.7072 * x)) := by ring
      _ = 0.028288 * x := by rw [Real.mul_self_sqrt hx0]; ring
      _ ≤ (1.17 * x) ^ 2 := by nlinarith
  nlinarith [Real.sqrt_nonneg (0.7072 * x)]

private lemma sqrt_concave_comb {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    u * Real.sqrt x + v * Real.sqrt y ≤ Real.sqrt (u * x + v * y) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : (u * Real.sqrt x + v * Real.sqrt y) ^ 2 =
      u ^ 2 * (Real.sqrt x * Real.sqrt x) + 2 * u * v * (Real.sqrt x * Real.sqrt y) +
        v ^ 2 * (Real.sqrt y * Real.sqrt y) := by ring
  rw [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy] at h1
  have h2 : 0 ≤ u * v * (Real.sqrt x - Real.sqrt y) ^ 2 :=
    mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
  have h3 : (Real.sqrt x - Real.sqrt y) ^ 2 =
      (Real.sqrt x * Real.sqrt x) - 2 * (Real.sqrt x * Real.sqrt y) +
        (Real.sqrt y * Real.sqrt y) := by ring
  rw [Real.mul_self_sqrt hx, Real.mul_self_sqrt hy] at h3
  rw [h3] at h2
  have h2' : 0 ≤ u * v * (x + y) - 2 * u * v * (Real.sqrt x * Real.sqrt y) := by
    linarith [show u * v * (x - 2 * (Real.sqrt x * Real.sqrt y) + y) =
      u * v * (x + y) - 2 * u * v * (Real.sqrt x * Real.sqrt y) by ring]
  have h4 : u * x + v * y = u ^ 2 * x + v ^ 2 * y + u * v * (x + y) := by
    calc u * x + v * y = u * (u + v) * x + v * (u + v) * y := by rw [huv]; ring
      _ = u ^ 2 * x + v ^ 2 * y + u * v * (x + y) := by ring
  linarith

private lemma concave_comb_contradiction {α β oStar o4995 o5 : ℝ}
    (hα : 0 ≤ α) (hαβ : α + β = 1)
    (hle : o4995 ≤ oStar) (hconc : α * oStar + β * o4995 ≤ o5) (hgt : o5 < o4995) :
    False := by
  have h1 : 0 ≤ α * (oStar - o4995) := mul_nonneg hα (sub_nonneg.mpr hle)
  have h2 : α * oStar + β * o4995 = (α + β) * o4995 + α * (oStar - o4995) := by ring
  rw [hαβ, one_mul] at h2
  linarith

private lemma off_day_loss_of_alert_le {d : Fin 7 → ℝ}
    (hd : d ∈ weeklyConstraintSet 10) (i : Fin 7)
    (hhi : week3Alertness caffeineParams d i ≤ -0.01551 + 0.7072 * d i) :
    0.2 * Real.sqrt (max (week3Alertness caffeineParams d i) 0) ≤ 1.17 * d i := by
  obtain ⟨ei, hei⟩ : ∃ x, x = week3Alertness caffeineParams d i := ⟨_, rfl⟩
  rw [← hei] at hhi ⊢
  by_cases hdi : d i ≤ 0.021
  · rw [max_eq_right (by linarith), Real.sqrt_zero, mul_zero]
    exact mul_nonneg (by norm_num) (hd.1 i)
  · push Not at hdi
    have hle_i : ei ≤ 0.7072 * d i := by
      rw [hei]; exact (alert_le_of_weeklyConstraintSet hd i).1
    have he_ub : max ei 0 ≤ 0.7072 * d i :=
      max_le hle_i (mul_nonneg (by norm_num) (hd.1 i))
    have hsq_le : Real.sqrt (max ei 0) ≤ Real.sqrt (0.7072 * d i) := Real.sqrt_le_sqrt he_ub
    exact (mul_le_mul_of_nonneg_left hsq_le (by norm_num)).trans (sqrt_linear_dom hdi.le)

private lemma off_day_losses_caffeineParams {d : Fin 7 → ℝ}
    (hd : d ∈ weeklyConstraintSet 10) (hd0_ge : 0.55 ≤ d 0) (hd3_ge : 0.55 ≤ d 3) :
    0.2 * Real.sqrt (max (week3Alertness caffeineParams d 1) 0) ≤ 1.17 * d 1 ∧
    0.2 * Real.sqrt (max (week3Alertness caffeineParams d 2) 0) ≤ 1.17 * d 2 ∧
    0.2 * Real.sqrt (max (week3Alertness caffeineParams d 4) 0) ≤ 1.17 * d 4 ∧
    0.2 * Real.sqrt (max (week3Alertness caffeineParams d 5) 0) ≤ 1.17 * d 5 ∧
    0.2 * Real.sqrt (max (week3Alertness caffeineParams d 6) 0) ≤ 1.17 * d 6 := by
  obtain ⟨R, hR_eq⟩ : ∃ R : Fin 7 → Fin 7 → ℝ, R = responseMatrix caffeineParams := ⟨_, rfl⟩
  have hR := hR_eq ▸ responseMatrix_caffeineParams_entry_bounds
  have hrow : ∀ i : Fin 7, week3Alertness caffeineParams d i =
      R i 0 * d 0 + R i 1 * d 1 + R i 2 * d 2 + R i 3 * d 3 +
        R i 4 * d 4 + R i 5 * d 5 + R i 6 * d 6 := fun i ↦ by
    rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, ← hR_eq,
      Fin.sum_univ_seven]
  have hnp : ∀ i j : Fin 7, i ≠ j → R i j * d j ≤ 0 := fun i j hij ↦
    mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i j hij).2.trans (by norm_num)) (hd.1 j)
  refine ⟨off_day_loss_of_alert_le hd 1 ?_, off_day_loss_of_alert_le hd 2 ?_,
    off_day_loss_of_alert_le hd 4 ?_, off_day_loss_of_alert_le hd 5 ?_,
    off_day_loss_of_alert_le hd 6 ?_⟩
  · rw [hrow 1]
    have h0 := hnp 1 0 (by decide)
    have h1 := mul_le_mul_of_nonneg_right (hR.1 1).2 (hd.1 1)
    have h2 := hnp 1 2 (by decide)
    have h3 : R 1 3 * d 3 ≤ -0.0282 * 0.55 :=
      (mul_le_mul_of_nonneg_right hR.2.2.2.1 (hd.1 3)).trans
        (mul_le_mul_of_nonpos_left hd3_ge (by norm_num))
    have h4 := hnp 1 4 (by decide)
    have h5 := hnp 1 5 (by decide)
    have h6 := hnp 1 6 (by decide)
    linarith
  · rw [hrow 2]
    have h0 : R 2 0 * d 0 ≤ -0.0434 * 0.55 :=
      (mul_le_mul_of_nonneg_right hR.2.2.2.2.1 (hd.1 0)).trans
        (mul_le_mul_of_nonpos_left hd0_ge (by norm_num))
    have h1 := hnp 2 1 (by decide)
    have h2 := mul_le_mul_of_nonneg_right (hR.1 2).2 (hd.1 2)
    have h3 : R 2 3 * d 3 ≤ -0.0207 * 0.55 :=
      (mul_le_mul_of_nonneg_right hR.2.2.2.2.2.1 (hd.1 3)).trans
        (mul_le_mul_of_nonpos_left hd3_ge (by norm_num))
    have h4 := hnp 2 4 (by decide)
    have h5 := hnp 2 5 (by decide)
    have h6 := hnp 2 6 (by decide)
    linarith
  · rw [hrow 4]
    have h0 : R 4 0 * d 0 ≤ -0.0366 * 0.55 :=
      (mul_le_mul_of_nonneg_right hR.2.2.2.2.2.2.1 (hd.1 0)).trans
        (mul_le_mul_of_nonpos_left hd0_ge (by norm_num))
    have h1 := hnp 4 1 (by decide)
    have h2 := hnp 4 2 (by decide)
    have h3 := hnp 4 3 (by decide)
    have h4 := mul_le_mul_of_nonneg_right (hR.1 4).2 (hd.1 4)
    have h5 := hnp 4 5 (by decide)
    have h6 := hnp 4 6 (by decide)
    linarith
  · rw [hrow 5]
    have h0 : R 5 0 * d 0 ≤ -0.0282 * 0.55 :=
      (mul_le_mul_of_nonneg_right hR.2.2.2.2.2.2.2.1 (hd.1 0)).trans
        (mul_le_mul_of_nonpos_left hd0_ge (by norm_num))
    have h1 := hnp 5 1 (by decide)
    have h2 := hnp 5 2 (by decide)
    have h3 : R 5 3 * d 3 ≤ -0.0434 * 0.55 :=
      (mul_le_mul_of_nonneg_right hR.2.2.2.2.2.2.2.2.1 (hd.1 3)).trans
        (mul_le_mul_of_nonpos_left hd3_ge (by norm_num))
    have h4 := hnp 5 4 (by decide)
    have h5 := mul_le_mul_of_nonneg_right (hR.1 5).2 (hd.1 5)
    have h6 := hnp 5 6 (by decide)
    linarith
  · rw [hrow 6]
    have h0 : R 6 0 * d 0 ≤ -0.0207 * 0.55 :=
      (mul_le_mul_of_nonneg_right hR.2.2.2.2.2.2.2.2.2.1 (hd.1 0)).trans
        (mul_le_mul_of_nonpos_left hd0_ge (by norm_num))
    have h1 := hnp 6 1 (by decide)
    have h2 := hnp 6 2 (by decide)
    have h3 : R 6 3 * d 3 ≤ -0.0439 * 0.55 :=
      (mul_le_mul_of_nonneg_right hR.2.2.2.2.2.2.2.2.2.2 (hd.1 3)).trans
        (mul_le_mul_of_nonpos_left hd3_ge (by norm_num))
    have h4 := hnp 6 4 (by decide)
    have h5 := hnp 6 5 (by decide)
    have h6 := mul_le_mul_of_nonneg_right (hR.1 6).2 (hd.1 6)
    linarith

private lemma scheduleObjective_caffeineParams_eq (d : Fin 7 → ℝ) :
    scheduleObjective caffeineParams caffeineWeights d =
      10 * Real.sqrt (max (week3Alertness caffeineParams d 0) 0) +
      0.2 * Real.sqrt (max (week3Alertness caffeineParams d 1) 0) +
      0.2 * Real.sqrt (max (week3Alertness caffeineParams d 2) 0) +
      10 * Real.sqrt (max (week3Alertness caffeineParams d 3) 0) +
      0.2 * Real.sqrt (max (week3Alertness caffeineParams d 4) 0) +
      0.2 * Real.sqrt (max (week3Alertness caffeineParams d 5) 0) +
      0.2 * Real.sqrt (max (week3Alertness caffeineParams d 6) 0) := by
  obtain ⟨e, he⟩ : ∃ x, x = week3Alertness caffeineParams d := ⟨_, rfl⟩
  rw [scheduleObjective_def, ← he, dosingObjective_def, Fin.sum_univ_seven]
  simp only [caffeineWeights_apply]
  norm_num

private lemma off_zero_arith {d1 d2 d4 d5 d6 s0 s1 s2 s3 s4 s5 s6 s0' s1' s2' s3' s4' s5' s6' : ℝ}
    (hoff_pos : 0 < d1 + d2 + d4 + d5 + d6)
    (hgain0 : (0.3331 / 5.32) * (d1 + d2 + d4 + d5 + d6) ≤ s0' - s0)
    (hgain3 : (0.31185 / 5.32) * (d1 + d2 + d4 + d5 + d6) ≤ s3' - s3)
    (hloss1 : 0.2 * s1 ≤ 1.17 * d1) (hloss2 : 0.2 * s2 ≤ 1.17 * d2)
    (hloss4 : 0.2 * s4 ≤ 1.17 * d4) (hloss5 : 0.2 * s5 ≤ 1.17 * d5)
    (hloss6 : 0.2 * s6 ≤ 1.17 * d6)
    (hs1' : 0 ≤ s1') (hs2' : 0 ≤ s2') (hs4' : 0 ≤ s4') (hs5' : 0 ≤ s5') (hs6' : 0 ≤ s6') :
    10 * s0 + 0.2 * s1 + 0.2 * s2 + 10 * s3 + 0.2 * s4 + 0.2 * s5 + 0.2 * s6 <
    10 * s0' + 0.2 * s1' + 0.2 * s2' + 10 * s3' + 0.2 * s4' + 0.2 * s5' + 0.2 * s6' := by
  linarith

private lemma maxOn_weeklyConstraintSet_caffeineParams_off_zero {d : Fin 7 → ℝ}
    (hd : d ∈ weeklyConstraintSet 10)
    (hmax : IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
      (weeklyConstraintSet 10) d) :
    d 1 = 0 ∧ d 2 = 0 ∧ d 4 = 0 ∧ d 5 = 0 ∧ d 6 = 0 := by
  obtain ⟨R, hR_eq⟩ : ∃ R : Fin 7 → Fin 7 → ℝ, R = responseMatrix caffeineParams := ⟨_, rfl⟩
  have hR := hR_eq ▸ responseMatrix_caffeineParams_entry_bounds
  obtain ⟨hd0_ge, hd3_ge, he0_ge, he3_ge⟩ :=
    maxOn_weeklyConstraintSet_caffeineParams_monThu_lb hd hmax
  have hsq7072 : Real.sqrt 7.072 ≤ 2.66 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  let offSum : ℝ := d 1 + d 2 + d 4 + d 5 + d 6
  have hoff_nn : 0 ≤ offSum := by
    dsimp [offSum]; linarith [hd.1 1, hd.1 2, hd.1 4, hd.1 5, hd.1 6]
  by_cases hoff_pos : 0 < offSum
  · exfalso
    let d' : Fin 7 → ℝ := shiftToMonThu d
    have hd'_mem : d' ∈ weeklyConstraintSet 10 := by
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · change 0 ≤ shiftToMonThu d 0; rw [shiftToMonThu_zero]
          linarith [hd.1 0, hd.1 1, hd.1 2, hd.1 4, hd.1 5, hd.1 6]
        · change 0 ≤ shiftToMonThu d 1; rw [shiftToMonThu_one]
        · change 0 ≤ shiftToMonThu d 2; rw [shiftToMonThu_two]
        · change 0 ≤ shiftToMonThu d 3; rw [shiftToMonThu_three]
          linarith [hd.1 3, hd.1 1, hd.1 2, hd.1 4, hd.1 5, hd.1 6]
        · change 0 ≤ shiftToMonThu d 4; rw [shiftToMonThu_four]
        · change 0 ≤ shiftToMonThu d 5; rw [shiftToMonThu_five]
        · change 0 ≤ shiftToMonThu d 6; rw [shiftToMonThu_six]
      · have hsum7 := hd.2; rw [Fin.sum_univ_seven] at hsum7
        simp only [Fin.sum_univ_seven, d', shiftToMonThu_zero, shiftToMonThu_one,
          shiftToMonThu_two, shiftToMonThu_three, shiftToMonThu_four, shiftToMonThu_five,
          shiftToMonThu_six]
        linarith
    have he'_diff0 : 0.3331 * offSum ≤
        week3Alertness caffeineParams d' 0 - week3Alertness caffeineParams d 0 := by
      simp only [week3Alertness_caffeineParams_eq, ← hR_eq, d', shiftToMonThu_zero,
        shiftToMonThu_one, shiftToMonThu_two, shiftToMonThu_three, shiftToMonThu_four,
        shiftToMonThu_five, shiftToMonThu_six, mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonneg_right
        (show 0.3331 ≤ (R 0 0 + R 0 3) / 2 - R 0 1 by
          linarith [(hR.1 0).1, hR.2.2.1.2, (hR.2.1 0 1 (by decide)).2]) (hd.1 1)
      have h2 := mul_le_mul_of_nonneg_right
        (show 0.3331 ≤ (R 0 0 + R 0 3) / 2 - R 0 2 by
          linarith [(hR.1 0).1, hR.2.2.1.2, (hR.2.1 0 2 (by decide)).2]) (hd.1 2)
      have h4 := mul_le_mul_of_nonneg_right
        (show 0.3331 ≤ (R 0 0 + R 0 3) / 2 - R 0 4 by
          linarith [(hR.1 0).1, hR.2.2.1.2, (hR.2.1 0 4 (by decide)).2]) (hd.1 4)
      have h5 := mul_le_mul_of_nonneg_right
        (show 0.3331 ≤ (R 0 0 + R 0 3) / 2 - R 0 5 by
          linarith [(hR.1 0).1, hR.2.2.1.2, (hR.2.1 0 5 (by decide)).2]) (hd.1 5)
      have h6 := mul_le_mul_of_nonneg_right
        (show 0.3331 ≤ (R 0 0 + R 0 3) / 2 - R 0 6 by
          linarith [(hR.1 0).1, hR.2.2.1.2, (hR.2.1 0 6 (by decide)).2]) (hd.1 6)
      have h_alg : R 0 0 * (d 0 + (d 1 + d 2 + d 4 + d 5 + d 6) / 2) +
          R 0 3 * (d 3 + (d 1 + d 2 + d 4 + d 5 + d 6) / 2) -
          (R 0 0 * d 0 + R 0 1 * d 1 + R 0 2 * d 2 + R 0 3 * d 3 +
            R 0 4 * d 4 + R 0 5 * d 5 + R 0 6 * d 6) =
          ((R 0 0 + R 0 3) / 2 - R 0 1) * d 1 + ((R 0 0 + R 0 3) / 2 - R 0 2) * d 2 +
          ((R 0 0 + R 0 3) / 2 - R 0 4) * d 4 + ((R 0 0 + R 0 3) / 2 - R 0 5) * d 5 +
          ((R 0 0 + R 0 3) / 2 - R 0 6) * d 6 := by ring
      dsimp [offSum]; linarith
    have he'_diff3 : 0.31185 * offSum ≤
        week3Alertness caffeineParams d' 3 - week3Alertness caffeineParams d 3 := by
      simp only [week3Alertness_caffeineParams_eq, ← hR_eq, d', shiftToMonThu_zero,
        shiftToMonThu_one, shiftToMonThu_two, shiftToMonThu_three, shiftToMonThu_four,
        shiftToMonThu_five, shiftToMonThu_six, mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonneg_right
        (show 0.31185 ≤ (R 3 0 + R 3 3) / 2 - R 3 1 by
          linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1, (hR.2.1 3 1 (by decide)).2]) (hd.1 1)
      have h2 := mul_le_mul_of_nonneg_right
        (show 0.31185 ≤ (R 3 0 + R 3 3) / 2 - R 3 2 by
          linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1, (hR.2.1 3 2 (by decide)).2]) (hd.1 2)
      have h4 := mul_le_mul_of_nonneg_right
        (show 0.31185 ≤ (R 3 0 + R 3 3) / 2 - R 3 4 by
          linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1, (hR.2.1 3 4 (by decide)).2]) (hd.1 4)
      have h5 := mul_le_mul_of_nonneg_right
        (show 0.31185 ≤ (R 3 0 + R 3 3) / 2 - R 3 5 by
          linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1, (hR.2.1 3 5 (by decide)).2]) (hd.1 5)
      have h6 := mul_le_mul_of_nonneg_right
        (show 0.31185 ≤ (R 3 0 + R 3 3) / 2 - R 3 6 by
          linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1, (hR.2.1 3 6 (by decide)).2]) (hd.1 6)
      have h_alg : R 3 0 * (d 0 + (d 1 + d 2 + d 4 + d 5 + d 6) / 2) +
          R 3 3 * (d 3 + (d 1 + d 2 + d 4 + d 5 + d 6) / 2) -
          (R 3 0 * d 0 + R 3 1 * d 1 + R 3 2 * d 2 + R 3 3 * d 3 +
            R 3 4 * d 4 + R 3 5 * d 5 + R 3 6 * d 6) =
          ((R 3 0 + R 3 3) / 2 - R 3 1) * d 1 + ((R 3 0 + R 3 3) / 2 - R 3 2) * d 2 +
          ((R 3 0 + R 3 3) / 2 - R 3 4) * d 4 + ((R 3 0 + R 3 3) / 2 - R 3 5) * d 5 +
          ((R 3 0 + R 3 3) / 2 - R 3 6) * d 6 := by ring
      dsimp [offSum]; linarith
    have hgain0 : (0.3331 / 5.32) * offSum ≤
        Real.sqrt (max (week3Alertness caffeineParams d' 0) 0) -
          Real.sqrt (max (week3Alertness caffeineParams d 0) 0) := by
      have ha : 0 ≤ week3Alertness caffeineParams d 0 := by linarith
      have hb : 0 ≤ week3Alertness caffeineParams d' 0 := by linarith
      rw [max_eq_left ha, max_eq_left hb]
      have hsum : Real.sqrt (week3Alertness caffeineParams d 0) +
          Real.sqrt (week3Alertness caffeineParams d' 0) ≤ 5.32 := by
        have h1 := (Real.sqrt_le_sqrt (alert_le_of_weeklyConstraintSet hd 0).2).trans hsq7072
        have h2 := (Real.sqrt_le_sqrt (alert_le_of_weeklyConstraintSet hd'_mem 0).2).trans hsq7072
        linarith
      have hdiff : week3Alertness caffeineParams d' 0 - week3Alertness caffeineParams d 0 =
          (Real.sqrt (week3Alertness caffeineParams d' 0) -
            Real.sqrt (week3Alertness caffeineParams d 0)) *
            (Real.sqrt (week3Alertness caffeineParams d 0) +
              Real.sqrt (week3Alertness caffeineParams d' 0)) := by
        nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
      have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineParams d' 0) -
          Real.sqrt (week3Alertness caffeineParams d 0) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 5.32)]
      nlinarith
    have hgain3 : (0.31185 / 5.32) * offSum ≤
        Real.sqrt (max (week3Alertness caffeineParams d' 3) 0) -
          Real.sqrt (max (week3Alertness caffeineParams d 3) 0) := by
      have ha : 0 ≤ week3Alertness caffeineParams d 3 := by linarith
      have hb : 0 ≤ week3Alertness caffeineParams d' 3 := by linarith
      rw [max_eq_left ha, max_eq_left hb]
      have hsum : Real.sqrt (week3Alertness caffeineParams d 3) +
          Real.sqrt (week3Alertness caffeineParams d' 3) ≤ 5.32 := by
        have h1 := (Real.sqrt_le_sqrt (alert_le_of_weeklyConstraintSet hd 3).2).trans hsq7072
        have h2 := (Real.sqrt_le_sqrt (alert_le_of_weeklyConstraintSet hd'_mem 3).2).trans hsq7072
        linarith
      have hdiff : week3Alertness caffeineParams d' 3 - week3Alertness caffeineParams d 3 =
          (Real.sqrt (week3Alertness caffeineParams d' 3) -
            Real.sqrt (week3Alertness caffeineParams d 3)) *
            (Real.sqrt (week3Alertness caffeineParams d 3) +
              Real.sqrt (week3Alertness caffeineParams d' 3)) := by
        nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
      have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineParams d' 3) -
          Real.sqrt (week3Alertness caffeineParams d 3) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 5.32)]
      nlinarith
    obtain ⟨hloss1, hloss2, hloss4, hloss5, hloss6⟩ :=
      off_day_losses_caffeineParams hd hd0_ge hd3_ge
    obtain ⟨o, ho⟩ : ∃ x, x = scheduleObjective caffeineParams caffeineWeights d := ⟨_, rfl⟩
    obtain ⟨o', ho'⟩ : ∃ x, x = scheduleObjective caffeineParams caffeineWeights d' := ⟨_, rfl⟩
    have hle_o : o' ≤ o := by rw [ho, ho']; exact hmax hd'_mem
    have hlt_o : o < o' := by
      rw [ho, ho', scheduleObjective_caffeineParams_eq d, scheduleObjective_caffeineParams_eq d']
      have hoff_eq : offSum = d 1 + d 2 + d 4 + d 5 + d 6 := rfl
      rw [hoff_eq] at hgain0 hgain3 hoff_pos
      exact off_zero_arith hoff_pos hgain0 hgain3 hloss1 hloss2 hloss4 hloss5 hloss6
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact absurd hle_o (not_le_of_gt hlt_o)
  · push Not at hoff_pos
    have h0 : offSum = 0 := le_antisymm hoff_pos hoff_nn
    change d 1 + d 2 + d 4 + d 5 + d 6 = 0 at h0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [h0, hd.1 1, hd.1 2, hd.1 4, hd.1 5, hd.1 6]

private lemma maxOn_weeklyConstraintSet_caffeineParams_props {d : Fin 7 → ℝ}
    (hd : d ∈ weeklyConstraintSet 10)
    (hmax : IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
      (weeklyConstraintSet 10) d) :
    (d 1 = 0 ∧ d 2 = 0 ∧ d 4 = 0 ∧ d 5 = 0 ∧ d 6 = 0) ∧
      d 0 + d 3 = 10 ∧ 0.55 ≤ d 0 ∧ 0.55 ≤ d 3 ∧
      0.40 ≤ week3Alertness caffeineParams d 0 ∧ 0.40 ≤ week3Alertness caffeineParams d 3 := by
  obtain ⟨R, hR_eq⟩ : ∃ R : Fin 7 → Fin 7 → ℝ, R = responseMatrix caffeineParams := ⟨_, rfl⟩
  have hR := hR_eq ▸ responseMatrix_caffeineParams_entry_bounds
  obtain ⟨hd0_ge, hd3_ge, he0_ge, he3_ge⟩ :=
    maxOn_weeklyConstraintSet_caffeineParams_monThu_lb hd hmax
  have hoff_zero := maxOn_weeklyConstraintSet_caffeineParams_off_zero hd hmax
  have hsum_eq : d 0 + d 3 = 10 := by
    have hle10 : d 0 + d 3 ≤ 10 := by
      have hsum7 := hd.2; rw [Fin.sum_univ_seven] at hsum7
      linarith [hoff_zero.1, hoff_zero.2.1, hoff_zero.2.2.1, hoff_zero.2.2.2.1, hoff_zero.2.2.2.2]
    by_contra hne
    let δ : ℝ := 10 - (d 0 + d 3)
    have hδ : 0 < δ := sub_pos.mpr (lt_of_le_of_ne hle10 hne)
    let d' : Fin 7 → ℝ := monThuSchedule (d 0 + δ / 2)
    have hd'_mem : d' ∈ weeklyConstraintSet 10 :=
      monThuSchedule_mem_weeklyConstraintSet
        (by linarith [hd.1 0]) (by dsimp [δ]; linarith [hd.1 3])
    have he'_0 : week3Alertness caffeineParams d 0 < week3Alertness caffeineParams d' 0 := by
      simp only [week3Alertness_caffeineParams_eq, ← hR_eq, d', hoff_zero.1, hoff_zero.2.1,
        hoff_zero.2.2.1, hoff_zero.2.2.2.1, hoff_zero.2.2.2.2, monThuSchedule_zero,
        monThuSchedule_one, monThuSchedule_two, monThuSchedule_three, monThuSchedule_four,
        monThuSchedule_five, monThuSchedule_six, mul_zero, add_zero]
      have hpos : 0 < (R 0 0 + R 0 3) * (δ / 2) :=
        mul_pos (by linarith [(hR.1 0).1, hR.2.2.1.2]) (half_pos hδ)
      linarith [show 10 - (d 0 + δ / 2) = d 3 + δ / 2 by dsimp [δ]; ring]
    have he'_3 : week3Alertness caffeineParams d 3 < week3Alertness caffeineParams d' 3 := by
      simp only [week3Alertness_caffeineParams_eq, ← hR_eq, d', hoff_zero.1, hoff_zero.2.1,
        hoff_zero.2.2.1, hoff_zero.2.2.2.1, hoff_zero.2.2.2.2, monThuSchedule_zero,
        monThuSchedule_one, monThuSchedule_two, monThuSchedule_three, monThuSchedule_four,
        monThuSchedule_five, monThuSchedule_six, mul_zero, add_zero]
      have hpos : 0 < (R 3 0 + R 3 3) * (δ / 2) :=
        mul_pos (by linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1]) (half_pos hδ)
      linarith [show 10 - (d 0 + δ / 2) = d 3 + δ / 2 by dsimp [δ]; ring]
    have hoff_d_neg : ∀ i : Fin 7, i ≠ 0 → i ≠ 3 →
        week3Alertness caffeineParams d i ≤ 0 := fun i hi0 hi3 ↦ by
      rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, ← hR_eq,
        Fin.sum_univ_seven]
      simp only [hoff_zero.1, hoff_zero.2.1, hoff_zero.2.2.1, hoff_zero.2.2.2.1,
        hoff_zero.2.2.2.2, mul_zero, add_zero]
      have h0 := mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 0 hi0).2.trans (by norm_num)) (hd.1 0)
      have h3 := mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 3 hi3).2.trans (by norm_num)) (hd.1 3)
      linarith
    have hobj_lt : scheduleObjective caffeineParams caffeineWeights d <
        scheduleObjective caffeineParams caffeineWeights d' := by
      simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
        caffeineWeights_apply]
      norm_num
      have h0 : Real.sqrt (max (week3Alertness caffeineParams d 0) 0) <
          Real.sqrt (max (week3Alertness caffeineParams d' 0) 0) := by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        exact Real.sqrt_lt_sqrt (by linarith) he'_0
      have h3 : Real.sqrt (max (week3Alertness caffeineParams d 3) 0) <
          Real.sqrt (max (week3Alertness caffeineParams d' 3) 0) := by
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        exact Real.sqrt_lt_sqrt (by linarith) he'_3
      have hz1 : max (week3Alertness caffeineParams d 1) 0 = 0 :=
        max_eq_right (hoff_d_neg 1 (by decide) (by decide))
      have hz2 : max (week3Alertness caffeineParams d 2) 0 = 0 :=
        max_eq_right (hoff_d_neg 2 (by decide) (by decide))
      have hz4 : max (week3Alertness caffeineParams d 4) 0 = 0 :=
        max_eq_right (hoff_d_neg 4 (by decide) (by decide))
      have hz5 : max (week3Alertness caffeineParams d 5) 0 = 0 :=
        max_eq_right (hoff_d_neg 5 (by decide) (by decide))
      have hz6 : max (week3Alertness caffeineParams d 6) 0 = 0 :=
        max_eq_right (hoff_d_neg 6 (by decide) (by decide))
      have hnn : ∀ i : Fin 7, 0 ≤ Real.sqrt (max (week3Alertness caffeineParams d' i) 0) :=
        fun _ ↦ Real.sqrt_nonneg _
      rw [hz1, hz2, hz4, hz5, hz6, Real.sqrt_zero]
      linarith [hnn 1, hnn 2, hnn 4, hnn 5, hnn 6]
    exact absurd (hmax hd'_mem) (not_le_of_gt hobj_lt)
  exact ⟨hoff_zero, hsum_eq, hd0_ge, hd3_ge, he0_ge, he3_ge⟩

private lemma scheduleObjective_monThu_4995_gt_five :
    scheduleObjective caffeineParams caffeineWeights (monThuSchedule 5) <
      scheduleObjective caffeineParams caffeineWeights (monThuSchedule 4.995) := by
  obtain ⟨R, hR_eq⟩ : ∃ R : Fin 7 → Fin 7 → ℝ, R = responseMatrix caffeineParams := ⟨_, rfl⟩
  have hR := hR_eq ▸ responseMatrix_caffeineParams_entry_bounds
  have he_eq : ∀ a : ℝ, ∀ i : Fin 7, week3Alertness caffeineParams (monThuSchedule a) i =
      R i 0 * a + R i 3 * (10 - a) := fun a i ↦ by
    rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, ← hR_eq,
      Fin.sum_univ_seven]
    simp only [monThuSchedule_zero, monThuSchedule_one, monThuSchedule_two,
      monThuSchedule_three, monThuSchedule_four, monThuSchedule_five, monThuSchedule_six,
      mul_zero, add_zero]
  have hoff_neg : ∀ a : ℝ, 0 ≤ a → a ≤ 10 → ∀ i : Fin 7, i ≠ 0 → i ≠ 3 →
      week3Alertness caffeineParams (monThuSchedule a) i ≤ 0 := fun a ha0 ha10 i hi0 hi3 ↦ by
    rw [he_eq a i]
    have h0 := mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 0 hi0).2.trans (by norm_num)) ha0
    have h3 := mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 3 hi3).2.trans (by norm_num))
      (sub_nonneg.mpr ha10)
    linarith
  have he5_0 : 3.316 ≤ week3Alertness caffeineParams (monThuSchedule 5) 0 ∧
      week3Alertness caffeineParams (monThuSchedule 5) 0 ≤ 3.5285 := by
    rw [he_eq 5 0]
    exact ⟨by linarith [(hR.1 0).1, hR.2.2.1.2],
      by linarith [(hR.1 0).2, (hR.2.1 0 3 (by decide)).2]⟩
  have he5_3 : 3.1035 ≤ week3Alertness caffeineParams (monThuSchedule 5) 3 ∧
      week3Alertness caffeineParams (monThuSchedule 5) 3 ≤ 3.2935 := by
    rw [he_eq 5 3]
    exact ⟨by linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1],
      by linarith [(hR.1 3).2, hR.2.2.1.1]⟩
  have he4995_0 : 3.3122 ≤ week3Alertness caffeineParams (monThuSchedule 4.995) 0 ∧
      -0.0037435 ≤ week3Alertness caffeineParams (monThuSchedule 4.995) 0 -
        week3Alertness caffeineParams (monThuSchedule 5) 0 ∧
      week3Alertness caffeineParams (monThuSchedule 4.995) 0 ≤
        week3Alertness caffeineParams (monThuSchedule 5) 0 := by
    have hdiff : week3Alertness caffeineParams (monThuSchedule 4.995) 0 -
        week3Alertness caffeineParams (monThuSchedule 5) 0 = -0.005 * (R 0 0 - R 0 3) := by
      rw [he_eq 4.995 0, he_eq 5 0]; ring
    have hd_lo : -0.0037435 ≤ -0.005 * (R 0 0 - R 0 3) := by
      linarith [(hR.1 0).2, hR.2.2.1.2]
    have hd_hi : -0.005 * (R 0 0 - R 0 3) ≤ -0.0035 := by
      linarith [(hR.1 0).1, (hR.2.1 0 3 (by decide)).2]
    exact ⟨by linarith [he5_0.1], by linarith, by linarith⟩
  have he4995_3 : 3.107 ≤ week3Alertness caffeineParams (monThuSchedule 4.995) 3 ∧
      week3Alertness caffeineParams (monThuSchedule 4.995) 3 ≤ 3.2975 ∧
      0.003766 ≤ week3Alertness caffeineParams (monThuSchedule 4.995) 3 -
        week3Alertness caffeineParams (monThuSchedule 5) 3 := by
    have hdiff : week3Alertness caffeineParams (monThuSchedule 4.995) 3 -
        week3Alertness caffeineParams (monThuSchedule 5) 3 = 0.005 * (R 3 3 - R 3 0) := by
      rw [he_eq 4.995 3, he_eq 5 3]; ring
    have hd_lo : 0.003766 ≤ 0.005 * (R 3 3 - R 3 0) := by
      linarith [(hR.1 3).1, hR.2.2.1.1]
    have hd_hi : 0.005 * (R 3 3 - R 3 0) ≤ 0.004 := by
      linarith [(hR.1 3).2, (hR.2.1 3 0 (by decide)).1]
    exact ⟨by linarith [he5_3.1], by linarith [he5_3.2], by linarith⟩
  have hloss0 : -0.001029 ≤
      Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 0) -
        Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 0) := by
    have ha : 0 ≤ week3Alertness caffeineParams (monThuSchedule 5) 0 := by linarith [he5_0.1]
    have hb : 0 ≤ week3Alertness caffeineParams (monThuSchedule 4.995) 0 := by linarith [he4995_0.1]
    have hsqa : 1.8209 ≤ Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 0) :=
      (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt he5_0.1)
    have hsqb : 1.8199 ≤ Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 0) :=
      (Real.le_sqrt_of_sq_le (by norm_num)).trans (Real.sqrt_le_sqrt he4995_0.1)
    have hdiff : week3Alertness caffeineParams (monThuSchedule 4.995) 0 -
        week3Alertness caffeineParams (monThuSchedule 5) 0 =
        (Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 0) -
          Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 0)) *
          (Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 0) +
            Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 0)) := by
      nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    have hsub : Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 0) -
        Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 0) ≤ 0 :=
      sub_nonpos.mpr (Real.sqrt_le_sqrt he4995_0.2.2)
    nlinarith [he4995_0.2.1]
  have hgain3 : 0.001036 ≤
      Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 3) -
        Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 3) := by
    have ha : 0 ≤ week3Alertness caffeineParams (monThuSchedule 5) 3 := by linarith [he5_3.1]
    have hb : 0 ≤ week3Alertness caffeineParams (monThuSchedule 4.995) 3 := by linarith [he4995_3.1]
    have hsqa : Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 3) ≤ 1.815 :=
      (Real.sqrt_le_sqrt he5_3.2).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    have hsqb : Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 3) ≤ 1.816 :=
      (Real.sqrt_le_sqrt he4995_3.2.1).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    have hdiff : week3Alertness caffeineParams (monThuSchedule 4.995) 3 -
        week3Alertness caffeineParams (monThuSchedule 5) 3 =
        (Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 3) -
          Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 3)) *
          (Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 3) +
            Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 3)) := by
      nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    have hsub : 0 ≤ Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 3) -
        Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 3) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [he4995_3.2.2]))
    nlinarith [he4995_3.2.2]
  simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
    caffeineWeights_apply]
  norm_num
  have h5_0 : max (week3Alertness caffeineParams (monThuSchedule 5) 0) 0 =
      week3Alertness caffeineParams (monThuSchedule 5) 0 := max_eq_left (by linarith [he5_0.1])
  have h5_3 : max (week3Alertness caffeineParams (monThuSchedule 5) 3) 0 =
      week3Alertness caffeineParams (monThuSchedule 5) 3 := max_eq_left (by linarith [he5_3.1])
  have h4995_0_eq : max (week3Alertness caffeineParams (monThuSchedule (999 / 200)) 0) 0 =
      week3Alertness caffeineParams (monThuSchedule 4.995) 0 := by
    rw [show (999 / 200 : ℝ) = 4.995 by norm_num]; exact max_eq_left (by linarith [he4995_0.1])
  have h4995_3_eq : max (week3Alertness caffeineParams (monThuSchedule (999 / 200)) 3) 0 =
      week3Alertness caffeineParams (monThuSchedule 4.995) 3 := by
    rw [show (999 / 200 : ℝ) = 4.995 by norm_num]; exact max_eq_left (by linarith [he4995_3.1])
  have hoff_z : ∀ k ∈ ({1, 2, 4, 5, 6} : Finset (Fin 7)),
      max (week3Alertness caffeineParams (monThuSchedule 5) k) 0 = 0 ∧
        max (week3Alertness caffeineParams (monThuSchedule (999 / 200)) k) 0 = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by fin_cases hk <;> decide
    have hk3 : k ≠ 3 := by fin_cases hk <;> decide
    refine ⟨max_eq_right (hoff_neg 5 (by norm_num) (by norm_num) k hk0 hk3), ?_⟩
    rw [show (999 / 200 : ℝ) = 4.995 by norm_num]
    exact max_eq_right (hoff_neg 4.995 (by norm_num) (by norm_num) k hk0 hk3)
  rw [h5_0, h5_3, h4995_0_eq, h4995_3_eq,
    (hoff_z 1 (by decide)).1, (hoff_z 2 (by decide)).1, (hoff_z 4 (by decide)).1,
    (hoff_z 5 (by decide)).1, (hoff_z 6 (by decide)).1,
    (hoff_z 1 (by decide)).2, (hoff_z 2 (by decide)).2, (hoff_z 4 (by decide)).2,
    (hoff_z 5 (by decide)).2, (hoff_z 6 (by decide)).2, Real.sqrt_zero]
  linarith

private lemma unique_isMaxOn_caffeineParams_pointwise {d dStar : Fin 7 → ℝ}
    (hd : d ∈ weeklyConstraintSet 10)
    (hd_max : IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
      (weeklyConstraintSet 10) d)
    (hdStar : dStar ∈ weeklyConstraintSet 10)
    (hdStar_max : IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
      (weeklyConstraintSet 10) dStar)
    (hne : d ≠ dStar) :
    ((1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams d 0) 0) +
      (1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams dStar 0) 0) <
      Real.sqrt (max (week3Alertness caffeineParams
        ((1 / 2 : ℝ) • d + (1 / 2 : ℝ) • dStar) 0) 0)) ∧
    (∀ i : Fin 7,
      (1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams d i) 0) +
        (1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams dStar i) 0) ≤
        Real.sqrt (max (week3Alertness caffeineParams
          ((1 / 2 : ℝ) • d + (1 / 2 : ℝ) • dStar) i) 0)) := by
  obtain ⟨R, hR_eq⟩ : ∃ R : Fin 7 → Fin 7 → ℝ, R = responseMatrix caffeineParams := ⟨_, rfl⟩
  have hR := hR_eq ▸ responseMatrix_caffeineParams_entry_bounds
  have hd_props := maxOn_weeklyConstraintSet_caffeineParams_props hd hd_max
  have hprops := maxOn_weeklyConstraintSet_caffeineParams_props hdStar hdStar_max
  have hdiff0 : d 0 ≠ dStar 0 := by
    intro heq; apply hne; ext i
    fin_cases i <;> simp [hd_props.1.1, hd_props.1.2.1, hd_props.1.2.2.1, hd_props.1.2.2.2.1,
      hd_props.1.2.2.2.2, hprops.1.1, hprops.1.2.1, hprops.1.2.2.1, hprops.1.2.2.2.1,
      hprops.1.2.2.2.2, heq, show d 3 = 10 - d 0 by linarith [hd_props.2.1],
      show dStar 3 = 10 - dStar 0 by linarith [hprops.2.1]]
  let dMid : Fin 7 → ℝ := (1 / 2 : ℝ) • d + (1 / 2 : ℝ) • dStar
  have he_lin : ∀ i : Fin 7, week3Alertness caffeineParams dMid i =
      (1 / 2 : ℝ) * week3Alertness caffeineParams d i +
        (1 / 2 : ℝ) * week3Alertness caffeineParams dStar i := fun i ↦ by
    simp only [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, dMid,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  have he0_ne : week3Alertness caffeineParams d 0 ≠ week3Alertness caffeineParams dStar 0 := by
    intro heq
    have hdiff_eq : week3Alertness caffeineParams d 0 - week3Alertness caffeineParams dStar 0 =
        (R 0 0 - R 0 3) * (d 0 - dStar 0) := by
      simp only [week3Alertness_caffeineParams_eq, ← hR_eq, hd_props.1.1, hd_props.1.2.1,
        hd_props.1.2.2.1, hd_props.1.2.2.2.1, hd_props.1.2.2.2.2, hprops.1.1, hprops.1.2.1,
        hprops.1.2.2.1, hprops.1.2.2.2.1, hprops.1.2.2.2.2, mul_zero, add_zero]
      have hd3 : d 3 = 10 - d 0 := by linarith [hd_props.2.1]
      have hdS3 : dStar 3 = 10 - dStar 0 := by linarith [hprops.2.1]
      rw [hd3, hdS3]; ring
    rw [heq, sub_self, eq_comm, mul_eq_zero] at hdiff_eq
    rcases hdiff_eq with hR0 | hd0
    · linarith [(hR.1 0).1, (hR.2.1 0 3 (by decide)).2]
    · exact hdiff0 (sub_eq_zero.mp hd0)
  have hsq_ne : Real.sqrt (week3Alertness caffeineParams d 0) ≠
      Real.sqrt (week3Alertness caffeineParams dStar 0) := fun hsq ↦
    he0_ne ((Real.sqrt_inj (by linarith [hd_props.2.2.2.2.1])
      (by linarith [hprops.2.2.2.2.1])).mp hsq)
  have hstrict0 : (1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams d 0) 0) +
      (1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams dStar 0) 0) <
      Real.sqrt (max (week3Alertness caffeineParams dMid 0) 0) := by
    have ha : 0 ≤ week3Alertness caffeineParams d 0 := by linarith [hd_props.2.2.2.2.1]
    have hb : 0 ≤ week3Alertness caffeineParams dStar 0 := by linarith [hprops.2.2.2.2.1]
    have hm : 0 ≤ week3Alertness caffeineParams dMid 0 := by rw [he_lin 0]; linarith
    rw [max_eq_left ha, max_eq_left hb, max_eq_left hm, he_lin 0]
    have hsq_pos : 0 < (Real.sqrt (week3Alertness caffeineParams d 0) -
        Real.sqrt (week3Alertness caffeineParams dStar 0)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hsq_ne)
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
  have hoff_neg_pair : ∀ i : Fin 7, i ≠ 0 → i ≠ 3 →
      week3Alertness caffeineParams d i ≤ 0 ∧ week3Alertness caffeineParams dStar i ≤ 0 := by
    intro i hi0 hi3
    constructor
    · rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, ← hR_eq,
        Fin.sum_univ_seven]
      simp only [hd_props.1.1, hd_props.1.2.1, hd_props.1.2.2.1, hd_props.1.2.2.2.1,
        hd_props.1.2.2.2.2, mul_zero, add_zero]
      have h0 := mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 0 hi0).2.trans (by norm_num)) (hd.1 0)
      have h3 := mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 3 hi3).2.trans (by norm_num)) (hd.1 3)
      linarith
    · rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, ← hR_eq,
        Fin.sum_univ_seven]
      simp only [hprops.1.1, hprops.1.2.1, hprops.1.2.2.1, hprops.1.2.2.2.1,
        hprops.1.2.2.2.2, mul_zero, add_zero]
      have h0 :=
        mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 0 hi0).2.trans (by norm_num)) (hdStar.1 0)
      have h3 :=
        mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 3 hi3).2.trans (by norm_num)) (hdStar.1 3)
      linarith
  refine ⟨hstrict0, fun i ↦ ?_⟩
  by_cases hi0 : i = 0
  · subst hi0; exact hstrict0.le
  · by_cases hi3 : i = 3
    · subst hi3
      have ha : 0 ≤ week3Alertness caffeineParams d 3 := by linarith [hd_props.2.2.2.2.2]
      have hb : 0 ≤ week3Alertness caffeineParams dStar 3 := by linarith [hprops.2.2.2.2.2]
      have hm : 0 ≤ week3Alertness caffeineParams dMid 3 := by rw [he_lin 3]; linarith
      rw [max_eq_left ha, max_eq_left hb, max_eq_left hm, he_lin 3]
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : 0 ≤ (Real.sqrt (week3Alertness caffeineParams d 3) -
          Real.sqrt (week3Alertness caffeineParams dStar 3)) ^ 2 := sq_nonneg _
      nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
    · obtain ⟨hdi, hdSi⟩ := hoff_neg_pair i hi0 hi3
      have hmi : week3Alertness caffeineParams dMid i ≤ 0 := by rw [he_lin i]; linarith
      rw [max_eq_right hdi, max_eq_right hdSi, max_eq_right hmi, Real.sqrt_zero]
      norm_num

private lemma unique_isMaxOn_weeklyConstraintSet_caffeineParams_aux {d dStar : Fin 7 → ℝ}
    (hd : d ∈ weeklyConstraintSet 10)
    (hd_max : IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
      (weeklyConstraintSet 10) d)
    (hdStar : dStar ∈ weeklyConstraintSet 10)
    (hdStar_max : IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
      (weeklyConstraintSet 10) dStar) :
    d = dStar := by
  by_contra hne
  let dMid : Fin 7 → ℝ := (1 / 2 : ℝ) • d + (1 / 2 : ℝ) • dStar
  have hdMid_mem : dMid ∈ weeklyConstraintSet 10 :=
    convex_weeklyConstraintSet 10 hd hdStar (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hstrict0, hle_all⟩ :=
    unique_isMaxOn_caffeineParams_pointwise hd hd_max hdStar hdStar_max hne
  have hmid_gt : (1 / 2 : ℝ) * scheduleObjective caffeineParams caffeineWeights d +
      (1 / 2 : ℝ) * scheduleObjective caffeineParams caffeineWeights dStar <
      scheduleObjective caffeineParams caffeineWeights dMid := by
    simp only [scheduleObjective_def, dosingObjective_def, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
    · rw [show (1 / 2 : ℝ) * (caffeineWeights i *
            Real.sqrt (max (week3Alertness caffeineParams d i) 0)) +
          (1 / 2 : ℝ) * (caffeineWeights i *
            Real.sqrt (max (week3Alertness caffeineParams dStar i) 0)) =
          caffeineWeights i * ((1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams d i) 0) +
            (1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams dStar i) 0)) by ring]
      exact mul_le_mul_of_nonneg_left (hle_all i) (caffeineWeights_pos i).le
    · rw [show (1 / 2 : ℝ) * (caffeineWeights 0 *
            Real.sqrt (max (week3Alertness caffeineParams d 0) 0)) +
          (1 / 2 : ℝ) * (caffeineWeights 0 *
            Real.sqrt (max (week3Alertness caffeineParams dStar 0) 0)) =
          caffeineWeights 0 * ((1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams d 0) 0) +
            (1 / 2 : ℝ) * Real.sqrt (max (week3Alertness caffeineParams dStar 0) 0)) by ring]
      exact mul_lt_mul_of_pos_left hstrict0 (caffeineWeights_pos 0)
  have hobj_lt : scheduleObjective caffeineParams caffeineWeights dStar <
      scheduleObjective caffeineParams caffeineWeights dMid := by
    have heq_obj : scheduleObjective caffeineParams caffeineWeights d =
        scheduleObjective caffeineParams caffeineWeights dStar :=
      le_antisymm (hdStar_max hd) (hd_max hdStar)
    have h12 : (1 / 2 : ℝ) * scheduleObjective caffeineParams caffeineWeights dStar +
        (1 / 2 : ℝ) * scheduleObjective caffeineParams caffeineWeights dStar =
        (1 / 2 : ℝ) * scheduleObjective caffeineParams caffeineWeights d +
        (1 / 2 : ℝ) * scheduleObjective caffeineParams caffeineWeights dStar :=
      congrArg (fun x ↦ (1 / 2 : ℝ) * x +
        (1 / 2 : ℝ) * scheduleObjective caffeineParams caffeineWeights dStar) heq_obj.symm
    have hmid_gt' := h12.trans_lt hmid_gt
    obtain ⟨oS, hoS⟩ : ∃ x, x = scheduleObjective caffeineParams caffeineWeights dStar := ⟨_, rfl⟩
    obtain ⟨oM, hoM⟩ : ∃ x, x = scheduleObjective caffeineParams caffeineWeights dMid := ⟨_, rfl⟩
    rw [← hoS, ← hoM] at hmid_gt' ⊢
    linarith only [hmid_gt']
  exact absurd (hdStar_max hdMid_mem) (not_le_of_gt hobj_lt)

/-- **Condition 4**: Under `caffeineParams` with weekly budget `10`, there exists a unique global
maximizer `dStar ∈ weeklyConstraintSet 10` of `scheduleObjective caffeineParams caffeineWeights`.
It assigns zero doses to Tuesday, Wednesday, Friday, Saturday, and Sunday, uses the full 10-cup
budget across Monday and Thursday (`dStar 0 + dStar 3 = 10`), and allocates strictly more caffeine
to Thursday than Monday (`0 < dStar 0 < dStar 3`). -/
theorem exists_unique_isMaxOn_weeklyConstraintSet_caffeineParams :
    ∃ dStar ∈ weeklyConstraintSet 10,
      IsMaxOn (scheduleObjective caffeineParams caffeineWeights) (weeklyConstraintSet 10) dStar ∧
      (dStar 1 = 0 ∧ dStar 2 = 0 ∧ dStar 4 = 0 ∧ dStar 5 = 0 ∧ dStar 6 = 0) ∧
      dStar 0 + dStar 3 = 10 ∧
      0 < dStar 0 ∧ 0 < dStar 3 ∧ dStar 0 < dStar 3 ∧
      ∀ d ∈ weeklyConstraintSet 10,
        IsMaxOn (scheduleObjective caffeineParams caffeineWeights) (weeklyConstraintSet 10) d →
          d = dStar := by
  obtain ⟨dStar, hdStar_mem, hdStar_max⟩ :=
    exists_isMaxOn_weeklyConstraintSet caffeineParams_baseline₀ caffeineParams_cHalf
      caffeineWeights (by norm_num : (0 : ℝ) ≤ 10)
  have hprops := maxOn_weeklyConstraintSet_caffeineParams_props hdStar_mem hdStar_max
  obtain ⟨R, hR_eq⟩ : ∃ R : Fin 7 → Fin 7 → ℝ, R = responseMatrix caffeineParams := ⟨_, rfl⟩
  have hR := hR_eq ▸ responseMatrix_caffeineParams_entry_bounds
  have hdStar_eq_mt : dStar = monThuSchedule (dStar 0) := by
    ext i
    fin_cases i <;> simp [monThuSchedule, hprops.1.1, hprops.1.2.1, hprops.1.2.2.1,
      hprops.1.2.2.2.1, hprops.1.2.2.2.2, ← hprops.2.1]
  have ha_lt_five : dStar 0 < 5 := by
    by_contra hge; push Not at hge
    have h4995_mem : monThuSchedule 4.995 ∈ weeklyConstraintSet 10 :=
      monThuSchedule_mem_weeklyConstraintSet (by norm_num) (by norm_num)
    have hle : scheduleObjective caffeineParams caffeineWeights (monThuSchedule 4.995) ≤
        scheduleObjective caffeineParams caffeineWeights dStar := hdStar_max h4995_mem
    let α : ℝ := 0.005 / (dStar 0 - 4.995)
    let β : ℝ := (dStar 0 - 5) / (dStar 0 - 4.995)
    have hden : 0 < dStar 0 - 4.995 := by linarith
    have hα : 0 ≤ α := div_nonneg (by norm_num) hden.le
    have hβ : 0 ≤ β := div_nonneg (by linarith) hden.le
    have hαβ : α + β = 1 := by dsimp [α, β]; field_simp [hden.ne']; ring
    have hcomb : α • dStar + β • monThuSchedule 4.995 = monThuSchedule 5 := by
      ext i
      rw [hdStar_eq_mt]
      fin_cases i <;> simp [monThuSchedule, α, β] <;> field_simp [hden.ne'] <;> ring
    have he_comb : ∀ i : Fin 7, week3Alertness caffeineParams (monThuSchedule 5) i =
        α * week3Alertness caffeineParams dStar i +
          β * week3Alertness caffeineParams (monThuSchedule 4.995) i := fun i ↦ by
      rw [← hcomb]
      simp only [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
    have he4995_0 : 0 ≤ week3Alertness caffeineParams (monThuSchedule 4.995) 0 := by
      rw [week3Alertness_caffeineParams_monThuSchedule, ← hR_eq]
      linarith [(hR.1 0).1, hR.2.2.1.2]
    have he4995_3 : 0 ≤ week3Alertness caffeineParams (monThuSchedule 4.995) 3 := by
      rw [week3Alertness_caffeineParams_monThuSchedule, ← hR_eq]
      linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1]
    have hoff_mt_neg : ∀ a : ℝ, 0 ≤ a → a ≤ 10 → ∀ i : Fin 7, i ≠ 0 → i ≠ 3 →
        week3Alertness caffeineParams (monThuSchedule a) i ≤ 0 := fun a ha0 ha10 i hi0 hi3 ↦ by
      rw [week3Alertness_caffeineParams_monThuSchedule, ← hR_eq]
      have h0 := mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 0 hi0).2.trans (by norm_num)) ha0
      have h3 := mul_nonpos_of_nonpos_of_nonneg ((hR.2.1 i 3 hi3).2.trans (by norm_num))
        (sub_nonneg.mpr ha10)
      linarith
    have hobj_mt : ∀ a : ℝ, 0 ≤ a → a ≤ 10 →
        scheduleObjective caffeineParams caffeineWeights (monThuSchedule a) =
          10 * Real.sqrt (max (week3Alertness caffeineParams (monThuSchedule a) 0) 0) +
          10 * Real.sqrt (max (week3Alertness caffeineParams (monThuSchedule a) 3) 0) :=
      fun a ha0 ha10 ↦ by
        simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
          caffeineWeights_apply]
        norm_num
        rw [max_eq_right (hoff_mt_neg a ha0 ha10 1 (by decide) (by decide)),
          max_eq_right (hoff_mt_neg a ha0 ha10 2 (by decide) (by decide)),
          max_eq_right (hoff_mt_neg a ha0 ha10 4 (by decide) (by decide)),
          max_eq_right (hoff_mt_neg a ha0 ha10 5 (by decide) (by decide)),
          max_eq_right (hoff_mt_neg a ha0 ha10 6 (by decide) (by decide)), Real.sqrt_zero]
        ring
    have hdStar0_le10 : dStar 0 ≤ 10 := by linarith [hprops.2.1, hdStar_mem.1 3]
    have hsq0 : α * Real.sqrt (week3Alertness caffeineParams dStar 0) +
        β * Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 0) ≤
        Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 0) := by
      rw [he_comb 0]
      exact sqrt_concave_comb (by linarith [hprops.2.2.2.2.1]) he4995_0 hα hβ hαβ
    have hsq3 : α * Real.sqrt (week3Alertness caffeineParams dStar 3) +
        β * Real.sqrt (week3Alertness caffeineParams (monThuSchedule 4.995) 3) ≤
        Real.sqrt (week3Alertness caffeineParams (monThuSchedule 5) 3) := by
      rw [he_comb 3]
      exact sqrt_concave_comb (by linarith [hprops.2.2.2.2.2]) he4995_3 hα hβ hαβ
    have hconc : α * scheduleObjective caffeineParams caffeineWeights dStar +
        β * scheduleObjective caffeineParams caffeineWeights (monThuSchedule 4.995) ≤
        scheduleObjective caffeineParams caffeineWeights (monThuSchedule 5) := by
      rw [hdStar_eq_mt, hobj_mt (dStar 0) (hdStar_mem.1 0) hdStar0_le10,
        hobj_mt 4.995 (by norm_num) (by norm_num), hobj_mt 5 (by norm_num) (by norm_num),
        ← hdStar_eq_mt]
      rw [max_eq_left (by linarith [hprops.2.2.2.2.1]), max_eq_left he4995_0,
        max_eq_left (by linarith [hprops.2.2.2.2.2]), max_eq_left he4995_3,
        max_eq_left (by rw [he_comb 0]; nlinarith [hprops.2.2.2.2.1]),
        max_eq_left (by rw [he_comb 3]; nlinarith [hprops.2.2.2.2.2])]
      linarith
    obtain ⟨oStar, hoStar⟩ : ∃ x, x = scheduleObjective caffeineParams caffeineWeights dStar :=
      ⟨_, rfl⟩
    obtain ⟨o4995, ho4995⟩ : ∃ x, x =
        scheduleObjective caffeineParams caffeineWeights (monThuSchedule 4.995) := ⟨_, rfl⟩
    obtain ⟨o5, ho5⟩ : ∃ x, x =
        scheduleObjective caffeineParams caffeineWeights (monThuSchedule 5) := ⟨_, rfl⟩
    have h5_gt_4995 : o5 < o4995 := by
      rw [ho5, ho4995]; exact scheduleObjective_monThu_4995_gt_five
    rw [← hoStar, ← ho4995] at hle
    rw [← hoStar, ← ho4995, ← ho5] at hconc
    exact concave_comb_contradiction hα hαβ hle hconc h5_gt_4995
  exact ⟨dStar, hdStar_mem, hdStar_max, hprops.1, hprops.2.1,
    by linarith [hprops.2.2.1], by linarith [hprops.2.2.2.1], by linarith,
    fun d hd hd_max ↦ unique_isMaxOn_weeklyConstraintSet_caffeineParams_aux
      hd hd_max hdStar_mem hdStar_max⟩

/-- **Condition 4 (`monThuSchedule` form)**: There exists a unique Monday allocation
`aStar ∈ (0, 5)` such that `monThuSchedule aStar` is the unique global maximizer of
`scheduleObjective caffeineParams caffeineWeights` on `weeklyConstraintSet 10`. -/
theorem unique_isMaxOn_monThuSchedule_caffeineParams :
    ∃ aStar : ℝ, 0 < aStar ∧ aStar < 5 ∧
      monThuSchedule aStar ∈ weeklyConstraintSet 10 ∧
      IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
        (weeklyConstraintSet 10) (monThuSchedule aStar) ∧
      ∀ d ∈ weeklyConstraintSet 10,
        IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
          (weeklyConstraintSet 10) d → d = monThuSchedule aStar := by
  obtain ⟨dStar, hdStar_mem, hdStar_max, hoff, hsum, hd0_pos, _, hd0_lt, huniq⟩ :=
    exists_unique_isMaxOn_weeklyConstraintSet_caffeineParams
  have hdStar_eq : dStar = monThuSchedule (dStar 0) := by
    ext i
    fin_cases i <;> simp [monThuSchedule, hoff.1, hoff.2.1, hoff.2.2.1, hoff.2.2.2.1,
      hoff.2.2.2.2, ← hsum]
  refine ⟨dStar 0, hd0_pos, by linarith, hdStar_eq ▸ hdStar_mem, hdStar_eq ▸ hdStar_max, ?_⟩
  intro d hd hd_max
  exact (huniq d hd hd_max).trans hdStar_eq

end

end Papers.arxiv_2403_10709
