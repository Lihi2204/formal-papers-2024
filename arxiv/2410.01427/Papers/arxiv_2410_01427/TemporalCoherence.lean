module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Regularized e-processes:
   Anytime valid inference with knowledge-based efficiency gains", arXiv:2410.01427 (v4),
   https://arxiv.org/abs/2410.01427, DOI: https://doi.org/10.3150/25-bej1939. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01427.PossibilisticIM

/-!
# Ware Clinical Trial Contours, Zadeh Marginalization, and Temporal Coherence

Ware's CMT/ECMO clinical trial partial-prior contours, Turner–Grünwald binomial e-values, Zadeh
extension marginalization validity, fixed-data Walley finite-sum coherence, and Theorem 5 avoiding
one-sided contraction, two-sided contraction, and sure loss (`arXiv:2410.01427v4`).

## Main declarations

- `Papers.arxiv_2410_01427.wareCmtContour`, `Papers.arxiv_2410_01427.wareEcmoContour`,
  `Papers.arxiv_2410_01427.wareJointPriorContour`, `Papers.arxiv_2410_01427.wareBinomEVal`,
  `Papers.arxiv_2410_01427.upperJointProbReal_extContour_regEPossContour_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_exists_extContour_regEPossUpperProb_le`.
- `Papers.arxiv_2410_01427.zero_le_iSup_sum_regEPossUpperProb_sub_indicator`,
  `Papers.arxiv_2410_01427.HasSureLoss`, `Papers.arxiv_2410_01427.HasOneSidedContraction`,
  `Papers.arxiv_2410_01427.HasTwoSidedContraction`,
  `Papers.arxiv_2410_01427.upperProb_le_iSup_regEPossUpperProb`,
  `Papers.arxiv_2410_01427.iInf_regEPossLowerProb_le_one_sub_upperProb_compl`,
  `Papers.arxiv_2410_01427.not_hasOneSidedContraction_regEPoss`,
  `Papers.arxiv_2410_01427.not_hasTwoSidedContraction_regEPoss`,
  `Papers.arxiv_2410_01427.not_hasSureLoss_regEPoss`,
  `Papers.arxiv_2410_01427.exists_nontrivial_hasOneSidedContraction_bool`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v4`):
- `\label{S:ware}`, `\eqref{eq:ware.data}`: `wareCmtContour`, `wareEcmoContour`,
  `wareJointPriorContour`, `possLowerProb_wareCmtContour_Iic`, `possUpperProb_wareCmtContour_Iic`,
  `wareBinomEVal`, `upperJointProbReal_extContour_regEPossContour_le`,
  `upperJointProbReal_exists_extContour_regEPossUpperProb_le`.
- `\label{S:euq.coherence}`, `\eqref{eq:sure.loss}`, `\eqref{eq:contraction}`,
  `\eqref{eq:no.contraction}`:
  `zero_le_iSup_sum_regEPossUpperProb_sub_indicator`, `HasSureLoss`, `HasOneSidedContraction`,
  `HasTwoSidedContraction`, `upperProb_le_iSup_regEPossUpperProb`,
  `iInf_regEPossLowerProb_le_one_sub_upperProb_compl`, `not_hasOneSidedContraction_regEPoss`,
  `not_hasTwoSidedContraction_regEPoss`, `not_hasSureLoss_regEPoss`,
  `exists_nontrivial_hasOneSidedContraction_bool`.

## Formalization notes

See `Papers/arxiv_2410_01427/README.md` (`## Formalization Notes`): Ware CMT prior confidence
notation (`imeval.tex` line 1137) corresponds to lower probability
`possLowerProb_wareCmtContour_Iic = 1 / 2` vs. upper probability
`possUpperProb_wareCmtContour_Iic = 1`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

/-! ### 3. Ware clinical trial contours and Zadeh extension marginalization -/

section WareAndZadehMarginalization

/-- **Ware CMT partial-prior possibility contour** `0.5 + 0.5 * (Set.Iic 0.3).indicator 1 θ`. -/
noncomputable def wareCmtContour (θ : ℝ) : ℝ := 0.5 + 0.5 * (Set.Iic (0.3 : ℝ)).indicator 1 θ
/-- Unfolded function-level definition of `wareCmtContour`. -/
theorem wareCmtContour_def :
    wareCmtContour = fun θ : ℝ ↦ 0.5 + 0.5 * (Set.Iic (0.3 : ℝ)).indicator 1 θ := by rfl
/-- Pointwise evaluation formula for `wareCmtContour θ`. -/
@[simp, grind =] theorem wareCmtContour_apply (θ : ℝ) :
    wareCmtContour θ = 0.5 + 0.5 * (Set.Iic (0.3 : ℝ)).indicator 1 θ := by rfl
/-- **Ware ECMO partial-prior possibility contour** `0.1 + 0.9 * (Set.Ici 0.8).indicator 1 θ`. -/
noncomputable def wareEcmoContour (θ : ℝ) : ℝ := 0.1 + 0.9 * (Set.Ici (0.8 : ℝ)).indicator 1 θ
/-- Unfolded function-level definition of `wareEcmoContour`. -/
theorem wareEcmoContour_def :
    wareEcmoContour = fun θ : ℝ ↦ 0.1 + 0.9 * (Set.Ici (0.8 : ℝ)).indicator 1 θ := by rfl
/-- Pointwise evaluation formula for `wareEcmoContour θ`. -/
@[simp, grind =] theorem wareEcmoContour_apply (θ : ℝ) :
    wareEcmoContour θ = 0.1 + 0.9 * (Set.Ici (0.8 : ℝ)).indicator 1 θ := by rfl
/-- **Ware joint partial-prior possibility contour** `wareCmtContour p.1 * wareEcmoContour p.2`. -/
noncomputable def wareJointPriorContour (p : ℝ × ℝ) : ℝ := wareCmtContour p.1 * wareEcmoContour p.2
/-- Unfolded function-level definition of `wareJointPriorContour`. -/
theorem wareJointPriorContour_def :
    wareJointPriorContour = fun p : ℝ × ℝ ↦ wareCmtContour p.1 * wareEcmoContour p.2 := by rfl
/-- Pointwise evaluation formula for `wareJointPriorContour p`. -/
@[simp, grind =] theorem wareJointPriorContour_apply (p : ℝ × ℝ) :
    wareJointPriorContour p = wareCmtContour p.1 * wareEcmoContour p.2 := by rfl

/-- `wareCmtContour` is a sub-possibility contour on `ℝ`. -/
theorem isSubPossibilityContour_wareCmtContour :
    IsSubPossibilityContour wareCmtContour := fun θ ↦ by
  rw [wareCmtContour_apply]; by_cases h : θ ∈ Set.Iic (0.3 : ℝ)
  · rw [indicator_of_mem h, Pi.one_apply]; norm_num
  · rw [indicator_of_notMem h]; norm_num
/-- `wareCmtContour` is a normalized possibility contour on `ℝ`. -/
theorem isNormalPossibilityContour_wareCmtContour : IsNormalPossibilityContour wareCmtContour :=
  isNormalPossibilityContour_of_eq_one isSubPossibilityContour_wareCmtContour (θ₀ := 0.2) (by
    rw [wareCmtContour_apply, indicator_of_mem (show (0.2 : ℝ) ∈ Set.Iic 0.3 by norm_num),
      Pi.one_apply]; norm_num)
/-- `wareEcmoContour` is a sub-possibility contour on `ℝ`. -/
theorem isSubPossibilityContour_wareEcmoContour :
    IsSubPossibilityContour wareEcmoContour := fun θ ↦ by
  rw [wareEcmoContour_apply]; by_cases h : θ ∈ Set.Ici (0.8 : ℝ)
  · rw [indicator_of_mem h, Pi.one_apply]; norm_num
  · rw [indicator_of_notMem h]; norm_num
/-- `wareEcmoContour` is a normalized possibility contour on `ℝ`. -/
theorem isNormalPossibilityContour_wareEcmoContour : IsNormalPossibilityContour wareEcmoContour :=
  isNormalPossibilityContour_of_eq_one isSubPossibilityContour_wareEcmoContour (θ₀ := 0.9) (by
    rw [wareEcmoContour_apply, indicator_of_mem (show (0.9 : ℝ) ∈ Set.Ici 0.8 by norm_num),
      Pi.one_apply]; norm_num)
/-- `wareJointPriorContour` is a sub-possibility contour on `ℝ × ℝ`. -/
theorem isSubPossibilityContour_wareJointPriorContour :
    IsSubPossibilityContour wareJointPriorContour := fun p ↦
  let h1 := isSubPossibilityContour_wareCmtContour p.1
  let h2 := isSubPossibilityContour_wareEcmoContour p.2
  ⟨mul_nonneg h1.1 h2.1, (mul_le_of_le_one_left h2.1 h1.2).trans h2.2⟩
/-- `wareJointPriorContour` is a normalized possibility contour on `ℝ × ℝ`. -/
theorem isNormalPossibilityContour_wareJointPriorContour :
    IsNormalPossibilityContour wareJointPriorContour :=
  isNormalPossibilityContour_of_eq_one isSubPossibilityContour_wareJointPriorContour
    (θ₀ := (0.2, 0.9))
    (by rw [wareJointPriorContour_apply, wareCmtContour_apply, wareEcmoContour_apply,
          indicator_of_mem (show (0.2 : ℝ) ∈ Set.Iic 0.3 by norm_num),
          indicator_of_mem (show (0.9 : ℝ) ∈ Set.Ici 0.8 by norm_num), Pi.one_apply, Pi.one_apply]
        norm_num)

/-- `wareEcmoContour` assigns lower probability `9 / 10` to `[0.8, ∞)`. -/
theorem possLowerProb_wareEcmoContour_Ici :
    possLowerProb wareEcmoContour (Set.Ici (0.8 : ℝ)) = 9 / 10 := by
  rw [possLowerProb_eq_one_sub_possUpperProb_compl]
  have hupper : possUpperProb wareEcmoContour (Set.Ici (0.8 : ℝ))ᶜ = 1 / 10 := by
    refine le_antisymm ((possUpperProb_le_iff isSubPossibilityContour_wareEcmoContour
      (by norm_num)).mpr fun θ hθ ↦ by rw [wareEcmoContour_apply, indicator_of_notMem hθ]; norm_num)
      ?_
    have h0 : (0 : ℝ) ∈ (Set.Ici (0.8 : ℝ))ᶜ := by simp; norm_num
    have hle := le_possUpperProb_of_mem isSubPossibilityContour_wareEcmoContour h0
    rw [wareEcmoContour_apply, indicator_of_notMem h0] at hle; linarith
  linarith
/-- `wareCmtContour` assigns upper probability `1` to `(-∞, 0.3]` and `1 / 2` to `(0.3, ∞)`. -/
theorem possUpperProb_wareCmtContour_Iic :
    possUpperProb wareCmtContour (Set.Iic (0.3 : ℝ)) = 1 ∧
      possUpperProb wareCmtContour (Set.Iic (0.3 : ℝ))ᶜ = 1 / 2 := by
  refine ⟨le_antisymm (possUpperProb_le_one isSubPossibilityContour_wareCmtContour _) ?_,
    le_antisymm ((possUpperProb_le_iff isSubPossibilityContour_wareCmtContour (by norm_num)).mpr
      fun θ hθ ↦ by rw [wareCmtContour_apply, indicator_of_notMem hθ]; norm_num) ?_⟩
  · have h0 : (0.2 : ℝ) ∈ Set.Iic (0.3 : ℝ) := by norm_num
    have hle := le_possUpperProb_of_mem isSubPossibilityContour_wareCmtContour h0
    rw [wareCmtContour_apply, indicator_of_mem h0, Pi.one_apply] at hle; linarith
  · have h1 : (1 : ℝ) ∈ (Set.Iic (0.3 : ℝ))ᶜ := by simp; norm_num
    have hle := le_possUpperProb_of_mem isSubPossibilityContour_wareCmtContour h1
    rw [wareCmtContour_apply, indicator_of_notMem h1] at hle; linarith
/-- `wareCmtContour` assigns lower probability `1 / 2` to `(-∞, 0.3]`. -/
theorem possLowerProb_wareCmtContour_Iic :
    possLowerProb wareCmtContour (Set.Iic (0.3 : ℝ)) = 1 / 2 := by
  rw [possLowerProb_eq_one_sub_possUpperProb_compl, possUpperProb_wareCmtContour_Iic.2]; norm_num

/-- **Turner–Grünwald smoothed binomial likelihood-ratio e-value** for two-arm trial data
`(k₁, n₁, k₂, n₂)` with smoothing parameter `β`, specializing to Ware's CMT/ECMO data
`(6, 10, 9, 9)` at `β = 0.18`. -/
noncomputable def wareBinomEVal (k₁ n₁ k₂ n₂ : ℕ) (β : ℝ) (θ : ℝ × ℝ) : ℝ :=
  let h₁ := ((k₁ : ℝ) + β) / ((n₁ : ℝ) + 2 * β)
  let h₂ := ((k₂ : ℝ) + β) / ((n₂ : ℝ) + 2 * β)
  (h₁ ^ k₁ * (1 - h₁) ^ (n₁ - k₁) * h₂ ^ k₂ * (1 - h₂) ^ (n₂ - k₂)) /
    (θ.1 ^ k₁ * (1 - θ.1) ^ (n₁ - k₁) * θ.2 ^ k₂ * (1 - θ.2) ^ (n₂ - k₂))
/-- Unfolded function-level definition of `wareBinomEVal k₁ n₁ k₂ n₂ β`. -/
theorem wareBinomEVal_def (k₁ n₁ k₂ n₂ : ℕ) (β : ℝ) :
    wareBinomEVal k₁ n₁ k₂ n₂ β = fun θ : ℝ × ℝ ↦
      (((k₁ : ℝ) + β) / ((n₁ : ℝ) + 2 * β)) ^ k₁ *
          (1 - ((k₁ : ℝ) + β) / ((n₁ : ℝ) + 2 * β)) ^ (n₁ - k₁) *
          (((k₂ : ℝ) + β) / ((n₂ : ℝ) + 2 * β)) ^ k₂ *
          (1 - ((k₂ : ℝ) + β) / ((n₂ : ℝ) + 2 * β)) ^ (n₂ - k₂) /
        (θ.1 ^ k₁ * (1 - θ.1) ^ (n₁ - k₁) * θ.2 ^ k₂ * (1 - θ.2) ^ (n₂ - k₂)) := by rfl
/-- Pointwise evaluation formula for `wareBinomEVal k₁ n₁ k₂ n₂ β θ`. -/
@[simp, grind =] theorem wareBinomEVal_apply (k₁ n₁ k₂ n₂ : ℕ) (β : ℝ) (θ : ℝ × ℝ) :
    wareBinomEVal k₁ n₁ k₂ n₂ β θ =
      (((k₁ : ℝ) + β) / ((n₁ : ℝ) + 2 * β)) ^ k₁ *
          (1 - ((k₁ : ℝ) + β) / ((n₁ : ℝ) + 2 * β)) ^ (n₁ - k₁) *
          (((k₂ : ℝ) + β) / ((n₂ : ℝ) + 2 * β)) ^ k₂ *
          (1 - ((k₂ : ℝ) + β) / ((n₂ : ℝ) + 2 * β)) ^ (n₂ - k₂) /
        (θ.1 ^ k₁ * (1 - θ.1) ^ (n₁ - k₁) * θ.2 ^ k₂ * (1 - θ.2) ^ (n₂ - k₂)) := by rfl

private lemma smoothed_prop_mem_Icc {k n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hk : k ≤ n) :
    ((k : ℝ) + β) / ((n : ℝ) + 2 * β) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (n : ℝ) + 2 * β by positivity) with h0 | hpos
  · have hk0 : (k : ℝ) + β = 0 := by linarith
    simp [hk0]
  · rw [div_le_one hpos]; linarith

/-- Nonnegativity of `wareBinomEVal k₁ n₁ k₂ n₂ β θ` for parameters `θ ∈ [0, 1] × [0, 1]` and
`0 ≤ β`. -/
theorem wareBinomEVal_nonneg {k₁ n₁ k₂ n₂ : ℕ} {β : ℝ} (hβ : 0 ≤ β) {θ : ℝ × ℝ}
    (hθ₁ : θ.1 ∈ Icc (0 : ℝ) 1) (hθ₂ : θ.2 ∈ Icc (0 : ℝ) 1) (hk₁ : k₁ ≤ n₁) (hk₂ : k₂ ≤ n₂) :
    0 ≤ wareBinomEVal k₁ n₁ k₂ n₂ β θ := by
  rw [wareBinomEVal_apply]
  obtain ⟨h1_nn, h1_le⟩ := smoothed_prop_mem_Icc hβ hk₁
  obtain ⟨h2_nn, h2_le⟩ := smoothed_prop_mem_Icc hβ hk₂
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1_nn _) (pow_nonneg (sub_nonneg.mpr h1_le) _))
      (pow_nonneg h2_nn _)) (pow_nonneg (sub_nonneg.mpr h2_le) _))
    (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hθ₁.1 _)
      (pow_nonneg (sub_nonneg.mpr hθ₁.2) _)) (pow_nonneg hθ₂.1 _))
      (pow_nonneg (sub_nonneg.mpr hθ₂.2) _))

/-- **Ware E-Value Sample-Proportion Minimizer (`imeval.tex` Sec. 5, line 1140)**: for `0 ≤ β`,
`θ.1 ∈ (0, 1)`, and `θ.2 ∈ (0, 1]`, `wareBinomEVal 6 10 9 9 β` attains its minimum over
`(0, 1) × (0, 1]` at the sample proportions `(6 / 10, 1)`. -/
theorem wareBinomEVal_min_at_sample_prop {β : ℝ} (hβ : 0 ≤ β) {θ : ℝ × ℝ}
    (hθ₁ : θ.1 ∈ Ioo (0 : ℝ) 1) (hθ₂ : θ.2 ∈ Ioc (0 : ℝ) 1) :
    wareBinomEVal 6 10 9 9 β (6 / 10, 1) ≤ wareBinomEVal 6 10 9 9 β θ := by
  rw [wareBinomEVal_apply, wareBinomEVal_apply]
  obtain ⟨h1_nn, h1_le⟩ := smoothed_prop_mem_Icc hβ (by decide : 6 ≤ 10)
  obtain ⟨h2_nn, h2_le⟩ := smoothed_prop_mem_Icc hβ (by decide : 9 ≤ 9)
  have hnum_nn' : 0 ≤ ((((6 : ℕ) : ℝ) + β) / (((10 : ℕ) : ℝ) + 2 * β)) ^ 6 *
      (1 - (((6 : ℕ) : ℝ) + β) / (((10 : ℕ) : ℝ) + 2 * β)) ^ (10 - 6) *
      ((((9 : ℕ) : ℝ) + β) / (((9 : ℕ) : ℝ) + 2 * β)) ^ 9 *
      (1 - (((9 : ℕ) : ℝ) + β) / (((9 : ℕ) : ℝ) + 2 * β)) ^ (9 - 9) :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h1_nn _)
      (pow_nonneg (sub_nonneg.mpr h1_le) _)) (pow_nonneg h2_nn _))
      (pow_nonneg (sub_nonneg.mpr h2_le) _)
  have ht1 : θ.1 / (3 / 5) ≤ Real.exp (θ.1 / (3 / 5) - 1) := by
    linarith [Real.add_one_le_exp (θ.1 / (3 / 5) - 1)]
  have ht2 : (1 - θ.1) / (2 / 5) ≤ Real.exp ((1 - θ.1) / (2 / 5) - 1) := by
    linarith [Real.add_one_le_exp ((1 - θ.1) / (2 / 5) - 1)]
  have hp1 : (θ.1 / (3 / 5)) ^ 6 ≤ Real.exp (6 * (θ.1 / (3 / 5) - 1)) :=
    (pow_le_pow_left₀ (by linarith [hθ₁.1]) ht1 6).trans_eq
      (by rw [← Real.exp_nat_mul]; norm_num)
  have hp2 : ((1 - θ.1) / (2 / 5)) ^ 4 ≤ Real.exp (4 * ((1 - θ.1) / (2 / 5) - 1)) :=
    (pow_le_pow_left₀ (by linarith [hθ₁.2]) ht2 4).trans_eq
      (by rw [← Real.exp_nat_mul]; norm_num)
  have hprod1 : (θ.1 / (3 / 5)) ^ 6 * ((1 - θ.1) / (2 / 5)) ^ 4 ≤ 1 := by
    calc (θ.1 / (3 / 5)) ^ 6 * ((1 - θ.1) / (2 / 5)) ^ 4
        ≤ Real.exp (6 * (θ.1 / (3 / 5) - 1)) * Real.exp (4 * ((1 - θ.1) / (2 / 5) - 1)) :=
          mul_le_mul hp1 hp2 (by positivity) (Real.exp_nonneg _)
      _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 := Real.exp_zero
  have hcmt_le : θ.1 ^ 6 * (1 - θ.1) ^ 4 ≤ (6 / 10 : ℝ) ^ 6 * (1 - 6 / 10 : ℝ) ^ 4 := by
    have hc : (0 : ℝ) < (3 / 5) ^ 6 * (2 / 5) ^ 4 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hprod1 hc.le
    calc θ.1 ^ 6 * (1 - θ.1) ^ 4
        = (θ.1 / (3 / 5)) ^ 6 * ((1 - θ.1) / (2 / 5)) ^ 4 * ((3 / 5) ^ 6 * (2 / 5) ^ 4) := by ring
      _ ≤ 1 * ((3 / 5) ^ 6 * (2 / 5) ^ 4) := hmul
      _ = (6 / 10 : ℝ) ^ 6 * (1 - 6 / 10 : ℝ) ^ 4 := by norm_num
  have hecmo_le : θ.2 ^ 9 ≤ (1 : ℝ) ^ 9 := pow_le_pow_left₀ hθ₂.1.le hθ₂.2 9
  have hden_pos : 0 < θ.1 ^ 6 * (1 - θ.1) ^ (10 - 6) * θ.2 ^ 9 * (1 - θ.2) ^ (9 - 9) := by
    have h1m : 0 < 1 - θ.1 := sub_pos.mpr hθ₁.2
    have hθ1p : 0 < θ.1 := hθ₁.1
    have hθ2p : 0 < θ.2 := hθ₂.1
    norm_num; positivity
  have hden_le : θ.1 ^ 6 * (1 - θ.1) ^ (10 - 6) * θ.2 ^ 9 * (1 - θ.2) ^ (9 - 9) ≤
      (6 / 10 : ℝ) ^ 6 * (1 - 6 / 10 : ℝ) ^ (10 - 6) * (1 : ℝ) ^ 9 * (1 - 1 : ℝ) ^ (9 - 9) := by
    have h1m : 0 ≤ 1 - θ.1 := (sub_pos.mpr hθ₁.2).le
    have hθ1p : 0 ≤ θ.1 := hθ₁.1.le
    have hθ2p : 0 ≤ θ.2 := hθ₂.1.le
    norm_num at hcmt_le hecmo_le ⊢
    calc θ.1 ^ 6 * (1 - θ.1) ^ 4 * θ.2 ^ 9
        ≤ (11664 / 9765625 : ℝ) * 1 :=
          mul_le_mul hcmt_le hecmo_le (by positivity) (by norm_num)
      _ = 11664 / 9765625 := mul_one _
  exact div_le_div_of_nonneg_left hnum_nn' hden_pos hden_le

section ZadehMarginalValidity
variable {S Ω Θ Δ : Type*} [mS : MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Θ]
  {ℱ : Filtration ℕ mS} {P : Ω → Measure S} {f : Ω → Θ} {𝒬 : Set (Measure Θ)}

/-- **Strong anytime validity under Zadeh extension marginalization**: for any feature map
`h : Θ → Δ`, the Zadeh-marginalized contour `extContour h (regEPossContour ρ E τ z)` inherits
strong anytime validity `upperJointProbReal P f 𝒬 {p | extContour h (regEPossContour ρ E τ p.1)
(h (f p.2)) ≤ α} ≤ α` for all `α ∈ Set.Icc (0 : ℝ) 1`. -/
theorem upperJointProbReal_extContour_regEPossContour_le
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (h : Θ → Δ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬
      {p | extContour h (regEPossContour ρ E τ p.1) (h (f p.2)) ≤ α} ≤ α :=
  (upperJointProbReal_mono_set hP fun p hp ↦
    (le_extContour_apply (isSubPossibilityContour_regEPossContour ρ E τ p.1) h (f p.2)).trans
      hp).trans (upperJointProbReal_regEPossContour_le hP hf hρ hE hτ hα)
/-- **Uniform-in-hypotheses post-hoc probing safety under Zadeh extension marginalization**: for
any feature map `h : Θ → Δ` and all `α ∈ Set.Icc (0 : ℝ) 1`,
`upperJointProbReal P f 𝒬 {p | ∃ D : Set Δ, h (f p.2) ∈ D ∧ possUpperProb (extContour h
(regEPossContour ρ E τ p.1)) D ≤ α} ≤ α`. -/
theorem upperJointProbReal_exists_extContour_regEPossUpperProb_le
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (h : Θ → Δ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬
      {p | ∃ D : Set Δ, h (f p.2) ∈ D ∧
        possUpperProb (extContour h (regEPossContour ρ E τ p.1)) D ≤ α} ≤ α := by
  have hsub : {p : S × Ω | ∃ D : Set Δ, h (f p.2) ∈ D ∧
        possUpperProb (extContour h (regEPossContour ρ E τ p.1)) D ≤ α} ⊆
      {p : S × Ω | extContour h (regEPossContour ρ E τ p.1) (h (f p.2)) ≤ α} :=
    fun p ⟨_, hmem, hle⟩ ↦ (le_possUpperProb_of_mem (isSubPossibilityContour_extContour
      (isSubPossibilityContour_regEPossContour ρ E τ p.1) h) hmem).trans hle
  exact (upperJointProbReal_mono_set hP hsub).trans
    (upperJointProbReal_extContour_regEPossContour_le hP hf hρ hE hτ h hα)
end ZadehMarginalValidity
end WareAndZadehMarginalization

/-! ### 4. Fixed-data Walley coherence and avoiding one-sided contraction & sure loss -/

section CoherenceAndNoSureLoss

section FixedDataAndAnomalies
variable {Θ I : Type*}

/-- **Fixed-data Walley finite-sum coherence**: whenever
`⨅ θ : Θ, stoppedRegEProcess ρ E τ z θ ≤ 1` (`[Nonempty Θ]`), the regularized e-possibilistic upper
probability satisfies Walley's avoiding-sure-loss inequality
`0 ≤ ⨆ θ, ∑ k ∈ s, (regEPossUpperProb ρ E τ z (H k) - (H k).indicator 1 θ)`. -/
theorem zero_le_iSup_sum_regEPossUpperProb_sub_indicator [Nonempty Θ] {S : Type*}
    (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S)
    (hnorm : ⨅ θ : Θ, stoppedRegEProcess ρ E τ z θ ≤ 1) {ι : Type*} (s : Finset ι)
    (H : ι → Set Θ) :
    0 ≤ ⨆ θ : Θ, ∑ k ∈ s, (regEPossUpperProb ρ E τ z (H k) - (H k).indicator 1 θ) := by
  simpa only [regEPossUpperProb_apply] using
    zero_le_iSup_sum_possUpperProb_sub_indicator
      ((isNormalPossibilityContour_regEPossContour_iff ρ E τ z).mpr hnorm) s H

/-- **Temporal sure loss**: relative to prior `(lPrior, uPrior)`, an updating rule
`(lPost, uPost) : I → Set Θ → ℝ` suffers sure loss if there exists `H : Set Θ` with
`(⨆ i : I, uPost i H) < lPrior H` or `uPrior H < ⨅ i : I, lPost i H`. -/
def HasSureLoss (lPrior uPrior : Set Θ → ℝ) (lPost uPost : I → Set Θ → ℝ) : Prop :=
  ∃ H : Set Θ, (⨆ i : I, uPost i H) < lPrior H ∨ uPrior H < ⨅ i : I, lPost i H
/-- Unfolded propositional definition of `HasSureLoss`. -/
theorem hasSureLoss_def (lPrior uPrior : Set Θ → ℝ) (lPost uPost : I → Set Θ → ℝ) :
    HasSureLoss lPrior uPrior lPost uPost =
      ∃ H : Set Θ, (⨆ i : I, uPost i H) < lPrior H ∨ uPrior H < ⨅ i : I, lPost i H := by rfl
/-- Equivalence characterization of `HasSureLoss`. -/
@[simp, grind =] theorem hasSureLoss_iff {lPrior uPrior : Set Θ → ℝ}
    {lPost uPost : I → Set Θ → ℝ} :
    HasSureLoss lPrior uPrior lPost uPost ↔
      ∃ H : Set Θ, (⨆ i : I, uPost i H) < lPrior H ∨ uPrior H < ⨅ i : I, lPost i H := by rfl
/-- **One-sided contraction**: there exists `H : Set Θ` with `(⨆ i : I, uPost i H) < uPrior H` or
`lPrior H < ⨅ i : I, lPost i H`. -/
def HasOneSidedContraction (lPrior uPrior : Set Θ → ℝ) (lPost uPost : I → Set Θ → ℝ) : Prop :=
  ∃ H : Set Θ, (⨆ i : I, uPost i H) < uPrior H ∨ lPrior H < ⨅ i : I, lPost i H
/-- Unfolded propositional definition of `HasOneSidedContraction`. -/
theorem hasOneSidedContraction_def (lPrior uPrior : Set Θ → ℝ) (lPost uPost : I → Set Θ → ℝ) :
    HasOneSidedContraction lPrior uPrior lPost uPost =
      ∃ H : Set Θ, (⨆ i : I, uPost i H) < uPrior H ∨ lPrior H < ⨅ i : I, lPost i H := by rfl
/-- Equivalence characterization of `HasOneSidedContraction`. -/
@[simp, grind =] theorem hasOneSidedContraction_iff {lPrior uPrior : Set Θ → ℝ}
    {lPost uPost : I → Set Θ → ℝ} :
    HasOneSidedContraction lPrior uPrior lPost uPost ↔
      ∃ H : Set Θ, (⨆ i : I, uPost i H) < uPrior H ∨ lPrior H < ⨅ i : I, lPost i H := by rfl
/-- **Two-sided contraction**: there exists `H : Set Θ` with both `(⨆ i : I, uPost i H) < uPrior H`
and `lPrior H < ⨅ i : I, lPost i H`. -/
def HasTwoSidedContraction (lPrior uPrior : Set Θ → ℝ) (lPost uPost : I → Set Θ → ℝ) : Prop :=
  ∃ H : Set Θ, (⨆ i : I, uPost i H) < uPrior H ∧ lPrior H < ⨅ i : I, lPost i H
/-- Unfolded propositional definition of `HasTwoSidedContraction`. -/
theorem hasTwoSidedContraction_def (lPrior uPrior : Set Θ → ℝ) (lPost uPost : I → Set Θ → ℝ) :
    HasTwoSidedContraction lPrior uPrior lPost uPost =
      ∃ H : Set Θ, (⨆ i : I, uPost i H) < uPrior H ∧ lPrior H < ⨅ i : I, lPost i H := by rfl
/-- Equivalence characterization of `HasTwoSidedContraction`. -/
@[simp, grind =] theorem hasTwoSidedContraction_iff {lPrior uPrior : Set Θ → ℝ}
    {lPost uPost : I → Set Θ → ℝ} :
    HasTwoSidedContraction lPrior uPrior lPost uPost ↔
      ∃ H : Set Θ, (⨆ i : I, uPost i H) < uPrior H ∧ lPrior H < ⨅ i : I, lPost i H := by rfl
/-- Under `∀ H, lPrior H ≤ uPrior H`, `HasSureLoss` implies `HasOneSidedContraction`. -/
theorem HasSureLoss.hasOneSidedContraction {lPrior uPrior : Set Θ → ℝ}
    {lPost uPost : I → Set Θ → ℝ} (hle : ∀ H, lPrior H ≤ uPrior H)
    (h : HasSureLoss lPrior uPrior lPost uPost) :
    HasOneSidedContraction lPrior uPrior lPost uPost :=
  let ⟨H, hH⟩ := h; ⟨H, hH.imp (fun h1 ↦ h1.trans_le (hle H)) (fun h2 ↦ (hle H).trans_lt h2)⟩
/-- `HasTwoSidedContraction` implies `HasOneSidedContraction`. -/
theorem HasTwoSidedContraction.hasOneSidedContraction {lPrior uPrior : Set Θ → ℝ}
    {lPost uPost : I → Set Θ → ℝ} (h : HasTwoSidedContraction lPrior uPrior lPost uPost) :
    HasOneSidedContraction lPrior uPrior lPost uPost := let ⟨H, hH⟩ := h; ⟨H, Or.inl hH.1⟩
/-- **Uniform dilation (`imeval.tex` App. F, line 1576)**: dual updating phenomenon where some
`H : Set Θ` satisfies `uPrior H < ⨅ i : I, uPost i H` and `(⨆ i : I, lPost i H) < lPrior H`. -/
def HasUniformDilation (lPrior uPrior : Set Θ → ℝ) (lPost uPost : I → Set Θ → ℝ) : Prop :=
  ∃ H : Set Θ, uPrior H < (⨅ i : I, uPost i H) ∧ (⨆ i : I, lPost i H) < lPrior H
/-- Unfolded propositional definition of `HasUniformDilation`. -/
theorem hasUniformDilation_def (lPrior uPrior : Set Θ → ℝ) (lPost uPost : I → Set Θ → ℝ) :
    HasUniformDilation lPrior uPrior lPost uPost =
      ∃ H : Set Θ, uPrior H < (⨅ i : I, uPost i H) ∧ (⨆ i : I, lPost i H) < lPrior H := by rfl
/-- Equivalence characterization of `HasUniformDilation`. -/
@[simp, grind =] theorem hasUniformDilation_iff {lPrior uPrior : Set Θ → ℝ}
    {lPost uPost : I → Set Θ → ℝ} :
    HasUniformDilation lPrior uPrior lPost uPost ↔
      ∃ H : Set Θ, uPrior H < (⨅ i : I, uPost i H) ∧ (⨆ i : I, lPost i H) < lPrior H := by rfl
end FixedDataAndAnomalies

section NoContractionTheorem
variable {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S] {𝒬 : Set (Measure Θ)}

private lemma exists_le_one_of_isEVariable {P : Measure S} [IsProbabilityMeasure P]
    {E : S → ℝ} (hE : IsEVariable E P) : ∃ z : S, E z ≤ 1 := by
  by_contra hall; push Not at hall
  have hstrict : (0 : ℝ) < ∫ z, (E z - 1) ∂P := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun z ↦ sub_nonneg.mpr (hall z).le)
      (hE.integrable.sub (integrable_const 1))]
    have hsupp : Function.support (fun z ↦ E z - 1) = univ :=
      eq_univ_of_forall fun z ↦ sub_ne_zero.mpr (hall z).ne'
    rw [hsupp]; simp
  rw [integral_sub hE.integrable (integrable_const 1), integral_const, probReal_univ,
    smul_eq_mul, mul_one] at hstrict; linarith [hE.integral_le_one]

private lemma ofReal_upperProb_mul_biInf_le_one (hne : 𝒬.Nonempty)
    (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ)
    (H : Set Θ) : ENNReal.ofReal (upperProb 𝒬 H) * (⨅ θ ∈ H, ρ θ) ≤ 1 := by
  let c : ℝ≥0∞ := ⨅ θ ∈ H, ρ θ
  change ENNReal.ofReal (upperProb 𝒬 H) * c ≤ 1
  rcases eq_or_ne c 0 with hc0 | hc_ne0
  · simp [hc0]
  · let A : Set Θ := {θ | c ≤ ρ θ}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hρ.measurable
    have hQ_le : ∀ Q ∈ 𝒬, c * Q A ≤ 1 := fun Q hQ ↦
      ((lintegral_indicator_const hA_meas c).symm.trans_le (lintegral_mono fun θ ↦ by
        by_cases hθ : θ ∈ A
        · rw [indicator_of_mem hθ]; exact hθ
        · rw [indicator_of_notMem hθ]; exact bot_le)).trans (hρ.lintegral_le_one hQ)
    have h_le_A : upperProb 𝒬 H ≤ upperProb 𝒬 A :=
      upperProb_mono_set hne hQprob (fun _ hθ ↦ biInf_le ρ hθ)
    have h_en_A : ENNReal.ofReal (upperProb 𝒬 A) * c ≤ 1 := by
      have hnn : 0 ≤ upperProb 𝒬 A := upperProb_nonneg hne hQprob A
      rcases eq_or_ne c ⊤ with _ | _
      · have hzero : ∀ Q ∈ 𝒬, Q A = 0 := fun Q hQ ↦ by
          have h1 := hQ_le Q hQ; by_contra hnz
          rw [‹c = ⊤›, ENNReal.top_mul hnz, top_le_iff] at h1; exact ENNReal.one_ne_top h1
        have hupper0 : upperProb 𝒬 A = 0 := le_antisymm
          (by rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
              rintro _ ⟨Q, hQ, rfl⟩; dsimp only; simp [measureReal_def, hzero Q hQ]) hnn
        rw [hupper0]; simp
      · have hle_inv : upperProb 𝒬 A ≤ c⁻¹.toReal := by
          rw [upperProb_apply]; refine csSup_le (hne.image _) ?_
          rintro _ ⟨Q, hQ, rfl⟩; dsimp only; have := hQprob Q hQ; rw [measureReal_def]
          exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hc_ne0)
            (ENNReal.le_inv_iff_mul_le.mpr (by simpa [mul_comm] using hQ_le Q hQ))
        exact ENNReal.le_inv_iff_mul_le.mp ((ENNReal.ofReal_le_ofReal hle_inv).trans
          (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hc_ne0)).le)
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h_le_A) c).trans h_en_A

/-- **Upper-probability no-contraction bound**: for nonempty `S`, nonempty probability credal
family `𝒬`, regularizer `ρ`, and an e-process family `E : Θ → ℕ → S → ℝ` where each `θ` admits
at least one time `n` and probability measure `P_θ` making `E θ n` an e-variable,
`upperProb 𝒬 H ≤ ⨆ p : ℕ × S, regEPossUpperProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 H` for
every assertion `H : Set Θ`. -/
theorem upperProb_le_iSup_regEPossUpperProb [Nonempty S] (hne : 𝒬.Nonempty)
    (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ)
    {E : Θ → ℕ → S → ℝ} (hE : ∀ θ, ∃ n : ℕ, ∃ P_θ : Measure S,
      IsProbabilityMeasure P_θ ∧ IsEVariable (E θ n) P_θ) (H : Set Θ) :
    upperProb 𝒬 H ≤ ⨆ p : ℕ × S, regEPossUpperProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 H := by
  have hbdd : BddAbove (range fun p : ℕ × S ↦
      regEPossUpperProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 H) := by
    refine ⟨1, ?_⟩; rintro _ ⟨p, rfl⟩; dsimp only; rw [regEPossUpperProb_apply]
    exact possUpperProb_le_one (isSubPossibilityContour_regEPossContour ρ E _ p.2) H
  rcases H.eq_empty_or_nonempty with rfl | hH
  · rw [upperProb_empty]; simp only [regEPossUpperProb_apply, possUpperProb_empty, ciSup_const,
      le_refl]
  · have hpos_le : ∀ θ ∈ H, ∃ p : ℕ × S,
        capInvContour (ρ θ) ≤ regEPossUpperProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 H := by
      intro θ hθ; obtain ⟨n, P_θ, _, hE_var⟩ := hE θ
      obtain ⟨z, hz⟩ := exists_le_one_of_isEVariable hE_var
      have hle_ρ : stoppedRegEProcess ρ E (fun _ ↦ (n : WithTop ℕ)) z θ ≤ ρ θ := by
        rw [stoppedRegEProcess_const, regularizedEProcess_apply]
        exact mul_le_of_le_one_right (zero_le (a := ρ θ)) (ENNReal.ofReal_le_one.mpr hz)
      have hcap : capInvContour (ρ θ) ≤ regEPossContour ρ E (fun _ ↦ (n : WithTop ℕ)) z θ := by
        rw [regEPossContour_apply]; exact capInvContour_antitone hle_ρ
      refine ⟨(n, z), ?_⟩; rw [regEPossUpperProb_apply]
      exact hcap.trans (le_possUpperProb_of_mem
        (isSubPossibilityContour_regEPossContour ρ E (fun _ ↦ (n : WithTop ℕ)) z) hθ)
    have hupper_le : upperProb 𝒬 H ≤ capInvContour (⨅ θ ∈ H, ρ θ) := by
      have h1 := upperProb_le_one hne hQprob H
      rcases eq_or_lt_of_le h1 with heq | _
      · have hmul := ofReal_upperProb_mul_biInf_le_one hne hQprob hρ H
        rw [heq, ENNReal.ofReal_one, one_mul] at hmul; rw [capInvContour_eq_one_iff.mpr hmul, heq]
      · rw [← ENNReal.ofReal_le_ofReal_iff (capInvContour_nonneg _), ofReal_capInvContour]
        exact le_min (ENNReal.ofReal_le_one.mpr h1)
          (ENNReal.le_inv_iff_mul_le.mpr (ofReal_upperProb_mul_biInf_le_one hne hQprob hρ H))
    rcases eq_or_lt_of_le (upperProb_nonneg hne hQprob H) with h0 | hpos
    · rw [← h0]; refine Real.iSup_nonneg fun p ↦ ?_; rw [regEPossUpperProb_apply]
      exact possUpperProb_nonneg (isSubPossibilityContour_regEPossContour ρ E _ p.2) H
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let δ : ℝ := min (ε / 2) (upperProb 𝒬 H / 2)
      have hlt_cap : upperProb 𝒬 H - δ < capInvContour (⨅ θ ∈ H, ρ θ) := by
        linarith [lt_min (half_pos hε) (half_pos hpos)]
      have hb_pos : 0 < upperProb 𝒬 H - δ := by linarith [min_le_right (ε / 2) (upperProb 𝒬 H / 2)]
      have hb1 : upperProb 𝒬 H - δ < 1 := by
        linarith [upperProb_le_one hne hQprob H, lt_min (half_pos hε) (half_pos hpos)]
      have h_exists_θ : ∃ θ ∈ H, upperProb 𝒬 H - δ < capInvContour (ρ θ) := by
        by_contra hnot; push Not at hnot
        have h_inf : (ENNReal.ofReal (upperProb 𝒬 H - δ))⁻¹ ≤ ⨅ θ ∈ H, ρ θ :=
          le_iInf₂ fun θ hθ ↦ (capInvContour_le_iff_of_lt_one hb_pos.le hb1).mp (hnot θ hθ)
        exact absurd hlt_cap (not_lt_of_ge
          ((capInvContour_le_iff_of_lt_one hb_pos.le hb1).mpr h_inf))
      obtain ⟨θ, hθ, _⟩ := h_exists_θ; obtain ⟨p, _⟩ := hpos_le θ hθ
      linarith [le_ciSup hbdd p, min_le_left (ε / 2) (upperProb 𝒬 H / 2)]

/-- **Lower-probability no-contraction bound**: under the hypotheses of
`upperProb_le_iSup_regEPossUpperProb`,
`⨅ p : ℕ × S, regEPossLowerProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 H ≤ 1 - upperProb 𝒬 Hᶜ`. -/
theorem iInf_regEPossLowerProb_le_one_sub_upperProb_compl [Nonempty S] (hne : 𝒬.Nonempty)
    (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ)
    {E : Θ → ℕ → S → ℝ} (hE : ∀ θ, ∃ n : ℕ, ∃ P_θ : Measure S,
      IsProbabilityMeasure P_θ ∧ IsEVariable (E θ n) P_θ) (H : Set Θ) :
    (⨅ p : ℕ × S, regEPossLowerProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 H) ≤
      1 - upperProb 𝒬 Hᶜ := by
  have hup := upperProb_le_iSup_regEPossUpperProb hne hQprob hρ hE Hᶜ
  have hbdd : BddBelow (range fun p : ℕ × S ↦
      regEPossLowerProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 H) := by
    refine ⟨0, ?_⟩; rintro _ ⟨p, rfl⟩; dsimp only; rw [regEPossLowerProb_apply]
    exact possLowerProb_nonneg (isSubPossibilityContour_regEPossContour ρ E _ p.2) H
  have hsup_le : (⨆ p : ℕ × S, regEPossUpperProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 Hᶜ) ≤
      1 - ⨅ p : ℕ × S, regEPossLowerProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2 H := by
    refine ciSup_le fun p ↦ ?_
    have hle := ciInf_le hbdd p; rw [regEPossLowerProb_eq_one_sub_compl] at hle; linarith
  linarith

end NoContractionTheorem

section SurjectiveEVariableBridge
variable {Θ S Ω : Type*} [mS : MeasurableSpace S]

/-- Bridge from an e-process family `∀ ω, IsEProcess (E (f ω)) ℱ (P ω)` with surjective `f` to the
parameterwise e-variable existence hypothesis. -/
theorem exists_isEVariable_of_surjective_isEProcess {ℱ : Filtration ℕ mS} {P : Ω → Measure S}
    {f : Ω → Θ} (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Surjective f)
    {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) (θ : Θ) :
    ∃ n : ℕ, ∃ P_θ : Measure S, IsProbabilityMeasure P_θ ∧ IsEVariable (E θ n) P_θ :=
  let ⟨ω, hω⟩ := hf θ; hω ▸ ⟨0, P ω, hP ω, (hE ω).isEVariable_apply 0⟩
end SurjectiveEVariableBridge

section NoSureLossCorollaries
variable {Θ S : Type*} [MeasurableSpace Θ] [MeasurableSpace S] {𝒬 : Set (Measure Θ)}

/-- **Avoiding one-sided contraction**: using the conjugate lower prior
`fun H ↦ 1 - upperProb 𝒬 Hᶜ` (which agrees with `lowerProb 𝒬 H` on all measurable `H`), the
regularized e-possibilistic IM updating rule over `(n, z) : ℕ × S` avoids one-sided contraction. -/
theorem not_hasOneSidedContraction_regEPoss [Nonempty S] (hne : 𝒬.Nonempty)
    (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ)
    {E : Θ → ℕ → S → ℝ} (hE : ∀ θ, ∃ n : ℕ, ∃ P_θ : Measure S,
      IsProbabilityMeasure P_θ ∧ IsEVariable (E θ n) P_θ) :
    ¬ HasOneSidedContraction (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬)
      (fun p : ℕ × S ↦ regEPossLowerProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2)
      (fun p : ℕ × S ↦ regEPossUpperProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2) := by
  rintro ⟨H, hlt | hlt⟩
  · exact not_lt_of_ge (upperProb_le_iSup_regEPossUpperProb hne hQprob hρ hE H) hlt
  · exact not_lt_of_ge (iInf_regEPossLowerProb_le_one_sub_upperProb_compl hne hQprob hρ hE H) hlt
/-- **Avoiding two-sided contraction** for regularized e-possibilistic IM updating. -/
theorem not_hasTwoSidedContraction_regEPoss [Nonempty S] (hne : 𝒬.Nonempty)
    (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ)
    {E : Θ → ℕ → S → ℝ} (hE : ∀ θ, ∃ n : ℕ, ∃ P_θ : Measure S,
      IsProbabilityMeasure P_θ ∧ IsEVariable (E θ n) P_θ) :
    ¬ HasTwoSidedContraction (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬)
      (fun p : ℕ × S ↦ regEPossLowerProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2)
      (fun p : ℕ × S ↦ regEPossUpperProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2) :=
  fun h ↦ not_hasOneSidedContraction_regEPoss hne hQprob hρ hE h.hasOneSidedContraction
/-- **Avoiding sure loss** for regularized e-possibilistic IM updating. -/
theorem not_hasSureLoss_regEPoss [Nonempty S] (hne : 𝒬.Nonempty)
    (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ)
    {E : Θ → ℕ → S → ℝ} (hE : ∀ θ, ∃ n : ℕ, ∃ P_θ : Measure S,
      IsProbabilityMeasure P_θ ∧ IsEVariable (E θ n) P_θ) :
    ¬ HasSureLoss (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬)
      (fun p : ℕ × S ↦ regEPossLowerProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2)
      (fun p : ℕ × S ↦ regEPossUpperProb ρ E (fun _ ↦ (p.1 : WithTop ℕ)) p.2) := by
  intro hsl
  have hle : ∀ H : Set Θ, 1 - upperProb 𝒬 Hᶜ ≤ upperProb 𝒬 H := fun H ↦ by
    have h1 := upperProb_union_le hne hQprob H Hᶜ
    rw [union_compl_self, upperProb_univ hne hQprob] at h1; linarith
  exact not_hasOneSidedContraction_regEPoss hne hQprob hρ hE (hsl.hasOneSidedContraction hle)
end NoSureLossCorollaries

section Witnesses
/-- **Nontrivial `[Nontrivial]` witnesses on `Bool`** exhibiting an uncalibrated updating rule
that suffers sure loss and one-sided/two-sided contraction, contrasted with the regularized
e-possibilistic IM updating rule avoiding one-sided contraction and sure loss. -/
theorem exists_nontrivial_hasOneSidedContraction_bool :
    Nontrivial Bool ∧
      ∃ (𝒬 : Set (Measure Bool)) (lPost uPost : Bool → Set Bool → ℝ) (E : Bool → ℕ → Bool → ℝ),
        𝒬.Nonempty ∧ (∀ Q ∈ 𝒬, IsProbabilityMeasure Q) ∧ IsRegularizer 𝒬 (1 : Bool → ℝ≥0∞) ∧
        (∀ θ, ∃ n : ℕ, ∃ P_θ : Measure Bool, IsProbabilityMeasure P_θ ∧ IsEVariable (E θ n) P_θ) ∧
        HasSureLoss (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬) lPost uPost ∧
        HasOneSidedContraction (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬) lPost uPost ∧
        HasTwoSidedContraction (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬) lPost uPost ∧
        ¬ HasUniformDilation (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬) lPost uPost ∧
        HasUniformDilation (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬)
          (fun (_ : Bool) _ ↦ 0) (fun (_ : Bool) _ ↦ 1) ∧
        ¬ HasOneSidedContraction (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬)
          (fun p : ℕ × Bool ↦
            regEPossLowerProb (1 : Bool → ℝ≥0∞) E (fun _ ↦ (p.1 : WithTop ℕ)) p.2)
          (fun p : ℕ × Bool ↦
            regEPossUpperProb (1 : Bool → ℝ≥0∞) E (fun _ ↦ (p.1 : WithTop ℕ)) p.2) := by
  let Q₀ : Measure Bool :=
    ENNReal.ofReal (1 / 2) • Measure.dirac true + ENNReal.ofReal (1 / 2) • Measure.dirac false
  have hQ₀_prob : IsProbabilityMeasure Q₀ := ⟨by
    simp only [Q₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have : IsProbabilityMeasure Q₀ := hQ₀_prob
  let 𝒬 : Set (Measure Bool) := {Q₀}
  have hne : 𝒬.Nonempty := singleton_nonempty Q₀
  have hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q := by rintro Q rfl; exact hQ₀_prob
  let lPost : Bool → Set Bool → ℝ := fun _ _ ↦ 3 / 4
  let uPost : Bool → Set Bool → ℝ := fun _ _ ↦ 1 / 4
  let E : Bool → ℕ → Bool → ℝ := fun _ _ _ ↦ 1
  have hE : ∀ θ : Bool, ∃ n : ℕ, ∃ P_θ : Measure Bool,
      IsProbabilityMeasure P_θ ∧ IsEVariable (E θ n) P_θ := fun _ ↦
    ⟨0, Q₀, hQ₀_prob, isEVariable_one Q₀⟩
  have hQ₀_true : Q₀.real {true} = 1 / 2 := by simp [Q₀, measureReal_def]
  have hlow_true : 1 - upperProb 𝒬 ({true} : Set Bool)ᶜ = 1 / 2 := by
    rw [upperProb_singleton, probReal_compl_eq_one_sub .of_discrete, hQ₀_true]; norm_num
  have hup_true : upperProb 𝒬 {true} = 1 / 2 := by rw [upperProb_singleton, hQ₀_true]
  have hsl : HasSureLoss (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬) lPost uPost :=
    ⟨{true}, Or.inl (by simp only [uPost, ciSup_const, hlow_true]; norm_num)⟩
  have htwo : HasTwoSidedContraction (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬) lPost uPost :=
    ⟨{true}, by simp only [uPost, ciSup_const, hup_true]; norm_num,
      by simp only [lPost, ciInf_const, hlow_true]; norm_num⟩
  have hnot_dil : ¬ HasUniformDilation (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬) lPost uPost := by
    rintro ⟨H, h1, h2⟩
    simp only [uPost, lPost, ciInf_const, ciSup_const] at h1 h2
    rcases H.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · rw [compl_empty, upperProb_univ hne hQprob] at h2; norm_num at h2
    · have hb_half : Q₀.real {b} = 1 / 2 := by cases b <;> simp [Q₀, measureReal_def]
      have hge : (1 / 2 : ℝ) ≤ upperProb 𝒬 H := by
        rw [upperProb_singleton]
        exact hb_half ▸ measureReal_mono (singleton_subset_iff.mpr hb) (measure_ne_top Q₀ H)
      linarith
  have hdil : HasUniformDilation (fun H ↦ 1 - upperProb 𝒬 Hᶜ) (upperProb 𝒬)
      (fun (_ : Bool) (_ : Set Bool) ↦ (0 : ℝ)) (fun (_ : Bool) (_ : Set Bool) ↦ (1 : ℝ)) :=
    ⟨{true}, by simp only [ciInf_const, hup_true]; norm_num,
      by simp only [ciSup_const, hlow_true]; norm_num⟩
  exact ⟨inferInstance, 𝒬, lPost, uPost, E, hne, hQprob, isRegularizer_const_one hQprob, hE,
    hsl, htwo.hasOneSidedContraction, htwo, hnot_dil, hdil,
    not_hasOneSidedContraction_regEPoss hne hQprob (isRegularizer_const_one hQprob) hE⟩
end Witnesses
end CoherenceAndNoSureLoss
end Papers.arxiv_2410_01427
