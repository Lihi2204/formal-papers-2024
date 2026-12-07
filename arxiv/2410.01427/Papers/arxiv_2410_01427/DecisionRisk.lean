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

public import Papers.arxiv_2410_01427.RegularizedVille

import PaperLib.Statistics.Sequential.ConfidenceSequence

/-!
# Possibilistic Decision Assessment, Cap-Corrected Risk Bounds, and Decision Ville Inequalities

Possibilistic IM Choquet action risk (`regIMActionRisk`, `unregIMActionRisk`, `IsOptimalIMAction`),
guarded action loss ratios, sharp cap-corrected Theorem 4 expectation bounds (`≤ 2`, excess `≤ 1`,
and uncapped `≤ 1`), unconditional exact Decision Ville bounds (`≤ α`), and fair-coin and
`2 - ε → 2` sharpness counterexamples (`arXiv:2410.01427v4`).

## Main declarations

- `Papers.arxiv_2410_01427.regIMActionRisk`, `Papers.arxiv_2410_01427.unregIMActionRisk`,
  `Papers.arxiv_2410_01427.IsOptimalIMAction`, `Papers.arxiv_2410_01427.actionLossRatio`,
  `Papers.arxiv_2410_01427.uncappedIMActionRisk`,
  `Papers.arxiv_2410_01427.uncappedActionLossRatio`.
- `Papers.arxiv_2410_01427.actionLossRatio_le_max_one`,
  `Papers.arxiv_2410_01427.upperJointLIntegral_iSup_actionLossRatio_le_two`,
  `Papers.arxiv_2410_01427.upperJointLIntegral_iSup_actionLossRatio_sub_one_le_one`,
  `Papers.arxiv_2410_01427.upperJointLIntegral_iSup_uncappedActionLossRatio_le_one`,
  `Papers.arxiv_2410_01427.upperJointProbReal_iSup_actionLossRatio_inv_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_actionLossRatio_comp_inv_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_inv_mul_regIMActionRisk_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_inv_mul_regIMActionRisk_lt_le`.
- `Papers.arxiv_2410_01427.exists_fairCoin_counterexample_actionLossRatio`,
  `Papers.arxiv_2410_01427.exists_sharpness_family_actionLossRatio`,
  `Papers.arxiv_2410_01427.upperJointProbReal_inv_mul_regIMActionRisk_zero_loss_eq_one`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v4`):
- `\label{SS:euq.behavior}`, `\eqref{eq:a.hat}`: `regIMActionRisk`, `unregIMActionRisk`,
  `IsOptimalIMAction`, `exists_isOptimalIMAction_of_finite`, `actionLossRatio`.
- `\label{thm:imdec}`, `\eqref{eq:dec.bound}`, `\eqref{eq:dec.ville}`:
  `actionLossRatio_le_max_one`, `upperJointLIntegral_iSup_actionLossRatio_le_two`,
  `upperJointLIntegral_iSup_actionLossRatio_sub_one_le_one`,
  `upperJointLIntegral_iSup_uncappedActionLossRatio_le_one`,
  `upperJointProbReal_iSup_actionLossRatio_inv_le`,
  `upperJointProbReal_actionLossRatio_comp_inv_le`,
  `upperJointProbReal_inv_mul_regIMActionRisk_le`.

## Formalization notes

See `Papers/arxiv_2410_01427/README.md` (`## Formalization Notes`, Theorem 4 / `\label{thm:imdec}`):
fair-coin counterexample attaining `3 / 2 > 1` (`exists_fairCoin_counterexample_actionLossRatio`),
sharpness family `2 - ε → 2` (`exists_sharpness_family_actionLossRatio`), and zero-loss boundary
note on line 1041.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

/-! ### 1. Possibilistic IM decision assessment, action optimality, and guarded loss ratios -/

section DecisionAssessment
variable {A Θ S : Type*}

/-- **Regularized IM upper expected loss** of action `a : A` given data `z : S`. -/
noncomputable def regIMActionRisk (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) : ℝ≥0∞ :=
  possChoquetLIntegral (regEPossContour ρ E τ z) (loss a)
/-- Unfolded function-level definition of `regIMActionRisk ρ E τ loss z`. -/
theorem regIMActionRisk_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) : regIMActionRisk ρ E τ loss z =
      fun a ↦ possChoquetLIntegral (regEPossContour ρ E τ z) (loss a) := by rfl
/-- Evaluation formula for `regIMActionRisk ρ E τ loss z a`. -/
@[simp, grind =] theorem regIMActionRisk_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) :
    regIMActionRisk ρ E τ loss z a = possChoquetLIntegral (regEPossContour ρ E τ z) (loss a) := by
  rfl
/-- **Unregularized IM upper expected loss** of action `a : A` given data `z : S`. -/
noncomputable def unregIMActionRisk (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) : ℝ≥0∞ :=
  possChoquetLIntegral (ePossContour E τ z) (loss a)
/-- Unfolded function-level definition of `unregIMActionRisk E τ loss z`. -/
theorem unregIMActionRisk_def (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) : unregIMActionRisk E τ loss z =
      fun a ↦ possChoquetLIntegral (ePossContour E τ z) (loss a) := by rfl
/-- Evaluation formula for `unregIMActionRisk E τ loss z a`. -/
@[simp, grind =] theorem unregIMActionRisk_apply (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) :
    unregIMActionRisk E τ loss z a = possChoquetLIntegral (ePossContour E τ z) (loss a) := by rfl
/-- At `ρ = 1`, `regIMActionRisk` coincides with `unregIMActionRisk`. -/
theorem regIMActionRisk_one_left (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) :
    regIMActionRisk 1 E τ loss z a = unregIMActionRisk E τ loss z a := by
  rw [regIMActionRisk_apply, regEPossContour_one_left, unregIMActionRisk_apply]
/-- Monotonicity of `regIMActionRisk` in the loss function. -/
theorem regIMActionRisk_mono_loss (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    {loss₁ loss₂ : A → Θ → ℝ≥0∞} {a : A} (hle : ∀ θ, loss₁ a θ ≤ loss₂ a θ) (z : S) :
    regIMActionRisk ρ E τ loss₁ z a ≤ regIMActionRisk ρ E τ loss₂ z a :=
  possChoquetLIntegral_mono _ hle
/-- Positive homogeneity of `regIMActionRisk` over `ℝ≥0∞`. -/
theorem regIMActionRisk_const_mul (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (c : ℝ≥0∞) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) :
    regIMActionRisk ρ E τ (fun a' θ ↦ c * loss a' θ) z a = c * regIMActionRisk ρ E τ loss z a :=
  possChoquetLIntegral_const_mul _ c (loss a)
/-- Stopped-process Markov lower bound on `regIMActionRisk`. -/
theorem min_one_inv_stoppedRegEProcess_mul_le_regIMActionRisk (ρ : Θ → ℝ≥0∞)
    (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) :
    min 1 (stoppedRegEProcess ρ E τ z θ)⁻¹ * loss a θ ≤ regIMActionRisk ρ E τ loss z a := by
  rw [← ofReal_capInvContour, ← regEPossContour_apply, regIMActionRisk_apply]
  exact ofReal_mul_le_possChoquetLIntegral
    (isSubPossibilityContour_regEPossContour ρ E τ z) (loss a) θ

/-- **IM-optimal action**: `aHat` minimizes the regularized IM upper expected loss at data `z`. -/
def IsOptimalIMAction (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (aHat : A) : Prop :=
  ∀ a, regIMActionRisk ρ E τ loss z aHat ≤ regIMActionRisk ρ E τ loss z a
/-- Unfolded propositional definition of `IsOptimalIMAction`. -/
theorem isOptimalIMAction_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (aHat : A) : IsOptimalIMAction ρ E τ loss z aHat =
      (∀ a, regIMActionRisk ρ E τ loss z aHat ≤ regIMActionRisk ρ E τ loss z a) := by rfl
/-- Equivalence characterization of `IsOptimalIMAction`. -/
@[simp, grind =] theorem isOptimalIMAction_iff {ρ : Θ → ℝ≥0∞} {E : Θ → ℕ → S → ℝ}
    {τ : S → WithTop ℕ} {loss : A → Θ → ℝ≥0∞} {z : S} {aHat : A} :
    IsOptimalIMAction ρ E τ loss z aHat ↔
      ∀ a, regIMActionRisk ρ E τ loss z aHat ≤ regIMActionRisk ρ E τ loss z a := by rfl
/-- Over any nonempty finite action space, an IM-optimal action exists. -/
theorem exists_isOptimalIMAction_of_finite [Finite A] [Nonempty A] (ρ : Θ → ℝ≥0∞)
    (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) :
    ∃ aHat : A, IsOptimalIMAction ρ E τ loss z aHat := by
  cases nonempty_fintype A
  obtain ⟨aHat, _, haHat⟩ :=
    Finset.exists_min_image Finset.univ (regIMActionRisk ρ E τ loss z) Finset.univ_nonempty
  exact ⟨aHat, fun a ↦ haHat a (Finset.mem_univ a)⟩

/-- **Guarded oracle-to-IM loss ratio** in `ℝ≥0∞`: `0` when `loss a θ = 0`, else `loss / risk`. -/
noncomputable def actionLossRatio (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) : ℝ≥0∞ :=
  if loss a θ = 0 then 0 else loss a θ / regIMActionRisk ρ E τ loss z a
/-- Unfolded function-level definition of `actionLossRatio ρ E τ loss z a`. -/
theorem actionLossRatio_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) : actionLossRatio ρ E τ loss z a =
      fun θ ↦ if loss a θ = 0 then 0 else loss a θ / regIMActionRisk ρ E τ loss z a := by rfl
/-- Pointwise evaluation formula for `actionLossRatio ρ E τ loss z a θ`. -/
@[simp, grind =] theorem actionLossRatio_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) :
    actionLossRatio ρ E τ loss z a θ =
      if loss a θ = 0 then 0 else loss a θ / regIMActionRisk ρ E τ loss z a := by rfl
/-- `actionLossRatio` coincides with `ENNReal` division `loss a θ / regIMActionRisk`. -/
theorem actionLossRatio_eq_div (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) :
    actionLossRatio ρ E τ loss z a θ = loss a θ / regIMActionRisk ρ E τ loss z a := by
  rw [actionLossRatio_apply]; split_ifs with h0 <;> simp [h0]
/-- Explicit all-cases verification for `actionLossRatio` on finite nonnegative real losses. -/
theorem actionLossRatio_ofReal_cases (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    {loss : A → Θ → ℝ} (hloss : ∀ a θ, 0 ≤ loss a θ) (z : S) (a : A) (θ : Θ) :
    let L := fun a' θ' ↦ ENNReal.ofReal (loss a' θ')
    let R := regIMActionRisk ρ E τ L z a
    L a θ < ⊤ ∧ (loss a θ = 0 → actionLossRatio ρ E τ L z a θ = 0) ∧
      (0 < loss a θ → R = 0 → actionLossRatio ρ E τ L z a θ = ⊤) ∧
      (0 < loss a θ → R = ⊤ → actionLossRatio ρ E τ L z a θ = 0) ∧
      (0 < loss a θ → 0 < R → R < ⊤ →
        actionLossRatio ρ E τ L z a θ = ENNReal.ofReal (loss a θ / R.toReal)) := by
  intro L R
  refine ⟨ENNReal.ofReal_lt_top, fun h0 ↦ by simp [actionLossRatio_apply, L, h0],
    fun hpos hR0 ↦ ?_, fun _ hRtop ↦ ?_, fun hpos hR0 hRtop ↦ ?_⟩
  · rw [actionLossRatio_eq_div]; change L a θ / R = ⊤
    rw [hR0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hpos).ne']
  · rw [actionLossRatio_eq_div]; change L a θ / R = 0; rw [hRtop, ENNReal.div_top]
  · rw [actionLossRatio_eq_div]; change ENNReal.ofReal (loss a θ) / R = _
    rw [div_eq_mul_inv, ← ENNReal.ofReal_toReal hRtop.ne,
      ← ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hR0.ne' hRtop.ne),
      ← ENNReal.ofReal_mul (hloss a θ), div_eq_mul_inv, ENNReal.ofReal_toReal hRtop.ne]

/-- **Uncapped reciprocal IM upper expected loss** integrating over `(0, ∞)`. -/
noncomputable def uncappedIMActionRisk (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioi (0 : ℝ),
    ⨆ θ ∈ {θ | ENNReal.ofReal s ≤ (stoppedRegEProcess ρ E τ z θ)⁻¹}, loss a θ
/-- Unfolded function-level definition of `uncappedIMActionRisk ρ E τ loss z`. -/
theorem uncappedIMActionRisk_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) : uncappedIMActionRisk ρ E τ loss z = fun a ↦
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ⨆ θ ∈ {θ | ENNReal.ofReal s ≤ (stoppedRegEProcess ρ E τ z θ)⁻¹}, loss a θ := by rfl
/-- Evaluation formula for `uncappedIMActionRisk ρ E τ loss z a`. -/
@[simp, grind =] theorem uncappedIMActionRisk_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) :
    uncappedIMActionRisk ρ E τ loss z a = ∫⁻ s in Set.Ioi (0 : ℝ),
      ⨆ θ ∈ {θ | ENNReal.ofReal s ≤ (stoppedRegEProcess ρ E τ z θ)⁻¹}, loss a θ := by rfl
/-- **Uncapped oracle-to-IM loss ratio** in `ℝ≥0∞`. -/
noncomputable def uncappedActionLossRatio (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) : ℝ≥0∞ :=
  if loss a θ = 0 then 0 else loss a θ / uncappedIMActionRisk ρ E τ loss z a
/-- Unfolded function-level definition of `uncappedActionLossRatio ρ E τ loss z a`. -/
theorem uncappedActionLossRatio_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) : uncappedActionLossRatio ρ E τ loss z a =
      fun θ ↦ if loss a θ = 0 then 0 else loss a θ / uncappedIMActionRisk ρ E τ loss z a := by rfl
/-- Pointwise evaluation formula for `uncappedActionLossRatio ρ E τ loss z a θ`. -/
@[simp, grind =] theorem uncappedActionLossRatio_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) :
    uncappedActionLossRatio ρ E τ loss z a θ =
      if loss a θ = 0 then 0 else loss a θ / uncappedIMActionRisk ρ E τ loss z a := by rfl

private lemma volume_restrict_Ioi_setOf_ofReal_le (r : ℝ≥0∞) :
    volume.restrict (Set.Ioi (0 : ℝ)) {s : ℝ | ENNReal.ofReal s ≤ r} = r := by
  rw [Measure.restrict_apply (measurableSet_le ENNReal.measurable_ofReal measurable_const)]
  rcases eq_or_ne r ⊤ with rfl | hr
  · simp
  · have hset : {s : ℝ | ENNReal.ofReal s ≤ r} ∩ Set.Ioi 0 = Set.Ioc 0 r.toReal := by
      ext s; simp [ENNReal.ofReal_le_iff_le_toReal hr, and_comm]
    rw [hset, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal hr]

/-- Fundamental pointwise Markov lower bound for `uncappedIMActionRisk`. -/
theorem inv_stoppedRegEProcess_mul_le_uncappedIMActionRisk (ρ : Θ → ℝ≥0∞)
    (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) :
    (stoppedRegEProcess ρ E τ z θ)⁻¹ * loss a θ ≤ uncappedIMActionRisk ρ E τ loss z a := by
  rw [uncappedIMActionRisk_apply]
  let S₀ : Set ℝ := {s : ℝ | ENNReal.ofReal s ≤ (stoppedRegEProcess ρ E τ z θ)⁻¹}
  calc (stoppedRegEProcess ρ E τ z θ)⁻¹ * loss a θ
      = ∫⁻ s in Set.Ioi (0 : ℝ), S₀.indicator (fun _ ↦ loss a θ) s := by
        rw [lintegral_indicator_const (measurableSet_le ENNReal.measurable_ofReal measurable_const),
          volume_restrict_Ioi_setOf_ofReal_le, mul_comm]
    _ ≤ _ := lintegral_mono fun s ↦ by
        by_cases hs : s ∈ S₀
        · rw [indicator_of_mem hs]; exact le_iSup_of_le θ (le_iSup_of_le hs le_rfl)
        · rw [indicator_of_notMem hs]; exact bot_le
/-- Capped IM action risk is always at most uncapped IM action risk. -/
theorem regIMActionRisk_le_uncappedIMActionRisk (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) :
    regIMActionRisk ρ E τ loss z a ≤ uncappedIMActionRisk ρ E τ loss z a := by
  rw [regIMActionRisk_apply, possChoquetLIntegral_apply, uncappedIMActionRisk_apply]
  refine (setLIntegral_mono' measurableSet_Ioo fun s _ ↦ iSup₂_le fun θ hθ ↦
    le_iSup_of_le θ (le_iSup_of_le ?_ le_rfl)).trans (lintegral_mono_set Ioo_subset_Ioi_self)
  have hle := ENNReal.ofReal_le_ofReal hθ.le
  rw [regEPossContour_apply, ofReal_capInvContour] at hle
  exact hle.trans (min_le_right 1 _)

end DecisionAssessment

/-! ### 2. Sharp cap-corrected decision bounds and unconditional Decision Ville inequalities -/

section RepairedTheorem4

private lemma inv_min_one_inv_eq_max_one (e : ℝ≥0∞) : (min (1 : ℝ≥0∞) e⁻¹)⁻¹ = max 1 e := by
  rcases le_or_gt e 1 with hle | hgt
  · rw [min_eq_left ((inv_one (G := ℝ≥0∞)).symm ▸ ENNReal.inv_le_inv.mpr hle), inv_one,
      max_eq_left hle]
  · rw [min_eq_right ((inv_one (G := ℝ≥0∞)).symm ▸ ENNReal.inv_le_inv.mpr hgt.le), inv_inv,
      max_eq_right hgt.le]

section PointwiseDecision
variable {A Θ S : Type*}

/-- **Pointwise Max Bound**: `actionLossRatio ρ E τ loss z a θ ≤
max 1 (stoppedRegEProcess ρ E τ z θ)`. -/
theorem actionLossRatio_le_max_one (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) :
    actionLossRatio ρ E τ loss z a θ ≤ max 1 (stoppedRegEProcess ρ E τ z θ) := by
  rw [actionLossRatio_apply]; split_ifs with h0
  · exact zero_le
  · set e : ℝ≥0∞ := stoppedRegEProcess ρ E τ z θ
    set R : ℝ≥0∞ := regIMActionRisk ρ E τ loss z a
    rcases eq_or_ne e ⊤ with hetop | hene
    · rw [hetop]; simp
    · have hmin_pos : min (1 : ℝ≥0∞) e⁻¹ ≠ 0 := by simp [ENNReal.inv_eq_zero, hene]
      have hmin_top : min (1 : ℝ≥0∞) e⁻¹ ≠ ⊤ :=
        ((min_le_left 1 e⁻¹).trans_lt ENNReal.one_lt_top).ne
      have hmarkov := min_one_inv_stoppedRegEProcess_mul_le_regIMActionRisk ρ E τ loss z a θ
      calc loss a θ / R = ((min 1 e⁻¹)⁻¹ * (min 1 e⁻¹ * loss a θ)) / R := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hmin_pos hmin_top, one_mul]
        _ ≤ ((min 1 e⁻¹)⁻¹ * R) / R := by gcongr
        _ = (min 1 e⁻¹)⁻¹ * (R / R) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        _ ≤ (min 1 e⁻¹)⁻¹ * 1 := mul_le_mul_right ENNReal.div_self_le_one _
        _ = max 1 e := by rw [mul_one, inv_min_one_inv_eq_max_one]
/-- **Uniform Pointwise Max Bound** over all actions `a : A`. -/
theorem iSup_actionLossRatio_le_max_one (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (θ : Θ) :
    (⨆ a : A, actionLossRatio ρ E τ loss z a θ) ≤ max 1 (stoppedRegEProcess ρ E τ z θ) :=
  iSup_le fun a ↦ actionLossRatio_le_max_one ρ E τ loss z a θ
/-- **Uniform Pointwise Additive Bound**. -/
theorem iSup_actionLossRatio_le_one_add (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (θ : Θ) :
    (⨆ a : A, actionLossRatio ρ E τ loss z a θ) ≤ 1 + stoppedRegEProcess ρ E τ z θ :=
  (iSup_actionLossRatio_le_max_one ρ E τ loss z θ).trans (max_le le_self_add le_add_self)
/-- **Uniform Pointwise Excess-Over-Oracle Bound**. -/
theorem iSup_actionLossRatio_sub_one_le (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (θ : Θ) :
    (⨆ a : A, actionLossRatio ρ E τ loss z a θ) - 1 ≤ stoppedRegEProcess ρ E τ z θ := by
  refine (tsub_le_tsub_right (iSup_actionLossRatio_le_max_one ρ E τ loss z θ) 1).trans ?_
  rcases le_or_gt (stoppedRegEProcess ρ E τ z θ) 1 with hle | hgt
  · rw [max_eq_left hle, tsub_self]; exact zero_le
  · rw [max_eq_right hgt.le]; exact tsub_le_self
/-- **Uncapped Pointwise Bound**. -/
theorem uncappedActionLossRatio_le (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (a : A) (θ : Θ) :
    uncappedActionLossRatio ρ E τ loss z a θ ≤ stoppedRegEProcess ρ E τ z θ := by
  rw [uncappedActionLossRatio_apply]; split_ifs with h0
  · exact zero_le
  · set e : ℝ≥0∞ := stoppedRegEProcess ρ E τ z θ
    set U : ℝ≥0∞ := uncappedIMActionRisk ρ E τ loss z a
    have hmarkov : e⁻¹ * loss a θ ≤ U :=
      inv_stoppedRegEProcess_mul_le_uncappedIMActionRisk ρ E τ loss z a θ
    rcases eq_or_ne e ⊤ with hetop | hene
    · rw [hetop]; exact le_top
    · rcases eq_or_ne e 0 with he0 | hene0
      · rw [he0, ENNReal.inv_zero, ENNReal.top_mul h0, top_le_iff] at hmarkov
        rw [hmarkov, ENNReal.div_top]; exact zero_le
      · calc loss a θ / U = (e * (e⁻¹ * loss a θ)) / U := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hene0 hene, one_mul]
          _ ≤ (e * U) / U := by gcongr
          _ = e * (U / U) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
          _ ≤ e * 1 := mul_le_mul_right ENNReal.div_self_le_one _
          _ = e := mul_one _
/-- **Uniform Uncapped Pointwise Bound**. -/
theorem iSup_uncappedActionLossRatio_le (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (loss : A → Θ → ℝ≥0∞) (z : S) (θ : Θ) :
    (⨆ a : A, uncappedActionLossRatio ρ E τ loss z a θ) ≤ stoppedRegEProcess ρ E τ z θ :=
  iSup_le fun a ↦ uncappedActionLossRatio_le ρ E τ loss z a θ

end PointwiseDecision

section ExpectationAndVille
variable {A S Ω Θ : Type*} [mS : MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Θ]
  {ℱ : Filtration ℕ mS} {P : Ω → Measure S} {f : Ω → Θ} {𝒬 : Set (Measure Θ)}

/-- **Sharp Cap-Corrected Upper Joint Action-Loss Ratio Bound (`≤ 2`)**. -/
theorem upperJointLIntegral_iSup_actionLossRatio_le_two (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0∞) :
    upperJointLIntegral P f 𝒬 (fun z ω ↦ ⨆ a : A, actionLossRatio ρ E τ loss z a (f ω)) ≤ 2 := by
  refine (upperJointLIntegral_mono_fun fun z ω ↦
    iSup_actionLossRatio_le_one_add ρ E τ loss z (f ω)).trans ?_
  rw [upperJointLIntegral_le_iff]; intro Q hQ R hR; have := (mem_pullbackPriors_iff.mp hR).1
  have hinner : ∀ ω : Ω, ∫⁻ z, (1 + stoppedRegEProcess ρ E τ z (f ω)) ∂(P ω) =
      1 + ∫⁻ z, stoppedRegEProcess ρ E τ z (f ω) ∂(P ω) := fun ω ↦ by
    have := hP ω; rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]; rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  exact (add_le_add_right ((le_upperJointLIntegral_of_mem (P := P) hQ hR
    (fun z ω ↦ stoppedRegEProcess ρ E τ z (f ω))).trans
    (upperJointLIntegral_stoppedRegEProcess_le_one hf hρ hE hτ)) 1).trans_eq one_add_one_eq_two
/-- **Vacuous-Prior Specialization of the Cap-Corrected Action-Loss Ratio Bound (`≤ 2`)**. -/
theorem iSup_lintegral_iSup_actionLossRatio_one_le_two [MeasurableSingletonClass Ω]
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f)
    (hvac : ∀ ω : Ω, Measure.dirac (f ω) ∈ 𝒬) (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (loss : A → Θ → ℝ≥0∞) :
    (⨆ ω : Ω, ∫⁻ z, (⨆ a : A, actionLossRatio 1 E τ loss z a (f ω)) ∂(P ω)) ≤ 2 := by
  rw [← upperJointLIntegral_vacuous hf hvac]
  exact upperJointLIntegral_iSup_actionLossRatio_le_two hP hf
    (isRegularizer_const_one hQprob) hE hτ loss
/-- **Excess-Over-Oracle Upper Joint Action-Loss Ratio Bound (`≤ 1`)**. -/
theorem upperJointLIntegral_iSup_actionLossRatio_sub_one_le_one (hf : Measurable f)
    {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0∞) : upperJointLIntegral P f 𝒬
      (fun z ω ↦ (⨆ a : A, actionLossRatio ρ E τ loss z a (f ω)) - 1) ≤ 1 :=
  (upperJointLIntegral_mono_fun fun z ω ↦ iSup_actionLossRatio_sub_one_le ρ E τ loss z (f ω)).trans
    (upperJointLIntegral_stoppedRegEProcess_le_one hf hρ hE hτ)
/-- **Uncapped Reciprocal Choquet Action-Loss Ratio Bound (`≤ 1`)**. -/
theorem upperJointLIntegral_iSup_uncappedActionLossRatio_le_one (hf : Measurable f)
    {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0∞) : upperJointLIntegral P f 𝒬
      (fun z ω ↦ ⨆ a : A, uncappedActionLossRatio ρ E τ loss z a (f ω)) ≤ 1 :=
  (upperJointLIntegral_mono_fun fun z ω ↦ iSup_uncappedActionLossRatio_le ρ E τ loss z (f ω)).trans
    (upperJointLIntegral_stoppedRegEProcess_le_one hf hρ hE hτ)

/-- **Exact Unconditional Decision Ville Inequality**: for all `α ∈ [0, 1]` and all stopping
times `τ`, the exceedance upper joint probability of the action-loss ratio is at most `α`. -/
theorem upperJointProbReal_iSup_actionLossRatio_inv_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0∞) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ ≤ ⨆ a : A, actionLossRatio ρ E τ loss p.1 a (f p.2)} ≤ α := by
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · exact upperJointProbReal_le_one hP f 𝒬 _
  · have hgt1 : (1 : ℝ≥0∞) < (ENNReal.ofReal α)⁻¹ := by
      rw [← inv_one (G := ℝ≥0∞)]; exact ENNReal.inv_strictAnti (ENNReal.ofReal_lt_one.mpr hlt)
    have hsub : {p : S × Ω |
        (ENNReal.ofReal α)⁻¹ ≤ ⨆ a : A, actionLossRatio ρ E τ loss p.1 a (f p.2)} ⊆
        {p : S × Ω | (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess ρ E τ p.1 (f p.2)} := fun p hp ↦ by
      have hmax := hp.trans (iSup_actionLossRatio_le_max_one ρ E τ loss p.1 (f p.2))
      rcases le_or_gt (stoppedRegEProcess ρ E τ p.1 (f p.2)) 1 with hle1 | hgt1'
      · exact absurd (hmax.trans_eq (max_eq_left hle1)) (not_le_of_gt hgt1)
      · exact hmax.trans_eq (max_eq_right hgt1'.le)
    exact (upperJointProbReal_mono_set hP hsub).trans
      (upperJointProbReal_stoppedRegEProcess_inv_le hf hρ hE hτ hα.1)
/-- **Data-Dependent Action Expectation Bound (`≤ 2`)** for any rule `aHat : S → A`. -/
theorem upperJointLIntegral_actionLossRatio_comp_le_two (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0∞) (aHat : S → A) :
    upperJointLIntegral P f 𝒬 (fun z ω ↦ actionLossRatio ρ E τ loss z (aHat z) (f ω)) ≤ 2 :=
  (upperJointLIntegral_mono_fun fun z ω ↦
    le_iSup (fun a ↦ actionLossRatio ρ E τ loss z a (f ω)) (aHat z)).trans
    (upperJointLIntegral_iSup_actionLossRatio_le_two hP hf hρ hE hτ loss)
/-- **Data-Dependent Action Excess Expectation Bound (`≤ 1`)** for any rule `aHat : S → A`. -/
theorem upperJointLIntegral_actionLossRatio_comp_sub_one_le_one (hf : Measurable f)
    {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0∞) (aHat : S → A) :
    upperJointLIntegral P f 𝒬 (fun z ω ↦ actionLossRatio ρ E τ loss z (aHat z) (f ω) - 1) ≤ 1 :=
  (upperJointLIntegral_mono_fun fun z ω ↦ tsub_le_tsub_right
    (le_iSup (fun a ↦ actionLossRatio ρ E τ loss z a (f ω)) (aHat z)) 1).trans
    (upperJointLIntegral_iSup_actionLossRatio_sub_one_le_one hf hρ hE hτ loss)
/-- **Data-Dependent Action Ratio Ville Bound (`≤ α`)** for any rule `aHat : S → A`. -/
theorem upperJointProbReal_actionLossRatio_comp_inv_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0∞) (aHat : S → A) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ ≤ actionLossRatio ρ E τ loss p.1 (aHat p.1) (f p.2)} ≤ α :=
  (upperJointProbReal_mono_set hP fun p hp ↦ (mem_ofPred_eq.mp hp).trans
    (le_iSup (fun a ↦ actionLossRatio ρ E τ loss p.1 a (f p.2)) (aHat p.1))).trans
    (upperJointProbReal_iSup_actionLossRatio_inv_le hP hf hρ hE hτ loss hα)
/-- **Unwrapped Data-Dependent Action Calibration (`0 < loss` and `loss < ⊤` guarded)**. -/
theorem upperJointProbReal_inv_mul_regIMActionRisk_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0) (aHat : S → A) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let L : A → Θ → ℝ≥0∞ := fun a θ ↦ (loss a θ : ℝ≥0∞)
    upperJointProbReal P f 𝒬
      {p | 0 < loss (aHat p.1) (f p.2) ∧
        (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) ≤ L (aHat p.1) (f p.2)} ≤
      α := by
  intro L
  have hsub : {p : S × Ω | 0 < loss (aHat p.1) (f p.2) ∧
      (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) ≤ L (aHat p.1) (f p.2)} ⊆
      {p : S × Ω | (ENNReal.ofReal α)⁻¹ ≤ actionLossRatio ρ E τ L p.1 (aHat p.1) (f p.2)} := by
    intro p ⟨hpos, hmul⟩; rw [mem_ofPred_eq, actionLossRatio_eq_div]
    let R := regIMActionRisk ρ E τ L p.1 (aHat p.1)
    rcases eq_or_ne R 0 with hR0 | hRne0
    · change (ENNReal.ofReal α)⁻¹ ≤ L (aHat p.1) (f p.2) / R
      rw [hR0, ENNReal.div_zero (ENNReal.coe_pos.mpr hpos).ne']; exact le_top
    · rcases eq_or_ne R ⊤ with hRtop | hRntop
      · change (ENNReal.ofReal α)⁻¹ * R ≤ L (aHat p.1) (f p.2) at hmul
        rw [hRtop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
          top_le_iff] at hmul
        exact absurd hmul ENNReal.coe_ne_top
      · exact (ENNReal.le_div_iff_mul_le (Or.inl hRne0) (Or.inl hRntop)).mpr hmul
  exact (upperJointProbReal_mono_set hP hsub).trans
    (upperJointProbReal_actionLossRatio_comp_inv_le hP hf hρ hE hτ L aHat hα)
/-- **Unwrapped Data-Dependent Action Calibration under Positive IM Risk**. -/
theorem upperJointProbReal_inv_mul_regIMActionRisk_le_of_risk_pos
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (loss : A → Θ → ℝ≥0) (aHat : S → A)
    (hrisk : ∀ z, 0 < regIMActionRisk ρ E τ (fun a θ ↦ (loss a θ : ℝ≥0∞)) z (aHat z))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let L : A → Θ → ℝ≥0∞ := fun a θ ↦ (loss a θ : ℝ≥0∞)
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) ≤ L (aHat p.1) (f p.2)} ≤
      α := by
  intro L
  have hsub : {p : S × Ω |
      (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) ≤ L (aHat p.1) (f p.2)} ⊆
      {p : S × Ω | 0 < loss (aHat p.1) (f p.2) ∧
        (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) ≤ L (aHat p.1) (f p.2)} :=
    fun p hp ↦ ⟨ENNReal.coe_pos.mp ((ENNReal.mul_pos
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (hrisk p.1).ne').trans_le hp), hp⟩
  exact (upperJointProbReal_mono_set hP hsub).trans
    (upperJointProbReal_inv_mul_regIMActionRisk_le hP hf hρ hE hτ loss aHat hα)

/-- **Strict Unwrapped Data-Dependent Action Calibration (`<`)** holds unconditionally. -/
theorem upperJointProbReal_inv_mul_regIMActionRisk_lt_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (loss : A → Θ → ℝ≥0) (aHat : S → A) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let L : A → Θ → ℝ≥0∞ := fun a θ ↦ (loss a θ : ℝ≥0∞)
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) < L (aHat p.1) (f p.2)} ≤
      α := by
  intro L
  have hsub : {p : S × Ω |
      (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) < L (aHat p.1) (f p.2)} ⊆
      {p : S × Ω | 0 < loss (aHat p.1) (f p.2) ∧
        (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) ≤ L (aHat p.1) (f p.2)} :=
    fun _ hp ↦ ⟨ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hp), hp.le⟩
  exact (upperJointProbReal_mono_set hP hsub).trans
    (upperJointProbReal_inv_mul_regIMActionRisk_le hP hf hρ hE hτ loss aHat hα)

end ExpectationAndVille
end RepairedTheorem4

/-! ### 3. Erratum A: compiling fair-coin counterexample and sharpness family (`2 - ε → 2`) -/

section ActionLossRatioCounterexamples

private noncomputable def decCoin (p : unitInterval) : Measure Bool :=
  bernoulliMeasure true false p
private instance instIsProbabilityMeasureDecCoin (p : unitInterval) :
    IsProbabilityMeasure (decCoin p) := by dsimp [decCoin]; infer_instance
private lemma decCoin_singleton_true (p : unitInterval) :
    decCoin p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [← ofReal_measureReal (measure_ne_top _ _), decCoin,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
private lemma decCoin_singleton_false (p : unitInterval) :
    decCoin p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [← ofReal_measureReal (measure_ne_top _ _), decCoin,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
private lemma integral_decCoin (p : unitInterval) (g : Bool → ℝ) :
    ∫ b, g b ∂(decCoin p) = (p : ℝ) * g true + (1 - (p : ℝ)) * g false := by
  simp only [decCoin, integral_bernoulliMeasure, smul_eq_mul]
private lemma lintegral_decCoin (p : unitInterval) (g : Bool → ℝ≥0∞) :
    ∫⁻ b, g b ∂(decCoin p) =
      ENNReal.ofReal (p : ℝ) * g true + ENNReal.ofReal (1 - (p : ℝ)) * g false := by
  rw [lintegral_fintype, Fintype.sum_bool, decCoin_singleton_true, decCoin_singleton_false,
    mul_comm (g true), mul_comm (g false)]

private def decRevealFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j _ := by
    cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; exact le_rfl]
  le' i := by cases i <;> [exact bot_le; exact le_rfl]
private def decTwoStep (g : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, _ => 1
  | _ + 1, b => g b

private lemma isTestMartingale_decTwoStep (p : unitInterval) {g : Bool → ℝ}
    (hnn : ∀ b, 0 ≤ g b) (hexp : (p : ℝ) * g true + (1 - (p : ℝ)) * g false = 1) :
    IsTestMartingale (decTwoStep g) decRevealFiltration (decCoin p) := by
  have hadp : StronglyAdapted decRevealFiltration (decTwoStep g) := fun n ↦ by
    cases n <;> [exact stronglyMeasurable_const;
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial]
  refine ⟨martingale_of_setIntegral_eq_succ hadp (fun _ ↦ Integrable.of_finite) fun i s hs ↦ ?_,
    fun n ↦ Eventually.of_forall fun b ↦ by cases n <;> [exact zero_le_one; exact hnn b],
    by dsimp only [decTwoStep]; rw [integral_decCoin]; ring⟩
  cases i with
  | zero =>
    change MeasurableSet[⊥] s at hs
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
    · simp
    · simp only [setIntegral_univ, decTwoStep]; rw [integral_decCoin, integral_decCoin, hexp]; ring
  | succ _ => rfl

private lemma possChoquetLIntegral_bool_true_eq {q : Bool → ℝ} (hq1 : q true ≤ 1)
    {L : Bool → ℝ≥0∞} (hLt : L true = 1) (hLf : L false = 0) :
    possChoquetLIntegral q L = ENNReal.ofReal (q true) := by
  rw [possChoquetLIntegral_apply]
  have hfun : (fun s : ℝ ↦ ⨆ θ ∈ {θ : Bool | s < q θ}, L θ) =
      (Iio (q true)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext s; by_cases hs : s < q true
    · rw [indicator_of_mem hs]
      exact le_antisymm (iSup₂_le fun θ _ ↦ by cases θ <;> simp [hLt, hLf])
        (le_iSup_of_le true (le_iSup_of_le hs (by simp [hLt])))
    · rw [indicator_of_notMem hs]
      exact le_antisymm
        (iSup₂_le fun θ hθ ↦ by cases θ <;> [simp [hLf]; exact absurd hθ hs]) zero_le
  have hinter : Iio (q true) ∩ Ioo (0 : ℝ) 1 = Ioo 0 (q true) := by
    ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    exact ⟨fun ⟨hq, h0, _⟩ ↦ ⟨h0, hq⟩, fun ⟨h0, hq⟩ ↦ ⟨hq, h0, hq.trans_le hq1⟩⟩
  rw [hfun, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    hinter, setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul]

private lemma exists_actionLossRatio_level_witness {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (P : Bool → Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (𝒬 : Set (Measure Bool)) (E : Bool → ℕ → Bool → ℝ) (N : Bool → ℕ) (loss : Unit → Bool → ℝ),
      (∀ b, IsProbabilityMeasure (P b)) ∧
      (∀ Q ∈ 𝒬, IsProbabilityMeasure Q) ∧ (∀ θ, Measure.dirac θ ∈ 𝒬) ∧
      IsAdmissibleRegularizer 𝒬 1 ∧ IsRegularizer 𝒬 1 ∧
      (∀ b, IsTestMartingale (E b) ℱ (P b) ∧ IsEProcess (E b) ℱ (P b)) ∧
      IsStoppingTime ℱ (fun z ↦ (N z : WithTop ℕ)) ∧
      (∀ a θ, 0 ≤ loss a θ) ∧ (∀ a θ, loss a θ ≤ 1) ∧
      upperJointLIntegral P id 𝒬 (fun z ω ↦ ⨆ a : Unit,
        actionLossRatio 1 E (fun z' ↦ (N z' : WithTop ℕ))
          (fun a θ ↦ ENNReal.ofReal (loss a θ)) z a (id ω)) = ENNReal.ofReal (2 - ε) ∧
      ∫ z, (actionLossRatio 1 E (fun z' ↦ (N z' : WithTop ℕ))
        (fun a θ ↦ ENNReal.ofReal (loss a θ)) z () true).toReal ∂(P true) = 2 - ε := by
  let P : Bool → Measure Bool := fun _ ↦ decCoin ⟨ε, hε.1.le, hε.2.le⟩
  let 𝒬 : Set (Measure Bool) := {Q : Measure Bool | IsProbabilityMeasure Q}
  let E : Bool → ℕ → Bool → ℝ := fun θ ↦
    if θ then decTwoStep (fun b ↦ if b then ε⁻¹ else 0) else decTwoStep (fun _ ↦ 1)
  let N : Bool → ℕ := fun _ ↦ 1
  let τ : Bool → WithTop ℕ := fun z ↦ (N z : WithTop ℕ)
  let loss : Unit → Bool → ℝ := fun _ θ ↦ if θ then 1 else 0
  let L : Unit → Bool → ℝ≥0∞ := fun a θ ↦ ENNReal.ofReal (loss a θ)
  have hdirac : ∀ θ : Bool, Measure.dirac θ ∈ 𝒬 := fun _ ↦ inferInstance
  have hadm : IsAdmissibleRegularizer 𝒬 1 :=
    isAdmissibleRegularizer_const_one ⟨Measure.dirac true, inferInstance⟩ (fun _ hQ ↦ hQ)
  have hE : ∀ b, IsTestMartingale (E b) decRevealFiltration (P b) ∧
      IsEProcess (E b) decRevealFiltration (P b) := fun b ↦ by
    cases b with
    | false =>
      dsimp only [E, P]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hm := isTestMartingale_decTwoStep ⟨ε, hε.1.le, hε.2.le⟩ (fun _ ↦ zero_le_one) (by ring)
      exact ⟨hm, hm.isEProcess⟩
    | true =>
      dsimp only [E, P]; simp only [↓reduceIte]
      have hm := isTestMartingale_decTwoStep ⟨ε, hε.1.le, hε.2.le⟩
        (g := fun b' ↦ if b' then ε⁻¹ else 0) (fun b' ↦ by cases b' <;> simp [hε.1.le])
        (by dsimp; rw [mul_zero, add_zero, mul_inv_cancel₀ hε.1.ne'])
      exact ⟨hm, hm.isEProcess⟩
  have hcont_tt : ePossContour E τ true true = ε := by
    rw [ePossContour_apply, stoppedRegEProcess_one_left]
    have hst : {z' : Bool | τ z' ≠ ⊤}.indicator (stoppedValue (E true) τ) true = ε⁻¹ := by
      simp [τ, N, stoppedValue, E, decTwoStep]
    rw [hst, capInvContour_apply, ENNReal.ofReal_inv_of_pos hε.1, inv_inv,
      min_eq_right (ENNReal.ofReal_le_one.mpr hε.2.le), ENNReal.toReal_ofReal hε.1.le]
  have hcont_tf : ePossContour E τ false true = 1 := by
    rw [ePossContour_apply, stoppedRegEProcess_one_left]
    have hst : {z' : Bool | τ z' ≠ ⊤}.indicator (stoppedValue (E true) τ) false = 0 := by
      simp [τ, N, stoppedValue, E, decTwoStep]
    rw [hst, ENNReal.ofReal_zero, capInvContour_zero]
  have hrat_tt : actionLossRatio 1 E τ L true () true = ENNReal.ofReal ε⁻¹ := by
    rw [actionLossRatio_eq_div, show L () true = 1 by simp [L, loss], one_div,
      regIMActionRisk_one_left, unregIMActionRisk_apply,
      possChoquetLIntegral_bool_true_eq (by rw [hcont_tt]; exact hε.2.le) (by simp [L, loss])
        (by simp [L, loss]),
      hcont_tt, ENNReal.ofReal_inv_of_pos hε.1]
  have hrat_tf : actionLossRatio 1 E τ L false () true = 1 := by
    rw [actionLossRatio_eq_div, show L () true = 1 by simp [L, loss], regIMActionRisk_one_left,
      unregIMActionRisk_apply,
      possChoquetLIntegral_bool_true_eq (by rw [hcont_tf]) (by simp [L, loss]) (by simp [L, loss]),
      hcont_tf, ENNReal.ofReal_one, div_one]
  have hint_t : ∫⁻ b, actionLossRatio 1 E τ L b () true ∂(P true) = ENNReal.ofReal (2 - ε) := by
    dsimp only [P]
    rw [lintegral_decCoin, hrat_tt, hrat_tf, mul_one, ← ENNReal.ofReal_mul hε.1.le,
      mul_inv_cancel₀ hε.1.ne', ENNReal.ofReal_one]
    dsimp only; rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr hε.2.le)]
    congr 1; ring
  refine ⟨P, decRevealFiltration, 𝒬, E, N, loss, fun _ ↦ instIsProbabilityMeasureDecCoin _,
    fun _ hQ ↦ hQ, hdirac, hadm, hadm.isRegularizer, hE, isStoppingTime_const _ 1,
    fun _ θ ↦ by cases θ <;> norm_num [loss], fun _ θ ↦ by cases θ <;> norm_num [loss], ?_, ?_⟩
  · rw [upperJointLIntegral_vacuous measurable_id hdirac, iSup_bool_eq]
    have hunit : ∀ ω z, (⨆ a : Unit, actionLossRatio 1 E τ L z a (id ω)) =
        actionLossRatio 1 E τ L z () ω := fun _ _ ↦ ciSup_unique
    rw [lintegral_congr_ae (Eventually.of_forall (hunit true)),
      lintegral_congr_ae (Eventually.of_forall (hunit false))]
    have hfalse0 : ∫⁻ z : Bool, actionLossRatio 1 E τ L z () false ∂(P false) = 0 := by
      have h0 : (fun z : Bool ↦ actionLossRatio 1 E τ L z () false) = 0 := funext fun _ ↦ by
        simp [actionLossRatio_apply, L, loss]
      rw [h0]; exact lintegral_zero
    rw [hint_t, hfalse0, max_eq_left zero_le]
  · dsimp only [P]
    rw [integral_decCoin, hrat_tt, hrat_tf, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hε.1.le), mul_inv_cancel₀ hε.1.ne']
    ring

/-- **Fair-Coin Action-Loss Ratio Counterexample**: for a fair-coin test martingale, vacuous
prior, unit stopping time, and indicator loss, the expected action-loss ratio equals `3 / 2 > 1`. -/
theorem exists_fairCoin_counterexample_actionLossRatio :
    ∃ (P : Bool → Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (𝒬 : Set (Measure Bool)) (E : Bool → ℕ → Bool → ℝ) (N : Bool → ℕ) (loss : Unit → Bool → ℝ),
      (∀ b, IsProbabilityMeasure (P b)) ∧
      (∀ Q ∈ 𝒬, IsProbabilityMeasure Q) ∧ (∀ θ, Measure.dirac θ ∈ 𝒬) ∧
      IsAdmissibleRegularizer 𝒬 1 ∧ IsRegularizer 𝒬 1 ∧
      (∀ b, IsTestMartingale (E b) ℱ (P b) ∧ IsEProcess (E b) ℱ (P b)) ∧
      IsStoppingTime ℱ (fun z ↦ (N z : WithTop ℕ)) ∧
      (∀ a θ, 0 ≤ loss a θ) ∧ (∀ a θ, loss a θ ≤ 1) ∧
      upperJointLIntegral P id 𝒬 (fun z ω ↦ ⨆ a : Unit,
        actionLossRatio 1 E (fun z' ↦ (N z' : WithTop ℕ))
          (fun a θ ↦ ENNReal.ofReal (loss a θ)) z a (id ω)) = ENNReal.ofReal (3 / 2) ∧
      ∫ z, (actionLossRatio 1 E (fun z' ↦ (N z' : WithTop ℕ))
        (fun a θ ↦ ENNReal.ofReal (loss a θ)) z () true).toReal ∂(P true) = 3 / 2 ∧
      (1 : ℝ) < 3 / 2 := by
  obtain ⟨P, ℱ, 𝒬, E, N, loss, hP, hQ, hd, ha, hr, hE, hτ, h0, h1, hup, hre⟩ :=
    exists_actionLossRatio_level_witness (ε := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  refine ⟨P, ℱ, 𝒬, E, N, loss, hP, hQ, hd, ha, hr, hE, hτ, h0, h1, ?_, ?_, by norm_num⟩
  · simpa only [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] using hup
  · simpa only [show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num] using hre

/-- **Erratum A Sharpness Family (`2 - ε → 2`)**: the constant `2` in
`upperJointLIntegral_iSup_actionLossRatio_le_two` is sharp. -/
theorem exists_sharpness_family_actionLossRatio :
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (P : Bool → Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
        (𝒬 : Set (Measure Bool)) (E : Bool → ℕ → Bool → ℝ) (N : Bool → ℕ)
        (loss : Unit → Bool → ℝ),
        (∀ b, IsProbabilityMeasure (P b)) ∧
        (∀ Q ∈ 𝒬, IsProbabilityMeasure Q) ∧ (∀ θ, Measure.dirac θ ∈ 𝒬) ∧
        IsAdmissibleRegularizer 𝒬 1 ∧ IsRegularizer 𝒬 1 ∧
        (∀ b, IsTestMartingale (E b) ℱ (P b) ∧ IsEProcess (E b) ℱ (P b)) ∧
        IsStoppingTime ℱ (fun z ↦ (N z : WithTop ℕ)) ∧
        (∀ a θ, 0 ≤ loss a θ) ∧ (∀ a θ, loss a θ ≤ 1) ∧
        upperJointLIntegral P id 𝒬 (fun z ω ↦ ⨆ a : Unit,
          actionLossRatio 1 E (fun z' ↦ (N z' : WithTop ℕ))
            (fun a θ ↦ ENNReal.ofReal (loss a θ)) z a (id ω)) = ENNReal.ofReal (2 - ε) ∧
        ∫ z, (actionLossRatio 1 E (fun z' ↦ (N z' : WithTop ℕ))
          (fun a θ ↦ ENNReal.ofReal (loss a θ)) z () true).toReal ∂(P true) = 2 - ε) ∧
      ⨆ ε : Set.Ioo (0 : ℝ) 1, (2 - (ε : ℝ)) = 2 := by
  refine ⟨fun _ hε ↦ exists_actionLossRatio_level_witness hε, ?_⟩
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  refine le_antisymm (ciSup_le fun ε ↦ by linarith [ε.2.1])
    (le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
  have hle1 : min (δ / 2) (1 / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hsup := le_ciSup (f := fun ε : Set.Ioo (0 : ℝ) 1 ↦ 2 - (ε : ℝ))
    ⟨2, by rintro _ ⟨ε, rfl⟩; linarith [ε.2.1]⟩ ⟨min (δ / 2) (1 / 2), hle1⟩
  linarith [min_le_left (δ / 2) (1 / 2)]

/-- **Zero-Loss / Zero-Risk Unwrapped Product Degeneracy**: when `loss = 0`, the unwrapped product
event equals `Set.univ` and has upper joint probability `1 > α` for `α < 1`. -/
theorem upperJointProbReal_inv_mul_regIMActionRisk_zero_loss_eq_one
    {A S Ω Θ : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : Ω → Measure S) (hP : ∀ ω, IsProbabilityMeasure (P ω)) {f : Ω → Θ}
    {𝒬 : Set (Measure Θ)} (hne : 𝒬.Nonempty) (hsec : ∀ Q ∈ 𝒬, (pullbackPriors f Q).Nonempty)
    (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (aHat : S → A) (α : ℝ) :
    let L : A → Θ → ℝ≥0∞ := 0
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) ≤ L (aHat p.1) (f p.2)} =
      1 := by
  intro L
  have huniv : {p : S × Ω |
      (ENNReal.ofReal α)⁻¹ * regIMActionRisk ρ E τ L p.1 (aHat p.1) ≤ L (aHat p.1) (f p.2)} =
      Set.univ := by ext p; simp [L]
  rw [huniv, upperJointProbReal_apply, upperJointProb_apply]
  have hup : upperJointLIntegral P f 𝒬
      (fun z ω ↦ (Set.univ : Set (S × Ω)).indicator 1 (z, ω)) = 1 := by
    refine le_antisymm (upperJointProb_apply P f 𝒬 Set.univ ▸ upperJointProb_le_one hP f 𝒬 _) ?_
    obtain ⟨Q, hQ⟩ := hne; obtain ⟨R, hR⟩ := hsec Q hQ; have := (mem_pullbackPriors_iff.mp hR).1
    have hint1 :
        (∫⁻ ω, (∫⁻ z, (Set.univ : Set (S × Ω)).indicator 1 (z, ω) ∂(P ω)) ∂R) = 1 := by simp
    exact hint1 ▸ le_upperJointLIntegral_of_mem (P := P) hQ hR _
  rw [hup, ENNReal.toReal_one]

end ActionLossRatioCounterexamples


end Papers.arxiv_2410_01427
