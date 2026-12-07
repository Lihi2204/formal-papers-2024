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

/-!
# Regularized E-Possibilistic Inferential Models, Anytime Validity, and Probing Safety

Unregularized and regularized e-possibilistic inferential models (`ePossUpperProb`,
`ePossLowerProb`, `regEPossUpperProb`, `regEPossLowerProb`), stopping-nuisance contour domination,
contour normalization dichotomy, strong anytime validity, uniform post-hoc probing safety, and
likelihood-principle invariance (`arXiv:2410.01427v4`).

## Main declarations

- `Papers.arxiv_2410_01427.ePossUpperProb`, `Papers.arxiv_2410_01427.ePossLowerProb`,
  `Papers.arxiv_2410_01427.regEPossUpperProb`, `Papers.arxiv_2410_01427.regEPossLowerProb`,
  `Papers.arxiv_2410_01427.iSup_stoppingTime_measureReal_le_ePossContour`,
  `Papers.arxiv_2410_01427.not_isNormalPossibilityContour_regEPossContour_iff`,
  `Papers.arxiv_2410_01427.isNormalPossibilityContour_regEPossContour_iff`.
- `Papers.arxiv_2410_01427.iSup_measureReal_ePossUpperProb_le`,
  `Papers.arxiv_2410_01427.iSup_measureReal_one_sub_le_ePossLowerProb`,
  `Papers.arxiv_2410_01427.iSup_measureReal_ePossContour_le`,
  `Papers.arxiv_2410_01427.exists_mem_ePossUpperProb_le_iff`,
  `Papers.arxiv_2410_01427.iSup_measureReal_exists_ePossUpperProb_le`.
- `Papers.arxiv_2410_01427.exists_mem_regEPossUpperProb_le_iff`,
  `Papers.arxiv_2410_01427.upperJointProbReal_vacuous_regEPossContour`,
  `Papers.arxiv_2410_01427.upperJointProbReal_exists_regEPossUpperProb_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_mem_and_regEPossUpperProb_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_mem_and_regEPossUpperProb_le_min`,
  `Papers.arxiv_2410_01427.upperJointProbReal_notMem_and_one_sub_le_regEPossLowerProb`,
  `Papers.arxiv_2410_01427.regEPoss_eq_of_proportional_likelihood`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v4`):
- `\label{SS:ims}`, `\eqref{eq:valid.vac}`, `\eqref{eq:strong.valid.vac}`,
  `\eqref{eq:uniform.valid.vac}`, `\eqref{eq:equivalence}`,
  `\label{re:typically}`: `ePossUpperProb`, `ePossLowerProb`,
  `iSup_stoppingTime_measureReal_le_ePossContour`,
  `not_isNormalPossibilityContour_regEPossContour_iff`, `iSup_measureReal_ePossUpperProb_le`,
  `iSup_measureReal_ePossContour_le`, `iSup_measureReal_exists_ePossUpperProb_le`.
- `\label{SS:euq.properties}`, `\eqref{eq:strong.valid}`, `\label{re:betting}`: `regEPossUpperProb`,
  `regEPossLowerProb`,
  `upperJointProbReal_exists_regEPossUpperProb_le`,
  `upperJointProbReal_mem_and_regEPossUpperProb_le`, `regEPoss_eq_of_proportional_likelihood`.

## Formalization Notes

See `Papers/arxiv_2410_01427/README.md` (`## Formalization Notes`, Remark 6) for the infimum vs.
pointwise formulation of contour normalization on infinite parameter spaces.
-/

public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

/-! ### 1. E-possibilistic IM capacities, nuisance-stopping domination, and normalization -/

section CapacitiesAndNormalization
variable {Θ S : Type*}

/-- **Unregularized e-possibilistic upper probability** `possUpperProb (ePossContour E τ z) H`. -/
noncomputable def ePossUpperProb (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) (H : Set Θ) : ℝ :=
  possUpperProb (ePossContour E τ z) H
/-- Unfolded function-level definition of `ePossUpperProb E τ z`. -/
theorem ePossUpperProb_def (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) :
    ePossUpperProb E τ z = possUpperProb (ePossContour E τ z) := by rfl
/-- Evaluation formula `ePossUpperProb E τ z H = possUpperProb (ePossContour E τ z) H`. -/
@[simp, grind =] theorem ePossUpperProb_apply (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S)
    (H : Set Θ) : ePossUpperProb E τ z H = possUpperProb (ePossContour E τ z) H := by rfl
/-- **Unregularized e-possibilistic lower probability** `possLowerProb (ePossContour E τ z) H`. -/
noncomputable def ePossLowerProb (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) (H : Set Θ) : ℝ :=
  possLowerProb (ePossContour E τ z) H
/-- Unfolded function-level definition of `ePossLowerProb E τ z`. -/
theorem ePossLowerProb_def (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) :
    ePossLowerProb E τ z = possLowerProb (ePossContour E τ z) := by rfl
/-- Evaluation formula `ePossLowerProb E τ z H = possLowerProb (ePossContour E τ z) H`. -/
@[simp, grind =] theorem ePossLowerProb_apply (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S)
    (H : Set Θ) : ePossLowerProb E τ z H = possLowerProb (ePossContour E τ z) H := by rfl
/-- **Regularized e-possibilistic upper probability**
`possUpperProb (regEPossContour ρ E τ z) H`. -/
noncomputable def regEPossUpperProb (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (z : S) (H : Set Θ) : ℝ := possUpperProb (regEPossContour ρ E τ z) H
/-- Unfolded function-level definition of `regEPossUpperProb ρ E τ z`. -/
theorem regEPossUpperProb_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) :
    regEPossUpperProb ρ E τ z = possUpperProb (regEPossContour ρ E τ z) := by rfl
/-- Evaluation formula `regEPossUpperProb ρ E τ z H = possUpperProb (regEPossContour ρ E τ z) H`.
-/
@[simp, grind =] theorem regEPossUpperProb_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (H : Set Θ) :
    regEPossUpperProb ρ E τ z H = possUpperProb (regEPossContour ρ E τ z) H := by rfl
/-- **Regularized e-possibilistic lower probability**
`possLowerProb (regEPossContour ρ E τ z) H`. -/
noncomputable def regEPossLowerProb (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (z : S) (H : Set Θ) : ℝ := possLowerProb (regEPossContour ρ E τ z) H
/-- Unfolded function-level definition of `regEPossLowerProb ρ E τ z`. -/
theorem regEPossLowerProb_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) :
    regEPossLowerProb ρ E τ z = possLowerProb (regEPossContour ρ E τ z) := by rfl
/-- Evaluation formula `regEPossLowerProb ρ E τ z H = possLowerProb (regEPossContour ρ E τ z) H`.
-/
@[simp, grind =] theorem regEPossLowerProb_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (H : Set Θ) :
    regEPossLowerProb ρ E τ z H = possLowerProb (regEPossContour ρ E τ z) H := by rfl

/-- At `ρ = 1`, `regEPossUpperProb 1 E τ` equals `ePossUpperProb E τ`. -/
theorem regEPossUpperProb_one_left (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) :
    regEPossUpperProb 1 E τ = ePossUpperProb E τ := by
  ext z H; rw [regEPossUpperProb_apply, ePossUpperProb_apply, regEPossContour_one_left]
/-- At `ρ = 1`, `regEPossLowerProb 1 E τ` equals `ePossLowerProb E τ`. -/
theorem regEPossLowerProb_one_left (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) :
    regEPossLowerProb 1 E τ = ePossLowerProb E τ := by
  ext z H; rw [regEPossLowerProb_apply, ePossLowerProb_apply, regEPossContour_one_left]
/-- Complement conjugacy `regEPossLowerProb ρ E τ z H = 1 - regEPossUpperProb ρ E τ z Hᶜ`. -/
theorem regEPossLowerProb_eq_one_sub_compl (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (H : Set Θ) :
    regEPossLowerProb ρ E τ z H = 1 - regEPossUpperProb ρ E τ z Hᶜ :=
  possLowerProb_eq_one_sub_possUpperProb_compl (regEPossContour ρ E τ z) H
/-- Complement conjugacy `ePossLowerProb E τ z H = 1 - ePossUpperProb E τ z Hᶜ`. -/
theorem ePossLowerProb_eq_one_sub_compl (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S)
    (H : Set Θ) : ePossLowerProb E τ z H = 1 - ePossUpperProb E τ z Hᶜ :=
  possLowerProb_eq_one_sub_possUpperProb_compl (ePossContour E τ z) H
/-- Strict contour-superlevel set `{θ | α < regEPossContour ρ E τ z θ}` equals
`strictRegConfidenceRegion ρ E τ α z`. -/
theorem setOf_lt_regEPossContour_eq_strictRegConfidenceRegion (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (α : ℝ) (z : S) :
    {θ | α < regEPossContour ρ E τ z θ} = strictRegConfidenceRegion ρ E τ α z := by
  ext θ; rw [mem_ofPred_eq, mem_strictRegConfidenceRegion_iff]
/-- Sublevel characterization of `regEPossUpperProb` for `α ∈ [0, 1)`. -/
theorem regEPossUpperProb_le_iff_of_lt_one (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (H : Set Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    regEPossUpperProb ρ E τ z H ≤ α ↔
      ∀ θ ∈ H, (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess ρ E τ z θ := by
  rw [regEPossUpperProb_apply,
    possUpperProb_le_iff (isSubPossibilityContour_regEPossContour ρ E τ z) hα0]
  refine forall₂_congr fun θ _ ↦ ?_
  rw [regEPossContour_apply, capInvContour_le_iff_of_lt_one hα0 hα1]

/-- Infimum equivalence `regEPossUpperProb ρ E τ z H ≤ α ↔ (ENNReal.ofReal α)⁻¹ ≤ ⨅ θ ∈ H, ...`
for `α ∈ [0, 1)` (`imeval.tex` line 783). -/
theorem regEPossUpperProb_le_iff_le_biInf (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (H : Set Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    regEPossUpperProb ρ E τ z H ≤ α ↔
      (ENNReal.ofReal α)⁻¹ ≤ ⨅ θ ∈ H, stoppedRegEProcess ρ E τ z θ := by
  rw [regEPossUpperProb_le_iff_of_lt_one ρ E τ z H hα0 hα1, le_iInf₂_iff]

/-- Unregularized infimum equivalence `ePossUpperProb E τ z H ≤ α ↔ (ENNReal.ofReal α)⁻¹ ≤ ⨅ θ ∈ H,
...` for `α ∈ [0, 1)` (`imeval.tex` line 783). -/
theorem ePossUpperProb_le_iff_le_biInf (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S)
    (H : Set Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ePossUpperProb E τ z H ≤ α ↔
      (ENNReal.ofReal α)⁻¹ ≤ ⨅ θ ∈ H, stoppedRegEProcess 1 E τ z θ := by
  rw [← regEPossUpperProb_one_left, regEPossUpperProb_le_iff_le_biInf 1 E τ z H hα0 hα1]

/-- **Sub-normal failure characterization**: on nonempty `Θ`, `regEPossContour ρ E τ z` fails to be
a normalized possibility contour iff `1 < ⨅ θ : Θ, stoppedRegEProcess ρ E τ z θ`. -/
theorem not_isNormalPossibilityContour_regEPossContour_iff [Nonempty Θ] (ρ : Θ → ℝ≥0∞)
    (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) :
    ¬ IsNormalPossibilityContour (regEPossContour ρ E τ z) ↔
      1 < ⨅ θ : Θ, stoppedRegEProcess ρ E τ z θ := by
  rw [not_isNormalPossibilityContour_iff_sSup_lt_one
    (isSubPossibilityContour_regEPossContour ρ E τ z)]
  refine ⟨fun hsup ↦ ?_, fun hinf ↦ ?_⟩
  · rw [← possUpperProb_univ] at hsup
    let α : ℝ := max 0 (possUpperProb (regEPossContour ρ E τ z) univ)
    have hα1 : α < 1 := max_lt zero_lt_one hsup
    have hle := (regEPossUpperProb_le_iff_of_lt_one ρ E τ z univ (le_max_left _ _) hα1).mp
      (le_max_right _ _)
    exact ((inv_one (G := ℝ≥0∞)) ▸ ENNReal.inv_strictAnti (ENNReal.ofReal_lt_one.mpr hα1)).trans_le
      (le_iInf fun θ ↦ hle θ (mem_univ θ))
  · let c : ℝ≥0∞ := min 2 (⨅ θ : Θ, stoppedRegEProcess ρ E τ z θ)
    have h1c : 1 < c := lt_min (by norm_num) hinf
    let α : ℝ := c⁻¹.toReal
    have hα_eq : ENNReal.ofReal α = c⁻¹ :=
      ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (lt_trans zero_lt_one h1c).ne')
    have hα1 : α < 1 := ENNReal.ofReal_lt_one.mp (hα_eq.trans_lt (ENNReal.inv_lt_one.mpr h1c))
    have hupper : regEPossUpperProb ρ E τ z univ ≤ α :=
      (regEPossUpperProb_le_iff_of_lt_one _ _ _ _ _ ENNReal.toReal_nonneg hα1).mpr fun θ _ ↦ by
        rw [hα_eq, inv_inv]; exact (min_le_right _ _).trans (iInf_le _ θ)
    rw [regEPossUpperProb_apply, possUpperProb_univ] at hupper; exact hupper.trans_lt hα1

/-- **Possibility contour normalization characterization**: on nonempty `Θ`,
`regEPossContour ρ E τ z` is a normalized possibility contour iff
`⨅ θ : Θ, stoppedRegEProcess ρ E τ z θ ≤ 1`. -/
theorem isNormalPossibilityContour_regEPossContour_iff [Nonempty Θ] (ρ : Θ → ℝ≥0∞)
    (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) :
    IsNormalPossibilityContour (regEPossContour ρ E τ z) ↔
      ⨅ θ : Θ, stoppedRegEProcess ρ E τ z θ ≤ 1 := by
  rw [← not_iff_not, not_isNormalPossibilityContour_regEPossContour_iff, not_le]

/-- On a nonempty finite parameter space `Θ`, `regEPossContour ρ E τ z` fails to be normalized iff
`1 < stoppedRegEProcess ρ E τ z θ` for every `θ : Θ` (`imeval.tex` Remark 6). -/
theorem not_isNormalPossibilityContour_regEPossContour_iff_forall_gt_one [Finite Θ] [Nonempty Θ]
    (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) :
    ¬ IsNormalPossibilityContour (regEPossContour ρ E τ z) ↔
      ∀ θ : Θ, 1 < stoppedRegEProcess ρ E τ z θ := by
  rw [not_isNormalPossibilityContour_regEPossContour_iff]
  obtain ⟨θ_min, hmin⟩ := Finite.exists_min (fun θ : Θ ↦ stoppedRegEProcess ρ E τ z θ)
  have hinf_eq : (⨅ θ : Θ, stoppedRegEProcess ρ E τ z θ) = stoppedRegEProcess ρ E τ z θ_min :=
    le_antisymm (iInf_le _ θ_min) (le_iInf hmin)
  rw [hinf_eq]
  exact ⟨fun h θ ↦ h.trans_le (hmin θ), fun h ↦ h θ_min⟩

/-- **Stopping-time nuisance contour domination**: for any sample `z₀`, stopping time `τ₀`, and
parameter `θ`, the supremum over all `ℱ`-stopping times `τ` and fiber indices `ω` with `f ω = θ`
of `(P ω).real {z | stoppedRegEProcess 1 E τ₀ z₀ θ ≤ stoppedRegEProcess 1 E τ.1 z θ}` is at most
`ePossContour E τ₀ z₀ θ`. -/
theorem iSup_stoppingTime_measureReal_le_ePossContour [mS : MeasurableSpace S]
    {ℱ : Filtration ℕ mS} {Ω : Type*} {P : Ω → Measure S} {f : Ω → Θ}
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) (τ₀ : S → WithTop ℕ) (z₀ : S) (θ : Θ) :
    (⨆ (τ : {τ : S → WithTop ℕ // IsStoppingTime ℱ τ}) (ω : {ω : Ω // f ω = θ}),
      (P ω.1).real {z | stoppedRegEProcess 1 E τ₀ z₀ θ ≤ stoppedRegEProcess 1 E τ.1 z θ}) ≤
      ePossContour E τ₀ z₀ θ := by
  let e₀ : ℝ≥0∞ := stoppedRegEProcess 1 E τ₀ z₀ θ
  rcases isEmpty_or_nonempty {τ : S → WithTop ℕ // IsStoppingTime ℱ τ} with _ | _
  · simp
  · refine ciSup_le fun τ ↦ ?_
    rcases isEmpty_or_nonempty {ω : Ω // f ω = θ} with _ | _
    · simp
    · refine ciSup_le fun ω ↦ ?_
      have hvar := (hE ω.1).isEVariable_stoppedValue_indicator τ.2
      rw [ω.2] at hvar; have := hP ω.1; rw [ePossContour_apply]
      rcases le_or_gt e₀ 1 with he₀ | he₀
      · rw [capInvContour_eq_one_iff.mpr he₀]; exact measureReal_le_one
      · rcases eq_or_ne e₀ ⊤ with htop | hne_top
        · have hemp : {z : S | e₀ ≤ stoppedRegEProcess 1 E τ.1 z θ} = ∅ := by
            ext z; simp only [mem_ofPred_eq, htop, top_le_iff, mem_empty_iff_false, iff_false]
            rw [stoppedRegEProcess_one_left]; exact ENNReal.ofReal_ne_top
          change (P ω.1).real {z : S | e₀ ≤ stoppedRegEProcess 1 E τ.1 z θ} ≤ capInvContour e₀
          rw [hemp, measureReal_empty]; exact capInvContour_nonneg _
        · have he₀_pos : 0 < e₀.toReal := ENNReal.toReal_pos (zero_lt_one.trans he₀).ne' hne_top
          have hsub : {z : S | e₀ ≤ stoppedRegEProcess 1 E τ.1 z θ} ⊆
              {z : S | e₀.toReal ≤ {z' | τ.1 z' ≠ ⊤}.indicator (stoppedValue (E θ) τ.1) z} := by
            intro z hz; simp only [mem_ofPred_eq, stoppedRegEProcess_one_left] at hz ⊢
            rw [← ENNReal.ofReal_toReal hne_top] at hz
            have hnn : 0 ≤ {z' | τ.1 z' ≠ ⊤}.indicator (stoppedValue (E θ) τ.1) z := by
              by_contra hlt; push Not at hlt; rw [ENNReal.ofReal_of_nonpos hlt.le] at hz
              exact (ENNReal.ofReal_pos.mpr he₀_pos).not_ge hz
            exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hz
          have hcap : capInvContour e₀ = 1 / e₀.toReal := by
            rw [capInvContour_apply, min_eq_right (ENNReal.inv_le_one.mpr he₀.le),
              ENNReal.toReal_inv, one_div]
          exact hcap ▸ (measureReal_mono hsub).trans (hvar.measureReal_ge_le he₀_pos)

end CapacitiesAndNormalization

/-! ### 2. Anytime validity, post-hoc probing safety, and likelihood-principle invariance -/

section AnytimeValidity

section PathwiseProbing
variable {Θ S : Type*}

/-- **Pathwise equivalence for uniform post-hoc probing** (unregularized):
`(∃ H : Set Θ, θ ∈ H ∧ ePossUpperProb E τ z H ≤ α) ↔ ePossContour E τ z θ ≤ α`. -/
theorem exists_mem_ePossUpperProb_le_iff (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S)
    (θ : Θ) (α : ℝ) :
    (∃ H : Set Θ, θ ∈ H ∧ ePossUpperProb E τ z H ≤ α) ↔ ePossContour E τ z θ ≤ α :=
  ⟨fun ⟨_, hmem, hle⟩ ↦
    (le_possUpperProb_of_mem (isSubPossibilityContour_ePossContour E τ z) hmem).trans hle,
    fun hle ↦ ⟨{θ}, mem_singleton θ, by simpa [ePossUpperProb_apply] using hle⟩⟩
/-- **Pathwise equivalence for uniform post-hoc probing** (regularized):
`(∃ H : Set Θ, θ ∈ H ∧ regEPossUpperProb ρ E τ z H ≤ α) ↔ regEPossContour ρ E τ z θ ≤ α`. -/
theorem exists_mem_regEPossUpperProb_le_iff (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (θ : Θ) (α : ℝ) :
    (∃ H : Set Θ, θ ∈ H ∧ regEPossUpperProb ρ E τ z H ≤ α) ↔ regEPossContour ρ E τ z θ ≤ α :=
  ⟨fun ⟨_, hmem, hle⟩ ↦
    (le_possUpperProb_of_mem (isSubPossibilityContour_regEPossContour ρ E τ z) hmem).trans hle,
    fun hle ↦ ⟨{θ}, mem_singleton θ, by simpa [regEPossUpperProb_apply] using hle⟩⟩
end PathwiseProbing

section UnregularizedValidity
variable {S Ω Θ : Type*} [mS : MeasurableSpace S] {ℱ : Filtration ℕ mS}
  {P : Ω → Measure S} {f : Ω → Θ}

private lemma biSup_le_of_nonneg_im {ι : Type*} {s : Set ι} {g : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ i ∈ s, g i ≤ c) : (⨆ i ∈ s, g i) ≤ c := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [hc]
  · refine ciSup_le fun i ↦ ?_
    by_cases hi : i ∈ s
    · simp only [ciSup_pos hi]; exact hle i hi
    · simp [hi, hc]

/-- **Anytime validity of unregularized e-possibilistic upper probability**: for every assertion
`H : Set Θ`, every `ℱ`-stopping time `τ`, and all `α ∈ Set.Icc (0 : ℝ) 1`,
`⨆ ω ∈ {ω | f ω ∈ H}, (P ω).real {z | ePossUpperProb E τ z H ≤ α} ≤ α`. -/
theorem iSup_measureReal_ePossUpperProb_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (H : Set Θ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (⨆ ω ∈ {ω | f ω ∈ H}, (P ω).real {z | ePossUpperProb E τ z H ≤ α}) ≤ α := by
  refine biSup_le_of_nonneg_im hα.1 fun ω hω ↦ ?_
  have := hP ω
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · exact measureReal_le_one
  · have hsub : {z : S | ePossUpperProb E τ z H ≤ α} ⊆
        {z : S | (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess 1 E τ z (f ω)} := fun z hz ↦ by
      rw [mem_ofPred_eq, ← regEPossUpperProb_one_left E τ,
        regEPossUpperProb_le_iff_of_lt_one _ _ _ _ _ hα.1 hα1] at hz; exact hz (f ω) hω
    rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
    · have hemp : {z : S | (ENNReal.ofReal (0 : ℝ))⁻¹ ≤ stoppedRegEProcess 1 E τ z (f ω)} = ∅ := by
        ext z; simp only [mem_ofPred_eq, ENNReal.ofReal_zero, ENNReal.inv_zero, top_le_iff,
          stoppedRegEProcess_one_left, mem_empty_iff_false, iff_false]; exact ENNReal.ofReal_ne_top
      exact (measureReal_mono hsub (by simp)).trans (by rw [hemp, measureReal_empty])
    · have hvar := (hE ω).isEVariable_stoppedValue_indicator hτ
      have hsub' : {z : S | (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess 1 E τ z (f ω)} ⊆
          {z : S | 1 / α ≤ {z' | τ z' ≠ ⊤}.indicator (stoppedValue (E (f ω)) τ) z} := fun z hz ↦ by
        simp only [mem_ofPred_eq, stoppedRegEProcess_one_left] at hz ⊢
        rw [← ENNReal.ofReal_inv_of_pos hα_pos, ← one_div] at hz
        have hnn : 0 ≤ {z' | τ z' ≠ ⊤}.indicator (stoppedValue (E (f ω)) τ) z := by
          by_contra hlt; push Not at hlt; rw [ENNReal.ofReal_of_nonpos hlt.le] at hz
          exact (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hα_pos)).not_ge hz
        exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hz
      exact (measureReal_mono (hsub.trans hsub')).trans (hvar.measureReal_one_div_le hα_pos)

/-- **Dual no-false-confidence bound** for unregularized e-possibilistic lower probability: for
every `H : Set Θ`, `ℱ`-stopping time `τ`, and `α ∈ Set.Icc (0 : ℝ) 1`,
`⨆ ω ∈ {ω | f ω ∉ H}, (P ω).real {z | 1 - α ≤ ePossLowerProb E τ z H} ≤ α`. -/
theorem iSup_measureReal_one_sub_le_ePossLowerProb (hP : ∀ ω, IsProbabilityMeasure (P ω))
    {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) (H : Set Θ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (⨆ ω ∈ {ω | f ω ∉ H}, (P ω).real {z | 1 - α ≤ ePossLowerProb E τ z H}) ≤ α := by
  have heq : ∀ z, (1 - α ≤ ePossLowerProb E τ z H) ↔ ePossUpperProb E τ z Hᶜ ≤ α := fun z ↦ by
    rw [ePossLowerProb_eq_one_sub_compl]; constructor <;> intro h <;> linarith
  simp_rw [heq]; exact iSup_measureReal_ePossUpperProb_le hP hE hτ Hᶜ hα

/-- **Strong anytime validity of unregularized e-possibilistic contours**: for all
`α ∈ Set.Icc (0 : ℝ) 1`, `⨆ ω : Ω, (P ω).real {z | ePossContour E τ z (f ω) ≤ α} ≤ α`. -/
theorem iSup_measureReal_ePossContour_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (⨆ ω : Ω, (P ω).real {z | ePossContour E τ z (f ω) ≤ α}) ≤ α := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · simp [hα.1]
  · refine ciSup_le fun ω ↦ ?_
    have hspec := iSup_measureReal_ePossUpperProb_le hP hE hτ {f ω} hα
    have hω_mem : ω ∈ {ω' : Ω | f ω' ∈ ({f ω} : Set Θ)} := rfl
    have hbdd : BddAbove (range fun ω' ↦
        ⨆ (h' : ω' ∈ {ω'' : Ω | f ω'' ∈ ({f ω} : Set Θ)}),
          (P ω').real {z | ePossUpperProb E τ z {f ω} ≤ α}) := by
      refine ⟨1, ?_⟩; rintro _ ⟨ω', rfl⟩; dsimp only
      by_cases h' : ω' ∈ {ω'' : Ω | f ω'' ∈ ({f ω} : Set Θ)}
      · have := hP ω'; rw [ciSup_pos h']; exact measureReal_le_one
      · rw [ciSup_neg h']; norm_num
    have hpos : (P ω).real {z | ePossUpperProb E τ z {f ω} ≤ α} =
        ⨆ (h' : ω ∈ {ω'' : Ω | f ω'' ∈ ({f ω} : Set Θ)}),
          (P ω).real {z | ePossUpperProb E τ z {f ω} ≤ α} :=
      (ciSup_pos (f := fun _ : ω ∈ {ω'' : Ω | f ω'' ∈ ({f ω} : Set Θ)} ↦
        (P ω).real {z | ePossUpperProb E τ z {f ω} ≤ α}) hω_mem).symm
    simpa [ePossUpperProb_apply, possUpperProb_singleton] using
      (hpos.trans_le (le_ciSup hbdd ω)).trans hspec

/-- **Uniform-in-hypotheses anytime validity** (unregularized): for all `α ∈ Set.Icc (0 : ℝ) 1`,
`⨆ ω : Ω, (P ω).real {z | ∃ H : Set Θ, f ω ∈ H ∧ ePossUpperProb E τ z H ≤ α} ≤ α`. -/
theorem iSup_measureReal_exists_ePossUpperProb_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (⨆ ω : Ω, (P ω).real {z | ∃ H : Set Θ, f ω ∈ H ∧ ePossUpperProb E τ z H ≤ α}) ≤ α := by
  simp_rw [exists_mem_ePossUpperProb_le_iff]; exact iSup_measureReal_ePossContour_le hP hE hτ hα

section JointRegularized
variable [MeasurableSpace Ω] [MeasurableSpace Θ] {𝒬 : Set (Measure Θ)}

/-- **Vacuous-prior specialization of regularized contour validity**: when `ρ = 1`, `𝒬` contains
all point masses `Measure.dirac (f ω)`, and `E (f ω)` is `ℱ`-strongly adapted, the induced upper
joint probability `{p | regEPossContour 1 E τ p.1 (f p.2) ≤ α}` equals the frequentist supremum
`⨆ ω, (P ω).real {z | ePossContour E τ z (f ω) ≤ α}`. -/
theorem upperJointProbReal_vacuous_regEPossContour [MeasurableSingletonClass Ω]
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f)
    (hvac : ∀ ω : Ω, Measure.dirac (f ω) ∈ 𝒬) {E : Θ → ℕ → S → ℝ}
    (hadp : ∀ ω : Ω, StronglyAdapted ℱ (E (f ω))) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (α : ℝ) :
    upperJointProbReal P f 𝒬 {p | regEPossContour 1 E τ p.1 (f p.2) ≤ α} =
      ⨆ ω : Ω, (P ω).real {z | ePossContour E τ z (f ω) ≤ α} := by
  simp_rw [regEPossContour_one_left]
  rw [upperJointProbReal_apply, upperJointProb_apply, upperJointLIntegral_vacuous hf hvac]
  have hterm : ∀ ω : Ω, (∫⁻ z : S,
      ({p : S × Ω | ePossContour E τ p.1 (f p.2) ≤ α}).indicator (1 : S × Ω → ℝ≥0∞) (z, ω)
        ∂(P ω)) = ENNReal.ofReal ((P ω).real {z : S | ePossContour E τ z (f ω) ≤ α}) := fun ω ↦ by
    have := hP ω
    have hfun : (fun z : S ↦ ePossContour E τ z (f ω)) =
        capInvContour ∘ fun z ↦ stoppedRegEProcess 1 E τ z (f ω) :=
      funext fun z ↦ by rw [ePossContour_apply, comp_apply]
    have hmeas : MeasurableSet {z : S | ePossContour E τ z (f ω) ≤ α} :=
      measurableSet_le (hfun ▸ measurable_capInvContour.comp
        (measurable_stoppedRegEProcess_right 1 (hadp ω) hτ)) measurable_const
    have hind : (fun z : S ↦
        ({p : S × Ω | ePossContour E τ p.1 (f p.2) ≤ α}).indicator (1 : S × Ω → ℝ≥0∞) (z, ω)) =
        ({z : S | ePossContour E τ z (f ω) ≤ α}).indicator (1 : S → ℝ≥0∞) := by
      ext z; by_cases hz : ePossContour E τ z (f ω) ≤ α
      · rw [indicator_of_mem (show (z, ω) ∈ {p : S × Ω | ePossContour E τ p.1 (f p.2) ≤ α} from hz),
          indicator_of_mem (show z ∈ {z : S | ePossContour E τ z (f ω) ≤ α} from hz)]; rfl
      · rw [indicator_of_notMem
            (show (z, ω) ∉ {p : S × Ω | ePossContour E τ p.1 (f p.2) ≤ α} from hz),
          indicator_of_notMem (show z ∉ {z : S | ePossContour E τ z (f ω) ≤ α} from hz)]
    rw [hind, lintegral_indicator_one hmeas, ofReal_measureReal (measure_ne_top (P ω) _)]
  simp_rw [hterm]
  rcases isEmpty_or_nonempty Ω with _ | _
  · simp
  · have hbdd : BddAbove (range fun ω : Ω ↦ (P ω).real {z : S | ePossContour E τ z (f ω) ≤ α}) :=
      ⟨1, by rintro _ ⟨ω, rfl⟩; have := hP ω; exact measureReal_le_one⟩
    refine le_antisymm
      (ENNReal.toReal_le_of_le_ofReal (Real.iSup_nonneg fun _ ↦ measureReal_nonneg)
        (iSup_le fun ω ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd ω))) (ciSup_le fun ω ↦ ?_)
    have htop : (⨆ ω' : Ω, ENNReal.ofReal ((P ω').real {z : S | ePossContour E τ z (f ω') ≤ α})) ≠
        ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun ω' ↦ by
          have := hP ω'; exact (ENNReal.ofReal_le_ofReal measureReal_le_one).trans_eq
            ENNReal.ofReal_one)
    exact (ENNReal.toReal_ofReal measureReal_nonneg).symm.trans_le
      (ENNReal.toReal_mono htop (le_iSup (fun ω' : Ω ↦
        ENNReal.ofReal ((P ω').real {z : S | ePossContour E τ z (f ω') ≤ α})) ω))

/-- **Uniform-in-hypotheses anytime validity** (regularized): for all `α ∈ Set.Icc (0 : ℝ) 1`,
`upperJointProbReal P f 𝒬 {p | ∃ H : Set Θ, f p.2 ∈ H ∧ regEPossUpperProb ρ E τ p.1 H ≤ α} ≤ α`. -/
theorem upperJointProbReal_exists_regEPossUpperProb_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬
      {p | ∃ H : Set Θ, f p.2 ∈ H ∧ regEPossUpperProb ρ E τ p.1 H ≤ α} ≤ α := by
  have heq : {p : S × Ω | ∃ H : Set Θ, f p.2 ∈ H ∧ regEPossUpperProb ρ E τ p.1 H ≤ α} =
      {p : S × Ω | regEPossContour ρ E τ p.1 (f p.2) ≤ α} := by
    ext p; exact exists_mem_regEPossUpperProb_le_iff ρ E τ p.1 (f p.2) α
  exact heq ▸ upperJointProbReal_regEPossContour_le hP hf hρ hE hτ hα

/-- **Fixed-hypothesis joint anytime validity** (regularized): for every `H : Set Θ` and
`α ∈ Set.Icc (0 : ℝ) 1`,
`upperJointProbReal P f 𝒬 {p | f p.2 ∈ H ∧ regEPossUpperProb ρ E τ p.1 H ≤ α} ≤ α`. -/
theorem upperJointProbReal_mem_and_regEPossUpperProb_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (H : Set Θ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬 {p | f p.2 ∈ H ∧ regEPossUpperProb ρ E τ p.1 H ≤ α} ≤ α := by
  have hsub : {p : S × Ω | f p.2 ∈ H ∧ regEPossUpperProb ρ E τ p.1 H ≤ α} ⊆
      {p : S × Ω | ∃ H' : Set Θ, f p.2 ∈ H' ∧ regEPossUpperProb ρ E τ p.1 H' ≤ α} :=
    fun _ hp ↦ ⟨H, hp.1, hp.2⟩
  exact (upperJointProbReal_mono_set hP hsub).trans
    (upperJointProbReal_exists_regEPossUpperProb_le hP hf hρ hE hτ hα)

/-- **Sharpened prior-plausibility bound** for regularized e-possibilistic upper probabilities on
measurable assertions `H`. -/
theorem upperJointProbReal_mem_and_regEPossUpperProb_le_min (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) (hne : 𝒬.Nonempty) (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {H : Set Θ} (hH : MeasurableSet H) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬 {p | f p.2 ∈ H ∧ regEPossUpperProb ρ E τ p.1 H ≤ α} ≤
      min α (upperProb 𝒬 H) := by
  refine le_min (upperJointProbReal_mem_and_regEPossUpperProb_le hP hf hρ hE hτ H hα) ?_
  have hsub : {p : S × Ω | f p.2 ∈ H ∧ regEPossUpperProb ρ E τ p.1 H ≤ α} ⊆
      {p : S × Ω | f p.2 ∈ H} := fun _ hp ↦ hp.1
  exact (upperJointProbReal_mono_set hP hsub).trans
    (upperJointProbReal_preimage_le_upperProb hP hf hne hQprob hH)

/-- **Regularized lower-probability false-confidence bound**: for every `H : Set Θ` and
`α ∈ Set.Icc (0 : ℝ) 1`,
`upperJointProbReal P f 𝒬 {p | f p.2 ∉ H ∧ 1 - α ≤ regEPossLowerProb ρ E τ p.1 H} ≤ α`. -/
theorem upperJointProbReal_notMem_and_one_sub_le_regEPossLowerProb
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (H : Set Θ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬 {p | f p.2 ∉ H ∧ 1 - α ≤ regEPossLowerProb ρ E τ p.1 H} ≤ α := by
  have heq : {p : S × Ω | f p.2 ∉ H ∧ 1 - α ≤ regEPossLowerProb ρ E τ p.1 H} =
      {p : S × Ω | f p.2 ∈ Hᶜ ∧ regEPossUpperProb ρ E τ p.1 Hᶜ ≤ α} := by
    ext p; simp only [mem_ofPred_eq, mem_compl_iff, regEPossLowerProb_eq_one_sub_compl]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact heq ▸ upperJointProbReal_mem_and_regEPossUpperProb_le hP hf hρ hE hτ Hᶜ hα
end JointRegularized
end UnregularizedValidity

section LikelihoodPrinciple
variable {Θ S₁ S₂ : Type*}

/-- **Likelihood-principle invariance (contour)**: if two data realizations `(E₁, τ₁, z₁)` and
`(E₂, τ₂, z₂)` produce identical unregularized e-values `stoppedRegEProcess 1`, then their
regularized e-possibilistic contours agree everywhere. -/
theorem regEPossContour_eq_of_eq (ρ : Θ → ℝ≥0∞) {E₁ : Θ → ℕ → S₁ → ℝ} {E₂ : Θ → ℕ → S₂ → ℝ}
    {τ₁ : S₁ → WithTop ℕ} {τ₂ : S₂ → WithTop ℕ} {z₁ : S₁} {z₂ : S₂}
    (heq : ∀ θ, stoppedRegEProcess 1 E₁ τ₁ z₁ θ = stoppedRegEProcess 1 E₂ τ₂ z₂ θ) :
    regEPossContour ρ E₁ τ₁ z₁ = regEPossContour ρ E₂ τ₂ z₂ := by
  ext θ; have h1 := heq θ; simp only [stoppedRegEProcess_one_left] at h1
  rw [regEPossContour_apply, regEPossContour_apply, stoppedRegEProcess_apply,
    stoppedRegEProcess_apply, h1]
/-- **Likelihood-principle invariance (upper probability)** across models/stopping rules. -/
theorem regEPossUpperProb_eq_of_eq (ρ : Θ → ℝ≥0∞) {E₁ : Θ → ℕ → S₁ → ℝ} {E₂ : Θ → ℕ → S₂ → ℝ}
    {τ₁ : S₁ → WithTop ℕ} {τ₂ : S₂ → WithTop ℕ} {z₁ : S₁} {z₂ : S₂}
    (heq : ∀ θ, stoppedRegEProcess 1 E₁ τ₁ z₁ θ = stoppedRegEProcess 1 E₂ τ₂ z₂ θ) :
    regEPossUpperProb ρ E₁ τ₁ z₁ = regEPossUpperProb ρ E₂ τ₂ z₂ := by
  ext H; rw [regEPossUpperProb_apply, regEPossUpperProb_apply, regEPossContour_eq_of_eq ρ heq]
/-- **Likelihood-principle invariance (lower probability)** across models/stopping rules. -/
theorem regEPossLowerProb_eq_of_eq (ρ : Θ → ℝ≥0∞) {E₁ : Θ → ℕ → S₁ → ℝ} {E₂ : Θ → ℕ → S₂ → ℝ}
    {τ₁ : S₁ → WithTop ℕ} {τ₂ : S₂ → WithTop ℕ} {z₁ : S₁} {z₂ : S₂}
    (heq : ∀ θ, stoppedRegEProcess 1 E₁ τ₁ z₁ θ = stoppedRegEProcess 1 E₂ τ₂ z₂ θ) :
    regEPossLowerProb ρ E₁ τ₁ z₁ = regEPossLowerProb ρ E₂ τ₂ z₂ := by
  ext H; rw [regEPossLowerProb_apply, regEPossLowerProb_apply, regEPossContour_eq_of_eq ρ heq]
private lemma div_eq_of_proportional {L₁ L₂ : Θ → ℝ} {N₁ N₂ c : ℝ} (hc : 0 < c)
    (hL : ∀ θ, L₁ θ = c * L₂ θ) (hN : N₁ = c * N₂) (θ : Θ) : N₁ / L₁ θ = N₂ / L₂ θ := by
  rw [hL θ, hN, mul_div_mul_left N₂ (L₂ θ) hc.ne']
/-- **Likelihood-principle invariance under proportional likelihoods**: when two realizations
`(E₁, τ₁, z₁)` and `(E₂, τ₂, z₂)` evaluate to `N₁ / L₁ θ` and `N₂ / L₂ θ` with proportional
likelihoods (`∀ θ, L₁ θ = c * L₂ θ` and `N₁ = c * N₂` for `0 < c`), their entire
`(regEPossContour, regEPossUpperProb, regEPossLowerProb)` outputs coincide. -/
theorem regEPoss_eq_of_proportional_likelihood (ρ : Θ → ℝ≥0∞)
    {E₁ : Θ → ℕ → S₁ → ℝ} {E₂ : Θ → ℕ → S₂ → ℝ}
    {τ₁ : S₁ → WithTop ℕ} {τ₂ : S₂ → WithTop ℕ} {z₁ : S₁} {z₂ : S₂}
    {L₁ L₂ : Θ → ℝ} {N₁ N₂ c : ℝ} (hc : 0 < c) (hL : ∀ θ, L₁ θ = c * L₂ θ) (hN : N₁ = c * N₂)
    (hE₁ : ∀ θ, {z' | τ₁ z' ≠ ⊤}.indicator (stoppedValue (E₁ θ) τ₁) z₁ = N₁ / L₁ θ)
    (hE₂ : ∀ θ, {z' | τ₂ z' ≠ ⊤}.indicator (stoppedValue (E₂ θ) τ₂) z₂ = N₂ / L₂ θ) :
    regEPossContour ρ E₁ τ₁ z₁ = regEPossContour ρ E₂ τ₂ z₂ ∧
      regEPossUpperProb ρ E₁ τ₁ z₁ = regEPossUpperProb ρ E₂ τ₂ z₂ ∧
      regEPossLowerProb ρ E₁ τ₁ z₁ = regEPossLowerProb ρ E₂ τ₂ z₂ := by
  have heq : ∀ θ, stoppedRegEProcess 1 E₁ τ₁ z₁ θ = stoppedRegEProcess 1 E₂ τ₂ z₂ θ := fun θ ↦ by
    simp only [stoppedRegEProcess_one_left]; rw [hE₁ θ, hE₂ θ, div_eq_of_proportional hc hL hN θ]
  exact ⟨regEPossContour_eq_of_eq ρ heq, regEPossUpperProb_eq_of_eq ρ heq,
    regEPossLowerProb_eq_of_eq ρ heq⟩
end LikelihoodPrinciple

section RankingIMAndOptimality

/-- **Fixed-sample ranking possibilistic IM contour (`imeval.tex` Sec. 4.2)**:
`π_z(θ) = ⨆ ω : {ω // f ω = θ}, (P ω.1).real {z' | r z' θ ≤ r z θ}`. -/
noncomputable def rankingIMContour {S Ω Θ : Type*} [MeasurableSpace S]
    (P : Ω → Measure S) (f : Ω → Θ) (r : S → Θ → ℝ) (z : S) (θ : Θ) : ℝ :=
  ⨆ ω : {ω : Ω // f ω = θ}, (P ω.1).real {z' | r z' θ ≤ r z θ}
/-- Function-level unfolding of `rankingIMContour`. -/
theorem rankingIMContour_def {S Ω Θ : Type*} [MeasurableSpace S]
    (P : Ω → Measure S) (f : Ω → Θ) (r : S → Θ → ℝ) :
    rankingIMContour P f r =
      fun z θ ↦ ⨆ ω : {ω : Ω // f ω = θ}, (P ω.1).real {z' | r z' θ ≤ r z θ} := by rfl
/-- Pointwise evaluation of `rankingIMContour`. -/
@[simp, grind =] theorem rankingIMContour_apply {S Ω Θ : Type*} [MeasurableSpace S]
    (P : Ω → Measure S) (f : Ω → Θ) (r : S → Θ → ℝ) (z : S) (θ : Θ) :
    rankingIMContour P f r z θ =
      ⨆ ω : {ω : Ω // f ω = θ}, (P ω.1).real {z' | r z' θ ≤ r z θ} := by rfl
/-- `rankingIMContour P f r z` is a sub-possibility contour whenever every `P ω` is a probability
measure. -/
theorem isSubPossibilityContour_rankingIMContour {S Ω Θ : Type*} [MeasurableSpace S]
    {P : Ω → Measure S} (hP : ∀ ω, IsProbabilityMeasure (P ω)) (f : Ω → Θ) (r : S → Θ → ℝ)
    (z : S) : IsSubPossibilityContour (rankingIMContour P f r z) := fun θ ↦ by
  rw [rankingIMContour_apply]
  rcases isEmpty_or_nonempty {ω : Ω // f ω = θ} with _ | _
  · simp
  · refine ⟨Real.iSup_nonneg fun _ ↦ measureReal_nonneg,
      ciSup_le fun u ↦ by have := hP u.1; exact measureReal_le_one⟩

/-- **Relative profile likelihood (`imeval.tex` Sec. 4.2)** along `f : Ω → Θ`. -/
noncomputable def relativeProfileLikelihood {S Ω Θ : Type*} (f : Ω → Θ) (L : S → Ω → ℝ≥0∞)
    (z : S) (θ : Θ) : ℝ≥0∞ :=
  (⨆ ω ∈ {ω : Ω | f ω = θ}, L z ω) / (⨆ ω : Ω, L z ω)
/-- Function-level unfolding of `relativeProfileLikelihood`. -/
theorem relativeProfileLikelihood_def {S Ω Θ : Type*} (f : Ω → Θ) (L : S → Ω → ℝ≥0∞) :
    relativeProfileLikelihood f L =
      fun z θ ↦ (⨆ ω ∈ {ω : Ω | f ω = θ}, L z ω) / (⨆ ω : Ω, L z ω) := by rfl
/-- Pointwise evaluation of `relativeProfileLikelihood`. -/
@[simp, grind =] theorem relativeProfileLikelihood_apply {S Ω Θ : Type*} (f : Ω → Θ)
    (L : S → Ω → ℝ≥0∞) (z : S) (θ : Θ) :
    relativeProfileLikelihood f L z θ =
      (⨆ ω ∈ {ω : Ω | f ω = θ}, L z ω) / (⨆ ω : Ω, L z ω) := by rfl
/-- `relativeProfileLikelihood` never exceeds `1`. -/
theorem relativeProfileLikelihood_le_one {S Ω Θ : Type*} (f : Ω → Θ) (L : S → Ω → ℝ≥0∞)
    (z : S) (θ : Θ) : relativeProfileLikelihood f L z θ ≤ 1 := by
  rw [relativeProfileLikelihood_apply]
  have hle : (⨆ ω ∈ {ω : Ω | f ω = θ}, L z ω) ≤ ⨆ ω : Ω, L z ω :=
    iSup₂_le fun ω _ ↦ le_iSup (fun ω' ↦ L z ω') ω
  calc (⨆ ω ∈ {ω : Ω | f ω = θ}, L z ω) / (⨆ ω : Ω, L z ω)
      ≤ (⨆ ω : Ω, L z ω) / (⨆ ω : Ω, L z ω) := by gcongr
    _ ≤ 1 := ENNReal.div_self_le_one

/-- **Fixed-sample possibilistic IM validity (`imeval.tex` Eq. `\eqref{eq:valid}`)**: for any
measurable ranking `r`, `⨆ ω ∈ {ω | f ω ∈ H}, (P ω).real {z | possUpperProb (rankingIMContour P f
r z) H ≤ α} ≤ α` for all `α ∈ [0, 1]`. -/
theorem iSup_measureReal_possUpperProb_rankingIMContour_le {S Ω Θ : Type*} [MeasurableSpace S]
    {P : Ω → Measure S} (hP : ∀ ω, IsProbabilityMeasure (P ω)) {f : Ω → Θ} {r : S → Θ → ℝ}
    (hr : ∀ ω, Measurable (fun z ↦ r z (f ω))) (H : Set Θ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    (⨆ ω ∈ {ω : Ω | f ω ∈ H},
      (P ω).real {z | possUpperProb (rankingIMContour P f r z) H ≤ α}) ≤ α := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · simp [hα.1]
  · refine ciSup_le fun ω ↦ ?_
    by_cases hω : f ω ∈ H
    · simp only [mem_ofPred_eq, ciSup_pos hω]
      have := hP ω
      have hpvar : IsPVariable (fun z ↦ (P ω).real {z' | r z' (f ω) ≤ r z (f ω)}) (P ω) :=
        isPVariable_measureReal_le (hr ω)
      have hsub : {z : S | possUpperProb (rankingIMContour P f r z) H ≤ α} ⊆
          {z : S | (P ω).real {z' | r z' (f ω) ≤ r z (f ω)} ≤ α} := fun z hz ↦ by
        have hbdd : BddAbove (range fun u : {ω' : Ω // f ω' = f ω} ↦
            (P u.1).real {z' | r z' (f ω) ≤ r z (f ω)}) :=
          ⟨1, by rintro _ ⟨u, rfl⟩; have := hP u.1; exact measureReal_le_one⟩
        have h1 : (P ω).real {z' | r z' (f ω) ≤ r z (f ω)} ≤ rankingIMContour P f r z (f ω) :=
          le_ciSup hbdd ⟨ω, rfl⟩
        have h2 : rankingIMContour P f r z (f ω) ≤ possUpperProb (rankingIMContour P f r z) H :=
          le_possUpperProb_of_mem (isSubPossibilityContour_rankingIMContour hP f r z) hω
        exact (h1.trans h2).trans hz
      exact (measureReal_mono hsub).trans (hpvar.measureReal_le hα)
    · simp [hω, hα.1]

/-- **Dual fixed-sample no-false-confidence bound (`imeval.tex` line 717)**. -/
theorem iSup_measureReal_one_sub_le_possLowerProb_rankingIMContour {S Ω Θ : Type*}
    [MeasurableSpace S] {P : Ω → Measure S} (hP : ∀ ω, IsProbabilityMeasure (P ω)) {f : Ω → Θ}
    {r : S → Θ → ℝ} (hr : ∀ ω, Measurable (fun z ↦ r z (f ω))) (H : Set Θ) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    (⨆ ω ∈ {ω : Ω | f ω ∉ H},
      (P ω).real {z | 1 - α ≤ possLowerProb (rankingIMContour P f r z) H}) ≤ α := by
  have heq : ∀ z, (1 - α ≤ possLowerProb (rankingIMContour P f r z) H) ↔
      possUpperProb (rankingIMContour P f r z) Hᶜ ≤ α := fun z ↦ by
    rw [possLowerProb_eq_one_sub_possUpperProb_compl]; constructor <;> intro h <;> linarith
  simp_rw [heq]; exact iSup_measureReal_possUpperProb_rankingIMContour_le hP hr Hᶜ hα

/-- **Possibilistic IM Efficiency Dominance (`imeval.tex` Remark 5 / Martin 2022b Lemma 1)**: for
any `[0, 1]`-valued monotone data-dependent upper probability `u`, its singleton contour
`π z θ := u z {θ}` defines a sub-possibility contour with `possUpperProb (π z) H ≤ u z H` for all
`H`, and strong validity of `u` on singletons implies uniform post-hoc validity of
`possUpperProb (π z)`. -/
theorem possUpperProb_singleton_le_and_uniform_valid {S Ω Θ : Type*} [MeasurableSpace S]
    {P : Ω → Measure S} {f : Ω → Θ} {u : S → Set Θ → ℝ}
    (h0 : ∀ z H, 0 ≤ u z H) (h1 : ∀ z H, u z H ≤ 1)
    (hmono : ∀ z {H₁ H₂ : Set Θ}, H₁ ⊆ H₂ → u z H₁ ≤ u z H₂) :
    let π : S → Θ → ℝ := fun z θ ↦ u z {θ}
    (∀ z, IsSubPossibilityContour (π z)) ∧
    (∀ z H, possUpperProb (π z) H ≤ u z H) ∧
    (∀ {α : ℝ}, (⨆ ω : Ω, (P ω).real {z | u z {f ω} ≤ α}) ≤ α →
      (⨆ ω : Ω, (P ω).real {z | ∃ H : Set Θ, f ω ∈ H ∧ possUpperProb (π z) H ≤ α}) ≤ α) := by
  intro π
  have hsub : ∀ z, IsSubPossibilityContour (π z) := fun z θ ↦ ⟨h0 z {θ}, h1 z {θ}⟩
  have hle : ∀ z H, possUpperProb (π z) H ≤ u z H := fun z H ↦
    (possUpperProb_le_iff (hsub z) (h0 z H)).mpr fun θ hθ ↦ hmono z (singleton_subset_iff.mpr hθ)
  refine ⟨hsub, hle, fun {α} hval ↦ ?_⟩
  have heq : ∀ z ω, (∃ H : Set Θ, f ω ∈ H ∧ possUpperProb (π z) H ≤ α) ↔ u z {f ω} ≤ α :=
    fun z ω ↦ ⟨fun ⟨H, hmem, hH⟩ ↦ (le_possUpperProb_of_mem (hsub z) hmem).trans hH,
      fun hu ↦ ⟨{f ω}, mem_singleton _, by simpa [possUpperProb_singleton, π] using hu⟩⟩
  simp_rw [heq]; exact hval

/-- Domain-authentic `[Nontrivial]` witness on `Bool` for `rankingIMContour` and
`relativeProfileLikelihood`. -/
theorem exists_nontrivial_rankingIMContour_bool :
    Nontrivial Bool ∧
      let P : Bool → Measure Bool := fun b ↦ Measure.dirac b
      let L : Bool → Bool → ℝ≥0∞ := fun z ω ↦ if z = ω then 1 else 0
      let r : Bool → Bool → ℝ := fun z θ ↦ if z = θ then 1 else 0
      relativeProfileLikelihood id L true true = 1 ∧
      relativeProfileLikelihood id L true false = 0 ∧
      rankingIMContour P id r true true = 1 ∧
      rankingIMContour P id r true false = 0 := by
  refine ⟨inferInstance, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [relativeProfileLikelihood_apply]
    have hnum : (⨆ ω ∈ {ω : Bool | id ω = true}, (if true = ω then (1 : ℝ≥0∞) else 0)) = 1 :=
      le_antisymm (iSup₂_le fun ω _ ↦ by cases ω <;> simp)
        (le_iSup_of_le true (le_iSup_of_le rfl le_rfl))
    have hden : (⨆ ω : Bool, (if true = ω then (1 : ℝ≥0∞) else 0)) = 1 :=
      le_antisymm (iSup_le fun ω ↦ by cases ω <;> simp) (le_iSup_of_le true le_rfl)
    rw [hnum, hden, ENNReal.div_self one_ne_zero ENNReal.one_ne_top]
  · rw [relativeProfileLikelihood_apply]
    have hnum : (⨆ ω ∈ {ω : Bool | id ω = false}, (if true = ω then (1 : ℝ≥0∞) else 0)) = 0 :=
      le_antisymm (iSup₂_le fun ω hω ↦ by cases ω <;> simp at hω ⊢) zero_le
    rw [hnum, ENNReal.zero_div]
  · rw [rankingIMContour_apply]
    have huniq : Unique {ω : Bool // id ω = true} :=
      ⟨⟨⟨true, rfl⟩⟩, fun u ↦ Subtype.ext u.2⟩
    have hdef : (default : {ω : Bool // id ω = true}).1 = true :=
      (default : {ω : Bool // id ω = true}).2
    rw [ciSup_unique, hdef]
    simp
  · rw [rankingIMContour_apply]
    have huniq : Unique {ω : Bool // id ω = false} :=
      ⟨⟨⟨false, rfl⟩⟩, fun u ↦ Subtype.ext u.2⟩
    have hdef : (default : {ω : Bool // id ω = false}).1 = false :=
      (default : {ω : Bool // id ω = false}).2
    rw [ciSup_unique, hdef]
    simp [Measure.real]

end RankingIMAndOptimality
end AnytimeValidity


end Papers.arxiv_2410_01427
