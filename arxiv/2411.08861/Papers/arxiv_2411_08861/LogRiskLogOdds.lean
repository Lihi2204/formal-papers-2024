module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Drago Plecko, "Interaction Testing in
   Variation Analysis", arXiv:2411.08861 (v1), https://arxiv.org/abs/2411.08861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08861.InteractionAnalysis
public import Papers.arxiv_2411_08861.Identification
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Interaction Testing on the Log-Risk and Log-Odds Scales

Formalizes Appendix F and the Theorem 3 proof note in Appendix A
(`sections/A1TheoremProofs.tex` line 37) from Drago Plečko, *Interaction Testing in Variation
Analysis* (`arXiv:2411.08861v1`), under standard Lean axioms.

## Main declarations

* `StandardFairnessModel.poOdds`, `StandardFairnessModel.IsMarkovian.integrable_poRiskNested`,
  `StandardFairnessModel.riskDiff_eq_poDiff`.
* `ConfoundedSCM.obsLogRisk`, `logRiskSCM`, `obsLogOdds`, `logOddsSCM`, `StrTLRSLRZero`,
  `StrTLOSLOZero`, `tvlr`, `xTLR`, `xSLR`, `xTLRSLR`, `xTLRSLR_eq_zero_of_strTLRSLRZero`,
  `tvlo`, `xTLO`, `xSLO`, `xTLOSLO`, `xTLOSLO_eq_zero_of_strTLOSLOZero`.
* `StandardFairnessModel.logRiskSFM`, `logOddsSFM`, `StrTLRSLRZero`, `StrTLOSLOZero`,
  `StrDLRILRZero`, `StrDLOILOZero`, `strTLRSLRZero_iff_logRiskSFM_strTESEZero`,
  `strTLOSLOZero_iff_logOddsSFM_strTESEZero`, `toConfoundedSCM_strTLRSLRZero_iff`,
  `toConfoundedSCM_strTLOSLOZero_iff`, `strDLRILRZero_iff_logRiskSFM_strDEIEZero`,
  `strDLOILOZero_iff_logOddsSFM_strDEIEZero`.
* `StandardFairnessModel.xDRR`, `drrIRR`, `ex7PrintedSFM`, `ex7ConfoundedWSFM`,
  `logOddsWitnessSFM`, `logOddsWitnessSFM_verified`.
* `StandardFairnessModel.tvlr`, `xTLR`, `xDLR`, `xILR`, `xSLR`, `xDLRILR`, `xTLRSLR`, Theorem 3,
  Proposition 4, Algorithm 2 (`parsimoniousTVLRDecomp`), symmetries, and log-odds counterparts.
-/

@[expose] public section
namespace Papers.arxiv_2411_08861
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal

/-! ### 1. Measurability of `logit` and `expit` Link Functions -/

private theorem measurable_logit : Measurable logit :=
  (funext logit_def) ▸
    Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))

private theorem measurable_expit : Measurable expit :=
  (funext expit_def) ▸ Real.measurable_exp.div (measurable_const.add Real.measurable_exp)

/-! ### 2. ConfoundedSCM: Definition 14(a,b), Log-Risk/Log-Odds SCMs, and Admissibility -/

namespace ConfoundedSCM
variable {Ω ZVal XVal UZ UX UY : Type*} (M : ConfoundedSCM Ω ZVal XVal UZ UX UY) [MeasurableSpace Ω]

/-- Observed log-risk $\log P(\omega) := \log P_{X(\omega)}(\omega)$ on a `ConfoundedSCM`. -/
noncomputable def obsLogRisk (μ : Measure Ω) (ω : Ω) : ℝ := Real.log (M.poRisk μ (M.obsX ω) ω)
/-- Log-risk transformed `ConfoundedSCM` replacing $f_Y$ by $(x, z, \_) \mapsto \log p_y(x, z)$. -/
noncomputable def logRiskSCM (μ : Measure Ω) : ConfoundedSCM Ω ZVal XVal UZ UX UY :=
  { M with fY := fun x z _ ↦ Real.log (M.outcomeRisk μ x z) }
/-- Observed log-odds $\mathrm{logit}\,P(\omega) := \mathrm{logit}\,P_{X(\omega)}(\omega)$ on a
`ConfoundedSCM`. -/
noncomputable def obsLogOdds (μ : Measure Ω) (ω : Ω) : ℝ := logit (M.poRisk μ (M.obsX ω) ω)
/-- Log-odds transformed `ConfoundedSCM` replacing $f_Y$ by
$(x, z, \_) \mapsto \mathrm{logit}\,p_y(x, z)$. -/
noncomputable def logOddsSCM (μ : Measure Ω) : ConfoundedSCM Ω ZVal XVal UZ UX UY :=
  { M with fY := fun x z _ ↦ logit (M.outcomeRisk μ x z) }
@[simp] theorem logRiskSCM_poY (μ : Measure Ω) (x : XVal) (ω : Ω) :
    (M.logRiskSCM μ).poY x ω = Real.log (M.poRisk μ x ω) := rfl
@[simp] theorem logOddsSCM_poY (μ : Measure Ω) (x : XVal) (ω : Ω) :
    (M.logOddsSCM μ).poY x ω = logit (M.poRisk μ x ω) := rfl

/-- **Definition 14(a)**: `Str-TLR-SLR = 0` on a `ConfoundedSCM`. -/
def StrTLRSLRZero (μ : Measure Ω) : Prop :=
  (∃ (f1 : XVal → ℝ) (f2 : ZVal → ℝ), ∀ x z, M.outcomeRisk μ x z = Real.exp (f1 x + f2 z)) ∨
    M.FXIndepZ
/-- **Definition 14(b)**: `Str-TLO-SLO = 0` on a `ConfoundedSCM`. -/
def StrTLOSLOZero (μ : Measure Ω) : Prop :=
  (∃ (f1 : XVal → ℝ) (f2 : ZVal → ℝ), ∀ x z, M.outcomeRisk μ x z = expit (f1 x + f2 z)) ∨
    M.FXIndepZ
/-- Under `0 < outcomeRisk`, `StrTLRSLRZero` is equivalent to additive separability of `log p_y`. -/
theorem strTLRSLRZero_iff_log_add {μ : Measure Ω} (hpos : ∀ x z, 0 < M.outcomeRisk μ x z) :
    M.StrTLRSLRZero μ ↔ (∃ (f1 : XVal → ℝ) (f2 : ZVal → ℝ),
      ∀ x z, Real.log (M.outcomeRisk μ x z) = f1 x + f2 z) ∨ M.FXIndepZ :=
  or_congr ⟨fun ⟨f1, f2, hf⟩ ↦ ⟨f1, f2, fun x z ↦ by rw [hf, Real.log_exp]⟩,
    fun ⟨f1, f2, hf⟩ ↦ ⟨f1, f2, fun x z ↦ by rw [← hf, Real.exp_log (hpos x z)]⟩⟩ Iff.rfl
/-- Under `outcomeRisk ∈ (0, 1)`, `StrTLOSLOZero` is equivalent to additive `logit p_y`. -/
theorem strTLOSLOZero_iff_logit_add {μ : Measure Ω}
    (h01 : ∀ x z, 0 < M.outcomeRisk μ x z ∧ M.outcomeRisk μ x z < 1) :
    M.StrTLOSLOZero μ ↔ (∃ (f1 : XVal → ℝ) (f2 : ZVal → ℝ),
      ∀ x z, logit (M.outcomeRisk μ x z) = f1 x + f2 z) ∨ M.FXIndepZ :=
  or_congr ⟨fun ⟨f1, f2, hf⟩ ↦ ⟨f1, f2, fun x z ↦ by rw [hf, logit_expit]⟩,
    fun ⟨f1, f2, hf⟩ ↦ ⟨f1, f2, fun x z ↦ by
      rw [← hf, expit_logit (h01 x z).1 (h01 x z).2]⟩⟩ Iff.rfl
/-- `StrTLRSLRZero μ` implies `(M.logRiskSCM μ).StrTESEZero`. -/
theorem StrTLRSLRZero.logRiskSCM_strTESEZero {μ : Measure Ω} (h : M.StrTLRSLRZero μ) :
    (M.logRiskSCM μ).StrTESEZero :=
  h.elim (fun ⟨f1, f2, hf⟩ ↦ Or.inl ⟨fun x _ ↦ f1 x, fun z _ ↦ f2 z, fun x z _ ↦ by
    change Real.log (M.outcomeRisk μ x z) = _; rw [hf, Real.log_exp]⟩) Or.inr
/-- `StrTLOSLOZero μ` implies `(M.logOddsSCM μ).StrTESEZero`. -/
theorem StrTLOSLOZero.logOddsSCM_strTESEZero {μ : Measure Ω} (h : M.StrTLOSLOZero μ) :
    (M.logOddsSCM μ).StrTESEZero :=
  h.elim (fun ⟨f1, f2, hf⟩ ↦ Or.inl ⟨fun x _ ↦ f1 x, fun z _ ↦ f2 z, fun x z _ ↦ by
    change logit (M.outcomeRisk μ x z) = _; rw [hf, logit_expit]⟩) Or.inr
/-- Markovianity preservation under `logRiskSCM`. -/
theorem IsMarkovian.logRiskSCM {M : ConfoundedSCM Ω ZVal XVal UZ UX UY}
    [MeasurableSpace ZVal] [MeasurableSpace XVal] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UY] {μ : Measure Ω} (hM : M.IsMarkovian μ) :
    (M.logRiskSCM μ).IsMarkovian μ := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  have hMeas : Measurable (uncurry (M.outcomeRisk μ)) :=
    (hM.measurable_fY.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk (hM.measurable_uY.comp measurable_snd)))
        ).stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨hM.measurable_uZ, hM.measurable_uX, hM.measurable_uY, hM.measurable_fZ, hM.measurable_fX,
    Real.measurable_log.comp (hMeas.comp (measurable_fst.prodMk measurable_snd.fst)),
    hM.indep_exog⟩
/-- Markovianity preservation under `logOddsSCM`. -/
theorem IsMarkovian.logOddsSCM {M : ConfoundedSCM Ω ZVal XVal UZ UX UY}
    [MeasurableSpace ZVal] [MeasurableSpace XVal] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UY] {μ : Measure Ω} (hM : M.IsMarkovian μ) :
    (M.logOddsSCM μ).IsMarkovian μ := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  have hMeas : Measurable (uncurry (M.outcomeRisk μ)) :=
    (hM.measurable_fY.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk (hM.measurable_uY.comp measurable_snd)))
        ).stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨hM.measurable_uZ, hM.measurable_uX, hM.measurable_uY, hM.measurable_fZ, hM.measurable_fX,
    measurable_logit.comp (hMeas.comp (measurable_fst.prodMk measurable_snd.fst)),
    hM.indep_exog⟩
/-- Total variation on the log-risk scale for a `ConfoundedSCM`. -/
noncomputable def tvlr (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logRiskSCM μ).tv μ x0 x1
/-- $x$-specific total log-risk effect on a `ConfoundedSCM`. -/
noncomputable def xTLR (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logRiskSCM μ).xTE μ x0 x1 x
/-- $x$-specific spurious log-risk effect on a `ConfoundedSCM`. -/
noncomputable def xSLR (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logRiskSCM μ).xSE μ x0 x1
/-- $x$-specific total-spurious log-risk interaction on a `ConfoundedSCM`. -/
noncomputable def xTLRSLR (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logRiskSCM μ).xTESE μ x0 x1
/-- Total variation on the log-odds scale for a `ConfoundedSCM`. -/
noncomputable def tvlo (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logOddsSCM μ).tv μ x0 x1
/-- $x$-specific total log-odds effect on a `ConfoundedSCM`. -/
noncomputable def xTLO (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logOddsSCM μ).xTE μ x0 x1 x
/-- $x$-specific spurious log-odds effect on a `ConfoundedSCM`. -/
noncomputable def xSLO (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logOddsSCM μ).xSE μ x0 x1
/-- $x$-specific total-spurious log-odds interaction on a `ConfoundedSCM`. -/
noncomputable def xTLOSLO (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logOddsSCM μ).xTESE μ x0 x1

section DefLemmas
variable (μ : Measure Ω) (x0 x1 x : XVal) (ω : Ω)
theorem obsLogRisk_def : M.obsLogRisk μ ω = Real.log (M.poRisk μ (M.obsX ω) ω) := rfl
theorem logRiskSCM_def :
    M.logRiskSCM μ = { M with fY := fun x z _ ↦ Real.log (M.outcomeRisk μ x z) } := rfl
theorem obsLogOdds_def : M.obsLogOdds μ ω = logit (M.poRisk μ (M.obsX ω) ω) := rfl
theorem logOddsSCM_def :
    M.logOddsSCM μ = { M with fY := fun x z _ ↦ logit (M.outcomeRisk μ x z) } := rfl
theorem strTLRSLRZero_def : M.StrTLRSLRZero μ =
    ((∃ (f1 : XVal → ℝ) (f2 : ZVal → ℝ), ∀ x z, M.outcomeRisk μ x z = Real.exp (f1 x + f2 z)) ∨
      M.FXIndepZ) := rfl
theorem strTLOSLOZero_def : M.StrTLOSLOZero μ =
    ((∃ (f1 : XVal → ℝ) (f2 : ZVal → ℝ), ∀ x z, M.outcomeRisk μ x z = expit (f1 x + f2 z)) ∨
      M.FXIndepZ) := rfl
theorem tvlr_def : M.tvlr μ x0 x1 = (M.logRiskSCM μ).tv μ x0 x1 := rfl
theorem xTLR_def : M.xTLR μ x0 x1 x = (M.logRiskSCM μ).xTE μ x0 x1 x := rfl
theorem xSLR_def : M.xSLR μ x0 x1 = (M.logRiskSCM μ).xSE μ x0 x1 := rfl
theorem xTLRSLR_def : M.xTLRSLR μ x0 x1 = (M.logRiskSCM μ).xTESE μ x0 x1 := rfl
theorem tvlo_def : M.tvlo μ x0 x1 = (M.logOddsSCM μ).tv μ x0 x1 := rfl
theorem xTLO_def : M.xTLO μ x0 x1 x = (M.logOddsSCM μ).xTE μ x0 x1 x := rfl
theorem xSLO_def : M.xSLO μ x0 x1 = (M.logOddsSCM μ).xSE μ x0 x1 := rfl
theorem xTLOSLO_def : M.xTLOSLO μ x0 x1 = (M.logOddsSCM μ).xTESE μ x0 x1 := rfl
end DefLemmas

/-- Three-term `TVLR` decomposition on a `ConfoundedSCM`. -/
theorem tvlr_eq_xTLR_add_xSLR_add_xTLRSLR (μ : Measure Ω) (x0 x1 : XVal) :
    M.tvlr μ x0 x1 = M.xTLR μ x0 x1 x0 + M.xSLR μ x0 x1 + M.xTLRSLR μ x0 x1 :=
  (M.logRiskSCM μ).tv_eq_xTE_add_xSE_add_xTESE μ x0 x1
/-- Three-term `TVLO` decomposition on a `ConfoundedSCM`. -/
theorem tvlo_eq_xTLO_add_xSLO_add_xTLOSLO (μ : Measure Ω) (x0 x1 : XVal) :
    M.tvlo μ x0 x1 = M.xTLO μ x0 x1 x0 + M.xSLO μ x0 x1 + M.xTLOSLO μ x0 x1 :=
  (M.logOddsSCM μ).tv_eq_xTE_add_xSE_add_xTESE μ x0 x1
/-- **Proposition 4 (TLR-SLR on `ConfoundedSCM`)**:
`M.StrTLRSLRZero μ` implies `M.xTLRSLR μ x0 x1 = 0`. -/
theorem xTLRSLR_eq_zero_of_strTLRSLRZero {M : ConfoundedSCM Ω ZVal XVal UZ UX UY}
    [MeasurableSpace ZVal] [MeasurableSpace XVal] [MeasurableSingletonClass XVal]
    [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UY] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x0 x1 : XVal} (hM : M.IsMarkovian μ)
    (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint0 : Integrable (fun ω ↦ Real.log (M.poRisk μ x0 ω)) μ)
    (hint1 : Integrable (fun ω ↦ Real.log (M.poRisk μ x1 ω)) μ) (hStr : M.StrTLRSLRZero μ) :
    M.xTLRSLR μ x0 x1 = 0 :=
  (M.logRiskSCM μ).xTESE_eq_zero_of_strTESEZero hM.logRiskSCM hx0 hx1 hint0 hint1
    hStr.logRiskSCM_strTESEZero
/-- Structural admissibility of `xTLOSLO` under `StrTLOSLOZero` on a `ConfoundedSCM`. -/
theorem xTLOSLO_eq_zero_of_strTLOSLOZero {M : ConfoundedSCM Ω ZVal XVal UZ UX UY}
    [MeasurableSpace ZVal] [MeasurableSpace XVal] [MeasurableSingletonClass XVal]
    [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UY] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x0 x1 : XVal} (hM : M.IsMarkovian μ)
    (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint0 : Integrable (fun ω ↦ logit (M.poRisk μ x0 ω)) μ)
    (hint1 : Integrable (fun ω ↦ logit (M.poRisk μ x1 ω)) μ) (hStr : M.StrTLOSLOZero μ) :
    M.xTLOSLO μ x0 x1 = 0 :=
  (M.logOddsSCM μ).xTESE_eq_zero_of_strTESEZero hM.logOddsSCM hx0 hx1 hint0 hint1
    hStr.logOddsSCM_strTESEZero
end ConfoundedSCM

/-! ### 3. StandardFairnessModel: Transformed SFMs, Tower Difference, and Definition 14 -/

namespace StandardFairnessModel
variable {Ω ZVal XVal WVal UZ UX UW UY : Type*}
  (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY) [MeasurableSpace Ω]

/-- Unit-level nested counterfactual odds
$O_{x_y, W_{x_w}}(\omega) := P_{x_y, W_{x_w}}(\omega) / (1 - P_{x_y, W_{x_w}}(\omega))$. -/
noncomputable def poOdds (μ : Measure Ω) (x_y x_w : XVal) (ω : Ω) : ℝ :=
  M.poRiskNested μ x_y x_w ω / (1 - M.poRiskNested μ x_y x_w ω)
@[simp] theorem log_poOdds_eq_logit_poRiskNested (μ : Measure Ω) (x_y x_w : XVal) (ω : Ω) :
    Real.log (M.poOdds μ x_y x_w ω) = logit (M.poRiskNested μ x_y x_w ω) := rfl
/-- Observed unit-level log-risk $\log P(\omega) := \log P_{X(\omega)}(\omega)$. -/
noncomputable def obsLogRisk (μ : Measure Ω) (ω : Ω) : ℝ := Real.log (M.poRisk μ (M.obsX ω) ω)
/-- Log-risk transformed SFM replacing $f_Y$ by $(x, z, w, \_) \mapsto \log p_y(x, z, w)$. -/
noncomputable def logRiskSFM (μ : Measure Ω) :
    StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY :=
  { M with fY := fun x z w _ ↦ Real.log (M.outcomeRisk μ x z w) }
/-- Log-odds transformed SFM replacing $f_Y$ by $(x, z, w, \_) \mapsto \mathrm{logit}\,p_y$. -/
noncomputable def logOddsSFM (μ : Measure Ω) :
    StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY :=
  { M with fY := fun x z w _ ↦ logit (M.outcomeRisk μ x z w) }
@[simp] theorem logRiskSFM_obsY (μ : Measure Ω) : (M.logRiskSFM μ).obsY = M.obsLogRisk μ := rfl
@[simp] theorem logRiskSFM_poYNested (μ : Measure Ω) (x_y x_w : XVal) (ω : Ω) :
    (M.logRiskSFM μ).poYNested x_y x_w ω = Real.log (M.poRiskNested μ x_y x_w ω) := rfl
@[simp] theorem logOddsSFM_poYNested (μ : Measure Ω) (x_y x_w : XVal) (ω : Ω) :
    (M.logOddsSFM μ).poYNested x_y x_w ω = logit (M.poRiskNested μ x_y x_w ω) := rfl

/-- **Definition 14(a) on SFM**: `Str-TLR-SLR = 0` via separable
`exp` reduced outcome risk or `FXIndepZ`. -/
def StrTLRSLRZero (μ : Measure Ω) : Prop :=
  (∃ (f1 : XVal → UW → ℝ) (f2 : ZVal → UW → ℝ),
    ∀ x z uW, M.outcomeRisk μ x z (M.fW x z uW) = Real.exp (f1 x uW + f2 z uW)) ∨ M.FXIndepZ
/-- `StrTLRSLRZero μ` implies `(M.logRiskSFM μ).StrTESEZero`. -/
theorem StrTLRSLRZero.logRiskSFM_strTESEZero {μ : Measure Ω} (h : M.StrTLRSLRZero μ) :
    (M.logRiskSFM μ).StrTESEZero :=
  h.elim (fun ⟨f1, f2, hf⟩ ↦ Or.inl ⟨fun x p ↦ f1 x p.1, fun z p ↦ f2 z p.1, fun x z p ↦ by
    change Real.log (M.outcomeRisk μ x z (M.fW x z p.1)) = _; rw [hf, Real.log_exp]⟩) Or.inr
/-- Sufficient condition for `M.StrTLRSLRZero μ` under separable `exp` risk or `FXIndepZ`. -/
theorem strTLRSLRZero_of_sufficient {μ : Measure Ω}
    (h : (∃ (f1 : XVal → ℝ) (f2 : ZVal → ℝ),
            ∀ x z w, M.outcomeRisk μ x z w = Real.exp (f1 x + f2 z)) ∨
          ((∃ (f1 : XVal → ℝ) (f2 : ZVal → WVal → ℝ),
            ∀ x z w, M.outcomeRisk μ x z w = Real.exp (f1 x + f2 z w)) ∧ M.FWIndepX) ∨
          ((∃ (f1 : XVal → WVal → ℝ) (f2 : ZVal → ℝ),
            ∀ x z w, M.outcomeRisk μ x z w = Real.exp (f1 x w + f2 z)) ∧
            ∃ gW : XVal → UW → WVal, ∀ x z uW, M.fW x z uW = gW x uW) ∨ M.FXIndepZ) :
    M.StrTLRSLRZero μ := by
  rcases h with ⟨f1, f2, hf⟩ | ⟨⟨f1, f2, hf⟩, gW, hgW⟩ | ⟨⟨f1, f2, hf⟩, gW, hgW⟩ | hFX
  · exact Or.inl ⟨fun x _ ↦ f1 x, fun z _ ↦ f2 z, fun x z uW ↦ hf x z (M.fW x z uW)⟩
  · exact Or.inl ⟨fun x _ ↦ f1 x, fun z uW ↦ f2 z (gW z uW), fun x z uW ↦ by rw [hgW, hf]⟩
  · exact Or.inl ⟨fun x uW ↦ f1 x (gW x uW), fun z _ ↦ f2 z, fun x z uW ↦ by rw [hgW, hf]⟩
  · exact Or.inr hFX
/-- **Definition 14(b) on SFM**: `Str-TLO-SLO = 0` via separable
`expit` reduced outcome risk or `FXIndepZ`. -/
def StrTLOSLOZero (μ : Measure Ω) : Prop :=
  (∃ (f1 : XVal → UW → ℝ) (f2 : ZVal → UW → ℝ),
    ∀ x z uW, M.outcomeRisk μ x z (M.fW x z uW) = expit (f1 x uW + f2 z uW)) ∨ M.FXIndepZ
/-- `StrTLOSLOZero μ` implies `(M.logOddsSFM μ).StrTESEZero`. -/
theorem StrTLOSLOZero.logOddsSFM_strTESEZero {μ : Measure Ω} (h : M.StrTLOSLOZero μ) :
    (M.logOddsSFM μ).StrTESEZero :=
  h.elim (fun ⟨f1, f2, hf⟩ ↦ Or.inl ⟨fun x p ↦ f1 x p.1, fun z p ↦ f2 z p.1, fun x z p ↦ by
    change logit (M.outcomeRisk μ x z (M.fW x z p.1)) = _; rw [hf, logit_expit]⟩) Or.inr
/-- Sufficient condition for `M.StrTLOSLOZero μ` under separable `expit` risk or `FXIndepZ`. -/
theorem strTLOSLOZero_of_expit_add_or_fXIndepZ {μ : Measure Ω}
    (h : (∃ (f1 : XVal → ℝ) (f2 : ZVal → ℝ),
            ∀ x z w, M.outcomeRisk μ x z w = expit (f1 x + f2 z)) ∨ M.FXIndepZ) :
    M.StrTLOSLOZero μ :=
  h.elim (fun ⟨f1, f2, hf⟩ ↦ Or.inl ⟨fun x _ ↦ f1 x, fun z _ ↦ f2 z,
    fun x z uW ↦ hf x z (M.fW x z uW)⟩) Or.inr
private theorem exists_sep_tese_of_uY {μ : Measure Ω} {L R : ℝ → ℝ}
    (hpos : ∀ x z uW, 0 < M.outcomeRisk μ x z (M.fW x z uW))
    (hLR : ∀ x z uW, R (L (M.outcomeRisk μ x z (M.fW x z uW))) =
      M.outcomeRisk μ x z (M.fW x z uW))
    {f1 : XVal → UW × UY → ℝ} {f2 : ZVal → UW × UY → ℝ}
    (hf : ∀ x z p, L (M.outcomeRisk μ x z (M.fW x z p.1)) = f1 x p + f2 z p) :
    ∃ (g1 : XVal → UW → ℝ) (g2 : ZVal → UW → ℝ),
      ∀ x z uW, M.outcomeRisk μ x z (M.fW x z uW) = R (g1 x uW + g2 z uW) := by
  by_cases hX : IsEmpty XVal; · exact ⟨fun x _ ↦ hX.elim x, fun _ _ ↦ 0, fun x ↦ hX.elim x⟩
  by_cases hZ : IsEmpty ZVal; · exact ⟨fun _ _ ↦ 0, fun z _ ↦ hZ.elim z, fun _ z ↦ hZ.elim z⟩
  by_cases hUW : IsEmpty UW; · exact ⟨fun _ uW ↦ hUW.elim uW, fun _ _ ↦ 0, fun _ _ u ↦ hUW.elim u⟩
  obtain ⟨x0⟩ := not_isEmpty_iff.mp hX; obtain ⟨z0⟩ := not_isEmpty_iff.mp hZ
  obtain ⟨uW0⟩ := not_isEmpty_iff.mp hUW
  obtain ⟨ω0⟩ := (@not_isEmpty_iff Ω).mp fun _ ↦ (hpos x0 z0 uW0).ne' integral_of_isEmpty
  exact ⟨fun x uW ↦ f1 x (uW, M.uY ω0), fun z uW ↦ f2 z (uW, M.uY ω0),
    fun x z uW ↦ by rw [← hf x z (uW, M.uY ω0), hLR]⟩
/-- Under `0 < outcomeRisk μ x z (fW x z uW)`,
`M.StrTLRSLRZero μ ↔ (M.logRiskSFM μ).StrTESEZero`. -/
theorem strTLRSLRZero_iff_logRiskSFM_strTESEZero {μ : Measure Ω}
    (hpos : ∀ x z uW, 0 < M.outcomeRisk μ x z (M.fW x z uW)) :
    M.StrTLRSLRZero μ ↔ (M.logRiskSFM μ).StrTESEZero :=
  ⟨StrTLRSLRZero.logRiskSFM_strTESEZero M, fun h ↦ h.elim
    (fun ⟨_, _, hf⟩ ↦ Or.inl (M.exists_sep_tese_of_uY hpos
      (fun x z uW ↦ Real.exp_log (hpos x z uW)) hf)) Or.inr⟩
/-- Under `outcomeRisk μ x z (fW x z uW) ∈ (0, 1)`,
`M.StrTLOSLOZero μ ↔ (M.logOddsSFM μ).StrTESEZero`. -/
theorem strTLOSLOZero_iff_logOddsSFM_strTESEZero {μ : Measure Ω}
    (h01 : ∀ x z uW,
      0 < M.outcomeRisk μ x z (M.fW x z uW) ∧ M.outcomeRisk μ x z (M.fW x z uW) < 1) :
    M.StrTLOSLOZero μ ↔ (M.logOddsSFM μ).StrTESEZero :=
  ⟨StrTLOSLOZero.logOddsSFM_strTESEZero M, fun h ↦ h.elim
    (fun ⟨_, _, hf⟩ ↦ Or.inl (M.exists_sep_tese_of_uY (fun x z uW ↦ (h01 x z uW).1)
      (fun x z uW ↦ expit_logit (h01 x z uW).1 (h01 x z uW).2) hf)) Or.inr⟩
private theorem toConfoundedSCM_outcomeRisk_eq [Subsingleton UW] (μ : Measure Ω)
    (x : XVal) (z : ZVal) (uW : UW) :
    M.toConfoundedSCM.outcomeRisk μ x z = M.outcomeRisk μ x z (M.fW x z uW) := by
  rw [ConfoundedSCM.outcomeRisk_def, outcomeRisk_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  change M.fY x z (M.fW x z (M.uW ω)) (M.uY ω) = M.fY x z (M.fW x z uW) (M.uY ω)
  rw [Subsingleton.elim (M.uW ω) uW]
/-- When `UW` has a unique inhabitant, `M.toConfoundedSCM.StrTLRSLRZero μ ↔ M.StrTLRSLRZero μ`. -/
theorem toConfoundedSCM_strTLRSLRZero_iff [Nonempty UW] [Subsingleton UW] (μ : Measure Ω) :
    M.toConfoundedSCM.StrTLRSLRZero μ ↔ M.StrTLRSLRZero μ := by
  obtain ⟨uW0⟩ := ‹Nonempty UW›
  exact or_congr ⟨fun ⟨f1, f2, hf⟩ ↦ ⟨fun x _ ↦ f1 x, fun z _ ↦ f2 z, fun x z uW ↦ by
      rw [← M.toConfoundedSCM_outcomeRisk_eq μ x z uW, hf]⟩,
    fun ⟨f1, f2, hf⟩ ↦ ⟨fun x ↦ f1 x uW0, fun z ↦ f2 z uW0, fun x z ↦ by
      rw [M.toConfoundedSCM_outcomeRisk_eq μ x z uW0, hf]⟩⟩ Iff.rfl
/-- When `UW` has a unique inhabitant, `M.toConfoundedSCM.StrTLOSLOZero μ ↔ M.StrTLOSLOZero μ`. -/
theorem toConfoundedSCM_strTLOSLOZero_iff [Nonempty UW] [Subsingleton UW] (μ : Measure Ω) :
    M.toConfoundedSCM.StrTLOSLOZero μ ↔ M.StrTLOSLOZero μ := by
  obtain ⟨uW0⟩ := ‹Nonempty UW›
  exact or_congr ⟨fun ⟨f1, f2, hf⟩ ↦ ⟨fun x _ ↦ f1 x, fun z _ ↦ f2 z, fun x z uW ↦ by
      rw [← M.toConfoundedSCM_outcomeRisk_eq μ x z uW, hf]⟩,
    fun ⟨f1, f2, hf⟩ ↦ ⟨fun x ↦ f1 x uW0, fun z ↦ f2 z uW0, fun x z ↦ by
      rw [M.toConfoundedSCM_outcomeRisk_eq μ x z uW0, hf]⟩⟩ Iff.rfl
/-- **Definition 14(c)**: `Str-DLR-ILR = 0` on an SFM. -/
def StrDLRILRZero (μ : Measure Ω) : Prop :=
  (∃ (f1 : XVal → ZVal → ℝ) (f2 : ZVal → WVal → ℝ),
    ∀ x z w, M.outcomeRisk μ x z w = Real.exp (f1 x z + f2 z w)) ∨ M.FWIndepX
/-- **Definition 14(d)**: `Str-DLO-ILO = 0` on an SFM. -/
def StrDLOILOZero (μ : Measure Ω) : Prop :=
  (∃ (f1 : XVal → ZVal → ℝ) (f2 : ZVal → WVal → ℝ),
    ∀ x z w, M.outcomeRisk μ x z w = expit (f1 x z + f2 z w)) ∨ M.FWIndepX
/-- `StrDLRILRZero μ` implies `(M.logRiskSFM μ).StrDEIEZero`. -/
theorem StrDLRILRZero.logRiskSFM_strDEIEZero {μ : Measure Ω} (h : M.StrDLRILRZero μ) :
    (M.logRiskSFM μ).StrDEIEZero :=
  h.elim (fun ⟨f1, f2, hf⟩ ↦ Or.inl ⟨fun x z _ ↦ f1 x z, fun z w _ ↦ f2 z w, fun x z w _ ↦ by
    change Real.log (M.outcomeRisk μ x z w) = _; rw [hf, Real.log_exp]⟩) Or.inr
/-- `StrDLOILOZero μ` implies `(M.logOddsSFM μ).StrDEIEZero`. -/
theorem StrDLOILOZero.logOddsSFM_strDEIEZero {μ : Measure Ω} (h : M.StrDLOILOZero μ) :
    (M.logOddsSFM μ).StrDEIEZero :=
  h.elim (fun ⟨f1, f2, hf⟩ ↦ Or.inl ⟨fun x z _ ↦ f1 x z, fun z w _ ↦ f2 z w, fun x z w _ ↦ by
    change logit (M.outcomeRisk μ x z w) = _; rw [hf, logit_expit]⟩) Or.inr
private theorem exists_sep_of_uY {μ : Measure Ω} {L R : ℝ → ℝ}
    (hpos : ∀ x z w, 0 < M.outcomeRisk μ x z w)
    (hLR : ∀ x z w, R (L (M.outcomeRisk μ x z w)) = M.outcomeRisk μ x z w)
    {f1 : XVal → ZVal → UY → ℝ} {f2 : ZVal → WVal → UY → ℝ}
    (hf : ∀ x z w u, L (M.outcomeRisk μ x z w) = f1 x z u + f2 z w u) :
    ∃ (g1 : XVal → ZVal → ℝ) (g2 : ZVal → WVal → ℝ),
      ∀ x z w, M.outcomeRisk μ x z w = R (g1 x z + g2 z w) := by
  by_cases hX : IsEmpty XVal; · exact ⟨fun x _ ↦ hX.elim x, fun _ _ ↦ 0, fun x ↦ hX.elim x⟩
  by_cases hZ : IsEmpty ZVal; · exact ⟨fun _ z ↦ hZ.elim z, fun _ _ ↦ 0, fun _ z ↦ hZ.elim z⟩
  by_cases hW : IsEmpty WVal; · exact ⟨fun _ _ ↦ 0, fun _ w ↦ hW.elim w, fun _ _ w ↦ hW.elim w⟩
  obtain ⟨x0⟩ := not_isEmpty_iff.mp hX; obtain ⟨z0⟩ := not_isEmpty_iff.mp hZ
  obtain ⟨w0⟩ := not_isEmpty_iff.mp hW
  obtain ⟨ω0⟩ := (@not_isEmpty_iff Ω).mp fun _ ↦ (hpos x0 z0 w0).ne' integral_of_isEmpty
  exact ⟨fun x z ↦ f1 x z (M.uY ω0), fun z w ↦ f2 z w (M.uY ω0),
    fun x z w ↦ by rw [← hf x z w (M.uY ω0), hLR]⟩
/-- Under `0 < outcomeRisk μ x z w`, `M.StrDLRILRZero μ ↔ (M.logRiskSFM μ).StrDEIEZero`. -/
theorem strDLRILRZero_iff_logRiskSFM_strDEIEZero {μ : Measure Ω}
    (hpos : ∀ x z w, 0 < M.outcomeRisk μ x z w) :
    M.StrDLRILRZero μ ↔ (M.logRiskSFM μ).StrDEIEZero :=
  ⟨StrDLRILRZero.logRiskSFM_strDEIEZero M, fun h ↦ h.elim
    (fun ⟨_, _, hf⟩ ↦ Or.inl (M.exists_sep_of_uY hpos (fun x z w ↦ Real.exp_log (hpos x z w)) hf))
    Or.inr⟩
/-- Under `outcomeRisk μ x z w ∈ (0, 1)`, `M.StrDLOILOZero μ ↔ (M.logOddsSFM μ).StrDEIEZero`. -/
theorem strDLOILOZero_iff_logOddsSFM_strDEIEZero {μ : Measure Ω}
    (h01 : ∀ x z w, 0 < M.outcomeRisk μ x z w ∧ M.outcomeRisk μ x z w < 1) :
    M.StrDLOILOZero μ ↔ (M.logOddsSFM μ).StrDEIEZero :=
  ⟨StrDLOILOZero.logOddsSFM_strDEIEZero M, fun h ↦ h.elim
    (fun ⟨_, _, hf⟩ ↦ Or.inl (M.exists_sep_of_uY (fun x z w ↦ (h01 x z w).1)
      (fun x z w ↦ expit_logit (h01 x z w).1 (h01 x z w).2) hf)) Or.inr⟩

/-! ### 4. Risk-Ratio, Log-Risk (Def. 15, Thm. 3, Prop. 4, Alg. 2), and Log-Odds Measures -/

/-- $x$-specific direct risk ratio $x\text{-DRR}_{x_0, x_1}(y \mid x)$ (`A6RRORScale.tex` l. 73). -/
noncomputable def xDRR (μ : Measure Ω) (x0 x1 x : XVal) : ℝ :=
  M.poExp μ x1 x0 x / M.poExp μ x0 x0 x
/-- Multiplicative risk-ratio interaction candidate `drrIRR`. -/
noncomputable def drrIRR (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  (M.poExpMarginal μ x1 x0 / M.poExpMarginal μ x0 x0) *
    (M.poExpMarginal μ x0 x1 / M.poExpMarginal μ x1 x1)
/-- Total variation log-risk measure $\mathrm{TVLR}_{x_0, x_1}(\log p)$. -/
noncomputable def tvlr (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logRiskSFM μ).tv μ x0 x1
/-- `tvlr` equals $\mathbb{E}[\log P \mid x_1] - \mathbb{E}[\log P \mid x_0]$. -/
theorem tvlr_eq_condExpEvent_obsLogRisk (μ : Measure Ω) (x0 x1 : XVal) :
    M.tvlr μ x0 x1 = condExpEvent μ (M.obsLogRisk μ) (M.eventX x1) -
      condExpEvent μ (M.obsLogRisk μ) (M.eventX x0) := rfl
/-- Duplicate-subscript formula $\mathbb{E}[\log P \mid x_1] - \mathbb{E}[\log P \mid x_1]$
printed in `A6RRORScale.tex` line 128. -/
noncomputable def tvlrPrinted (μ : Measure Ω) (x1 : XVal) : ℝ :=
  condExpEvent μ (M.obsLogRisk μ) (M.eventX x1) - condExpEvent μ (M.obsLogRisk μ) (M.eventX x1)
@[simp] theorem tvlrPrinted_eq_zero (μ : Measure Ω) (x1 : XVal) : M.tvlrPrinted μ x1 = 0 :=
  sub_self _
/-- **Def. 15**: $x$-specific total log-risk `xTLR`. -/
noncomputable def xTLR (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logRiskSFM μ).xTE μ x0 x1 x
/-- **Def. 15**: $x$-specific direct log-risk `xDLR`. -/
noncomputable def xDLR (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logRiskSFM μ).xDE μ x0 x1 x
/-- **Def. 15**: $x$-specific indirect log-risk `xILR`. -/
noncomputable def xILR (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logRiskSFM μ).xIE μ x0 x1 x
/-- **Def. 15**: $x$-specific spurious log-risk `xSLR`. -/
noncomputable def xSLR (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logRiskSFM μ).xSE μ x0 x1
/-- **Def. 15**: $x$-specific direct-indirect log-risk `xDLRILR`. -/
noncomputable def xDLRILR (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logRiskSFM μ).xDEIE μ x0 x1 x
/-- **Def. 15**: $x$-specific total-spurious log-risk `xTLRSLR`. -/
noncomputable def xTLRSLR (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logRiskSFM μ).xTESE μ x0 x1
/-- **Algorithm 2**: four-branch parsimonious `TVLR`
decomposition driven by `(rejectTLRSLR, rejectDLRILR)`. -/
noncomputable def parsimoniousTVLRDecomp (μ : Measure Ω) (x0 x1 : XVal)
    (rejectTLRSLR rejectDLRILR : Bool) : TVDecompTerms :=
  (M.logRiskSFM μ).parsimoniousTVDecomp μ x0 x1 rejectTLRSLR rejectDLRILR
/-- Total variation log-odds measure $\mathrm{TVLO}_{x_0, x_1}(\log o)$. -/
noncomputable def tvlo (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logOddsSFM μ).tv μ x0 x1
/-- $x$-specific total log-odds effect `xTLO`. -/
noncomputable def xTLO (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logOddsSFM μ).xTE μ x0 x1 x
/-- $x$-specific direct log-odds effect `xDLO` (`A6RRORScale.tex` Eq. 149, line 196). -/
noncomputable def xDLO (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logOddsSFM μ).xDE μ x0 x1 x
/-- $x$-specific indirect log-odds effect `xILO`. -/
noncomputable def xILO (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logOddsSFM μ).xIE μ x0 x1 x
/-- $x$-specific spurious log-odds effect `xSLO`. -/
noncomputable def xSLO (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logOddsSFM μ).xSE μ x0 x1
/-- $x$-specific direct-indirect log-odds interaction `xDLOILO`. -/
noncomputable def xDLOILO (μ : Measure Ω) (x0 x1 x : XVal) : ℝ := (M.logOddsSFM μ).xDEIE μ x0 x1 x
/-- $x$-specific total-spurious log-odds interaction `xTLOSLO`. -/
noncomputable def xTLOSLO (μ : Measure Ω) (x0 x1 : XVal) : ℝ := (M.logOddsSFM μ).xTESE μ x0 x1

section DefLemmas
variable (μ : Measure Ω) (x0 x1 x x_y x_w : XVal) (ω : Ω) (rejectTLRSLR rejectDLRILR : Bool)
theorem poOdds_def :
    M.poOdds μ x_y x_w ω = M.poRiskNested μ x_y x_w ω / (1 - M.poRiskNested μ x_y x_w ω) := rfl
theorem obsLogRisk_def : M.obsLogRisk μ ω = Real.log (M.poRisk μ (M.obsX ω) ω) := rfl
theorem logRiskSFM_def :
    M.logRiskSFM μ = { M with fY := fun x z w _ ↦ Real.log (M.outcomeRisk μ x z w) } := rfl
theorem logOddsSFM_def :
    M.logOddsSFM μ = { M with fY := fun x z w _ ↦ logit (M.outcomeRisk μ x z w) } := rfl
theorem strTLRSLRZero_def : M.StrTLRSLRZero μ =
    ((∃ (f1 : XVal → UW → ℝ) (f2 : ZVal → UW → ℝ),
      ∀ x z uW, M.outcomeRisk μ x z (M.fW x z uW) = Real.exp (f1 x uW + f2 z uW)) ∨ M.FXIndepZ) :=
  rfl
theorem strTLOSLOZero_def : M.StrTLOSLOZero μ =
    ((∃ (f1 : XVal → UW → ℝ) (f2 : ZVal → UW → ℝ),
      ∀ x z uW, M.outcomeRisk μ x z (M.fW x z uW) = expit (f1 x uW + f2 z uW)) ∨ M.FXIndepZ) :=
  rfl
theorem strDLRILRZero_def : M.StrDLRILRZero μ =
    ((∃ (f1 : XVal → ZVal → ℝ) (f2 : ZVal → WVal → ℝ),
      ∀ x z w, M.outcomeRisk μ x z w = Real.exp (f1 x z + f2 z w)) ∨ M.FWIndepX) := rfl
theorem strDLOILOZero_def : M.StrDLOILOZero μ =
    ((∃ (f1 : XVal → ZVal → ℝ) (f2 : ZVal → WVal → ℝ),
      ∀ x z w, M.outcomeRisk μ x z w = expit (f1 x z + f2 z w)) ∨ M.FWIndepX) := rfl
theorem xDRR_def : M.xDRR μ x0 x1 x = M.poExp μ x1 x0 x / M.poExp μ x0 x0 x := rfl
theorem drrIRR_def : M.drrIRR μ x0 x1 =
    (M.poExpMarginal μ x1 x0 / M.poExpMarginal μ x0 x0) *
      (M.poExpMarginal μ x0 x1 / M.poExpMarginal μ x1 x1) := rfl
theorem tvlr_def : M.tvlr μ x0 x1 = (M.logRiskSFM μ).tv μ x0 x1 := rfl
theorem tvlrPrinted_def : M.tvlrPrinted μ x1 =
    condExpEvent μ (M.obsLogRisk μ) (M.eventX x1) -
      condExpEvent μ (M.obsLogRisk μ) (M.eventX x1) := rfl
theorem xTLR_def : M.xTLR μ x0 x1 x = (M.logRiskSFM μ).xTE μ x0 x1 x := rfl
theorem xDLR_def : M.xDLR μ x0 x1 x = (M.logRiskSFM μ).xDE μ x0 x1 x := rfl
theorem xILR_def : M.xILR μ x0 x1 x = (M.logRiskSFM μ).xIE μ x0 x1 x := rfl
theorem xSLR_def : M.xSLR μ x0 x1 = (M.logRiskSFM μ).xSE μ x0 x1 := rfl
theorem xDLRILR_def : M.xDLRILR μ x0 x1 x = (M.logRiskSFM μ).xDEIE μ x0 x1 x := rfl
theorem xTLRSLR_def : M.xTLRSLR μ x0 x1 = (M.logRiskSFM μ).xTESE μ x0 x1 := rfl
theorem parsimoniousTVLRDecomp_def :
    M.parsimoniousTVLRDecomp μ x0 x1 rejectTLRSLR rejectDLRILR =
      (M.logRiskSFM μ).parsimoniousTVDecomp μ x0 x1 rejectTLRSLR rejectDLRILR := rfl
theorem tvlo_def : M.tvlo μ x0 x1 = (M.logOddsSFM μ).tv μ x0 x1 := rfl
theorem xTLO_def : M.xTLO μ x0 x1 x = (M.logOddsSFM μ).xTE μ x0 x1 x := rfl
theorem xDLO_def : M.xDLO μ x0 x1 x = (M.logOddsSFM μ).xDE μ x0 x1 x := rfl
theorem xILO_def : M.xILO μ x0 x1 x = (M.logOddsSFM μ).xIE μ x0 x1 x := rfl
theorem xSLO_def : M.xSLO μ x0 x1 = (M.logOddsSFM μ).xSE μ x0 x1 := rfl
theorem xDLOILO_def : M.xDLOILO μ x0 x1 x = (M.logOddsSFM μ).xDEIE μ x0 x1 x := rfl
theorem xTLOSLO_def : M.xTLOSLO μ x0 x1 = (M.logOddsSFM μ).xTESE μ x0 x1 := rfl
end DefLemmas

/-- **Theorem 3 (3-term decomposition)**:
`tvlr = xTLR + xSLR + xTLRSLR`. -/
theorem tvlr_eq_xTLR_add_xSLR_add_xTLRSLR (μ : Measure Ω) (x0 x1 : XVal) :
    M.tvlr μ x0 x1 = M.xTLR μ x0 x1 x0 + M.xSLR μ x0 x1 + M.xTLRSLR μ x0 x1 :=
  (M.logRiskSFM μ).tv_eq_xTE_add_xSE_add_xTESE μ x0 x1
/-- **Theorem 3 (5-term decomposition)**:
`tvlr = xDLR + xILR + xDLRILR + xSLR + xTLRSLR`. -/
theorem tvlr_eq_xDLR_add_xILR_add_xDLRILR_add_xSLR_add_xTLRSLR (μ : Measure Ω) (x0 x1 : XVal) :
    M.tvlr μ x0 x1 = M.xDLR μ x0 x1 x0 + M.xILR μ x0 x1 x0 + M.xDLRILR μ x0 x1 x0 +
      M.xSLR μ x0 x1 + M.xTLRSLR μ x0 x1 :=
  (M.logRiskSFM μ).tv_eq_xDE_add_xIE_add_xDEIE_add_xSE_add_xTESE μ x0 x1
/-- **Proposition 4 (DLR-ILR on SFM)**:
`M.StrDLRILRZero μ` implies `M.xDLRILR μ x0 x1 x = 0`. -/
theorem xDLRILR_eq_zero_of_strDLRILRZero
    {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    {μ : Measure Ω} {x0 x1 x : XVal} (hEx : MeasurableSet (M.eventX x))
    (h11 : IntegrableOn (fun ω ↦ Real.log (M.poRisk μ x1 ω)) (M.eventX x) μ)
    (h01 : IntegrableOn (fun ω ↦ Real.log (M.poRiskNested μ x0 x1 ω)) (M.eventX x) μ)
    (h10 : IntegrableOn (fun ω ↦ Real.log (M.poRiskNested μ x1 x0 ω)) (M.eventX x) μ)
    (h00 : IntegrableOn (fun ω ↦ Real.log (M.poRisk μ x0 ω)) (M.eventX x) μ)
    (hStr : M.StrDLRILRZero μ) : M.xDLRILR μ x0 x1 x = 0 :=
  (M.logRiskSFM μ).xDEIE_eq_zero_of_strDEIEZero hEx h11 h01 h10 h00 hStr.logRiskSFM_strDEIEZero
/-- Log-ratio equivalence (`A6RRORScale.tex` Eq. 146): when `poRisk > 0`, `xTLRSLR = 0` iff
$\mathbb{E}[\log(P_{x_1}/P_{x_0}) \mid x_1] = \mathbb{E}[\log(P_{x_1}/P_{x_0}) \mid x_0]$. -/
theorem xTLRSLR_eq_zero_iff_log_div_eq {μ : Measure Ω} {x0 x1 : XVal}
    (hx0 : MeasurableSet (M.eventX x0)) (hx1 : MeasurableSet (M.eventX x1))
    (hpos0 : ∀ ω, 0 < M.poRisk μ x0 ω) (hpos1 : ∀ ω, 0 < M.poRisk μ x1 ω)
    (hint0 : Integrable (fun ω ↦ Real.log (M.poRisk μ x0 ω)) μ)
    (hint1 : Integrable (fun ω ↦ Real.log (M.poRisk μ x1 ω)) μ) :
    M.xTLRSLR μ x0 x1 = 0 ↔
      condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x1 ω / M.poRisk μ x0 ω)) (M.eventX x1) =
        condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x1 ω / M.poRisk μ x0 ω)) (M.eventX x0) := by
  have hdiv : (fun ω ↦ Real.log (M.poRisk μ x1 ω / M.poRisk μ x0 ω)) =
      fun ω ↦ Real.log (M.poRisk μ x1 ω) - Real.log (M.poRisk μ x0 ω) :=
    funext fun ω ↦ Real.log_div (hpos1 ω).ne' (hpos0 ω).ne'
  rw [hdiv, condExpEvent_sub_of_integrableOn hx1 hint1.integrableOn hint0.integrableOn,
    condExpEvent_sub_of_integrableOn hx0 hint1.integrableOn hint0.integrableOn]
  exact sub_eq_zero
/-- Spurious-symmetry characterization (`A6RRORScale.tex` Eq. 147, line 186). -/
theorem xTLRSLR_eq_zero_iff_spurious_symm (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTLRSLR μ x0 x1 = 0 ↔
      condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x1 ω)) (M.eventX x1) -
          condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x1 ω)) (M.eventX x0) =
        condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x0 ω)) (M.eventX x1) -
          condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x0 ω)) (M.eventX x0) := by
  change (condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x1 ω)) (M.eventX x1) -
      condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x0 ω)) (M.eventX x1)) -
    (condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x1 ω)) (M.eventX x0) -
      condExpEvent μ (fun ω ↦ Real.log (M.poRisk μ x0 ω)) (M.eventX x0)) = 0 ↔ _
  constructor <;> intro h <;> linarith
/-- Anti-symmetry identity `xTLRSLR μ x0 x1 = -xSLR μ x1 x0 - xSLR μ x0 x1`. -/
theorem xTLRSLR_eq_neg_xSLR_sub_xSLR (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTLRSLR μ x0 x1 = -M.xSLR μ x1 x0 - M.xSLR μ x0 x1 :=
  (M.logRiskSFM μ).xTESE_eq_neg_xSE_sub_xSE μ x0 x1
/-- Soundness of Algorithm 2: when retained nulls hold, `parsimoniousTVLRDecomp` sums to `tvlr`. -/
theorem parsimoniousTVLRDecomp_sum_eq_tvlr (μ : Measure Ω) (x0 x1 : XVal)
    (rejectTLRSLR rejectDLRILR : Bool) (hTLRSLR : ¬ rejectTLRSLR → M.xTLRSLR μ x0 x1 = 0)
    (hDLRILR : ¬ rejectDLRILR → M.xDLRILR μ x0 x1 x0 = 0) :
    (M.parsimoniousTVLRDecomp μ x0 x1 rejectTLRSLR rejectDLRILR).sum = M.tvlr μ x0 x1 :=
  (M.logRiskSFM μ).parsimoniousTVDecomp_sum_eq_tv μ x0 x1 rejectTLRSLR rejectDLRILR hTLRSLR hDLRILR
/-- Three-term total variation log-odds decomposition: `tvlo = xTLO + xSLO + xTLOSLO`. -/
theorem tvlo_eq_xTLO_add_xSLO_add_xTLOSLO (μ : Measure Ω) (x0 x1 : XVal) :
    M.tvlo μ x0 x1 = M.xTLO μ x0 x1 x0 + M.xSLO μ x0 x1 + M.xTLOSLO μ x0 x1 :=
  (M.logOddsSFM μ).tv_eq_xTE_add_xSE_add_xTESE μ x0 x1
/-- Five-term total variation log-odds decomposition (`tvlo_eq_five_term`). -/
theorem tvlo_eq_five_term (μ : Measure Ω) (x0 x1 : XVal) :
    M.tvlo μ x0 x1 = M.xDLO μ x0 x1 x0 + M.xILO μ x0 x1 x0 + M.xDLOILO μ x0 x1 x0 +
      M.xSLO μ x0 x1 + M.xTLOSLO μ x0 x1 :=
  (M.logOddsSFM μ).tv_eq_xDE_add_xIE_add_xDEIE_add_xSE_add_xTESE μ x0 x1
/-- Structural admissibility of `xDLOILO` under `StrDLOILOZero` on a `StandardFairnessModel`. -/
theorem xDLOILO_eq_zero_of_strDLOILOZero
    {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    {μ : Measure Ω} {x0 x1 x : XVal} (hEx : MeasurableSet (M.eventX x))
    (h11 : IntegrableOn (fun ω ↦ logit (M.poRisk μ x1 ω)) (M.eventX x) μ)
    (h01 : IntegrableOn (fun ω ↦ logit (M.poRiskNested μ x0 x1 ω)) (M.eventX x) μ)
    (h10 : IntegrableOn (fun ω ↦ logit (M.poRiskNested μ x1 x0 ω)) (M.eventX x) μ)
    (h00 : IntegrableOn (fun ω ↦ logit (M.poRisk μ x0 ω)) (M.eventX x) μ)
    (hStr : M.StrDLOILOZero μ) : M.xDLOILO μ x0 x1 x = 0 :=
  (M.logOddsSFM μ).xDEIE_eq_zero_of_strDEIEZero hEx h11 h01 h10 h00 hStr.logOddsSFM_strDEIEZero

section MarkovianSFM
variable {M} [MeasurableSpace ZVal] [MeasurableSpace XVal] [MeasurableSpace WVal]
  [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY]
  {μ : Measure Ω}
/-- Integrability of `M.poRiskNested μ x_y x_w` from `Integrable (M.poYNested x_y x_w) μ` on any
Markovian `StandardFairnessModel`. -/
theorem IsMarkovian.integrable_poRiskNested (hM : M.IsMarkovian μ) {x_y x_w : XVal}
    (hInt : Integrable (M.poYNested x_y x_w) μ) : Integrable (M.poRiskNested μ x_y x_w) μ := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  let S : Set (Fin 4) := {0, 1, 2}; let T : Set (Fin 4) := {3}
  let A : Ω → ZVal × WVal := fun ω ↦ (M.obsZ ω, M.poW x_w ω)
  let F : (ZVal × WVal) → UY → ℝ := fun zw uY ↦ M.fY x_y zw.1 zw.2 uY
  have hA : Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] A := by
    have hZ := hM.measurable_obsZ_biSup (S := S) (by simp [S])
    have hW := hM.measurable_poW_biSup x_w (S := S) (by simp [S]) (by simp [S])
    let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i; exact hZ.prodMk hW
  have hB : Measurable[⨆ i ∈ T, M.exogMeasurableSpace i] M.uY :=
    hM.measurable_uY_biSup (S := T) (by simp [T])
  have hA_m : Measurable A := hA.mono (hM.biSup_le S) le_rfl
  have hB_m : Measurable M.uY := hB.mono (hM.biSup_le T) le_rfl
  have hF : Measurable (uncurry F) := hM.measurable_fY.comp (measurable_const.prodMk
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hIndAB : IndepFun A M.uY μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right (hM.indep_biSup_disjoint (by
        rw [Set.disjoint_left]; rintro i hi hT; simp [S, T] at hi hT; omega))
        (@Measurable.comap_le Ω UY _ _ M.uY hB))
      (@Measurable.comap_le Ω (ZVal × WVal) _ _ A hA)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA_m.aemeasurable hB_m.aemeasurable).mp hIndAB
  have hInt_prod : Integrable (uncurry F) ((Measure.map A μ).prod (Measure.map M.uY μ)) :=
    hmap ▸ (integrable_map_measure hF.aestronglyMeasurable (hA_m.prodMk hB_m).aemeasurable).mpr hInt
  have hEq : (fun zw : ZVal × WVal ↦ M.outcomeRisk μ x_y zw.1 zw.2) =
      fun zw ↦ ∫ u, F zw u ∂Measure.map M.uY μ := funext fun zw ↦
    (integral_map hB_m.aemeasurable
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  have hInt_left : Integrable (fun zw : ZVal × WVal ↦ M.outcomeRisk μ x_y zw.1 zw.2)
      (Measure.map A μ) := hEq.symm ▸ hInt_prod.integral_prod_left
  exact (integrable_map_measure hInt_left.aestronglyMeasurable hA_m.aemeasurable).mp hInt_left
/-- Risk-difference tower corollary (`A6RRORScale.tex` line 8):
$\mathbb{E}[P_{C_1} - P_{C_0} \mid X = x_z] = \mathbb{E}[Y_{C_1} - Y_{C_0} \mid X = x_z]$. -/
theorem riskDiff_eq_poDiff [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ)
    {x_y0 x_w0 x_y1 x_w1 x_z : XVal}
    (hInt0 : Integrable (M.poYNested x_y0 x_w0) μ)
    (hInt1 : Integrable (M.poYNested x_y1 x_w1) μ) :
    condExpEvent μ (fun ω ↦ M.poRiskNested μ x_y1 x_w1 ω - M.poRiskNested μ x_y0 x_w0 ω)
        (M.eventX x_z) =
      condExpEvent μ (fun ω ↦ M.poYNested x_y1 x_w1 ω - M.poYNested x_y0 x_w0 ω)
        (M.eventX x_z) := by
  have hEx : MeasurableSet (M.eventX x_z) := hM.measurable_obsX (measurableSet_singleton x_z)
  rw [condExpEvent_sub_of_integrableOn hEx (hM.integrable_poRiskNested hInt1).integrableOn
      (hM.integrable_poRiskNested hInt0).integrableOn,
    condExpEvent_sub_of_integrableOn hEx hInt1.integrableOn hInt0.integrableOn,
    M.poRiskNested_condExpEvent_eq_poExp hM x_y1 x_w1 x_z hInt1,
    M.poRiskNested_condExpEvent_eq_poExp hM x_y0 x_w0 x_z hInt0, poExp_def, poExp_def]
/-- Joint measurability of `M.outcomeRisk μ` for any Markovian `StandardFairnessModel`. -/
theorem IsMarkovian.measurable_outcomeRisk (hM : M.IsMarkovian μ) :
    Measurable (fun p : XVal × ZVal × WVal ↦ M.outcomeRisk μ p.1 p.2.1 p.2.2) := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  exact (hM.measurable_fY.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    (measurable_fst.snd.snd.prodMk (hM.measurable_uY.comp measurable_snd))))
      ).stronglyMeasurable.integral_prod_right'.measurable
/-- Markovian preservation for `logRiskSFM` (automatic on all Markovian SFMs). -/
theorem IsMarkovian.logRiskSFM (hM : M.IsMarkovian μ)
    (hMeas : Measurable (fun p : XVal × ZVal × WVal ↦ M.outcomeRisk μ p.1 p.2.1 p.2.2) :=
      hM.measurable_outcomeRisk) :
    (M.logRiskSFM μ).IsMarkovian μ :=
  ⟨hM.measurable_uZ, hM.measurable_uX, hM.measurable_uW, hM.measurable_uY,
    hM.measurable_fZ, hM.measurable_fX, hM.measurable_fW,
    Real.measurable_log.comp (hMeas.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))), hM.indep_exog⟩
/-- Markovian preservation for `logOddsSFM` (automatic on all Markovian SFMs). -/
theorem IsMarkovian.logOddsSFM (hM : M.IsMarkovian μ)
    (hMeas : Measurable (fun p : XVal × ZVal × WVal ↦ M.outcomeRisk μ p.1 p.2.1 p.2.2) :=
      hM.measurable_outcomeRisk) :
    (M.logOddsSFM μ).IsMarkovian μ :=
  ⟨hM.measurable_uZ, hM.measurable_uX, hM.measurable_uW, hM.measurable_uY,
    hM.measurable_fZ, hM.measurable_fX, hM.measurable_fW,
    measurable_logit.comp (hMeas.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd.fst))), hM.indep_exog⟩
/-- **Proposition 4 (TLR-SLR on SFM)**:
`M.StrTLRSLRZero μ` implies `M.xTLRSLR μ x0 x1 = 0`. -/
theorem xTLRSLR_eq_zero_of_strTLRSLRZero [MeasurableSingletonClass XVal] [IsProbabilityMeasure μ]
    {x0 x1 : XVal} (hM : M.IsMarkovian μ) (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint0 : Integrable (fun ω ↦ Real.log (M.poRisk μ x0 ω)) μ)
    (hint1 : Integrable (fun ω ↦ Real.log (M.poRisk μ x1 ω)) μ) (hStr : M.StrTLRSLRZero μ) :
    M.xTLRSLR μ x0 x1 = 0 :=
  (M.logRiskSFM μ).xTESE_eq_zero_of_strTESEZero hM.logRiskSFM hx0 hx1 hint0 hint1
    hStr.logRiskSFM_strTESEZero
/-- Structural admissibility of `xTLOSLO` under `StrTLOSLOZero` on a Markovian SFM. -/
theorem xTLOSLO_eq_zero_of_strTLOSLOZero [MeasurableSingletonClass XVal] [IsProbabilityMeasure μ]
    {x0 x1 : XVal} (hM : M.IsMarkovian μ) (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint0 : Integrable (fun ω ↦ logit (M.poRisk μ x0 ω)) μ)
    (hint1 : Integrable (fun ω ↦ logit (M.poRisk μ x1 ω)) μ) (hStr : M.StrTLOSLOZero μ) :
    M.xTLOSLO μ x0 x1 = 0 :=
  (M.logOddsSFM μ).xTESE_eq_zero_of_strTESEZero hM.logOddsSFM hx0 hx1 hint0 hint1
    hStr.logOddsSFM_strTESEZero
end MarkovianSFM
end StandardFairnessModel

/-! ### 5. Genuine Binary-Outcome Markovian Models for Example 7 and Errata #5--#6 -/

/-- Sample space `Bool × Bool × Fin 10 × Fin 4` for the binary-outcome Example 7 SFMs. -/
abbrev Ex7Omega : Type := Bool × Bool × Fin 10 × Fin 4
/-- Quantile probability weights `(e^{-3}, e^{-2} - e^{-3}, e^{-1} - e^{-2}, 1 - e^{-1})`. -/
noncomputable def ex7UYRealWeight : Fin 4 → ℝ
  | 0 => Real.exp (-3) | 1 => Real.exp (-2) - Real.exp (-3)
  | 2 => Real.exp (-1) - Real.exp (-2) | 3 => 1 - Real.exp (-1)
private theorem ex7UYRealWeight_nonneg (i : Fin 4) : 0 ≤ ex7UYRealWeight i := by
  fin_cases i
  exacts [(Real.exp_pos _).le, sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num)),
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num)),
    sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).le]
/-- Four-atom quantile probability measure on `Fin 4` realizing binary exponential-risk outcomes. -/
noncomputable def ex7UYMeasure : Measure (Fin 4) :=
  ∑ i : Fin 4, ENNReal.ofReal (ex7UYRealWeight i) • Measure.dirac i
instance instIsProbabilityMeasureEx7UYMeasure : IsProbabilityMeasure ex7UYMeasure where
  measure_univ := by
    have hn := ex7UYRealWeight_nonneg
    simp only [ex7UYMeasure, Fin.sum_univ_four, add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add (hn 0) (hn 1),
      ← ENNReal.ofReal_add (add_nonneg (hn 0) (hn 1)) (hn 2),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (hn 0) (hn 1)) (hn 2)) (hn 3)]
    rw [show ex7UYRealWeight 0 + ex7UYRealWeight 1 + ex7UYRealWeight 2 + ex7UYRealWeight 3 = 1
      by simp only [ex7UYRealWeight]; ring, ENNReal.ofReal_one]
/-- Product exogenous probability measure on `Ex7Omega`. -/
noncomputable def ex7Measure : Measure Ex7Omega :=
  (finiteUniformMeasure Bool).prod
    ((finiteUniformMeasure Bool).prod ((finiteUniformMeasure (Fin 10)).prod ex7UYMeasure))
instance instIsProbabilityMeasureEx7Measure : IsProbabilityMeasure ex7Measure := by
  unfold ex7Measure; infer_instance
/-- Binary `{0, 1}` outcome mechanism $f_Y(x, z, w, u_Y) = \mathbf{1}(u_Y \le x + x z + w)$. -/
def ex7BinaryFY (x z w : Bool) (uY : Fin 4) : ℝ :=
  if uY.1 ≤ (if x then 1 else 0) + (if x && z then 1 else 0) + (if w then 1 else 0) then 1 else 0
/-- **Printed Example 7 SFM**: genuine binary-outcome
Markovian SFM (`Z, X ~ Bern(0.5)`, `W ~ Bern(0.5 + 0.1 X)`, `Y ~ Bern(exp(X + X Z + W - 3))`). -/
def ex7PrintedSFM : StandardFairnessModel Ex7Omega Bool Bool Bool Bool Bool (Fin 10) (Fin 4) :=
  ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2.1, fun ω ↦ ω.2.2.2, id, fun _ uX ↦ uX,
    fun x _ uW ↦ decide (uW.1 < if x then 6 else 5), ex7BinaryFY⟩
/-- **Repaired Example 7 SFM (`ex7ConfoundedWSFM`)**: genuine binary-outcome Markovian SFM with
$Z \to W$ edge `W ~ Bern(0.4 + 0.2 X + 0.2 Z)` and `Y ~ Bern(exp(X + X Z + W - 3))`. -/
def ex7ConfoundedWSFM :
    StandardFairnessModel Ex7Omega Bool Bool Bool Bool Bool (Fin 10) (Fin 4) :=
  ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2.1, fun ω ↦ ω.2.2.2, id, fun _ uX ↦ uX,
    fun x z uW ↦ decide (uW.1 < 4 + (if x then 2 else 0) + (if z then 2 else 0)), ex7BinaryFY⟩
private theorem prod4_apply {α0 α1 α2 α3 : Type*} [MeasurableSpace α0] [MeasurableSpace α1]
    [MeasurableSpace α2] [MeasurableSpace α3] (μ0 : Measure α0) (μ1 : Measure α1)
    (μ2 : Measure α2) (μ3 : Measure α3) [SFinite μ1] [SFinite μ2] [SFinite μ3]
    (B0 : Set α0) (B1 : Set α1) (B2 : Set α2) (B3 : Set α3) :
    (μ0.prod (μ1.prod (μ2.prod μ3))) (B0 ×ˢ (B1 ×ˢ (B2 ×ˢ B3))) =
      μ0 B0 * μ1 B1 * μ2 B2 * μ3 B3 := by
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]; ring
private theorem iIndep_exog_prod4 {UZ UX UW UY ZVal XVal WVal : Type*}
    [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY]
    (μ0 : Measure UZ) (μ1 : Measure UX) (μ2 : Measure UW) (μ3 : Measure UY)
    [IsProbabilityMeasure μ0] [IsProbabilityMeasure μ1]
    [IsProbabilityMeasure μ2] [IsProbabilityMeasure μ3]
    (M : StandardFairnessModel (UZ × UX × UW × UY) ZVal XVal WVal UZ UX UW UY)
    (huZ : M.uZ = fun ω ↦ ω.1) (huX : M.uX = fun ω ↦ ω.2.1)
    (huW : M.uW = fun ω ↦ ω.2.2.1) (huY : M.uY = fun ω ↦ ω.2.2.2) :
    iIndep M.exogMeasurableSpace (μ0.prod (μ1.prod (μ2.prod μ3))) := by
  let μ := μ0.prod (μ1.prod (μ2.prod μ3))
  rw [iIndep_iff]; intro s f hf
  let g : Fin 4 → Set (UZ × UX × UW × UY) := fun i ↦ if i ∈ s then f i else Set.univ
  have hg (i : Fin 4) : MeasurableSet[M.exogMeasurableSpace i] (g i) :=
    if hi : i ∈ s then by simpa [g, hi] using hf i hi else by simp [g, hi]
  obtain ⟨B0, -, hB0⟩ := hg 0; obtain ⟨B1, -, hB1⟩ := hg 1
  obtain ⟨B2, -, hB2⟩ := hg 2; obtain ⟨B3, -, hB3⟩ := hg 3
  have hInter : (⋂ i ∈ s, f i) = B0 ×ˢ (B1 ×ˢ (B2 ×ˢ B3)) := by
    ext ⟨b0, b1, b2, b3⟩
    have hAll : (∀ i ∈ s, (b0, b1, b2, b3) ∈ f i) ↔ ∀ i : Fin 4, (b0, b1, b2, b3) ∈ g i :=
      ⟨fun h i ↦ by by_cases hi : i ∈ s <;> simp [g, hi, h],
        fun h i hi ↦ by simpa [g, hi] using h i⟩
    have h4 : (∀ i : Fin 4, (b0, b1, b2, b3) ∈ g i) ↔ (b0, b1, b2, b3) ∈ g 0 ∧
        (b0, b1, b2, b3) ∈ g 1 ∧ (b0, b1, b2, b3) ∈ g 2 ∧ (b0, b1, b2, b3) ∈ g 3 :=
      ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun h i ↦ by fin_cases i <;> tauto⟩
    rw [Set.mem_iInter₂, hAll, h4, ← hB0, ← hB1, ← hB2, ← hB3, huZ, huX, huW, huY]; rfl
  have hProd : (∏ i ∈ s, μ (f i)) = ∏ i : Fin 4, μ (g i) := by
    rw [← Finset.prod_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [g, hi]]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [g, hi]
  have h0 : g 0 = B0 ×ˢ (.univ ×ˢ (.univ ×ˢ .univ)) := by ext ⟨_, _, _, _⟩; simp [← hB0, huZ]
  have h1 : g 1 = .univ ×ˢ (B1 ×ˢ (.univ ×ˢ .univ)) := by ext ⟨_, _, _, _⟩; simp [← hB1, huX]
  have h2 : g 2 = .univ ×ˢ (.univ ×ˢ (B2 ×ˢ .univ)) := by ext ⟨_, _, _, _⟩; simp [← hB2, huW]
  have h3 : g 3 = .univ ×ˢ (.univ ×ˢ (.univ ×ˢ B3)) := by ext ⟨_, _, _, _⟩; simp [← hB3, huY]
  change μ (⋂ i ∈ s, f i) = ∏ i ∈ s, μ (f i)
  rw [hInter, hProd, Fin.prod_univ_four, h0, h1, h2, h3]
  simp only [μ, prod4_apply, measure_univ]; ring
private theorem isMarkovian_ex7_of_projections
    (M : StandardFairnessModel Ex7Omega Bool Bool Bool Bool Bool (Fin 10) (Fin 4))
    (huZ : M.uZ = fun ω ↦ ω.1) (huX : M.uX = fun ω ↦ ω.2.1)
    (huW : M.uW = fun ω ↦ ω.2.2.1) (huY : M.uY = fun ω ↦ ω.2.2.2) :
    M.IsMarkovian ex7Measure :=
  ⟨measurable_of_finite _, measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    measurable_of_finite _, measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    iIndep_exog_prod4 _ _ _ _ M huZ huX huW huY⟩
/-- Both `ex7PrintedSFM` and `ex7ConfoundedWSFM` are Markovian binary-outcome SFMs. -/
theorem ex7Models_isMarkovian_and_binary :
    ex7PrintedSFM.IsMarkovian ex7Measure ∧ ex7ConfoundedWSFM.IsMarkovian ex7Measure ∧
      (∀ ω, ex7PrintedSFM.obsY ω = 0 ∨ ex7PrintedSFM.obsY ω = 1) ∧
      (∀ ω, ex7ConfoundedWSFM.obsY ω = 0 ∨ ex7ConfoundedWSFM.obsY ω = 1) := by
  have hBin (x z w uY) : ex7BinaryFY x z w uY = 0 ∨ ex7BinaryFY x z w uY = 1 := by
    dsimp [ex7BinaryFY]; split_ifs <;> simp
  exact ⟨isMarkovian_ex7_of_projections ex7PrintedSFM rfl rfl rfl rfl,
    isMarkovian_ex7_of_projections ex7ConfoundedWSFM rfl rfl rfl rfl,
    fun _ ↦ hBin _ _ _ _, fun _ ↦ hBin _ _ _ _⟩
private theorem dirac_sum_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ≥0∞) (a : α) :
    (∑ i : α, w i • Measure.dirac i) {a} = w a := by
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton a), smul_eq_mul]
  rw [Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
private theorem ex7Measure_real_singleton (b0 b1 : Bool) (uW : Fin 10) (uY : Fin 4) :
    ex7Measure.real {(b0, b1, uW, uY)} = (1 / 40 : ℝ) * ex7UYRealWeight uY := by
  have hS : ({(b0, b1, uW, uY)} : Set Ex7Omega) = {b0} ×ˢ ({b1} ×ˢ ({uW} ×ˢ {uY})) := by
    ext ⟨_, _, _, _⟩; simp [Prod.mk.injEq]
  rw [measureReal_def, hS, ex7Measure, prod4_apply, finiteUniformMeasure_singleton,
    finiteUniformMeasure_singleton, finiteUniformMeasure_singleton, ex7UYMeasure,
    dirac_sum_singleton]
  simp only [Fintype.card_bool, Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (ex7UYRealWeight_nonneg uY)]
  ring
private theorem sum_fin10_real (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; abel
private theorem sum_ex7UYRealWeight_mul (x z w : Bool) :
    (∑ uY : Fin 4, (1 / 40 : ℝ) * ex7UYRealWeight uY * ex7BinaryFY x z w uY) =
      (1 / 40 : ℝ) * Real.exp (boolIndicator x + boolIndicator x * boolIndicator z +
        boolIndicator w - 3) := by
  rw [Fin.sum_univ_four]; cases x <;> cases z <;> cases w <;>
    simp only [ex7BinaryFY, ex7UYRealWeight, boolIndicator_false, boolIndicator_true,
      Bool.and_self, Bool.true_and, Bool.false_and, ↓reduceIte, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, show (3 : Fin 4).1 = 3 from rfl] <;> norm_num <;> ring
private theorem integral_ex7BinaryFY (x z w : Bool) :
    (∫ ω : Ex7Omega, ex7BinaryFY x z w ω.2.2.2 ∂ex7Measure) =
      Real.exp (boolIndicator x + boolIndicator x * boolIndicator z + boolIndicator w - 3) := by
  rw [integral_fintype Integrable.of_finite]
  simp only [ex7Measure_real_singleton, smul_eq_mul, Fintype.sum_prod_type, sum_ex7UYRealWeight_mul,
    Fintype.sum_bool, sum_fin10_real]; ring
/-- Both Example 7 binary SFMs realize $p_y(x, z, w) = \exp(x + x z + w - 3)$. -/
theorem ex7Models_outcomeRisk (x z w : Bool) :
    ex7PrintedSFM.outcomeRisk ex7Measure x z w =
      Real.exp (boolIndicator x + boolIndicator x * boolIndicator z + boolIndicator w - 3) ∧
    ex7ConfoundedWSFM.outcomeRisk ex7Measure x z w =
      Real.exp (boolIndicator x + boolIndicator x * boolIndicator z + boolIndicator w - 3) :=
  ⟨integral_ex7BinaryFY x z w, integral_ex7BinaryFY x z w⟩
private theorem ex7_poExpMarginal_eq_sum
    (M : StandardFairnessModel Ex7Omega Bool Bool Bool Bool Bool (Fin 10) (Fin 4))
    (huZ : M.uZ = fun ω ↦ ω.1) (huW : M.uW = fun ω ↦ ω.2.2.1)
    (huY : M.uY = fun ω ↦ ω.2.2.2) (hfZ : M.fZ = id) (hfY : M.fY = ex7BinaryFY) (xy xw : Bool) :
    M.poExpMarginal ex7Measure xy xw = (1 / 20 : ℝ) * ∑ z : Bool, ∑ uW : Fin 10,
      Real.exp (boolIndicator xy + boolIndicator xy * boolIndicator z +
        boolIndicator (M.fW xw z uW) - 3) := by
  change condExpEvent ex7Measure (M.poYNested xy xw) Set.univ = _
  have hEq : M.poYNested xy xw = fun ω : Ex7Omega ↦
      ex7BinaryFY xy ω.1 (M.fW xw ω.1 ω.2.2.1) ω.2.2.2 :=
    funext fun ω ↦ by
      change M.fY xy (M.fZ (M.uZ ω)) (M.fW xw (M.fZ (M.uZ ω)) (M.uW ω)) (M.uY ω) = _
      rw [huZ, huW, huY, hfZ, hfY]; rfl
  rw [condExpEvent_univ, hEq, integral_fintype Integrable.of_finite]
  simp only [ex7Measure_real_singleton, smul_eq_mul, Fintype.sum_prod_type]
  simp_rw [sum_ex7UYRealWeight_mul, Fintype.sum_bool, ← Finset.mul_sum]; ring
/-- **Eq. (130) (`A6RRORScale.tex` l. 91)**:
$\mathbb{E}[Y_{1, W_0}] = \frac{1}{4}(1+2e^{-1}+e^{-2})$. -/
theorem ex7PrintedSFM_poExpMarginal_true_false :
    ex7PrintedSFM.poExpMarginal ex7Measure true false =
      (1 / 4 : ℝ) * (1 + 2 * Real.exp (-1) + Real.exp (-2)) := by
  rw [ex7_poExpMarginal_eq_sum ex7PrintedSFM rfl rfl rfl rfl rfl, Fintype.sum_bool,
    sum_fin10_real, sum_fin10_real]; simp [ex7PrintedSFM]; norm_num; ring
/-- **Eq. (131) (`A6RRORScale.tex` l. 92)**:
$\mathbb{E}[Y_{0, W_0}] = \frac{1}{4}(2e^{-3}+2e^{-2})$. -/
theorem ex7PrintedSFM_poExpMarginal_false_false :
    ex7PrintedSFM.poExpMarginal ex7Measure false false =
      (1 / 4 : ℝ) * (2 * Real.exp (-3) + 2 * Real.exp (-2)) := by
  rw [ex7_poExpMarginal_eq_sum ex7PrintedSFM rfl rfl rfl rfl rfl, Fintype.sum_bool,
    sum_fin10_real, sum_fin10_real]; simp [ex7PrintedSFM]; norm_num; ring
/-- **Eq. (132) (`A6RRORScale.tex` l. 93)**:
$\mathbb{E}[Y_{0, W_1}] = \frac{1}{5}(2e^{-3}+3e^{-2})$. -/
theorem ex7PrintedSFM_poExpMarginal_false_true :
    ex7PrintedSFM.poExpMarginal ex7Measure false true =
      (1 / 5 : ℝ) * (2 * Real.exp (-3) + 3 * Real.exp (-2)) := by
  rw [ex7_poExpMarginal_eq_sum ex7PrintedSFM rfl rfl rfl rfl rfl, Fintype.sum_bool,
    sum_fin10_real, sum_fin10_real]; simp [ex7PrintedSFM]; norm_num; ring
/-- **Eq. (133) (`A6RRORScale.tex` l. 94)**:
$\mathbb{E}[Y_{1, W_1}] = \frac{1}{10}(3+5e^{-1}+2e^{-2})$. -/
theorem ex7PrintedSFM_poExpMarginal_true_true :
    ex7PrintedSFM.poExpMarginal ex7Measure true true =
      (1 / 10 : ℝ) * (3 + 5 * Real.exp (-1) + 2 * Real.exp (-2)) := by
  rw [ex7_poExpMarginal_eq_sum ex7PrintedSFM rfl rfl rfl rfl rfl, Fintype.sum_bool,
    sum_fin10_real, sum_fin10_real]; simp [ex7PrintedSFM]; norm_num; ring
/-- **Erratum #5 (`A6RRORScale.tex` line 99)**: in `ex7PrintedSFM`, `drrIRR` equals `1`. -/
theorem ex7PrintedSFM_drrIRR_eq_one : ex7PrintedSFM.drrIRR ex7Measure false true = 1 := by
  rw [StandardFairnessModel.drrIRR, ex7PrintedSFM_poExpMarginal_true_false,
    ex7PrintedSFM_poExpMarginal_false_false, ex7PrintedSFM_poExpMarginal_false_true,
    ex7PrintedSFM_poExpMarginal_true_true]
  have h00 : (1 / 4 : ℝ) * (2 * Real.exp (-3) + 2 * Real.exp (-2)) ≠ 0 := by positivity
  have h11 : (1 / 10 : ℝ) * (3 + 5 * Real.exp (-1) + 2 * Real.exp (-2)) ≠ 0 := by positivity
  have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hexp3 : Real.exp (-3) = Real.exp (-1) * (Real.exp (-1) * Real.exp (-1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero h00 h11), one_mul, hexp2, hexp3]; ring
/-- In `ex7ConfoundedWSFM`, `StrDLRILRZero` holds (`log p_y = (X + X Z - 3) + W`). -/
theorem ex7ConfoundedWSFM_strDLRILRZero : ex7ConfoundedWSFM.StrDLRILRZero ex7Measure := by
  refine Or.inl ⟨fun x z ↦ boolIndicator x + boolIndicator x * boolIndicator z - 3,
    fun _ w ↦ boolIndicator w, fun x z w ↦ ?_⟩
  rw [(ex7Models_outcomeRisk x z w).2]; congr 1; ring
/-- **Repaired Example 7**: in `ex7ConfoundedWSFM` (with the
$Z \to W$ edge $W \sim \mathrm{Bern}(0.4 + 0.2 X + 0.2 Z)$), `StrDLRILRZero` holds yet
`drrIRR ≠ 1`, establishing non-admissibility of `drrIRR` while `xDLRILR = 0`. -/
theorem ex7ConfoundedWSFM_drrIRR_ne_one :
    ex7ConfoundedWSFM.StrDLRILRZero ex7Measure ∧
      ex7ConfoundedWSFM.drrIRR ex7Measure false true ≠ 1 ∧
      ex7ConfoundedWSFM.xDLRILR ex7Measure false true false = 0 := by
  refine ⟨ex7ConfoundedWSFM_strDLRILRZero, ?_, ex7ConfoundedWSFM.xDLRILR_eq_zero_of_strDLRILRZero
    MeasurableSet.of_discrete Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
    Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
    ex7ConfoundedWSFM_strDLRILRZero⟩
  have hEval (xy xw : Bool) :=
    ex7_poExpMarginal_eq_sum ex7ConfoundedWSFM rfl rfl rfl rfl rfl xy xw
  have hPos (xy xw : Bool) : 0 < ex7ConfoundedWSFM.poExpMarginal ex7Measure xy xw := by
    rw [hEval, Fintype.sum_bool, sum_fin10_real, sum_fin10_real]; positivity
  rw [StandardFairnessModel.drrIRR, div_mul_div_comm, ne_eq,
    div_eq_iff (mul_ne_zero (hPos false false).ne' (hPos true true).ne'), one_mul,
    hEval, hEval, hEval, hEval]
  simp only [Fintype.sum_bool, sum_fin10_real, ex7ConfoundedWSFM, boolIndicator_true,
    boolIndicator_false]; norm_num
  have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have hexp3 : Real.exp (-3) = Real.exp (-1) * (Real.exp (-1) * Real.exp (-1)) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  intro heq; rw [hexp2, hexp3] at heq
  have hpos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  exact (show 0 < (1 / 100 : ℝ) * (Real.exp (-1)) ^ 2 * (1 - Real.exp (-1)) ^ 3 by
    positivity).ne' (by linear_combination heq)
/-- **Erratum #6 (`A6RRORScale.tex` Theorem 3, line 128)**: on the Markovian binary-outcome SFM
`ex7PrintedSFM`, `tvlrPrinted = 0` whereas `xTLR + xSLR + xTLRSLR = tvlr = 8 / 5 ≠ 0`. -/
theorem tvlrPrinted_eq_zero_counterexample :
    let M := ex7PrintedSFM; let μ := ex7Measure
    M.IsMarkovian μ ∧ M.tvlrPrinted μ true = 0 ∧ M.tvlr μ false true = 8 / 5 ∧
      M.tvlrPrinted μ true ≠
        M.xTLR μ false true false + M.xSLR μ false true + M.xTLRSLR μ false true := by
  have htvlr : ex7PrintedSFM.tvlr ex7Measure false true = 8 / 5 := by
    have hCond (x : Bool) : condExpEvent ex7Measure (ex7PrintedSFM.obsLogRisk ex7Measure)
        (ex7PrintedSFM.eventX x) = if x then -9 / 10 else -5 / 2 := by
      rw [condExpEvent_eq_div _ _ MeasurableSet.of_discrete,
        ← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite,
        measureReal_def]
      have hLog (ω : Ex7Omega) : ex7PrintedSFM.obsLogRisk ex7Measure ω =
          boolIndicator ω.2.1 + boolIndicator ω.2.1 * boolIndicator ω.1 +
            boolIndicator (decide (ω.2.2.1.1 < if ω.2.1 then 6 else 5)) - 3 := by
        rw [StandardFairnessModel.obsLogRisk, ex7PrintedSFM.poRisk_obs,
          (ex7Models_outcomeRisk _ _ _).1, Real.log_exp]; rfl
      have hEv : ex7PrintedSFM.eventX x = Set.univ ×ˢ ({x} ×ˢ (Set.univ ×ˢ Set.univ)) := by
        ext ⟨_, b1, _, _⟩; rw [StandardFairnessModel.mem_eventX]
        change b1 = x ↔ _; simp
      have hex7 := prod4_apply (finiteUniformMeasure Bool) (finiteUniformMeasure Bool)
        (finiteUniformMeasure (Fin 10)) ex7UYMeasure Set.univ {x} Set.univ Set.univ
      change ex7Measure _ = _ at hex7
      rw [hEv, hex7]; simp only [measure_univ,
        finiteUniformMeasure_singleton x, Fintype.card_bool, Nat.cast_ofNat, one_mul, mul_one,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, ex7Measure_real_singleton, smul_eq_mul, hLog,
        Set.indicator_apply, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and, and_true,
        Fintype.sum_prod_type]
      cases x <;> · simp only [↓reduceIte, boolIndicator_true, boolIndicator_false,
        Fintype.sum_bool, sum_fin10_real, Fin.sum_univ_four, ex7UYRealWeight]; norm_num; ring
    rw [ex7PrintedSFM.tvlr_eq_condExpEvent_obsLogRisk, hCond true, hCond false]; norm_num
  refine ⟨ex7Models_isMarkovian_and_binary.1, ex7PrintedSFM.tvlrPrinted_eq_zero ex7Measure true,
    htvlr, ?_⟩
  rw [← ex7PrintedSFM.tvlr_eq_xTLR_add_xSLR_add_xTLRSLR ex7Measure false true, htvlr,
    ex7PrintedSFM.tvlrPrinted_eq_zero ex7Measure true]; norm_num

/-! ### 6. Binary-Outcome Log-Odds SFM Witness with Strict Interior Risks -/

/-- Sample space `Bool × Fin 10 × Bool × ℝ` for the binary-outcome log-odds SFM witness. -/
abbrev LogOddsOmega : Type := Bool × Fin 10 × Bool × ℝ
local instance instIsProbabilityMeasureRestrictIcc01 :
    IsProbabilityMeasure (Measure.restrict (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1)) where
  measure_univ := by simp [Real.volume_Icc]
/-- Product exogenous probability measure on `LogOddsOmega` with uniform `Icc 0 1` noise. -/
noncomputable def logOddsMeasure : Measure LogOddsOmega :=
  (finiteUniformMeasure Bool).prod ((finiteUniformMeasure (Fin 10)).prod
    ((finiteUniformMeasure Bool).prod (Measure.restrict volume (Set.Icc (0 : ℝ) 1))))
instance instIsProbabilityMeasureLogOddsMeasure : IsProbabilityMeasure logOddsMeasure := by
  unfold logOddsMeasure; infer_instance
/-- Genuine binary-outcome Markovian SFM witness on `LogOddsOmega` with active confounding and
mediation and strict `0 < outcomeRisk < 1` everywhere, satisfying both `StrTLOSLOZero` and
`StrDLOILOZero`. -/
noncomputable def logOddsWitnessSFM :
    StandardFairnessModel LogOddsOmega Bool Bool ℝ Bool (Fin 10) Bool ℝ :=
  ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2.1, fun ω ↦ ω.2.2.2, id,
    fun z uX ↦ decide (uX.1 < if z then 7 else 5),
    fun x z uW ↦ boolIndicator x + boolIndicator z + boolIndicator uW,
    fun x z w uY ↦
      if uY < expit ((1 / 4) * boolIndicator x + (1 / 4) * boolIndicator z + (1 / 4) * w - 1 / 2)
      then 1 else 0⟩
private theorem logOddsWitnessSFM_outcomeRisk (x z : Bool) (w : ℝ) :
    logOddsWitnessSFM.outcomeRisk logOddsMeasure x z w =
      expit ((1 / 4) * boolIndicator x + (1 / 4) * boolIndicator z + (1 / 4) * w - 1 / 2) := by
  set c := expit ((1 / 4) * boolIndicator x + (1 / 4) * boolIndicator z + (1 / 4) * w - 1 / 2)
  have hEq : logOddsWitnessSFM.poYXZW x z w =
      (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.Iio c))).indicator 1 := by
    ext ⟨_, _, _, uY⟩
    simp [StandardFairnessModel.poYXZW_apply, logOddsWitnessSFM, c, Set.indicator_apply]
  have hM : MeasurableSet (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ Set.Iio c)) :
      Set LogOddsOmega) :=
    MeasurableSet.univ.prod (MeasurableSet.univ.prod (MeasurableSet.univ.prod measurableSet_Iio))
  have hI : Set.Iio c ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 c := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h2, h1, (h2.trans (expit_lt_one _)).le⟩⟩
  rw [StandardFairnessModel.outcomeRisk_def, hEq, integral_indicator_one hM, measureReal_def,
    logOddsMeasure, prod4_apply, measure_univ, measure_univ,
    Measure.restrict_apply measurableSet_Iio, hI, Real.volume_Ico, sub_zero, one_mul, one_mul,
    one_mul, ENNReal.toReal_ofReal (expit_pos _).le]
/-- Verification of `logOddsWitnessSFM`: Markovianity, binary `{0, 1}` outcomes, strict interior
risks `0 < outcomeRisk < 1` everywhere, active confounding and mediation, `StrTLOSLOZero` and
`StrDLOILOZero`, and vanishing `xTLOSLO` and `xDLOILO`. -/
theorem logOddsWitnessSFM_verified :
    let M := logOddsWitnessSFM; let μ := logOddsMeasure
    M.IsMarkovian μ ∧ (∀ ω, M.obsY ω = 0 ∨ M.obsY ω = 1) ∧
      (∀ x z w, 0 < M.outcomeRisk μ x z w ∧ M.outcomeRisk μ x z w < 1) ∧
      ¬ M.FXIndepZ ∧ ¬ M.FWIndepX ∧ M.StrTLOSLOZero μ ∧ M.StrDLOILOZero μ ∧
      M.xTLOSLO μ false true = 0 ∧ M.xDLOILO μ false true false = 0 := by
  have hM : logOddsWitnessSFM.IsMarkovian logOddsMeasure := by
    have hLin : Measurable (fun p : Bool × Bool × ℝ × ℝ ↦ (1 / 4) * boolIndicator p.1 +
        (1 / 4) * boolIndicator p.2.1 + (1 / 4) * p.2.2.1 - 1 / 2) :=
      (((measurable_const.mul ((measurable_of_finite boolIndicator).comp measurable_fst)).add
        (measurable_const.mul ((measurable_of_finite boolIndicator).comp measurable_snd.fst))).add
          (measurable_const.mul measurable_snd.snd.fst)).sub measurable_const
    exact ⟨measurable_fst, measurable_snd.fst, measurable_snd.snd.fst, measurable_snd.snd.snd,
      measurable_id, measurable_of_finite _, measurable_of_finite _,
      Measurable.ite (measurableSet_lt measurable_snd.snd.snd (measurable_expit.comp hLin))
        measurable_const measurable_const,
      iIndep_exog_prod4 _ _ _ _ logOddsWitnessSFM rfl rfl rfl rfl⟩
  have hBin (ω : LogOddsOmega) : logOddsWitnessSFM.obsY ω = 0 ∨ logOddsWitnessSFM.obsY ω = 1 := by
    rw [logOddsWitnessSFM.obsY_apply]; dsimp [logOddsWitnessSFM]; split_ifs <;> simp
  have hStrT : logOddsWitnessSFM.StrTLOSLOZero logOddsMeasure :=
    Or.inl ⟨fun x uW ↦ (1 / 2) * boolIndicator x + (1 / 4) * boolIndicator uW,
      fun z _ ↦ (1 / 2) * boolIndicator z - 1 / 2, fun x z uW ↦ by
        rw [logOddsWitnessSFM_outcomeRisk]; dsimp [logOddsWitnessSFM]; congr 1; ring⟩
  have hStrD : logOddsWitnessSFM.StrDLOILOZero logOddsMeasure :=
    Or.inl ⟨fun x _ ↦ (1 / 4) * boolIndicator x,
      fun z w ↦ (1 / 4) * boolIndicator z + (1 / 4) * w - 1 / 2, fun x z w ↦ by
        rw [logOddsWitnessSFM_outcomeRisk]; congr 1; ring⟩
  have hEv (x : Bool) : logOddsMeasure (logOddsWitnessSFM.eventX x) ≠ 0 := by
    let u0 : Fin 10 := if x then 0 else 9
    have hSub : ({false} ×ˢ ({u0} ×ˢ (Set.univ ×ˢ Set.univ))) ⊆ logOddsWitnessSFM.eventX x := by
      rintro ⟨b0, b1, _, _⟩ ⟨rfl, rfl, -, -⟩
      change decide (u0.1 < if false then 7 else 5) = x; cases x <;> decide
    intro h0; have h1 := measure_mono_null hSub h0
    rw [logOddsMeasure, prod4_apply, finiteUniformMeasure_singleton,
      finiteUniformMeasure_singleton, measure_univ, measure_univ] at h1; norm_num at h1
  have hInt (xy xw : Bool) : Integrable
      (fun ω ↦ logit (logOddsWitnessSFM.poRiskNested logOddsMeasure xy xw ω)) logOddsMeasure := by
    let q : Bool × Bool → ℝ := fun p ↦ (1 / 4) * boolIndicator xy + (1 / 4) * boolIndicator p.1 +
      (1 / 4) * (boolIndicator xw + boolIndicator p.1 + boolIndicator p.2) - 1 / 2
    have hEq : (fun ω ↦ logit (logOddsWitnessSFM.poRiskNested logOddsMeasure xy xw ω)) =
        fun ω : LogOddsOmega ↦ q (ω.1, ω.2.2.1) := funext fun ω ↦ by
      rw [StandardFairnessModel.poRiskNested_def, logOddsWitnessSFM_outcomeRisk, logit_expit]; rfl
    rw [hEq]; exact Integrable.of_bound
      ((measurable_of_finite q).comp (measurable_fst.prodMk measurable_snd.snd.fst)
        ).aestronglyMeasurable 2 (Filter.Eventually.of_forall fun ω ↦ by
          dsimp [q]; cases xy <;> cases xw <;> cases ω.1 <;> cases ω.2.2.1 <;> norm_num)
  refine ⟨hM, hBin,
    fun x z w ↦ by rw [logOddsWitnessSFM_outcomeRisk]; exact ⟨expit_pos _, expit_lt_one _⟩,
    fun ⟨gX, hgX⟩ ↦ Bool.false_ne_true ((hgX false 5).trans (hgX true 5).symm),
    fun ⟨gW, hgW⟩ ↦ by
      have h := (hgW false false false).trans (hgW true false false).symm
      dsimp [logOddsWitnessSFM] at h; norm_num at h,
    hStrT, hStrD,
    logOddsWitnessSFM.xTLOSLO_eq_zero_of_strTLOSLOZero hM (hEv false) (hEv true)
      (hInt false false) (hInt true true) hStrT,
    logOddsWitnessSFM.xDLOILO_eq_zero_of_strDLOILOZero
      (hM.measurable_obsX (measurableSet_singleton false))
      (hInt true true).integrableOn (hInt false true).integrableOn
      (hInt true false).integrableOn (hInt false false).integrableOn hStrD⟩

end Papers.arxiv_2411_08861
