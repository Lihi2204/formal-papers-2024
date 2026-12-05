module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. William Townes, "Exponential tilting of
   subweibull distributions", arXiv:2407.11386, https://arxiv.org/abs/2407.11386. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TwoSidedLaplace
public import Mathlib.Data.EReal.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2407_11386.Laplace
public import Papers.arxiv_2407_11386.Subweibull

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Exponential Tilting of Sub-Weibull Distributions

Formalization of Section 4 of F. William Townes, *"Exponential tilting of subweibull
distributions"* (`arXiv:2407.11386v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2407_11386.tiltedMeasure` and `Papers.arxiv_2407_11386.expTiltedLaw`:
  exponentially tilted measure `μ.tilted (fun ω ↦ θ * X ω)` and pushforward distribution on `ℝ`,
  with CDF formula `expTiltedLaw_Iic` and `θ ↦ -θ` inversion duality
  `tiltedMeasure_tiltedMeasure_neg`.
- `Papers.arxiv_2407_11386.HasLightRightTail`, `Papers.arxiv_2407_11386.HasLightLeftTail`,
  `Papers.arxiv_2407_11386.HasLightTail`, `Papers.arxiv_2407_11386.tiltRightBound`, and
  `Papers.arxiv_2407_11386.tiltLeftBound`:
  light-tail predicates and extended-real tilting bounds `(-S, T)`.
- `Papers.arxiv_2407_11386.expTiltedLaw_subexponential_and_mgf` and
  `Papers.arxiv_2407_11386.exists_tilt_interval_subexponential_mgf`:
  existence, `1`-sub-Weibullness, and shifted moment-generating function formula on
  `(-S - θ, T - θ)` for `θ ∈ (-S, T)`.
- `Papers.arxiv_2407_11386.subweibullRadius_tiltedMeasure_nonneg` and
  `Papers.arxiv_2407_11386.isSubweibull_tiltedMeasure_nonneg`:
  preservation of the `q`-sub-Weibull property and radius of convergence (`q > 1`) for
  a.e.-nonnegative random variables.
- `Papers.arxiv_2407_11386.subweibullRadius_tiltedMeasure`,
  `Papers.arxiv_2407_11386.isSubweibull_tiltedMeasure`,
  `Papers.arxiv_2407_11386.isStrictlySubweibull_tiltedMeasure`,
  `Papers.arxiv_2407_11386.not_isSubweibull_tiltedMeasure`, and their pushforward counterparts:
  preservation of `q`-sub-Weibull tails and radii (`q > 1`), strict `q`-sub-Weibull tails
  (`q ≥ 1`), and non-`q`-sub-Weibull tails (`q > 1`, under `ℒ_X(-θ) < ∞`).

## Source correspondence

- `exp_tilt.tex` (`arXiv:2407.11386v1`), Section 4:
  - Definition 4.1: `tiltedMeasure`, `expTiltedLaw`, `expTiltedLaw_Iic`,
    `isProbabilityMeasure_tiltedMeasure_of_eLaplaceTransform_lt_top`,
    `tiltedMeasure_tiltedMeasure_neg`, `expTiltedLaw_expTiltedLaw_neg`.
  - Proposition 4.1: `HasLightRightTail`, `HasLightLeftTail`,
    `HasLightTail`, `tiltRightBound`, `tiltLeftBound`, `expTiltedLaw_subexponential_and_mgf`,
    `exists_tilt_interval_subexponential_mgf`.
  - Lemma 3: `tiltedMeasure_nonneg`,
    `tiltedMeasure_nonneg_integrable_exp_rpow_of_lt`,
    `tiltedMeasure_nonneg_not_integrable_exp_rpow_of_lt`, `subweibullRadius_tiltedMeasure_nonneg`,
    `isSubweibull_tiltedMeasure_nonneg`.
  - Theorem 4.1: `subweibullRadius_tiltedMeasure`,
    `isSubweibull_tiltedMeasure`, `isSubweibull_expTiltedLaw`, `subweibullRadius_expTiltedLaw`,
    `isStrictlySubweibull_tiltedMeasure`, `isStrictlySubweibull_expTiltedLaw`,
    `not_isSubweibull_tiltedMeasure`, `not_isSubweibull_expTiltedLaw` (part (3) makes explicit the
    Laplace-domain existence condition `ℒ_X(-θ) < ∞`, with counterexample
    `expMeasure_one_not_subweibull_two_and_tilt_undef`; see `README.md` under Formalization Notes).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_11386

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

private lemma aestronglyMeasurable_exp_mul_abs_rpow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X μ) (lam q : ℝ) :
    AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ :=
  ((Real.continuous_exp.measurable.comp
    ((continuous_abs.measurable.pow_const q).const_mul (lam ^ q))).comp_aemeasurable
    hX).aestronglyMeasurable

/-! ### Exponentially tilted measures and distributions -/

section Definition

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {θ : ℝ}

/-- Exponentially tilted measure on `Ω`, tilting `μ` by `ω ↦ θ * X ω`. Totalizes to `0` when
`exp (θ * X)` is not `μ`-integrable. -/
def tiltedMeasure (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) : Measure Ω := μ.tilted (fun ω ↦ θ * X ω)

/-- Pushforward law on `ℝ` of `X` under `tiltedMeasure X μ θ`. -/
def expTiltedLaw (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) : Measure ℝ := (tiltedMeasure X μ θ).map X

/-- Unfolding lemma for `tiltedMeasure`. -/
theorem tiltedMeasure_def (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) :
    tiltedMeasure X μ θ = μ.tilted (fun ω ↦ θ * X ω) := rfl

/-- Unfolding lemma for `expTiltedLaw`. -/
theorem expTiltedLaw_def (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) :
    expTiltedLaw X μ θ = (tiltedMeasure X μ θ).map X := rfl

/-- `tiltedMeasure X μ θ` is always absolutely continuous with respect to `μ`. -/
theorem tiltedMeasure_absolutelyContinuous : tiltedMeasure X μ θ ≪ μ :=
  tilted_absolutelyContinuous _ _

/-- When `exp (θ * X)` is `μ`-integrable, `μ ≪ tiltedMeasure X μ θ`. -/
theorem absolutelyContinuous_tiltedMeasure (hθ : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    μ ≪ tiltedMeasure X μ θ := absolutelyContinuous_tilted hθ

/-- Tilting at parameter `0` leaves any probability measure unchanged. -/
@[simp] theorem tiltedMeasure_zero [IsProbabilityMeasure μ] : tiltedMeasure X μ 0 = μ := by
  rw [tiltedMeasure_def]; simpa only [zero_mul] using tilted_const μ (0 : ℝ)

/-- Tilting at parameter `0` leaves the pushforward law unchanged. -/
@[simp] theorem expTiltedLaw_zero [IsProbabilityMeasure μ] : expTiltedLaw X μ 0 = μ.map X := by
  rw [expTiltedLaw_def, tiltedMeasure_zero]

/-- Tilting twice by `θ₁` and `θ₂` combines additively when `exp (θ₁ * X)` is `μ`-integrable. -/
theorem tiltedMeasure_tiltedMeasure {θ₁ : ℝ}
    (hθ₁ : Integrable (fun ω ↦ Real.exp (θ₁ * X ω)) μ) (θ₂ : ℝ) :
    tiltedMeasure X (tiltedMeasure X μ θ₁) θ₂ = tiltedMeasure X μ (θ₁ + θ₂) := by
  rw [tiltedMeasure_def, tiltedMeasure_def, tiltedMeasure_def, tilted_tilted hθ₁]
  congr 1; ext ω; simp [add_mul]

/-- The pushforward law `expTiltedLaw X μ θ` coincides with tilting `μ.map X` by `x ↦ θ * x`. -/
theorem expTiltedLaw_eq_map_tilted (hX : AEMeasurable X μ) :
    expTiltedLaw X μ θ = (μ.map X).tilted (fun x ↦ θ * x) := by
  let X₀ : Ω → ℝ := hX.mk X
  have hX₀_m : Measurable X₀ := hX.measurable_mk
  have hX₀_ae : X =ᵐ[μ] X₀ := hX.ae_eq_mk
  have htilt_congr : tiltedMeasure X μ θ = μ.tilted (fun ω ↦ θ * X₀ ω) := by
    rw [tiltedMeasure_def]; refine tilted_congr ?_; filter_upwards [hX₀_ae] with ω hω; rw [hω]
  rw [expTiltedLaw_def, htilt_congr,
    Measure.map_congr ((tilted_absolutelyContinuous _ _).ae_eq hX₀_ae), Measure.map_congr hX₀_ae]
  ext s hs
  rw [Measure.map_apply hX₀_m hs, tilted_apply' _ _ (hX₀_m hs), tilted_apply' _ _ hs,
    setLIntegral_map hs (by fun_prop) hX₀_m]
  have hint_eq : ∫ x, Real.exp (θ * x) ∂(μ.map X₀) = ∫ y, Real.exp (θ * X₀ y) ∂μ :=
    integral_map hX₀_m.aemeasurable (by fun_prop)
  simp_rw [hint_eq]

/-- Cumulative distribution function of `expTiltedLaw X μ θ`, expressing
`(expTiltedLaw X μ θ).real (Set.Iic x)` as
`∫ t in Set.Iic x, Real.exp (θ * t) / laplaceTransform X μ (-θ) ∂(μ.map X)` whenever `X` is
`AEMeasurable` with respect to `μ`. -/
theorem expTiltedLaw_Iic (hX : AEMeasurable X μ) (x : ℝ) :
    (expTiltedLaw X μ θ).real (Set.Iic x) =
      ∫ t in Set.Iic x, Real.exp (θ * t) / laplaceTransform X μ (-θ) ∂(μ.map X) := by
  let X₀ : Ω → ℝ := hX.mk X
  have hX₀_m : Measurable X₀ := hX.measurable_mk
  have hX₀_ae : X =ᵐ[μ] X₀ := hX.ae_eq_mk
  have h_lhs : (expTiltedLaw X μ θ) (Set.Iic x) = ENNReal.ofReal
      (∫ ω in X₀ ⁻¹' Set.Iic x, Real.exp (θ * X ω) / ∫ y, Real.exp (θ * X y) ∂μ ∂μ) := by
    rw [expTiltedLaw_def, Measure.map_congr (tiltedMeasure_absolutelyContinuous.ae_eq hX₀_ae),
      Measure.map_apply hX₀_m measurableSet_Iic, tiltedMeasure_def,
      tilted_apply_eq_ofReal_integral' _ (hX₀_m measurableSet_Iic)]
  have h_rhs : (∫ t in Set.Iic x, Real.exp (θ * t) / laplaceTransform X μ (-θ) ∂(μ.map X)) =
      ∫ ω in X₀ ⁻¹' Set.Iic x, Real.exp (θ * X ω) / ∫ y, Real.exp (θ * X y) ∂μ ∂μ := by
    rw [Measure.map_congr hX₀_ae,
      setIntegral_map measurableSet_Iic (by fun_prop) hX₀_m.aemeasurable]
    refine setIntegral_congr_ae (hX₀_m measurableSet_Iic) ?_
    filter_upwards [hX₀_ae] with ω hω _; rw [hω, laplaceTransform_def]; simp only [neg_neg]
  rw [measureReal_def, h_lhs, ENNReal.toReal_ofReal (setIntegral_nonneg (hX₀_m measurableSet_Iic)
    fun _ _ ↦ div_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ ↦ (Real.exp_pos _).le)), h_rhs]

/-- Finiteness of `eLaplaceTransform X μ (-θ)` is equivalent to `exp (θ * X)` integrable. -/
theorem eLaplaceTransform_neg_lt_top_iff (hX : AEMeasurable X μ) :
    eLaplaceTransform X μ (-θ) < ⊤ ↔ Integrable (fun ω ↦ Real.exp (θ * X ω)) μ := by
  simpa only [neg_neg] using eLaplaceTransform_lt_top_iff_integrable hX (t := -θ)

/-- `tiltedMeasure X μ θ` is a probability measure when `μ ≠ 0` and `exp (θ * X)` integrable. -/
theorem isProbabilityMeasure_tiltedMeasure [NeZero μ]
    (hθ : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    IsProbabilityMeasure (tiltedMeasure X μ θ) := isProbabilityMeasure_tilted hθ

/-- `tiltedMeasure X μ θ` is a probability measure when `μ ≠ 0`, `X` is `AEMeasurable`, and
`eLaplaceTransform X μ (-θ) < ⊤`. -/
theorem isProbabilityMeasure_tiltedMeasure_of_eLaplaceTransform_lt_top [NeZero μ]
    (hX : AEMeasurable X μ) (hθ : eLaplaceTransform X μ (-θ) < ⊤) :
    IsProbabilityMeasure (tiltedMeasure X μ θ) :=
  isProbabilityMeasure_tiltedMeasure ((eLaplaceTransform_neg_lt_top_iff hX).mp hθ)

/-- `expTiltedLaw X μ θ` is a probability measure when `μ ≠ 0`, `X` is `AEMeasurable`, and
`exp (θ * X)` is `μ`-integrable. -/
theorem isProbabilityMeasure_expTiltedLaw [NeZero μ] (hX : AEMeasurable X μ)
    (hθ : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    IsProbabilityMeasure (expTiltedLaw X μ θ) := by
  have _ : IsProbabilityMeasure (tiltedMeasure X μ θ) := isProbabilityMeasure_tiltedMeasure hθ
  rw [expTiltedLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (hX.mono_ac tiltedMeasure_absolutelyContinuous)).mpr inferInstance

/-- Tilting duality: tilting `tiltedMeasure X μ θ` by `-θ` recovers `μ`. -/
theorem tiltedMeasure_tiltedMeasure_neg [IsProbabilityMeasure μ]
    (hθ : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    tiltedMeasure X (tiltedMeasure X μ θ) (-θ) = μ := by
  rw [tiltedMeasure_tiltedMeasure hθ, add_neg_cancel, tiltedMeasure_zero]

/-- Tilting duality on pushforward laws: tilting `expTiltedLaw X μ θ` by `-θ` recovers `μ.map X`.
-/
theorem expTiltedLaw_expTiltedLaw_neg [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hθ : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    expTiltedLaw id (expTiltedLaw X μ θ) (-θ) = μ.map X := by
  have hθ_map : Integrable (fun x : ℝ ↦ Real.exp (θ * x)) (μ.map X) := by
    rw [integrable_map_measure (by fun_prop) hX]; simpa only [Function.comp_def] using hθ
  have h_sum : ((fun x : ℝ ↦ θ * x) + fun x : ℝ ↦ -θ * x) = fun _ ↦ (0 : ℝ) := by ext x; simp
  have _ : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [expTiltedLaw_def, Measure.map_id, tiltedMeasure_def]
  change (expTiltedLaw X μ θ).tilted (fun x ↦ -θ * x) = μ.map X
  rw [expTiltedLaw_eq_map_tilted hX]
  exact (tilted_tilted hθ_map (fun x ↦ -θ * x)).trans (by rw [h_sum]; exact tilted_const _ 0)

end Definition

/-! ### Exponential tilting with at least one light tail -/

section LightTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- `X` has a light right tail if `eLaplaceTransform X μ (-θ) < ⊤` for some `θ > 0`. -/
def HasLightRightTail (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ eLaplaceTransform X μ (-θ) < ⊤

/-- `X` has a light left tail if `eLaplaceTransform X μ (-θ) < ⊤` for some `θ < 0`. -/
def HasLightLeftTail (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∃ θ : ℝ, θ < 0 ∧ eLaplaceTransform X μ (-θ) < ⊤

/-- `X` has at least one light tail. -/
def HasLightTail (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  HasLightRightTail X μ ∨ HasLightLeftTail X μ

/-- Upper endpoint `T = sup {θ : ℒ_X(-θ) < ∞}` of the exponential-tilting interval. -/
def tiltRightBound (X : Ω → ℝ) (μ : Measure Ω) : EReal :=
  ⨆ (θ : ℝ) (_ : eLaplaceTransform X μ (-θ) < ⊤), (θ : EReal)

/-- Left bound `S = sup {-θ : ℒ_X(-θ) < ∞}` for the exponential-tilting interval `(-S, T)`. -/
def tiltLeftBound (X : Ω → ℝ) (μ : Measure Ω) : EReal :=
  ⨆ (θ : ℝ) (_ : eLaplaceTransform X μ (-θ) < ⊤), ((-θ : ℝ) : EReal)

/-- Unfolding lemma for `HasLightRightTail`. -/
theorem hasLightRightTail_def (X : Ω → ℝ) (μ : Measure Ω) :
    HasLightRightTail X μ ↔ ∃ θ : ℝ, 0 < θ ∧ eLaplaceTransform X μ (-θ) < ⊤ := Iff.rfl

/-- Unfolding lemma for `HasLightLeftTail`. -/
theorem hasLightLeftTail_def (X : Ω → ℝ) (μ : Measure Ω) :
    HasLightLeftTail X μ ↔ ∃ θ : ℝ, θ < 0 ∧ eLaplaceTransform X μ (-θ) < ⊤ := Iff.rfl

/-- Unfolding lemma for `HasLightTail`. -/
theorem hasLightTail_def (X : Ω → ℝ) (μ : Measure Ω) :
    HasLightTail X μ ↔ HasLightRightTail X μ ∨ HasLightLeftTail X μ := Iff.rfl

/-- Unfolding lemma for `tiltRightBound`. -/
theorem tiltRightBound_def (X : Ω → ℝ) (μ : Measure Ω) :
    tiltRightBound X μ = ⨆ (θ : ℝ) (_ : eLaplaceTransform X μ (-θ) < ⊤), (θ : EReal) := rfl

/-- Unfolding lemma for `tiltLeftBound`. -/
theorem tiltLeftBound_def (X : Ω → ℝ) (μ : Measure Ω) :
    tiltLeftBound X μ = ⨆ (θ : ℝ) (_ : eLaplaceTransform X μ (-θ) < ⊤), ((-θ : ℝ) : EReal) := rfl

private lemma eLaplaceTransform_neg_zero_lt_top [IsProbabilityMeasure μ] :
    eLaplaceTransform X μ (-0) < ⊤ := by
  rw [neg_zero, eLaplaceTransform_zero, measure_univ]; exact ENNReal.one_lt_top

/-- On any probability space, `0 ≤ tiltRightBound X μ`. -/
theorem tiltRightBound_nonneg [IsProbabilityMeasure μ] : 0 ≤ tiltRightBound X μ :=
  le_iSup_of_le (0 : ℝ) (le_iSup_of_le eLaplaceTransform_neg_zero_lt_top le_rfl)

/-- On any probability space, `0 ≤ tiltLeftBound X μ`. -/
theorem tiltLeftBound_nonneg [IsProbabilityMeasure μ] : 0 ≤ tiltLeftBound X μ :=
  le_iSup_of_le (0 : ℝ) (le_iSup_of_le eLaplaceTransform_neg_zero_lt_top (by simp))

/-- If `X` has at least one light tail, `0 < tiltLeftBound X μ + tiltRightBound X μ`. -/
theorem tiltLeftBound_add_tiltRightBound_pos [IsProbabilityMeasure μ]
    (hlight : HasLightTail X μ) : 0 < tiltLeftBound X μ + tiltRightBound X μ := by
  rcases hlight with ⟨θ, hθ_pos, hθ_fin⟩ | ⟨θ, hθ_neg, hθ_fin⟩
  · exact Right.add_pos_of_nonneg_of_pos tiltLeftBound_nonneg
      ((EReal.coe_pos.mpr hθ_pos).trans_le (le_iSup_of_le θ (le_iSup_of_le hθ_fin le_rfl)))
  · exact EReal.add_pos_of_pos_of_nonneg
      ((EReal.coe_pos.mpr (neg_pos.mpr hθ_neg)).trans_le
        (le_iSup_of_le θ (le_iSup_of_le hθ_fin le_rfl)))
      tiltRightBound_nonneg

private lemma exists_tilt_endpoints (hX : AEMeasurable X μ) {θ : ℝ}
    (hθL : -tiltLeftBound X μ < (θ : EReal)) (hθR : (θ : EReal) < tiltRightBound X μ) :
    ∃ v u : ℝ, v < θ ∧ θ < u ∧ Integrable (fun ω ↦ Real.exp (v * X ω)) μ ∧
      Integrable (fun ω ↦ Real.exp (u * X ω)) μ := by
  obtain ⟨u, hu⟩ := lt_iSup_iff.mp hθR
  obtain ⟨hu_fin, hθu⟩ := lt_iSup_iff.mp hu
  obtain ⟨v, hv⟩ := lt_iSup_iff.mp (show ((-θ : ℝ) : EReal) < tiltLeftBound X μ by
    rw [EReal.coe_neg]; exact EReal.neg_lt_comm.mp hθL)
  obtain ⟨hv_fin, hvθ⟩ := lt_iSup_iff.mp hv
  exact ⟨v, u, by linarith [EReal.coe_lt_coe_iff.mp hvθ], EReal.coe_lt_coe_iff.mp hθu,
    (eLaplaceTransform_neg_lt_top_iff hX).mp hv_fin,
    (eLaplaceTransform_neg_lt_top_iff hX).mp hu_fin⟩

/-- Every `θ ∈ (-tiltLeftBound X μ, tiltRightBound X μ)` has `eLaplaceTransform X μ (-θ) < ⊤`. -/
theorem eLaplaceTransform_lt_top_of_mem_tiltInterval (hX : AEMeasurable X μ) {θ : ℝ}
    (hθL : -tiltLeftBound X μ < (θ : EReal)) (hθR : (θ : EReal) < tiltRightBound X μ) :
    eLaplaceTransform X μ (-θ) < ⊤ := by
  obtain ⟨v, u, hvθ, hθu, hv_int, hu_int⟩ := exists_tilt_endpoints hX hθL hθR
  exact (eLaplaceTransform_neg_lt_top_iff hX).mpr
    (integrable_exp_mul_of_le_of_le hv_int hu_int hvθ.le hθu.le)

/-- For any probability measure `μ`, `AEMeasurable` random variable `X`, and tilting parameter
`θ ∈ (-tiltLeftBound X μ, tiltRightBound X μ)`, `eLaplaceTransform X μ (-θ)` is finite, both `X`
under `tiltedMeasure X μ θ` and `id` under `expTiltedLaw X μ θ` are `1`-sub-Weibull, and for
every `t ∈ (-tiltLeftBound X μ - θ, tiltRightBound X μ - θ)` the exponential moments are integrable
with moment-generating function `laplaceTransform X μ (-θ - t) / laplaceTransform X μ (-θ)`. -/
theorem expTiltedLaw_subexponential_and_mgf [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    {θ : ℝ} (hθL : -tiltLeftBound X μ < (θ : EReal))
    (hθR : (θ : EReal) < tiltRightBound X μ) :
    eLaplaceTransform X μ (-θ) < ⊤ ∧ IsSubweibull 1 X (tiltedMeasure X μ θ) ∧
    IsSubweibull 1 id (expTiltedLaw X μ θ) ∧
    ∀ t : ℝ, -tiltLeftBound X μ - (θ : EReal) < (t : EReal) →
      (t : EReal) < tiltRightBound X μ - (θ : EReal) →
        Integrable (fun ω ↦ Real.exp (t * X ω)) (tiltedMeasure X μ θ) ∧
        Integrable (fun x ↦ Real.exp (t * x)) (expTiltedLaw X μ θ) ∧
        mgf X (tiltedMeasure X μ θ) t =
          laplaceTransform X μ (-θ - t) / laplaceTransform X μ (-θ) ∧
        mgf id (expTiltedLaw X μ θ) t =
          laplaceTransform X μ (-θ - t) / laplaceTransform X μ (-θ) := by
  have hθ_fin := eLaplaceTransform_lt_top_of_mem_tiltInterval hX hθL hθR
  have hθ_int := (eLaplaceTransform_neg_lt_top_iff hX).mp hθ_fin
  have _ : IsProbabilityMeasure (tiltedMeasure X μ θ) := isProbabilityMeasure_tiltedMeasure hθ_int
  have hX_tilt : AEMeasurable X (tiltedMeasure X μ θ) :=
    hX.mono_ac tiltedMeasure_absolutelyContinuous
  have h_sub_tilt : IsSubweibull 1 X (tiltedMeasure X μ θ) := by
    obtain ⟨v, u, hvθ, hθu, hv_int, hu_int⟩ := exists_tilt_endpoints hX hθL hθR
    rw [isSubweibull_one_iff_exists_mgf_nhds hX_tilt]
    refine ⟨min (u - θ) (θ - v), lt_min (sub_pos.mpr hθu) (sub_pos.mpr hvθ), fun t ht ↦ ?_⟩
    rw [tiltedMeasure_def, integrable_exp_mul_tilted_mul_iff hθ_int]
    exact integrable_exp_mul_of_le_of_le hv_int hu_int
      (by linarith [ht.1, min_le_right (u - θ) (θ - v)])
      (by linarith [ht.2, min_le_left (u - θ) (θ - v)])
  refine ⟨hθ_fin, h_sub_tilt, (isSubweibull_congr_identDistrib ⟨hX_tilt, aemeasurable_id,
    by rw [Measure.map_id, expTiltedLaw_def]⟩).mp h_sub_tilt, fun t htL htR ↦ ?_⟩
  have hθtL : -tiltLeftBound X μ < ((θ + t : ℝ) : EReal) := by
    simpa only [← EReal.coe_add, add_comm t θ] using
      (EReal.sub_lt_iff (.inl (EReal.coe_ne_bot θ)) (.inl (EReal.coe_ne_top θ))).mp htL
  have hθtR : ((θ + t : ℝ) : EReal) < tiltRightBound X μ := by
    simpa only [← EReal.coe_add, add_comm t θ] using
      (EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot θ)) (.inl (EReal.coe_ne_top θ))).mp htR
  have ht_tilt : Integrable (fun ω ↦ Real.exp (t * X ω)) (tiltedMeasure X μ θ) := by
    rw [tiltedMeasure_def, integrable_exp_mul_tilted_mul_iff hθ_int]
    exact (eLaplaceTransform_neg_lt_top_iff hX).mp
      (eLaplaceTransform_lt_top_of_mem_tiltInterval hX hθtL hθtR)
  have ht_law : Integrable (fun x ↦ Real.exp (t * x)) (expTiltedLaw X μ θ) := by
    rw [expTiltedLaw_def, integrable_map_measure (by fun_prop) hX_tilt]
    simpa only [Function.comp_def] using ht_tilt
  have hmgf_tilt : mgf X (tiltedMeasure X μ θ) t =
      laplaceTransform X μ (-θ - t) / laplaceTransform X μ (-θ) := by
    rw [tiltedMeasure_def, mgf_tilted_mul, laplaceTransform_eq_mgf_neg,
      laplaceTransform_eq_mgf_neg]; congr 2 <;> ring_nf
  exact ⟨ht_tilt, ht_law, hmgf_tilt,
    by rw [expTiltedLaw_def, congr_fun (mgf_id_map hX_tilt) t, hmgf_tilt]⟩

/-- For any probability measure `μ` and `AEMeasurable` random variable `X` having at least one
light tail (`HasLightTail X μ`), there exist nonnegative extended reals `S, T : EReal` with
`0 < S + T` such that for every `θ ∈ (-S, T)`, the exponentially tilted measure and pushforward
law exist, are `1`-sub-Weibull, and have finite moment-generating function
`laplaceTransform X μ (-θ - t) / laplaceTransform X μ (-θ)` on `(-S - θ, T - θ)`. -/
theorem exists_tilt_interval_subexponential_mgf [IsProbabilityMeasure μ] (hX : AEMeasurable X μ)
    (hlight : HasLightTail X μ) :
    ∃ S T : EReal, 0 ≤ S ∧ 0 ≤ T ∧ 0 < S + T ∧
      ∀ θ : ℝ, -S < (θ : EReal) → (θ : EReal) < T →
        eLaplaceTransform X μ (-θ) < ⊤ ∧ IsSubweibull 1 X (tiltedMeasure X μ θ) ∧
        IsSubweibull 1 id (expTiltedLaw X μ θ) ∧
        ∀ t : ℝ, -S - (θ : EReal) < (t : EReal) → (t : EReal) < T - (θ : EReal) →
          Integrable (fun ω ↦ Real.exp (t * X ω)) (tiltedMeasure X μ θ) ∧
          Integrable (fun x ↦ Real.exp (t * x)) (expTiltedLaw X μ θ) ∧
          mgf X (tiltedMeasure X μ θ) t =
            laplaceTransform X μ (-θ - t) / laplaceTransform X μ (-θ) ∧
          mgf id (expTiltedLaw X μ θ) t =
            laplaceTransform X μ (-θ - t) / laplaceTransform X μ (-θ) :=
  ⟨tiltLeftBound X μ, tiltRightBound X μ, tiltLeftBound_nonneg, tiltRightBound_nonneg,
    tiltLeftBound_add_tiltRightBound_pos hlight,
    fun _ hL hR ↦ expTiltedLaw_subexponential_and_mgf hX hL hR⟩

end LightTail

/-! ### Preservation of nonnegative sub-Weibull tails -/

section NonnegLemma

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Every `q`-sub-Weibull random variable with `q > 1` is strictly `1`-sub-Weibull. -/
theorem isStrictlySubweibull_one_of_isSubweibull_of_one_lt {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hsub : IsSubweibull q X μ) : IsStrictlySubweibull 1 X μ := by
  obtain ⟨_, r, hr, hInt⟩ := isSubweibull_def.mp hsub
  refine isStrictlySubweibull_def.mpr ⟨zero_lt_one, fun lam hlam ↦ ?_⟩
  let q' : ℝ := q / (q - 1)
  have hpq : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  let c : ℝ := q ^ (1 / q) * r
  have hc : 0 < c := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hq) _) hr
  have hcq : c ^ q = q * r ^ q := by
    dsimp [c]; rw [Real.mul_rpow (Real.rpow_nonneg (zero_lt_one.trans hq).le _) hr.le,
      ← Real.rpow_mul (zero_lt_one.trans hq).le, one_div_mul_cancel (zero_lt_one.trans hq).ne',
      Real.rpow_one]
  refine (hInt.const_mul (Real.exp ((lam / c) ^ q' / q'))).mono
    (aestronglyMeasurable_exp_mul_abs_rpow hX lam 1) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.exp_pos _).le), ← Real.exp_add, Real.exp_le_exp, Real.rpow_one, Real.rpow_one]
  have hy := Real.young_inequality_of_nonneg (mul_nonneg hc.le (abs_nonneg (X ω)))
    (div_nonneg hlam.le hc.le) hpq
  have hmul : (c * |X ω|) * (lam / c) = lam * |X ω| := by field_simp [hc.ne']
  have haq : (c * |X ω|) ^ q / q = r ^ q * |X ω| ^ q := by
    rw [Real.mul_rpow hc.le (abs_nonneg _), hcq]; field_simp [(zero_lt_one.trans hq).ne']
  rw [hmul, haq] at hy; linarith

/-- For `q > 1`, every `q`-sub-Weibull random variable has `exp (θ * X)` `μ`-integrable ∀ θ. -/
theorem integrable_exp_mul_of_isSubweibull_of_one_lt {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hsub : IsSubweibull q X μ) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * X ω)) μ := by
  have hInt : Integrable (fun ω ↦ Real.exp ((|θ| + 1) * |X ω|)) μ := by
    simpa only [Real.rpow_one] using (isStrictlySubweibull_def.mp
      (isStrictlySubweibull_one_of_isSubweibull_of_one_lt hq hX hsub)).2 (|θ| + 1) (by positivity)
  refine hInt.mono (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  calc θ * X ω ≤ |θ * X ω| := le_abs_self _
    _ = |θ| * |X ω| := abs_mul _ _
    _ ≤ (|θ| + 1) * |X ω| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

/-- Nonnegativity is preserved for `tiltedMeasure` and `expTiltedLaw`. -/
theorem tiltedMeasure_nonneg (hX : AEMeasurable X μ) (hX_nn : 0 ≤ᵐ[μ] X) (θ : ℝ) :
    0 ≤ᵐ[tiltedMeasure X μ θ] X ∧ 0 ≤ᵐ[expTiltedLaw X μ θ] id := by
  have h1 : 0 ≤ᵐ[tiltedMeasure X μ θ] X := tiltedMeasure_absolutelyContinuous hX_nn
  refine ⟨h1, ?_⟩
  rw [expTiltedLaw_def]; change ∀ᵐ x : ℝ ∂(tiltedMeasure X μ θ).map X, 0 ≤ x
  have hset : {x : ℝ | ¬ (0 ≤ x)} = (Set.Ici (0 : ℝ))ᶜ := by ext x; simp
  have hpre : X ⁻¹' (Set.Ici (0 : ℝ))ᶜ = {ω : Ω | ¬ (0 ≤ X ω)} := by ext ω; simp
  rw [ae_iff, hset, Measure.map_apply_of_aemeasurable
    (hX.mono_ac tiltedMeasure_absolutelyContinuous) measurableSet_Ici.compl, hpre]
  exact ae_iff.mp h1

private lemma integrable_exp_rpow_tilted_of_lt_integrable
    {ν : Measure Ω} [IsProbabilityMeasure ν] {q : ℝ} (hq : 1 < q) (hX : AEMeasurable X ν)
    (hX_nn : 0 ≤ᵐ[ν] X) {lam ρ : ℝ≥0} (hlr : lam < ρ)
    (hInt : Integrable (fun ω ↦ Real.exp ((ρ : ℝ) ^ q * |X ω| ^ q)) ν) (φ : ℝ) :
    Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) (tiltedMeasure X ν φ) := by
  have hsub_ν : IsSubweibull q X ν := isSubweibull_def.mpr
    ⟨zero_lt_one.trans hq, ρ, lam.coe_nonneg.trans_lt (NNReal.coe_lt_coe.mpr hlr), hInt⟩
  rw [tiltedMeasure_def,
    integrable_tilted_iff (integrable_exp_mul_of_isSubweibull_of_one_lt hq hX hsub_ν φ)]
  have h_asm : AEStronglyMeasurable
      (fun ω ↦ Real.exp (φ * X ω) • Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) ν := by
    simp_rw [smul_eq_mul, ← Real.exp_add]
    exact (Real.continuous_exp.measurable.comp
      ((measurable_id.const_mul φ).add ((continuous_abs.measurable.pow_const q).const_mul _))
      |>.comp_aemeasurable hX).aestronglyMeasurable
  rcases le_or_gt φ 0 with hφ | hφ
  · refine hInt.mono h_asm ?_
    filter_upwards [hX_nn] with ω (hω : 0 ≤ X ω)
    rw [smul_eq_mul, ← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have h1 : φ * X ω ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hφ hω
    have h2 : (lam : ℝ) ^ q * |X ω| ^ q ≤ (ρ : ℝ) ^ q * |X ω| ^ q := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow lam.coe_nonneg hlr.le (zero_lt_one.trans hq).le)
      (Real.rpow_nonneg (abs_nonneg _) _)
    linarith
  · have hq0 : 0 < q := zero_lt_one.trans hq
    have hq1 : 0 < q - 1 := sub_pos.mpr hq
    have hδ : 0 < (ρ : ℝ) ^ q - (lam : ℝ) ^ q :=
      sub_pos.mpr (Real.rpow_lt_rpow lam.coe_nonneg (NNReal.coe_lt_coe.mpr hlr) hq0)
    let xStar : ℝ := (φ / ((ρ : ℝ) ^ q - (lam : ℝ) ^ q)) ^ (1 / (q - 1))
    have hxStar_pos : 0 < xStar := Real.rpow_pos_of_pos (div_pos hφ hδ) _
    refine ((integrable_const (Real.exp (φ * xStar + (lam : ℝ) ^ q * xStar ^ q))).add hInt).mono
      h_asm ?_
    filter_upwards [hX_nn] with ω (hω : 0 ≤ X ω)
    dsimp only [Pi.add_apply]
    rw [smul_eq_mul, ← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le), abs_of_nonneg hω]
    rcases le_or_gt (X ω) xStar with hx | hx
    · exact (Real.exp_le_exp.mpr (add_le_add (mul_le_mul_of_nonneg_left hx hφ.le)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hω hx hq0.le)
          (Real.rpow_nonneg lam.coe_nonneg _)))).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hpow_lt : xStar ^ (q - 1) ≤ X ω ^ (q - 1) :=
        Real.rpow_le_rpow hxStar_pos.le hx.le hq1.le
      rw [show xStar ^ (q - 1) = φ / ((ρ : ℝ) ^ q - (lam : ℝ) ^ q) by
        dsimp [xStar]; rw [← Real.rpow_mul (div_pos hφ hδ).le, one_div_mul_cancel hq1.ne',
          Real.rpow_one], div_le_iff₀ hδ] at hpow_lt
      have hmul_x : φ * X ω ≤ ((ρ : ℝ) ^ q - (lam : ℝ) ^ q) * X ω ^ q := by
        have hx_pow : X ω ^ (q - 1) * X ω = X ω ^ q := by
          nth_rw 2 [← Real.rpow_one (X ω)]
          rw [← Real.rpow_add (hxStar_pos.trans hx), sub_add_cancel]
        calc φ * X ω ≤ (X ω ^ (q - 1) * ((ρ : ℝ) ^ q - (lam : ℝ) ^ q)) * X ω :=
            mul_le_mul_of_nonneg_right hpow_lt hω
          _ = ((ρ : ℝ) ^ q - (lam : ℝ) ^ q) * X ω ^ q := by
            rw [mul_comm (X ω ^ (q - 1)), mul_assoc, hx_pow]
      exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- For a probability measure `μ`, `q > 1`, `AEMeasurable` a.e.-nonnegative `X`, and any `θ : ℝ`,
exponential moment integrability `Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q))` holds under
`tiltedMeasure X μ θ` for every `lam < subweibullRadius q X μ`. -/
theorem tiltedMeasure_nonneg_integrable_exp_rpow_of_lt [IsProbabilityMeasure μ] {q : ℝ}
    (hq : 1 < q) (hX : AEMeasurable X μ) (hX_nn : 0 ≤ᵐ[μ] X) (θ : ℝ) :
    ∀ lam : ℝ≥0, (lam : ℝ≥0∞) < subweibullRadius q X μ →
      Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) (tiltedMeasure X μ θ) := by
  intro lam hlam
  obtain ⟨ρ, hlam_ρ, hρ_rad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlam
  exact integrable_exp_rpow_tilted_of_lt_integrable hq hX hX_nn (ENNReal.coe_lt_coe.mp hlam_ρ)
    (integrable_exp_rpow_of_lt_subweibullRadius hρ_rad) θ

/-- For a probability measure `μ`, `q > 1`, an `AEMeasurable` a.e.-nonnegative `q`-sub-Weibull
random variable `X`, and any `θ : ℝ`, exponential moment integrability
`Integrable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q))` fails under `tiltedMeasure X μ θ` for every
`lam > subweibullRadius q X μ`. -/
theorem tiltedMeasure_nonneg_not_integrable_exp_rpow_of_lt [IsProbabilityMeasure μ] {q : ℝ}
    (hq : 1 < q) (hX : AEMeasurable X μ) (hX_nn : 0 ≤ᵐ[μ] X) (hsub : IsSubweibull q X μ)
    (θ : ℝ) :
    ∀ lam : ℝ≥0, subweibullRadius q X μ < (lam : ℝ≥0∞) →
      ¬ Integrable (fun ω ↦ Real.exp ((lam : ℝ) ^ q * |X ω| ^ q)) (tiltedMeasure X μ θ) := by
  intro lam hlam hInt_tilt
  obtain ⟨ρ, hrad_ρ, hρ_lam⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlam
  have hθ_int := integrable_exp_mul_of_isSubweibull_of_one_lt hq hX hsub θ
  have _ : IsProbabilityMeasure (tiltedMeasure X μ θ) := isProbabilityMeasure_tiltedMeasure hθ_int
  have hInt_back := integrable_exp_rpow_tilted_of_lt_integrable hq
    (hX.mono_ac tiltedMeasure_absolutelyContinuous)
    (tiltedMeasure_nonneg hX hX_nn θ).1 (ENNReal.coe_lt_coe.mp hρ_lam) hInt_tilt (-θ)
  rw [tiltedMeasure_tiltedMeasure_neg hθ_int] at hInt_back
  exact not_integrable_exp_rpow_of_subweibullRadius_lt (zero_lt_one.trans hq) hrad_ρ hInt_back

/-- For a probability measure `μ`, `q > 1`, an `AEMeasurable` a.e.-nonnegative `q`-sub-Weibull
random variable `X`, and any `θ : ℝ`, exponential tilting preserves `subweibullRadius q X`. -/
theorem subweibullRadius_tiltedMeasure_nonneg [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hX_nn : 0 ≤ᵐ[μ] X) (hsub : IsSubweibull q X μ) (θ : ℝ) :
    subweibullRadius q X (tiltedMeasure X μ θ) = subweibullRadius q X μ :=
  (subweibullRadius_eq_iff (zero_lt_one.trans hq)).mpr
    ⟨tiltedMeasure_nonneg_integrable_exp_rpow_of_lt hq hX hX_nn θ,
      tiltedMeasure_nonneg_not_integrable_exp_rpow_of_lt hq hX hX_nn hsub θ⟩

/-- For a probability measure `μ`, `q > 1`, an `AEMeasurable` a.e.-nonnegative `q`-sub-Weibull
random variable `X`, and any `θ : ℝ`, both `X` under `tiltedMeasure X μ θ` and `id` under
`expTiltedLaw X μ θ` remain `q`-sub-Weibull. -/
theorem isSubweibull_tiltedMeasure_nonneg [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hX_nn : 0 ≤ᵐ[μ] X) (hsub : IsSubweibull q X μ) (θ : ℝ) :
    IsSubweibull q X (tiltedMeasure X μ θ) ∧ IsSubweibull q id (expTiltedLaw X μ θ) := by
  have h1 : IsSubweibull q X (tiltedMeasure X μ θ) := by
    rw [isSubweibull_iff_subweibullRadius_pos,
      subweibullRadius_tiltedMeasure_nonneg hq hX hX_nn hsub]
    exact isSubweibull_iff_subweibullRadius_pos.mp hsub
  exact ⟨h1, (isSubweibull_congr_identDistrib ⟨hX.mono_ac tiltedMeasure_absolutelyContinuous,
    aemeasurable_id, by rw [Measure.map_id, expTiltedLaw_def]⟩).mp h1⟩

end NonnegLemma

/-! ### General preservation under exponential tilting -/

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private lemma cond_tilted_eq_tilted_cond [IsProbabilityMeasure μ] {s : Set Ω}
    (hs : NullMeasurableSet s μ) (hs0 : μ s ≠ 0) {f : Ω → ℝ}
    (hf : Integrable (fun ω ↦ Real.exp (f ω)) μ) :
    (μ.tilted f)[|s] = (μ[|s]).tilted f := by
  let s₀ : Set Ω := toMeasurable μ s
  have hs₀ : MeasurableSet s₀ := measurableSet_toMeasurable μ s
  have hs_ae : s =ᵐ[μ] s₀ := (NullMeasurableSet.toMeasurable_ae_eq hs).symm
  have hs_tilt_ae : s =ᵐ[μ.tilted f] s₀ := tilted_absolutelyContinuous μ f hs_ae
  rw [show (μ.tilted f)[|s] = (μ.tilted f)[|s₀] by
      rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hs_tilt_ae,
        Measure.restrict_congr_set hs_tilt_ae],
    show μ[|s] = μ[|s₀] by
      rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hs_ae,
        Measure.restrict_congr_set hs_ae]]
  have hs₀_ne : μ s₀ ≠ 0 := by rwa [← measure_congr hs_ae]
  let Z : ℝ := ∫ ω, Real.exp (f ω) ∂μ
  let Zs : ℝ := ∫ ω in s₀, Real.exp (f ω) ∂μ
  have hZ : 0 < Z := integral_exp_pos hf
  have _ : NeZero (μ.restrict s₀) := ⟨fun h ↦ hs₀_ne (Measure.restrict_eq_zero.mp h)⟩
  have hZs : 0 < Zs := integral_exp_pos hf.integrableOn
  have h_tilt_s₀ : (μ.tilted f) s₀ = ENNReal.ofReal (Zs / Z) := by
    rw [tilted_apply_eq_ofReal_integral' f hs₀]; congr 1; exact integral_div _ _
  have hc_pos : 0 < (μ s₀)⁻¹.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ s₀))
      (ENNReal.inv_ne_top.mpr hs₀_ne)
  have h_int_cond : ∫ ω, Real.exp (f ω) ∂(μ[|s₀]) = (μ s₀)⁻¹.toReal * Zs := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  ext u hu
  rw [cond_apply hs₀, h_tilt_s₀, tilted_apply' _ _ (hs₀.inter hu), tilted_apply' _ _ hu,
    h_int_cond, ProbabilityTheory.cond, setLIntegral_smul_measure, smul_eq_mul,
    ← ENNReal.ofReal_inv_of_pos (div_pos hZs hZ), inv_div,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hs₀_ne)).symm,
    ← lintegral_const_mul' (μ := (μ.restrict s₀).restrict u) _ _ ENNReal.ofReal_ne_top,
    Measure.restrict_restrict hu, Set.inter_comm u s₀]
  refine setLIntegral_congr_fun (hs₀.inter hu) fun ω _ ↦ ?_
  rw [← ENNReal.ofReal_mul (div_nonneg hZ.le hZs.le), ← ENNReal.ofReal_mul hc_pos.le,
    ENNReal.toReal_ofReal hc_pos.le]
  congr 1; dsimp only [Z, Zs] at *; field_simp [hZ.ne', hZs.ne', hc_pos.ne']

/-- For any probability measure `μ`, `q > 1`, `AEMeasurable` `q`-sub-Weibull random variable `X`,
and `θ : ℝ`, exponential tilting preserves the radius of convergence `subweibullRadius q X`. -/
theorem subweibullRadius_tiltedMeasure [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hsub : IsSubweibull q X μ) (θ : ℝ) :
    subweibullRadius q X (tiltedMeasure X μ θ) = subweibullRadius q X μ := by
  let s : Set Ω := {ω | X ω < 0}
  let t : Set Ω := {ω | 0 ≤ X ω}
  have hs_meas : NullMeasurableSet s μ := hX.nullMeasurable measurableSet_Iio
  have ht_meas : NullMeasurableSet t μ := hX.nullMeasurable measurableSet_Ici
  have hst_compl : sᶜ = t := by ext ω; simp [s, t]
  have hadd : μ.real s + μ.real t = 1 := by
    simpa [hst_compl] using measureReal_add_measureReal_compl₀ (μ := μ) hs_meas
  by_cases hp0 : μ.real s = 0
  · have hs0 : μ s = 0 := (measureReal_eq_zero_iff).mp hp0
    exact subweibullRadius_tiltedMeasure_nonneg hq hX (by
      change ∀ᵐ ω ∂μ, 0 ≤ X ω; rw [ae_iff]; simpa [s] using hs0) hsub θ
  · by_cases hp1 : μ.real s = 1
    · have ht0 : μ t = 0 := (measureReal_eq_zero_iff).mp (by linarith)
      have hneg_nn : 0 ≤ᵐ[μ] fun ω ↦ -X ω := by
        change ∀ᵐ ω ∂μ, 0 ≤ -X ω; rw [ae_iff]
        exact measure_mono_null (fun ω (hω : ¬ (0 ≤ -X ω)) ↦ by change 0 ≤ X ω; linarith) ht0
      have h_tilt_eq : tiltedMeasure X μ θ = tiltedMeasure (fun ω ↦ -X ω) μ (-θ) := by
        rw [tiltedMeasure_def, tiltedMeasure_def]; congr 1; ext ω; ring
      rw [← subweibullRadius_neg (X := X) (μ := tiltedMeasure X μ θ), h_tilt_eq,
        ← subweibullRadius_neg (X := X) (μ := μ)]
      exact subweibullRadius_tiltedMeasure_nonneg hq hX.neg hneg_nn
        (isSubweibull_neg.mpr hsub) (-θ)
    · have hθ_int := integrable_exp_mul_of_isSubweibull_of_one_lt hq hX hsub θ
      have _ : IsProbabilityMeasure (tiltedMeasure X μ θ) :=
        isProbabilityMeasure_tiltedMeasure hθ_int
      have hX_tilt : AEMeasurable X (tiltedMeasure X μ θ) :=
        hX.mono_ac tiltedMeasure_absolutelyContinuous
      have hs_ne : μ s ≠ 0 := fun h0 ↦ hp0 (by simp [measureReal_def, h0])
      have ht_ne : μ t ≠ 0 := fun h0 ↦ hp1 (by
        have : μ.real t = 0 := by simp [measureReal_def, h0]
        linarith)
      have hμ_ac := absolutelyContinuous_tiltedMeasure hθ_int
      have htp0 : (tiltedMeasure X μ θ).real s ≠ 0 :=
        mt (measureReal_eq_zero_iff).mp fun h0 ↦ hs_ne (hμ_ac h0)
      have htp1 : (tiltedMeasure X μ θ).real s ≠ 1 := by
        have hadd_t : (tiltedMeasure X μ θ).real s + (tiltedMeasure X μ θ).real t = 1 := by
          simpa [hst_compl] using measureReal_add_measureReal_compl₀ (μ := tiltedMeasure X μ θ)
            (hs_meas.mono_ac tiltedMeasure_absolutelyContinuous)
        intro h1; exact ht_ne (hμ_ac ((measureReal_eq_zero_iff).mp (by linarith)))
      have h_sub_parts :=
        (isSubweibull_iff_cond_neg_and_nonneg hX (zero_lt_one.trans hq) hp0 hp1).mp hsub
      have _ : IsProbabilityMeasure (μ[|s]) := cond_isProbabilityMeasure hs_ne
      have _ : IsProbabilityMeasure (μ[|t]) := cond_isProbabilityMeasure ht_ne
      have h_rad_neg : subweibullRadius q (fun ω ↦ -X ω) ((tiltedMeasure X μ θ)[|s]) =
          subweibullRadius q (fun ω ↦ -X ω) (μ[|s]) := by
        rw [show (tiltedMeasure X μ θ)[|s] = tiltedMeasure (fun ω ↦ -X ω) (μ[|s]) (-θ) by
          rw [tiltedMeasure_def, cond_tilted_eq_tilted_cond hs_meas hs_ne hθ_int,
            tiltedMeasure_def]; congr 1; ext ω; ring]
        refine subweibullRadius_tiltedMeasure_nonneg hq (hX.neg.mono_ac cond_absolutelyContinuous)
          ?_ h_sub_parts.1 (-θ)
        filter_upwards [ae_cond_mem₀ hs_meas] with ω (hω : X ω < 0); change 0 ≤ -X ω; linarith
      have h_rad_pos : subweibullRadius q X ((tiltedMeasure X μ θ)[|t]) =
          subweibullRadius q X (μ[|t]) := by
        rw [show (tiltedMeasure X μ θ)[|t] = tiltedMeasure X (μ[|t]) θ by
          rw [tiltedMeasure_def, cond_tilted_eq_tilted_cond ht_meas ht_ne hθ_int,
            tiltedMeasure_def]]
        exact subweibullRadius_tiltedMeasure_nonneg hq (hX.mono_ac cond_absolutelyContinuous)
          (ae_cond_mem₀ ht_meas) h_sub_parts.2 θ
      rw [subweibullRadius_eq_min_cond_neg_nonneg hX_tilt (zero_lt_one.trans hq) htp0 htp1,
        h_rad_neg, h_rad_pos,
        ← subweibullRadius_eq_min_cond_neg_nonneg hX (zero_lt_one.trans hq) hp0 hp1]

/-- For any probability measure `μ`, `q > 1`, `AEMeasurable` `q`-sub-Weibull random variable `X`,
and `θ : ℝ`, `X` remains `q`-sub-Weibull under `tiltedMeasure X μ θ`. -/
theorem isSubweibull_tiltedMeasure [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hsub : IsSubweibull q X μ) (θ : ℝ) :
    IsSubweibull q X (tiltedMeasure X μ θ) := by
  rw [isSubweibull_iff_subweibullRadius_pos, subweibullRadius_tiltedMeasure hq hX hsub θ]
  exact isSubweibull_iff_subweibullRadius_pos.mp hsub

/-- For any probability measure `μ`, `q > 1`, `AEMeasurable` `q`-sub-Weibull random variable `X`,
and `θ : ℝ`, the pushforward distribution `expTiltedLaw X μ θ` is `q`-sub-Weibull. -/
theorem isSubweibull_expTiltedLaw [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hsub : IsSubweibull q X μ) (θ : ℝ) :
    IsSubweibull q id (expTiltedLaw X μ θ) :=
  (isSubweibull_congr_identDistrib ⟨hX.mono_ac tiltedMeasure_absolutelyContinuous,
    aemeasurable_id, by rw [Measure.map_id, expTiltedLaw_def]⟩).mp
    (isSubweibull_tiltedMeasure hq hX hsub θ)

/-- For any probability measure `μ`, `q > 1`, `AEMeasurable` `q`-sub-Weibull random variable `X`,
and `θ : ℝ`, the pushforward distribution `expTiltedLaw X μ θ` has the same `q`-sub-Weibull
radius of convergence as `X` under `μ`. -/
theorem subweibullRadius_expTiltedLaw [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hsub : IsSubweibull q X μ) (θ : ℝ) :
    subweibullRadius q id (expTiltedLaw X μ θ) = subweibullRadius q X μ := by
  rw [← subweibullRadius_congr_identDistrib ⟨hX.mono_ac tiltedMeasure_absolutelyContinuous,
    aemeasurable_id, by rw [Measure.map_id, expTiltedLaw_def]⟩]
  exact subweibullRadius_tiltedMeasure hq hX hsub θ

/-- For any probability measure `μ`, `q ≥ 1`, `AEMeasurable` strictly `q`-sub-Weibull random
variable `X`, and `θ : ℝ`, `X` remains strictly `q`-sub-Weibull under `tiltedMeasure X μ θ`. -/
theorem isStrictlySubweibull_tiltedMeasure [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q)
    (hX : AEMeasurable X μ) (hstrict : IsStrictlySubweibull q X μ) (θ : ℝ) :
    IsStrictlySubweibull q X (tiltedMeasure X μ θ) := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · have h_all_int : ∀ u : ℝ, eLaplaceTransform X μ (-u) < ⊤ := fun u ↦ by
      rw [eLaplaceTransform_neg_lt_top_iff hX]
      have h_abs : Integrable (fun ω ↦ Real.exp ((|u| + 1) * |X ω|)) μ := by
        simpa only [Real.rpow_one] using
          (isStrictlySubweibull_def.mp hstrict).2 (|u| + 1) (by positivity)
      refine h_abs.mono (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_exp]
      calc u * X ω ≤ |u * X ω| := le_abs_self _
        _ = |u| * |X ω| := abs_mul _ _
        _ ≤ (|u| + 1) * |X ω| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have hR_top : tiltRightBound X μ = ⊤ := by
      rw [tiltRightBound_def, EReal.eq_top_iff_forall_lt]; intro y
      exact (EReal.coe_lt_coe_iff.mpr (lt_add_one y)).trans_le
        (le_iSup_of_le (y + 1) (le_iSup_of_le (h_all_int (y + 1)) le_rfl))
    have hL_top : tiltLeftBound X μ = ⊤ := by
      rw [tiltLeftBound_def, EReal.eq_top_iff_forall_lt]; intro y
      exact ((EReal.coe_lt_coe_iff.mpr (by linarith) : (y : EReal) <
          (((-( -(y + 1) : ℝ) : ℝ) : EReal))).trans_le
        (le_iSup_of_le (-(y + 1)) (le_iSup_of_le (h_all_int (-(y + 1))) le_rfl)))
    have h_prop := (expTiltedLaw_subexponential_and_mgf hX (θ := θ)
      (by simp [hL_top]) (by simp [hR_top])).2.2.2
    refine isStrictlySubweibull_def.mpr ⟨zero_lt_one, fun lam _ ↦ ?_⟩
    simpa only [Real.rpow_one] using integrable_exp_mul_abs
      (h_prop lam (by rw [hL_top, EReal.neg_top, EReal.bot_sub]; exact EReal.bot_lt_coe _)
        (by rw [hR_top]; exact EReal.coe_lt_top _)).1
      (h_prop (-lam) (by rw [hL_top, EReal.neg_top, EReal.bot_sub]; exact EReal.bot_lt_coe _)
        (by rw [hR_top]; exact EReal.coe_lt_top _)).1
  · rw [isStrictlySubweibull_iff_subweibullRadius_eq_top,
      subweibullRadius_tiltedMeasure hq_lt hX hstrict.isSubweibull θ,
      ← isStrictlySubweibull_iff_subweibullRadius_eq_top]
    exact hstrict

/-- For any probability measure `μ`, `q ≥ 1`, `AEMeasurable` strictly `q`-sub-Weibull random
variable `X`, and `θ : ℝ`, the pushforward distribution `expTiltedLaw X μ θ` is strictly
`q`-sub-Weibull. -/
theorem isStrictlySubweibull_expTiltedLaw [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q)
    (hX : AEMeasurable X μ) (hstrict : IsStrictlySubweibull q X μ) (θ : ℝ) :
    IsStrictlySubweibull q id (expTiltedLaw X μ θ) :=
  (isStrictlySubweibull_congr_identDistrib ⟨hX.mono_ac tiltedMeasure_absolutelyContinuous,
    aemeasurable_id, by rw [Measure.map_id, expTiltedLaw_def]⟩).mp
    (isStrictlySubweibull_tiltedMeasure hq hX hstrict θ)

/-- For any probability measure `μ`, `q > 1`, `AEMeasurable` random variable `X` that is not
`q`-sub-Weibull, and `θ : ℝ` such that `fun ω ↦ Real.exp (θ * X ω)` is `μ`-integrable, `X` is
not `q`-sub-Weibull under `tiltedMeasure X μ θ`. -/
theorem not_isSubweibull_tiltedMeasure [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hnot : ¬ IsSubweibull q X μ) {θ : ℝ}
    (hθ : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    ¬ IsSubweibull q X (tiltedMeasure X μ θ) := by
  intro hsub_tilt
  have _ : IsProbabilityMeasure (tiltedMeasure X μ θ) := isProbabilityMeasure_tiltedMeasure hθ
  have hback := isSubweibull_tiltedMeasure hq
    (hX.mono_ac tiltedMeasure_absolutelyContinuous) hsub_tilt (-θ)
  rw [tiltedMeasure_tiltedMeasure_neg hθ] at hback; exact hnot hback

/-- For any probability measure `μ`, `q > 1`, `AEMeasurable` random variable `X` that is not
`q`-sub-Weibull, and `θ : ℝ` such that `fun ω ↦ Real.exp (θ * X ω)` is `μ`-integrable, the
pushforward distribution `expTiltedLaw X μ θ` is not `q`-sub-Weibull. -/
theorem not_isSubweibull_expTiltedLaw [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 < q)
    (hX : AEMeasurable X μ) (hnot : ¬ IsSubweibull q X μ) {θ : ℝ}
    (hθ : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ) :
    ¬ IsSubweibull q id (expTiltedLaw X μ θ) := by
  rw [← isSubweibull_congr_identDistrib ⟨hX.mono_ac tiltedMeasure_absolutelyContinuous,
    aemeasurable_id, by rw [Measure.map_id, expTiltedLaw_def]⟩]
  exact not_isSubweibull_tiltedMeasure hq hX hnot hθ

end MainTheorems

/-! ### Counterexample and intended-domain non-vacuity witnesses -/

section CounterexamplesAndWitnesses

private lemma integrable_exp_mul_expMeasure_of_lt {r t : ℝ} (hr : 0 < r) (htr : t < r) :
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) (expMeasure r) := by
  rw [expMeasure, gammaMeasure]
  change Integrable (fun x : ℝ ↦ Real.exp (t * x))
    (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal 1 r x))
  rw [integrable_withDensity_iff (measurable_gammaPDFReal 1 r).ennreal_ofReal
    (ae_of_all _ fun _ ↦ by simp)]
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp (t * x) *
      (ENNReal.ofReal (gammaPDFReal 1 r x)).toReal) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr htr)).const_mul r)
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one hr x),
      show gammaPDFReal 1 r x = r * Real.exp (-(r * x)) by simp [gammaPDFReal, ite_eq_left hx.le],
      mul_comm (Real.exp (t * x)), mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ((integrable_indicator_iff measurableSet_Ioi).mpr hint_Ioi).congr ?_
  have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hae0] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hx.le), gammaPDFReal, hx.not_ge]
  · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]

/-- The unit exponential distribution `expMeasure 1` is not `2`-sub-Weibull and has
`eLaplaceTransform id (expMeasure 1) (-2) = ⊤`, so no exponentially tilted probability
distribution exists at `θ = 2`. -/
theorem expMeasure_one_not_subweibull_two_and_tilt_undef :
    ¬ IsSubweibull 2 id (expMeasure 1) ∧ eLaplaceTransform id (expMeasure 1) (-2) = ⊤ := by
  have htop := eLaplaceTransform_expMeasure_eq_top zero_lt_one (by norm_num : (-2 : ℝ) ≤ -1)
  have hnot_int : ¬ Integrable (fun x : ℝ ↦ Real.exp (2 * x)) (expMeasure 1) := fun hInt ↦
    ((eLaplaceTransform_neg_lt_top_iff (θ := 2) aemeasurable_id).mpr hInt).ne htop
  exact ⟨fun hsub ↦ hnot_int
    (integrable_exp_mul_of_isSubweibull_of_one_lt one_lt_two aemeasurable_id hsub 2), htop⟩

/-- Without integrability of `x ↦ Real.exp (θ * x)`, the totalized measure
`tiltedMeasure id (expMeasure 1) 2` collapses to `0` and is therefore vacuously `2`-sub-Weibull. -/
theorem tiltedMeasure_expMeasure_one_two_eq_zero_and_isSubweibull :
    tiltedMeasure id (expMeasure 1) 2 = 0 ∧
    IsSubweibull 2 id (tiltedMeasure id (expMeasure 1) 2) := by
  have h0 : tiltedMeasure id (expMeasure 1) 2 = 0 := tilted_of_not_integrable fun hInt ↦
    ((eLaplaceTransform_neg_lt_top_iff (θ := 2) aemeasurable_id).mpr hInt).ne
      expMeasure_one_not_subweibull_two_and_tilt_undef.2
  exact ⟨h0, by
    rw [h0, isSubweibull_def]; exact ⟨zero_lt_two, 1, zero_lt_one, integrable_zero_measure⟩⟩

/-- The standard Gaussian distribution `gaussianReal 0 1` is two-sided (`0 < P(X < 0) < 1`) and
`2`-sub-Weibull, and both its `2`-sub-Weibull property and radius of convergence are preserved under
tilting by `θ = 1`. -/
theorem witness_twoSided_gaussianReal_tilted :
    0 < (gaussianReal 0 1).real {x : ℝ | x < 0} ∧
    (gaussianReal 0 1).real {x : ℝ | x < 0} < 1 ∧
    IsSubweibull 2 id (tiltedMeasure id (gaussianReal 0 1) 1) ∧
    IsSubweibull 2 id (expTiltedLaw id (gaussianReal 0 1) 1) ∧
    subweibullRadius 2 id (tiltedMeasure id (gaussianReal 0 1) 1) =
      subweibullRadius 2 id (gaussianReal 0 1) := by
  have hac : volume ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hIio_ne : (gaussianReal 0 1) {x : ℝ | x < 0} ≠ 0 := fun h0 ↦ by
    have hvol : volume (Set.Iio (0 : ℝ)) = 0 := hac h0; simp [Real.volume_Iio] at hvol
  have hIci_ne : (gaussianReal 0 1) {x : ℝ | 0 ≤ x} ≠ 0 := fun h0 ↦ by
    have hvol : volume (Set.Ici (0 : ℝ)) = 0 := hac h0; simp [Real.volume_Ici] at hvol
  have hlt1 : (gaussianReal 0 1).real {x : ℝ | x < 0} < 1 := by
    have hadd := measureReal_add_measureReal_compl₀ (μ := gaussianReal 0 1)
      (s := Set.Iio (0 : ℝ)) measurableSet_Iio.nullMeasurableSet
    rw [show (Set.Iio (0 : ℝ))ᶜ = {x : ℝ | 0 ≤ x} by ext x; simp, probReal_univ] at hadd
    have hpos_ci : 0 < (gaussianReal 0 1).real {x : ℝ | 0 ≤ x} :=
      ENNReal.toReal_pos hIci_ne (measure_ne_top _ _)
    change (gaussianReal 0 1).real (Set.Iio (0 : ℝ)) < 1; linarith
  have hsub : IsSubweibull 2 id (gaussianReal 0 1) := by
    refine isSubweibull_def.mpr ⟨zero_lt_two, 1 / 2, by norm_num, ?_⟩
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have heq : (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) ^ (2 : ℝ) * |id x| ^ (2 : ℝ)) *
        (gaussianPDF 0 1 x).toReal) =
        fun x : ℝ ↦ (Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
      ext x; rw [id_eq, toReal_gaussianPDF, gaussianPDFReal_def]; dsimp only; push_cast
      rw [Real.rpow_two, Real.rpow_two, sq_abs, mul_one, mul_one, sub_zero,
        mul_left_comm _ ((Real.sqrt (2 * π))⁻¹), ← Real.exp_add]; congr 2; ring
    rw [heq]; exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  exact ⟨ENNReal.toReal_pos hIio_ne (measure_ne_top _ _), hlt1,
    isSubweibull_tiltedMeasure one_lt_two aemeasurable_id hsub 1,
    isSubweibull_expTiltedLaw one_lt_two aemeasurable_id hsub 1,
    subweibullRadius_tiltedMeasure one_lt_two aemeasurable_id hsub 1⟩

/-- The unit-rate Poisson distribution `(poissonMeasure 1).map Nat.cast` is strictly
`1`-sub-Weibull and remains strictly `1`-sub-Weibull under tilting by `θ = 1`. -/
theorem witness_strictlySubweibull_one_poisson_tilted :
    IsStrictlySubweibull 1 id ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) ∧
    IsStrictlySubweibull 1 id
      (tiltedMeasure id ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) 1) ∧
    IsStrictlySubweibull 1 id
      (expTiltedLaw id ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) 1) := by
  have hstrict : IsStrictlySubweibull 1 id ((poissonMeasure 1).map (Nat.cast : ℕ → ℝ)) := by
    refine isStrictlySubweibull_def.mpr ⟨zero_lt_one, fun lam _ ↦ ?_⟩
    rw [integrable_map_measure (by fun_prop) measurable_from_top.aemeasurable,
      integrable_poissonMeasure_iff]
    simp only [Function.comp_def, id_eq]
    have hfun : (fun n : ℕ ↦ Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ n /
        (Nat.factorial n : ℝ) * ‖Real.exp (lam ^ (1 : ℝ) * |((n : ℕ) : ℝ)| ^ (1 : ℝ))‖) =
        fun n : ℕ ↦ Real.exp (-1) * ((Real.exp lam) ^ n / (Nat.factorial n : ℝ)) := by
      ext n; rw [Real.rpow_one, Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg n),
        Real.norm_of_nonneg (Real.exp_pos _).le, NNReal.coe_one, one_pow, mul_one,
        ← Real.exp_nat_mul, mul_comm lam n, mul_div_assoc', div_mul_eq_mul_div]
    rw [hfun]; exact (Real.summable_pow_div_factorial (Real.exp lam)).mul_left (Real.exp (-1))
  exact ⟨hstrict, isStrictlySubweibull_tiltedMeasure le_rfl aemeasurable_id hstrict 1,
    isStrictlySubweibull_expTiltedLaw le_rfl aemeasurable_id hstrict 1⟩

/-- The unit exponential distribution `expMeasure 1` tilted by `θ = 1 / 2` yields a genuine
probability measure whose tilted measure and pushforward law remain non-`2`-sub-Weibull. -/
theorem witness_not_isSubweibull_expMeasure_one_tilted :
    IsProbabilityMeasure (tiltedMeasure id (expMeasure 1) (1 / 2)) ∧
    IsProbabilityMeasure (expTiltedLaw id (expMeasure 1) (1 / 2)) ∧
    ¬ IsSubweibull 2 id (tiltedMeasure id (expMeasure 1) (1 / 2)) ∧
    ¬ IsSubweibull 2 id (expTiltedLaw id (expMeasure 1) (1 / 2)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hθ := integrable_exp_mul_expMeasure_of_lt (r := 1) (t := 1 / 2) zero_lt_one (by norm_num)
  have hnot := expMeasure_one_not_subweibull_two_and_tilt_undef.1
  exact ⟨isProbabilityMeasure_tiltedMeasure hθ,
    isProbabilityMeasure_expTiltedLaw aemeasurable_id hθ,
    not_isSubweibull_tiltedMeasure one_lt_two aemeasurable_id hnot hθ,
    not_isSubweibull_expTiltedLaw one_lt_two aemeasurable_id hnot hθ⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2407_11386
