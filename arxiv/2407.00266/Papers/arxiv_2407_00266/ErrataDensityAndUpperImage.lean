module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Cialenco, Gabriela Kováčová,
   "Vector-valued robust stochastic control", arXiv:2407.00266 (v1),
   https://arxiv.org/abs/2407.00266, DOI: https://doi.org/10.1137/24m1673930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.VectorPreorder
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Density-Ratio, Orthant-Cone, and Upper-Image Errata Witnesses for `arXiv:2407.00266v1`

Formal refutations under standard Lean axioms of the unbounded density-ratio, orthant-valued
supremum, and upper-image Bellman errata in Igor Cialenco and Gabriela Kováčová, *Vector-valued
robust stochastic control* (`arXiv:2407.00266v1`,
`GK_IC-2024-06-28_arxiv_v1.tex`).

## Main declarations

- **Erratum 1a**: `Papers.arxiv_2407_00266.unitIntervalProb`,
  `Papers.arxiv_2407_00266.sqrtInvDensity`, `Papers.arxiv_2407_00266.sqrtInvProb`,
  `Papers.arxiv_2407_00266.erratum1a_continuous_counterexample`,
  `Papers.arxiv_2407_00266.erratum1a_continuous_eucl_counterexample`,
  `Papers.arxiv_2407_00266.erratum1aJointP`, `Papers.arxiv_2407_00266.erratum1aJointQ`,
  `Papers.arxiv_2407_00266.erratum1aJointY`,
  `Papers.arxiv_2407_00266.erratum1a_condExp_not_mem_L1`,
  `Papers.arxiv_2407_00266.boolUniformProb`, `Papers.arxiv_2407_00266.boolDiracTrue`,
  `Papers.arxiv_2407_00266.erratum1a_discrete_counterexample`.
- **Erratum 2**: `Papers.arxiv_2407_00266.nonnegOrthant_finOne_nontrivial`,
  `Papers.arxiv_2407_00266.nonnegOrthant_finOne_polyhedral_and_dual`,
  `Papers.arxiv_2407_00266.erratum2_cone2Sufficient_counterexample`.
- **Erratum 3 & proof-gap witnesses**: `Papers.arxiv_2407_00266.erratum3VSeq`,
  `Papers.arxiv_2407_00266.erratum3VSeqLp`, `Papers.arxiv_2407_00266.erratum3NonnegL1`,
  `Papers.arxiv_2407_00266.erratum3UpperImage0`,
  `Papers.arxiv_2407_00266.erratum3UpperImage1`,
  `Papers.arxiv_2407_00266.erratum3_bellman_comp2_counterexample`,
  `Papers.arxiv_2407_00266.interior_lpMeasCone_unitIntervalProb_empty`,
  `Papers.arxiv_2407_00266.erratum3_shifted_const_not_mem`.

## Source correspondence

- `\label{lemma:order_exp}` (ll. 450, 501--503): `erratum1a_continuous_counterexample`,
  `erratum1a_continuous_eucl_counterexample`, `erratum1a_condExp_not_mem_L1`,
  `erratum1a_discrete_counterexample`.
- `\label{lemma:cone2Sufficeint}` (l. 636): `nonnegOrthant_finOne_nontrivial`,
  `nonnegOrthant_finOne_polyhedral_and_dual`, `erratum2_cone2Sufficient_counterexample`.
- `\label{prop:Bellman-comp2}` (ll. 1166--1176, 1191, 1202):
  `erratum3_bellman_comp2_counterexample`, `interior_lpMeasCone_unitIntervalProb_empty`,
  `erratum3_shifted_const_not_mem`.

## Formalization Notes

In `GK_IC-2024-06-28_arxiv_v1.tex`: (1a) `lemma:order_exp` omits `Q`-integrability (`P ≪ Q` with
bounded ratios), (2) `lemma:cone2Sufficeint` yields `V ∈ ℒ_t(ℝ^d)` rather than `V ∈ ℒ_t(C)`, and
(3) `prop:Bellman-comp2` requires bounded density ratios (`Q ~ P` fails), while its proof at
ll. 1191 and 1202 invokes `int ℒ_{t+1}(ℝ^d_+)` (empty in `L^1`) and
`P_{t+1} + (1/n)·1 ⊆ V_{t+1} + L_{t+1}`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2407_00266

/-! ### Section 1: Erratum 1a — Unbounded Density Ratios and Missing `P ≪ Q` -/

section Erratum1a

/-- Reference probability measure `volume.restrict (Set.Ioc 0 1)` on `ℝ`. -/
@[expose] def unitIntervalProb : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

/-- Definitional equality for `unitIntervalProb`. -/
lemma unitIntervalProb_def : unitIntervalProb = volume.restrict (Set.Ioc (0 : ℝ) 1) := rfl

/-- `unitIntervalProb` is a probability measure. -/
instance instIsProbabilityMeasureUnitIntervalProb :
    IsProbabilityMeasure unitIntervalProb where
  measure_univ := by
    rw [unitIntervalProb_def, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num

/-- Unbounded Radon--Nikodym density `ω ↦ 1 / (2 * √ω)` on `(0, 1]`. -/
@[expose] def sqrtInvDensity (ω : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.sqrt ω))

/-- Definitional equality for `sqrtInvDensity`. -/
lemma sqrtInvDensity_def (ω : ℝ) :
    sqrtInvDensity ω = ENNReal.ofReal (1 / (2 * Real.sqrt ω)) := rfl

private lemma measurable_sqrtInvDensity : Measurable sqrtInvDensity := by
  rw [show sqrtInvDensity = fun ω ↦ ENNReal.ofReal (1 / (2 * Real.sqrt ω)) from
    funext sqrtInvDensity_def]
  fun_prop

private lemma lintegral_Ioc_sqrtInvDensity :
    ∫⁻ ω in Set.Ioc (0 : ℝ) 1, sqrtInvDensity ω ∂volume = 1 := by
  have hint : IntegrableOn (fun ω : ℝ ↦ (1 / 2 : ℝ) * ω ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _).1
  have hcongr : ∀ ω ∈ Set.Ioc (0 : ℝ) 1,
      sqrtInvDensity ω = ENNReal.ofReal ((1 / 2 : ℝ) * ω ^ (-1 / 2 : ℝ)) := fun ω hω ↦ by
    rw [sqrtInvDensity_def, Real.sqrt_eq_rpow,
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hω.1.le]; congr 1; ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, ← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]; norm_num
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun ω hω ↦
      mul_nonneg (by norm_num) (Real.rpow_nonneg hω.1.le _)

/-- Equivalent probability measure `Q = unitIntervalProb.withDensity sqrtInvDensity`
on `(0, 1]`. -/
@[expose] def sqrtInvProb : Measure ℝ := unitIntervalProb.withDensity sqrtInvDensity

/-- Definitional equality for `sqrtInvProb`. -/
lemma sqrtInvProb_def : sqrtInvProb = unitIntervalProb.withDensity sqrtInvDensity := rfl

/-- `sqrtInvProb` is a probability measure. -/
instance instIsProbabilityMeasureSqrtInvProb : IsProbabilityMeasure sqrtInvProb where
  measure_univ := by
    rw [sqrtInvProb_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      unitIntervalProb_def]
    exact lintegral_Ioc_sqrtInvDensity

/-- `sqrtInvProb` is absolutely continuous with respect to `unitIntervalProb`. -/
theorem sqrtInvProb_absolutelyContinuous : sqrtInvProb ≪ unitIntervalProb :=
  withDensity_absolutelyContinuous unitIntervalProb sqrtInvDensity

/-- `unitIntervalProb` is absolutely continuous with respect to `sqrtInvProb`. -/
theorem unitIntervalProb_absolutelyContinuous_sqrtInvProb : unitIntervalProb ≪ sqrtInvProb := by
  rw [sqrtInvProb_def]
  refine withDensity_absolutelyContinuous' measurable_sqrtInvDensity.aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with ω hω
  rw [sqrtInvDensity_def, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr hω.1))

/-- Lower random variable `X ω = -(1 + 1 / √ω)` on `(0, 1]`, integrable under
`unitIntervalProb` but not under `sqrtInvProb`. -/
@[expose] def erratum1aX (ω : ℝ) : ℝ :=
  if ω ∈ Set.Ioc (0 : ℝ) 1 then -(1 + 1 / Real.sqrt ω) else 0

/-- Definitional equality for `erratum1aX`. -/
lemma erratum1aX_def (ω : ℝ) :
    erratum1aX ω = if ω ∈ Set.Ioc (0 : ℝ) 1 then -(1 + 1 / Real.sqrt ω) else 0 := rfl

/-- Upper random variable `Y ω = -1` on `(0, 1]`. -/
@[expose] def erratum1aY (ω : ℝ) : ℝ := if ω ∈ Set.Ioc (0 : ℝ) 1 then -1 else 0

/-- Definitional equality for `erratum1aY`. -/
lemma erratum1aY_def (ω : ℝ) : erratum1aY ω = if ω ∈ Set.Ioc (0 : ℝ) 1 then -1 else 0 := rfl

private lemma erratum1aX_le_erratum1aY (ω : ℝ) : erratum1aX ω ≤ erratum1aY ω := by
  rw [erratum1aX_def, erratum1aY_def]; split_ifs
  · linarith [one_div_nonneg.mpr (Real.sqrt_nonneg ω)]
  · exact le_rfl

private lemma integrable_erratum1aX_unitIntervalProb :
    Integrable erratum1aX unitIntervalProb := by
  have hint : IntegrableOn (fun ω : ℝ ↦ -(1 + ω ^ (-1 / 2 : ℝ))) (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_const (c := (1 : ℝ))).add
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))).neg.1
  rw [unitIntervalProb_def]; change IntegrableOn erratum1aX (Set.Ioc 0 1) volume
  refine hint.congr_fun (fun ω hω ↦ ?_) measurableSet_Ioc
  simp only [erratum1aX_def, hω, ↓reduceIte]
  rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hω.1.le,
    ← one_div]

private lemma integrable_erratum1aY_unitIntervalProb : Integrable erratum1aY unitIntervalProb :=
  (integrable_const (-1 : ℝ)).congr <|
    (ae_restrict_mem measurableSet_Ioc).mono fun ω hω ↦ by simp [erratum1aY_def, hω]

private lemma erratum1aY_ae_eq_neg_one_sqrtInvProb :
    erratum1aY =ᵐ[sqrtInvProb] fun _ ↦ (-1 : ℝ) :=
  sqrtInvProb_absolutelyContinuous.ae_eq <|
    (ae_restrict_mem measurableSet_Ioc).mono fun ω hω ↦ by simp [erratum1aY_def, hω]

private lemma lintegral_Ioc_half_inv_eq_top :
    ∫⁻ ω in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * ω⁻¹) ∂volume = ⊤ := by
  by_contra hne
  have hi : IntegrableOn (fun ω : ℝ ↦ (1 / 2 : ℝ) * ω⁻¹) (Set.Ioc 0 1) volume :=
    ⟨Measurable.aestronglyMeasurable (by fun_prop), by
      rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioc fun ω hω ↦
        Real.eNorm_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hω.1.le))]
      exact lt_top_iff_ne_top.mpr hne⟩
  have hi' : IntegrableOn (fun ω : ℝ ↦ ω⁻¹) (Set.Ioc 0 1) volume :=
    IntegrableOn.congr_fun (hi.const_mul (2 : ℝ)) (fun ω _ ↦ by ring) measurableSet_Ioc
  have hi_iv := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi'
  rw [intervalIntegrable_inv_iff] at hi_iv
  rcases hi_iv with h01 | hnot0 <;> [norm_num at h01; exact hnot0 Set.left_mem_uIcc]

private lemma not_integrable_erratum1aX_sqrtInvProb : ¬ Integrable erratum1aX sqrtInvProb := by
  intro hint
  have hmeas : Measurable erratum1aX :=
    (show erratum1aX = fun ω ↦ if ω ∈ Set.Ioc (0 : ℝ) 1 then -(1 + 1 / Real.sqrt ω) else 0 from
      funext erratum1aX_def) ▸ Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const
  have heq : ∫⁻ ω, ‖erratum1aX ω‖ₑ ∂sqrtInvProb =
      ∫⁻ ω in Set.Ioc (0 : ℝ) 1, sqrtInvDensity ω * ‖erratum1aX ω‖ₑ ∂volume := by
    rw [sqrtInvProb_def, lintegral_withDensity_eq_lintegral_mul _ measurable_sqrtInvDensity
      hmeas.eNorm, unitIntervalProb_def]; rfl
  have hbound : ∫⁻ ω in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * ω⁻¹) ∂volume ≤
      ∫⁻ ω in Set.Ioc (0 : ℝ) 1, sqrtInvDensity ω * ‖erratum1aX ω‖ₑ ∂volume := by
    refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun ω hω ↦ ?_)
    rw [sqrtInvDensity_def, erratum1aX_def]; simp only [hω, ↓reduceIte]
    have hle : 1 / Real.sqrt ω ≤ ‖-(1 + 1 / Real.sqrt ω)‖ := by
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]; linarith
    have hmul : (1 / 2 : ℝ) * ω⁻¹ ≤ (1 / (2 * Real.sqrt ω)) * ‖-(1 + 1 / Real.sqrt ω)‖ :=
      calc (1 / 2 : ℝ) * ω⁻¹ = (1 / (2 * Real.sqrt ω)) * (1 / Real.sqrt ω) := by
            field_simp [(Real.sqrt_pos.mpr hω.1).ne', hω.1.ne']; rw [Real.sq_sqrt hω.1.le]
        _ ≤ (1 / (2 * Real.sqrt ω)) * ‖-(1 + 1 / Real.sqrt ω)‖ := by gcongr
    rw [← eNorm_norm, Real.eNorm_of_nonneg (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hmul
  exact hint.2.not_ge (heq ▸ lintegral_Ioc_half_inv_eq_top ▸ hbound)

/-- **Erratum 1a (continuous mutually equivalent non-integrability witness)**:
Under `Q = sqrtInvProb` and `P = unitIntervalProb` (`Q ≪ P ∧ P ≪ Q`), `X ≤ Y` everywhere and
`X, Y ∈ L¹(P)`, yet `¬ Integrable X Q` (while `Q[Y | ⊥] =ᵐ[P] -1`). -/
theorem erratum1a_continuous_counterexample :
    sqrtInvProb ≪ unitIntervalProb ∧ unitIntervalProb ≪ sqrtInvProb ∧
      Integrable erratum1aX unitIntervalProb ∧ Integrable erratum1aY unitIntervalProb ∧
      (∀ ω, erratum1aX ω ≤ erratum1aY ω) ∧ ¬ Integrable erratum1aX sqrtInvProb ∧
      sqrtInvProb[erratum1aY | ⊥] =ᵐ[unitIntervalProb] (fun _ ↦ (-1 : ℝ)) := by
  have hY_cond : sqrtInvProb[erratum1aY | ⊥] = fun _ ↦ (-1 : ℝ) := by
    rw [condExp_bot]; ext ω
    rw [integral_congr_ae erratum1aY_ae_eq_neg_one_sqrtInvProb, integral_const, probReal_univ,
      one_smul]
  exact ⟨sqrtInvProb_absolutelyContinuous, unitIntervalProb_absolutelyContinuous_sqrtInvProb,
    integrable_erratum1aX_unitIntervalProb, integrable_erratum1aY_unitIntervalProb,
    erratum1aX_le_erratum1aY, not_integrable_erratum1aX_sqrtInvProb,
    Eventually.of_forall (fun _ ↦ by rw [hY_cond])⟩

/-- `EuclideanSpace ℝ (Fin 1)` lift of `erratum1aX`. -/
@[expose] def erratum1aXEucl (ω : ℝ) : EuclideanSpace ℝ (Fin 1) := !₂[erratum1aX ω]

/-- `EuclideanSpace ℝ (Fin 1)` lift of `erratum1aY`. -/
@[expose] def erratum1aYEucl (ω : ℝ) : EuclideanSpace ℝ (Fin 1) := !₂[erratum1aY ω]

/-- Definitional equality for `erratum1aXEucl`. -/
lemma erratum1aXEucl_def (ω : ℝ) : erratum1aXEucl ω = !₂[erratum1aX ω] := rfl

/-- Definitional equality for `erratum1aYEucl`. -/
lemma erratum1aYEucl_def (ω : ℝ) : erratum1aYEucl ω = !₂[erratum1aY ω] := rfl

/-- **Erratum 1a (`ℝ¹` coordinatewise-cone non-integrability witness)**:
Mutually equivalent `Q ~ P`, `X, Y ∈ L¹(P; ℝ¹)`, and `∀ ω, 0 ≤ (Y ω - X ω).ofLp 0`, yet
`¬ Integrable X Q`. -/
theorem erratum1a_continuous_eucl_counterexample :
    sqrtInvProb ≪ unitIntervalProb ∧ unitIntervalProb ≪ sqrtInvProb ∧
      Integrable erratum1aXEucl unitIntervalProb ∧ Integrable erratum1aYEucl unitIntervalProb ∧
      (∀ ω, 0 ≤ (erratum1aYEucl ω - erratum1aXEucl ω).ofLp 0) ∧
      ¬ Integrable erratum1aXEucl sqrtInvProb := by
  have hIX : Integrable erratum1aXEucl unitIntervalProb := integrable_piLp_iff.mpr fun i ↦ by
    fin_cases i; simpa [erratum1aXEucl_def] using integrable_erratum1aX_unitIntervalProb
  have hIY : Integrable erratum1aYEucl unitIntervalProb := integrable_piLp_iff.mpr fun i ↦ by
    fin_cases i; simpa [erratum1aYEucl_def] using integrable_erratum1aY_unitIntervalProb
  have hnIQ : ¬ Integrable erratum1aXEucl sqrtInvProb := fun h ↦
    not_integrable_erratum1aX_sqrtInvProb
      (by simpa [erratum1aXEucl_def] using (integrable_piLp_iff.mp h) 0)
  exact ⟨sqrtInvProb_absolutelyContinuous, unitIntervalProb_absolutelyContinuous_sqrtInvProb,
    hIX, hIY, fun ω ↦ by
      simp [erratum1aXEucl_def, erratum1aYEucl_def, erratum1aX_le_erratum1aY ω], hnIQ⟩

private def fiberEmbed (b : Bool) (x : ℝ) : ℝ × Bool := (x, b)

private lemma measurable_fiberEmbed (b : Bool) : Measurable (fiberEmbed b) :=
  measurable_id.prodMk measurable_const

private def jointMeas (wT wF : ℝ → ℝ≥0∞) : Measure (ℝ × Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.map (fiberEmbed true) (unitIntervalProb.withDensity wT) +
    (1 / 2 : ℝ≥0∞) • Measure.map (fiberEmbed false) (unitIntervalProb.withDensity wF)

private lemma lintegral_jointMeas {wT wF : ℝ → ℝ≥0∞} (hwT : Measurable wT) (hwF : Measurable wF)
    {F : ℝ × Bool → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F p ∂jointMeas wT wF =
      (1 / 2 : ℝ≥0∞) * (∫⁻ x in Set.Ioc (0 : ℝ) 1, wT x * F (x, true) ∂volume) +
        (1 / 2 : ℝ≥0∞) * (∫⁻ x in Set.Ioc (0 : ℝ) 1, wF x * F (x, false) ∂volume) := by
  have hFT : Measurable (fun a ↦ F (fiberEmbed true a)) := hF.comp (measurable_fiberEmbed true)
  have hFF : Measurable (fun a ↦ F (fiberEmbed false a)) := hF.comp (measurable_fiberEmbed false)
  rw [jointMeas, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hF (measurable_fiberEmbed true), lintegral_map hF (measurable_fiberEmbed false),
    lintegral_withDensity_eq_lintegral_mul _ hwT hFT,
    lintegral_withDensity_eq_lintegral_mul _ hwF hFF,
    unitIntervalProb_def]
  rfl

/-- Reference probability measure `P` on `ℝ × Bool` with fiber weights `(x / 2, (2 - x) / 2)`
over `x ∈ (0, 1]`. -/
def erratum1aJointP : Measure (ℝ × Bool) :=
  jointMeas (fun x ↦ ENNReal.ofReal x) (fun x ↦ ENNReal.ofReal (2 - x))

/-- Equivalent probability measure `Q` on `ℝ × Bool` with symmetric fiber weights
`((3 / 4) √x, (3 / 4) √x)` over `x ∈ (0, 1]`. -/
def erratum1aJointQ : Measure (ℝ × Bool) :=
  jointMeas (fun x ↦ ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x))
    (fun x ↦ ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x))

/-- Nonnegative random variable `Y(x, b) = x⁻¹` on `(0, 1] × {true}` and `0` elsewhere, belonging
to `L¹(erratum1aJointP) ∩ L¹(erratum1aJointQ)`. -/
def erratum1aJointY (p : ℝ × Bool) : ℝ :=
  if p.2 = true ∧ p.1 ∈ Set.Ioc (0 : ℝ) 1 then p.1⁻¹ else 0

/-- Definitional equality for `erratum1aJointY`. -/
lemma erratum1aJointY_def (p : ℝ × Bool) :
    erratum1aJointY p = if p.2 = true ∧ p.1 ∈ Set.Ioc (0 : ℝ) 1 then p.1⁻¹ else 0 := by
  rfl

/-- `erratum1aJointP` is a probability measure. -/
instance instIsProbabilityMeasureErratum1aJointP : IsProbabilityMeasure erratum1aJointP where
  measure_univ := by
    rw [erratum1aJointP, ← lintegral_one, lintegral_jointMeas (by fun_prop) (by fun_prop)
      measurable_const]
    simp only [mul_one]
    have h1 : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal x ∂volume = ENNReal.ofReal (1 / 2) := by
      have hint1 : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioc 0 1) volume :=
        (intervalIntegral.intervalIntegrable_id (a := (0 : ℝ)) (b := 1)).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint1
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hx.1.le),
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
    have h2 : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - x) ∂volume =
        ENNReal.ofReal (3 / 2) := by
      have hint2 : IntegrableOn (fun x : ℝ ↦ 2 - x) (Set.Ioc 0 1) volume :=
        ((intervalIntegrable_const (c := (2 : ℝ)) (a := (0 : ℝ)) (b := 1)).sub
          (intervalIntegral.intervalIntegrable_id (a := (0 : ℝ)) (b := 1))).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint2
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          sub_nonneg.mpr (hx.2.trans (by norm_num))),
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub (intervalIntegrable_const (c := (2 : ℝ)))
          intervalIntegral.intervalIntegrable_id,
        intervalIntegral.integral_const, integral_id]; norm_num
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    rw [h1, h2, hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- `erratum1aJointQ` is a probability measure. -/
instance instIsProbabilityMeasureErratum1aJointQ : IsProbabilityMeasure erratum1aJointQ where
  measure_univ := by
    rw [erratum1aJointQ, ← lintegral_one, lintegral_jointMeas (by fun_prop) (by fun_prop)
      measurable_const]
    simp only [mul_one]
    have hq : ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) ∂volume = 1 := by
      have hint : IntegrableOn (fun x : ℝ ↦ (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ))
          (Set.Ioc 0 1) volume :=
        ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < 1 / 2)).const_mul _).1
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun x _ ↦ by rw [Real.sqrt_eq_rpow]),
        ← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
            mul_nonneg (by norm_num) (Real.rpow_nonneg hx.1.le _)),
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1 / 2))]
      norm_num
    rw [hq, mul_one]; exact ENNReal.add_halves 1

private lemma jointMeas_null_iff {wT wF : ℝ → ℝ≥0∞} (hwT : Measurable wT) (hwF : Measurable wF)
    (hposT : ∀ x ∈ Set.Ioc (0 : ℝ) 1, wT x ≠ 0) (hposF : ∀ x ∈ Set.Ioc (0 : ℝ) 1, wF x ≠ 0)
    {s : Set (ℝ × Bool)} (hs : MeasurableSet s) :
    jointMeas wT wF s = 0 ↔
      unitIntervalProb (fiberEmbed true ⁻¹' s) = 0 ∧
        unitIntervalProb (fiberEmbed false ⁻¹' s) = 0 := by
  have hacT1 : unitIntervalProb.withDensity wT ≪ unitIntervalProb :=
    withDensity_absolutelyContinuous _ _
  have hacT2 : unitIntervalProb ≪ unitIntervalProb.withDensity wT :=
    withDensity_absolutelyContinuous' hwT.aemeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono hposT)
  have hacF1 : unitIntervalProb.withDensity wF ≪ unitIntervalProb :=
    withDensity_absolutelyContinuous _ _
  have hacF2 : unitIntervalProb ≪ unitIntervalProb.withDensity wF :=
    withDensity_absolutelyContinuous' hwF.aemeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono hposF)
  rw [jointMeas, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.map_apply (measurable_fiberEmbed true) hs,
    Measure.map_apply (measurable_fiberEmbed false) hs, add_eq_zero,
    mul_eq_zero_iff_left (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0),
    mul_eq_zero_iff_left (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hacT2 h1, hacF2 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hacT1 h1, hacF1 h2⟩⟩

/-- **Erratum 1a (totalization-free `L¹(P) ∩ L¹(Q)` conditional-expectation witness)**:
Even when `Q ~ P` (`erratum1aJointQ ≪ erratum1aJointP ∧ erratum1aJointP ≪ erratum1aJointQ`) and
`0 ≤ erratum1aJointY` belongs to **both** `L¹(P)` and `L¹(Q)` (so `Q[Y | m₀]` is genuinely defined
without any non-integrable junk value), `Q[Y | m₀]` fails to be `P`-integrable and hence exits
`ℒ_0(ℝ) = L¹(P)`. -/
theorem erratum1a_condExp_not_mem_L1 :
    erratum1aJointQ ≪ erratum1aJointP ∧ erratum1aJointP ≪ erratum1aJointQ ∧
      MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ) ≤
        (inferInstance : MeasurableSpace (ℝ × Bool)) ∧
      (∀ p, 0 ≤ erratum1aJointY p) ∧
      Integrable erratum1aJointY erratum1aJointP ∧
      Integrable erratum1aJointY erratum1aJointQ ∧
      ¬ Integrable (erratum1aJointQ[erratum1aJointY |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ)])
        erratum1aJointP := by
  have hm₀ : MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace (ℝ × Bool)) := measurable_fst.comap_le
  have hpos_x : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal x ≠ 0 :=
    fun x hx ↦ (ENNReal.ofReal_pos.mpr hx.1).ne'
  have hpos_2x : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - x) ≠ 0 :=
    fun x hx ↦ (ENNReal.ofReal_pos.mpr (by linarith [hx.2])).ne'
  have hpos_q : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) ≠ 0 :=
    fun x hx ↦ (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr hx.1))).ne'
  have hQP : erratum1aJointQ ≪ erratum1aJointP := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦
    (jointMeas_null_iff (by fun_prop) (by fun_prop) hpos_q hpos_q hs).mpr
      ((jointMeas_null_iff (by fun_prop) (by fun_prop) hpos_x hpos_2x hs).mp h0)
  have hPQ : erratum1aJointP ≪ erratum1aJointQ := Measure.AbsolutelyContinuous.mk fun s hs h0 ↦
    (jointMeas_null_iff (by fun_prop) (by fun_prop) hpos_x hpos_2x hs).mpr
      ((jointMeas_null_iff (by fun_prop) (by fun_prop) hpos_q hpos_q hs).mp h0)
  have hY_nn : ∀ p, 0 ≤ erratum1aJointY p := fun p ↦ by
    simp only [erratum1aJointY]; split_ifs with hp
    · exact inv_nonneg.mpr hp.2.1.le
    · exact le_rfl
  have hY_meas : Measurable erratum1aJointY := by
    have hset : MeasurableSet {p : ℝ × Bool | p.2 = true ∧ p.1 ∈ Set.Ioc (0 : ℝ) 1} :=
      (measurable_snd (measurableSet_singleton true)).inter (measurable_fst measurableSet_Ioc)
    exact (show erratum1aJointY =
        {p : ℝ × Bool | p.2 = true ∧ p.1 ∈ Set.Ioc (0 : ℝ) 1}.indicator (fun p ↦ p.1⁻¹) by
      ext p; simp [erratum1aJointY, Set.indicator_apply]) ▸
      (measurable_fst.inv).indicator hset
  have hY_false (x : ℝ) : erratum1aJointY (x, false) = 0 := by simp [erratum1aJointY_def]
  have hY_P : Integrable erratum1aJointY erratum1aJointP := by
    refine ⟨hY_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, erratum1aJointP,
      lintegral_jointMeas (by fun_prop) (by fun_prop) hY_meas.eNorm]
    have hT : ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal x * ‖erratum1aJointY (x, true)‖ₑ ∂volume = 1 := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (1 : ℝ≥0∞)) fun x hx ↦ by
        simp only [erratum1aJointY_def, hx, and_self, ↓reduceIte,
          Real.eNorm_of_nonneg (inv_nonneg.mpr hx.1.le), ← ENNReal.ofReal_mul hx.1.le,
          mul_inv_cancel₀ hx.1.ne', ENNReal.ofReal_one]]
      simp [Real.volume_Ioc]
    have hF : ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (2 - x) * ‖erratum1aJointY (x, false)‖ₑ ∂volume = 0 := by
      simp [hY_false]
    rw [hT, hF]; finiteness
  have hY_Q : Integrable erratum1aJointY erratum1aJointQ := by
    refine ⟨hY_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, erratum1aJointQ,
      lintegral_jointMeas (by fun_prop) (by fun_prop) hY_meas.eNorm]
    have hT : ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) * ‖erratum1aJointY (x, true)‖ₑ ∂volume =
          3 := by
      have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) * ‖erratum1aJointY (x, true)‖ₑ =
            (3 : ℝ≥0∞) * sqrtInvDensity x := fun x hx ↦ by
        simp only [erratum1aJointY, hx, and_self, ↓reduceIte, sqrtInvDensity_def,
          Real.eNorm_of_nonneg (inv_nonneg.mpr hx.1.le),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.sqrt x)]
        have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
        rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; field_simp [(Real.sqrt_pos.mpr hx.1).ne', hx.1.ne']; rw [Real.sq_sqrt hx.1.le]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, lintegral_const_mul _
        measurable_sqrtInvDensity, lintegral_Ioc_sqrtInvDensity, mul_one]
    have hF : ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) * ‖erratum1aJointY (x, false)‖ₑ ∂volume =
          0 := by simp [hY_false]
    rw [hT, hF]; finiteness
  let g : ℝ × Bool → ℝ := fun p ↦ if p.1 ∈ Set.Ioc (0 : ℝ) 1 then (1 / 2 : ℝ) * p.1⁻¹ else 0
  have hg_sm0 :
      StronglyMeasurable[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ)] g := by
    have hm_g :
        Measurable[MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ)] g := by
      have hg_comp : g = (fun x : ℝ ↦ if x ∈ Set.Ioc (0 : ℝ) 1 then (1 / 2 : ℝ) * x⁻¹ else 0) ∘
          Prod.fst := rfl
      rw [hg_comp]
      exact (Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const).comp
        (Measurable.of_comap_le le_rfl)
    exact hm_g.stronglyMeasurable
  have hg_meas : Measurable g := (hg_sm0.mono hm₀).measurable
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ by
    simp only [g]; split_ifs with hp
    · exact mul_nonneg (by norm_num) (inv_nonneg.mpr hp.1.le)
    · exact le_rfl
  have hg_Q : Integrable g erratum1aJointQ := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, erratum1aJointQ,
      lintegral_jointMeas (by fun_prop) (by fun_prop) hg_meas.eNorm]
    have hbranch (b : Bool) : ∫⁻ x in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) * ‖g (x, b)‖ₑ ∂volume =
          (3 / 2 : ℝ≥0∞) := by
      have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) * ‖g (x, b)‖ₑ =
            (3 / 2 : ℝ≥0∞) * sqrtInvDensity x := fun x hx ↦ by
        simp only [g, hx, ↓reduceIte, sqrtInvDensity_def, Real.eNorm_of_nonneg
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (inv_nonneg.mpr hx.1.le)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (3 / 2 : ℝ) * Real.sqrt x)]
        have h32 : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
          rw [ENNReal.ofReal_div_of_pos two_pos]; norm_num
        rw [h32, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; field_simp [(Real.sqrt_pos.mpr hx.1).ne', hx.1.ne']; rw [Real.sq_sqrt hx.1.le]
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, lintegral_const_mul _
        measurable_sqrtInvDensity, lintegral_Ioc_sqrtInvDensity, mul_one]
    rw [hbranch true]; finiteness
  have hce : g =ᵐ[erratum1aJointQ]
      erratum1aJointQ[erratum1aJointY |
        MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace ℝ)] := by
    let _ : IsFiniteMeasure (erratum1aJointQ.trim hm₀) := isFiniteMeasure_trim hm₀
    refine ae_eq_condExp_of_forall_setIntegral_eq hm₀ hY_Q
      (fun _ _ _ ↦ hg_Q.integrableOn) (fun s hs _ ↦ ?_) hg_sm0.aestronglyMeasurable
    obtain ⟨A, hA, rfl⟩ := hs
    have hsB : MeasurableSet (Prod.fst ⁻¹' A : Set (ℝ × Bool)) := measurable_fst hA
    rw [← integral_indicator hsB, ← integral_indicator hsB,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦
        Set.indicator_nonneg (fun _ _ ↦ hg_nn _) p)
        (hg_meas.indicator hsB).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p ↦
        Set.indicator_nonneg (fun _ _ ↦ hY_nn _) p)
        (hY_meas.indicator hsB).aestronglyMeasurable]
    congr 1
    rw [erratum1aJointQ,
      lintegral_jointMeas (by fun_prop) (by fun_prop) (hg_meas.indicator hsB).ennreal_ofReal,
      lintegral_jointMeas (by fun_prop) (by fun_prop) (hY_meas.indicator hsB).ennreal_ofReal]
    let f : ℝ → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) *
        ENNReal.ofReal (((Prod.fst ⁻¹' A).indicator erratum1aJointY) (x, true))
    have hf_meas : Measurable f :=
      Measurable.mul (by fun_prop)
        (((hY_meas.indicator hsB).ennreal_ofReal).comp (measurable_fiberEmbed true))
    have hbranch (b : Bool) :
        ∫⁻ x in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) *
            ENNReal.ofReal (((Prod.fst ⁻¹' A).indicator g) (x, b)) ∂volume =
          (1 / 2 : ℝ≥0∞) * ∫⁻ x in Set.Ioc (0 : ℝ) 1, f x ∂volume := by
      rw [← lintegral_const_mul _ hf_meas]
      refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      by_cases hxA : x ∈ A
      · have hmem_b : (x, b) ∈ Prod.fst ⁻¹' A := hxA
        have hmem_t : (x, true) ∈ Prod.fst ⁻¹' A := hxA
        have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
          rw [ENNReal.ofReal_div_of_pos two_pos]; simp
        dsimp [f]
        rw [Set.indicator_of_mem hmem_b, Set.indicator_of_mem hmem_t]
        simp only [g, erratum1aJointY_def, hx, and_self, ↓reduceIte,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), hhalf]
        ac_rfl
      · have hnmem_b : (x, b) ∉ Prod.fst ⁻¹' A := hxA
        have hnmem_t : (x, true) ∉ Prod.fst ⁻¹' A := hxA
        dsimp [f]
        rw [Set.indicator_of_notMem hnmem_b, Set.indicator_of_notMem hnmem_t]
        simp
    have hfalse :
        ∫⁻ x in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((3 / 2 : ℝ) * Real.sqrt x) *
            ENNReal.ofReal (((Prod.fst ⁻¹' A).indicator erratum1aJointY) (x, false)) ∂volume =
          0 := by
      have hind_zero : ∀ x : ℝ,
          ((Prod.fst ⁻¹' A).indicator erratum1aJointY) (x, false) = 0 := fun x ↦ by
        by_cases hxA : x ∈ A
        · have hmem : (x, false) ∈ Prod.fst ⁻¹' A := hxA
          rw [Set.indicator_of_mem hmem, hY_false]
        · have hnmem : (x, false) ∉ Prod.fst ⁻¹' A := hxA
          rw [Set.indicator_of_notMem hnmem]
      simp [hind_zero]
    rw [hbranch true, hbranch false, hfalse, mul_zero, add_zero, ← mul_add, ← add_mul,
      ENNReal.add_halves 1, one_mul]
  have hg_not_P : ¬ Integrable g erratum1aJointP := fun hint ↦ by
    have heq : ∫⁻ p, ‖g p‖ₑ ∂erratum1aJointP =
        (1 / 2 : ℝ≥0∞) * (∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal x * ‖g (x, true)‖ₑ ∂volume) +
          (1 / 2 : ℝ≥0∞) *
            (∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - x) * ‖g (x, false)‖ₑ ∂volume) :=
      lintegral_jointMeas (by fun_prop) (by fun_prop) hg_meas.eNorm
    have hge : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 / 2 : ℝ) * x⁻¹) ∂volume ≤
        ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - x) * ‖g (x, false)‖ₑ ∂volume := by
      refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun x hx ↦ ?_)
      simp only [g, hx, ↓reduceIte,
        Real.eNorm_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (inv_nonneg.mpr hx.1.le)),
        ← ENNReal.ofReal_mul (by linarith [hx.2] : 0 ≤ 2 - x)]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left
        (mul_nonneg (by norm_num) (inv_nonneg.mpr hx.1.le)) (by linarith [hx.2]))
    have htop2 : (1 / 2 : ℝ≥0∞) *
        (∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (2 - x) * ‖g (x, false)‖ₑ ∂volume) = ⊤ := by
      rw [eq_top_iff, ← ENNReal.mul_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0),
        ← lintegral_Ioc_half_inv_eq_top]
      gcongr
    have hfull : ∫⁻ p, ‖g p‖ₑ ∂erratum1aJointP = ⊤ := by rw [heq, htop2, add_top]
    exact hint.2.ne hfull
  exact ⟨hQP, hPQ, hm₀, hY_nn, hY_P, hY_Q,
    fun hint ↦ hg_not_P (hint.congr (hPQ.ae_eq hce.symm))⟩

/-- Uniform `(1/2, 1/2)` probability measure on `Bool`. -/
@[expose] def boolUniformProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional equality for `boolUniformProb`. -/
lemma boolUniformProb_def : boolUniformProb =
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := rfl

/-- `boolUniformProb` is a probability measure. -/
instance instIsProbabilityMeasureBoolUniformProb : IsProbabilityMeasure boolUniformProb where
  measure_univ := by
    rw [boolUniformProb_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Dirac probability measure concentrated at `true` on `Bool`. -/
@[expose] def boolDiracTrue : Measure Bool := Measure.dirac true

/-- Definitional equality for `boolDiracTrue`. -/
lemma boolDiracTrue_def : boolDiracTrue = Measure.dirac true := rfl

/-- `boolDiracTrue` is a probability measure. -/
instance instIsProbabilityMeasureBoolDiracTrue : IsProbabilityMeasure boolDiracTrue := by
  rw [boolDiracTrue_def]; infer_instance

/-- Discrete `Bool` random variable `X`: `X true = -1`, `X false = -2`. -/
@[expose] def erratum1aDiscX (b : Bool) : ℝ := if b then -1 else -2

/-- Discrete `Bool` random variable `Y`: constantly `-1`. -/
@[expose] def erratum1aDiscY (b : Bool) : ℝ := if b then -1 else -1

/-- Alternate `boolDiracTrue`-a.e. representative `Y'` of `boolDiracTrue[Y | ⊤]`. -/
@[expose] def erratum1aDiscY' (b : Bool) : ℝ := if b then -1 else -10

/-- Definitional equality for `erratum1aDiscX`. -/
lemma erratum1aDiscX_def (b : Bool) : erratum1aDiscX b = if b then -1 else -2 := rfl

/-- Definitional equality for `erratum1aDiscY`. -/
lemma erratum1aDiscY_def (b : Bool) : erratum1aDiscY b = if b then -1 else -1 := rfl

/-- Definitional equality for `erratum1aDiscY'`. -/
lemma erratum1aDiscY'_def (b : Bool) : erratum1aDiscY' b = if b then -1 else -10 := rfl

private lemma boolUniformProb_singleton_false : boolUniformProb {false} = 1 / 2 := by
  rw [boolUniformProb_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Measure.dirac_apply' _ (measurableSet_singleton false)]
  norm_num

/-- **Erratum 1a (discrete bounded-upper-density witness failing `P ≪ Q`)**:
`boolDiracTrue ≤ 2 • boolUniformProb` (bounded density `≤ 2`), `X ≤ Y`, yet `Y'` agrees
`boolDiracTrue`-a.e. with `boolDiracTrue[Y | ⊤]` while failing `X ≤ Y'`
`boolUniformProb`-a.e. -/
theorem erratum1a_discrete_counterexample :
    boolDiracTrue ≤ (2 : ℝ≥0∞) • boolUniformProb ∧ ¬ boolUniformProb ≪ boolDiracTrue ∧
      Integrable erratum1aDiscX boolUniformProb ∧ Integrable erratum1aDiscY boolUniformProb ∧
      (∀ b, erratum1aDiscX b ≤ erratum1aDiscY b) ∧
      erratum1aDiscY' =ᵐ[boolDiracTrue] boolDiracTrue[erratum1aDiscY | ⊤] ∧
      ¬ (∀ᵐ b ∂boolUniformProb,
        boolDiracTrue[erratum1aDiscX | ⊤] b ≤ erratum1aDiscY' b) := by
  have hle_meas : boolDiracTrue ≤ (2 : ℝ≥0∞) • boolUniformProb :=
    Measure.le_iff.mpr fun s _ ↦ by
      rw [boolDiracTrue_def, boolUniformProb_def, smul_apply, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add, one_div, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      exact le_add_right le_rfl
  have hnot_ac : ¬ boolUniformProb ≪ boolDiracTrue := fun hac ↦ by
    have hfalse := hac (show boolDiracTrue {false} = 0 by simp [boolDiracTrue_def])
    rw [boolUniformProb_singleton_false] at hfalse; norm_num at hfalse
  have hCX : boolDiracTrue[erratum1aDiscX | ⊤] = erratum1aDiscX :=
    condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable .of_finite
  have hCY : boolDiracTrue[erratum1aDiscY | ⊤] = erratum1aDiscY :=
    condExp_of_stronglyMeasurable le_rfl Measurable.of_discrete.stronglyMeasurable .of_finite
  have hYY' : erratum1aDiscY' =ᵐ[boolDiracTrue] boolDiracTrue[erratum1aDiscY | ⊤] := by
    rw [hCY, boolDiracTrue_def]
    exact (ae_dirac_iff (p := fun b ↦ erratum1aDiscY' b = erratum1aDiscY b)
      MeasurableSet.of_discrete).mpr (by simp [erratum1aDiscY'_def, erratum1aDiscY_def])
  have hfail : ¬ (∀ᵐ b ∂boolUniformProb,
      boolDiracTrue[erratum1aDiscX | ⊤] b ≤ erratum1aDiscY' b) := fun h ↦ by
    rw [hCX, ae_iff] at h
    have hsub : {false} ⊆ {b | ¬ erratum1aDiscX b ≤ erratum1aDiscY' b} := fun b hb ↦ by
      simp only [Set.mem_singleton_iff] at hb; subst hb
      norm_num [erratum1aDiscX_def, erratum1aDiscY'_def]
    have hpos := measure_mono (μ := boolUniformProb) hsub
    rw [h, nonpos_iff_eq_zero, boolUniformProb_singleton_false] at hpos; norm_num at hpos
  exact ⟨hle_meas, hnot_ac, .of_finite, .of_finite,
    fun b ↦ by cases b <;> norm_num [erratum1aDiscX_def, erratum1aDiscY_def], hYY', hfail⟩

end Erratum1a

/-! ### Section 2: Erratum 2 — `lemma:cone2Sufficeint` Literal `V ∈ ℒ_t(C)` Failure -/

section Erratum2

/-- `ProperCone.nonnegOrthant (Fin 1)` is nontrivial: `{0} ⊂ C ⊂ Set.univ`. -/
theorem nonnegOrthant_finOne_nontrivial :
    ({0} : Set (EuclideanSpace ℝ (Fin 1))) ⊂
        (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) ∧
      (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) ⊂ Set.univ := by
  refine ⟨⟨fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ (ProperCone.nonnegOrthant (Fin 1)).zero_mem,
      fun hsub ↦ ?_⟩, ⟨Set.subset_univ _, fun hsub ↦ ?_⟩⟩
  · have hmem : (!₂[1] : EuclideanSpace ℝ (Fin 1)) ∈ ({0} : Set _) :=
      hsub (ProperCone.mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i; norm_num)
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0)
      (Set.mem_singleton_iff.mp hmem)
    norm_num at h0
  · have h0 := (ProperCone.mem_nonnegOrthant_iff.mp (hsub (Set.mem_univ (!₂[-1])))) 0
    norm_num at h0

/-- `ProperCone.nonnegOrthant (Fin 1)` is solid, polyhedral, and self-dual, with inner dual cone
generated by the linearly independent singleton family `![!₂[1]]`. -/
theorem nonnegOrthant_finOne_polyhedral_and_dual :
    let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![!₂[1]]
    (ProperCone.nonnegOrthant (Fin 1)).IsSolid ∧ b 0 ≠ 0 ∧ LinearIndependent ℝ b ∧
      (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) =
        ⋂ i : Fin 1, {z | 0 ≤ ⟪b i, z⟫} ∧
      (ProperCone.innerDual
          (ProperCone.nonnegOrthant (Fin 1) : Set (EuclideanSpace ℝ (Fin 1))) :
          Set (EuclideanSpace ℝ (Fin 1))) =
        {z | ∃ c : Fin 1 → ℝ, (∀ i, 0 ≤ c i) ∧ z = ∑ i, c i • b i} := by
  dsimp only; let b : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![!₂[1]]
  refine ⟨(ProperCone.isRegular_nonnegOrthant (Fin 1)).isSolid, ?_, ?_, ?_, ?_⟩
  · intro h0; have h := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) h0
    norm_num [b] at h
  · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i
    simpa [b] using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) hg
  · ext z; simp [ProperCone.mem_nonnegOrthant_iff, PiLp.inner_apply]
  · rw [(ProperCone.isSelfDual_nonnegOrthant (Fin 1)).innerDual_eq]; ext z
    simp only [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff, Set.mem_ofPred_eq,
      Fin.forall_fin_one, Fin.sum_univ_one]
    refine ⟨fun hz ↦ ⟨fun _ ↦ z.ofLp 0, hz, ?_⟩, ?_⟩
    · ext i; fin_cases i; simp
    · rintro ⟨c, hc, rfl⟩; simp [hc]

/-- **Erratum 2**:
For `C = ProperCone.nonnegOrthant (Fin 1)` (satisfying all hypotheses of
`\label{lemma:cone2Sufficeint}`) and any probability space `(Ω, μ)`, taking `X = Y = const !₂[-1]`
in `lpMeas _ ℝ ⊥ 1 μ`, there is no `V : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊥ 1 μ` taking
values a.e. in `ProperCone.nonnegOrthant (Fin 1)` such that
`(X + ℒ₀(C)) ∩ (Y + ℒ₀(C)) = V + ℒ₀(C)`. -/
theorem erratum2_cone2Sufficient_counterexample {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let X : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊥ 1 μ :=
      ⟨Lp.const 1 μ (!₂[-1]), (mem_lpMeas_iff_aestronglyMeasurable).mpr
        (stronglyMeasurable_const.aestronglyMeasurable.congr (Lp.coeFn_const 1 μ _).symm)⟩
    let Y := X
    ¬ ∃ V : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊥ 1 μ,
      (∀ᵐ ω ∂μ, (V : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω ∈ ProperCone.nonnegOrthant (Fin 1)) ∧
      {Z : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊥ 1 μ |
        (∀ᵐ ω ∂μ, (Z : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω -
          (X : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω ∈ ProperCone.nonnegOrthant (Fin 1)) ∧
        (∀ᵐ ω ∂μ, (Z : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω -
          (Y : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω ∈ ProperCone.nonnegOrthant (Fin 1))} =
      {Z : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊥ 1 μ |
        ∀ᵐ ω ∂μ, (Z : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω -
          (V : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω ∈ ProperCone.nonnegOrthant (Fin 1)} := by
  dsimp only; rintro ⟨V, hV_cone, heq⟩
  let X : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊥ 1 μ :=
    ⟨Lp.const 1 μ (!₂[-1]), (mem_lpMeas_iff_aestronglyMeasurable).mpr
      (stronglyMeasurable_const.aestronglyMeasurable.congr (Lp.coeFn_const 1 μ _).symm)⟩
  have hX_mem : X ∈ {Z : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊥ 1 μ |
      (∀ᵐ ω ∂μ, (Z : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω -
        (X : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω ∈ ProperCone.nonnegOrthant (Fin 1)) ∧
      (∀ᵐ ω ∂μ, (Z : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω -
        (X : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω ∈ ProperCone.nonnegOrthant (Fin 1))} := by
    simp only [Set.mem_ofPred_eq, sub_self]
    exact ⟨Eventually.of_forall fun _ ↦ (ProperCone.nonnegOrthant (Fin 1)).zero_mem,
      Eventually.of_forall fun _ ↦ (ProperCone.nonnegOrthant (Fin 1)).zero_mem⟩
  rw [heq] at hX_mem
  have hX_const : ((X : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) : Ω → _) =ᵐ[μ] fun _ ↦ !₂[-1] :=
    Lp.coeFn_const 1 μ (!₂[-1])
  obtain ⟨ω, hVω, hXVω, hXω⟩ := (hV_cone.and (hX_mem.and hX_const)).exists
  have h0 : 0 ≤ ((V : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω).ofLp 0 :=
    (ProperCone.mem_nonnegOrthant_iff.mp hVω) 0
  have h1 : 0 ≤ ((X : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω -
      (V : Lp (EuclideanSpace ℝ (Fin 1)) 1 μ) ω).ofLp 0 :=
    (ProperCone.mem_nonnegOrthant_iff.mp hXVω) 0
  rw [WithLp.ofLp_sub, Pi.sub_apply, hXω] at h1; norm_num at h1; linarith

end Erratum2

/-! ### Section 3: Erratum 3 and Proof-Gap Witnesses for `prop:Bellman-comp2` -/

section Erratum3

/-- Sequence `Vₙ ω = (n + 1) • 1_{(0, 1/(n+1)²]}(ω) !₂[1]` in `ℝ¹`. -/
@[expose] def erratum3VSeq (n : ℕ) (ω : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (n + 1 : ℝ) • (Set.Ioc (0 : ℝ) (1 / ((n + 1 : ℝ) ^ 2))).indicator (fun _ ↦ !₂[(1 : ℝ)]) ω

/-- Definitional equality for `erratum3VSeq`. -/
lemma erratum3VSeq_def (n : ℕ) (ω : ℝ) : erratum3VSeq n ω = (n + 1 : ℝ) •
    (Set.Ioc (0 : ℝ) (1 / ((n + 1 : ℝ) ^ 2))).indicator (fun _ ↦ !₂[(1 : ℝ)]) ω := rfl

/-- `Lp` representative of `erratum3VSeq n` in `L¹(unitIntervalProb; ℝ¹)`. -/
@[expose] def erratum3VSeqLp (n : ℕ) : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb :=
  indicatorConstLp 1
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) (1 / ((n + 1 : ℝ) ^ 2))))
    (measure_ne_top _ _) (!₂[(n + 1 : ℝ)])

/-- Definitional equality for `erratum3VSeqLp`. -/
lemma erratum3VSeqLp_def (n : ℕ) : erratum3VSeqLp n = indicatorConstLp 1
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) (1 / ((n + 1 : ℝ) ^ 2))))
    (measure_ne_top _ _) (!₂[(n + 1 : ℝ)]) := rfl

/-- Nonnegative `L¹(unitIntervalProb; ℝ¹)` cone. -/
@[expose] def erratum3NonnegL1 : Set (Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) :=
  {Z | ∀ᵐ ω ∂unitIntervalProb, (Z : ℝ → _) ω ∈ ProperCone.nonnegOrthant (Fin 1)}

/-- Definitional equality for `erratum3NonnegL1`. -/
lemma erratum3NonnegL1_def : erratum3NonnegL1 =
    {Z : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb |
      ∀ᵐ ω ∂unitIntervalProb, (Z : ℝ → _) ω ∈ ProperCone.nonnegOrthant (Fin 1)} := rfl

/-- Time-0 upper image `P₀ = closure ({Lp.const 1 unitIntervalProb !₂[1]} + L₀(ℝ₊))`. -/
@[expose] def erratum3UpperImage0 : Set (Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) :=
  closure ({Lp.const 1 unitIntervalProb (!₂[1])} + erratum3NonnegL1)

/-- Definitional equality for `erratum3UpperImage0`. -/
lemma erratum3UpperImage0_def : erratum3UpperImage0 =
    closure ({Lp.const 1 unitIntervalProb (!₂[1])} + erratum3NonnegL1) := rfl

/-- Time-1 upper image `P₁ = closure (range erratum3VSeqLp + L₁(ℝ₊))`. -/
@[expose] def erratum3UpperImage1 : Set (Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) :=
  closure (Set.range erratum3VSeqLp + erratum3NonnegL1)

/-- Definitional equality for `erratum3UpperImage1`. -/
lemma erratum3UpperImage1_def : erratum3UpperImage1 =
    closure (Set.range erratum3VSeqLp + erratum3NonnegL1) := rfl

private lemma norm_erratum3VSeqLp (n : ℕ) : ‖erratum3VSeqLp n‖ = 1 / (n + 1 : ℝ) := by
  rw [erratum3VSeqLp_def, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top,
    ENNReal.toReal_one, div_one, Real.rpow_one]
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hc_le : 1 / ((n + 1 : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hnorm_vec : ‖(!₂[(n + 1 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ = n + 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hn.le]
  have hmeas_real : unitIntervalProb.real
      (Set.Ioc (0 : ℝ) (1 / ((n + 1 : ℝ) ^ 2))) = 1 / ((n + 1 : ℝ) ^ 2) := by
    rw [measureReal_def, unitIntervalProb_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hc_le), Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hnorm_vec, hmeas_real]; field_simp [hn.ne']

private lemma tendsto_erratum3VSeqLp : Tendsto erratum3VSeqLp atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [sub_zero, norm_erratum3VSeqLp]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma zero_mem_erratum3UpperImage1 :
    (0 : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) ∈ erratum3UpperImage1 := by
  refine mem_closure_of_tendsto tendsto_erratum3VSeqLp (Eventually.of_forall fun n ↦ ?_)
  refine ⟨erratum3VSeqLp n, ⟨n, rfl⟩, 0, ?_, add_zero _⟩
  refine (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb).mono fun ω hω ↦ ?_
  rw [hω]; exact (ProperCone.nonnegOrthant (Fin 1)).zero_mem

private lemma integral_erratum3VSeq_coord_sqrtInvProb (n : ℕ) :
    Integrable (fun ω ↦ (erratum3VSeq n ω).ofLp 0) sqrtInvProb ∧
      ∫ ω, (erratum3VSeq n ω).ofLp 0 ∂sqrtInvProb = 1 := by
  let c : ℝ := 1 / ((n + 1 : ℝ) ^ 2)
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le : c ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  let g : ℝ → ℝ := fun ω ↦ ((n + 1 : ℝ) / 2) * ω ^ (-1 / 2 : ℝ)
  have hg_int : IntegrableOn g (Set.Ioc 0 c) volume :=
    ((intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _ : IntervalIntegrable g volume 0 c).1
  have hg_val : ∫ ω in Set.Ioc 0 c, g ω ∂volume = 1 := by
    rw [← intervalIntegral.integral_of_le hc_pos.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
    have hc_sqrt : c ^ (-1 / 2 + 1 : ℝ) = 1 / (n + 1 : ℝ) := by
      rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      dsimp [c]; rw [one_div, Real.sqrt_inv, Real.sqrt_sq hn.le, one_div]
    rw [show (0 : ℝ) ^ (-1 / 2 + 1 : ℝ) = 0 by norm_num [Real.zero_rpow], hc_sqrt]
    field_simp [hn.ne']; norm_num
  have hf_fun : (fun ω ↦ (erratum3VSeq n ω).ofLp 0) =
      (Set.Ioc 0 c).indicator (fun _ ↦ (n + 1 : ℝ)) := by
    ext ω; dsimp [c]; rw [erratum3VSeq_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hω : ω ∈ Set.Ioc 0 ((n + 1 : ℝ) ^ 2)⁻¹ <;> simp [one_div, hω]
  have hf_meas : Measurable (fun ω ↦ (erratum3VSeq n ω).ofLp 0) :=
    hf_fun ▸ measurable_const.indicator measurableSet_Ioc
  have hf_nonneg : ∀ ω, 0 ≤ (erratum3VSeq n ω).ofLp 0 := fun ω ↦ by
    rw [congrFun hf_fun ω]; exact Set.indicator_nonneg (fun _ _ ↦ hn.le) ω
  have hlin : ∫⁻ ω, ‖(erratum3VSeq n ω).ofLp 0‖ₑ ∂sqrtInvProb = 1 := by
    have heq : ∫⁻ ω, ‖(erratum3VSeq n ω).ofLp 0‖ₑ ∂sqrtInvProb =
        ∫⁻ ω in Set.Ioc 0 c, ENNReal.ofReal (g ω) ∂volume := by
      rw [sqrtInvProb_def, lintegral_withDensity_eq_lintegral_mul _ measurable_sqrtInvDensity
        hf_meas.eNorm, unitIntervalProb_def]
      change ∫⁻ ω in Set.Ioc (0 : ℝ) 1, sqrtInvDensity ω * ‖(erratum3VSeq n ω).ofLp 0‖ₑ = _
      simp_rw [congrFun hf_fun]
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ Set.Ioc 0 c
      · have hω1 : ω ∈ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_right hc_le hω
        simp only [Set.indicator_of_mem hω, Set.indicator_of_mem hω1, sqrtInvDensity_def, one_div,
          Real.eNorm_of_nonneg hn.le]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [Real.sqrt_eq_rpow, show (2 * ω ^ (1 / 2 : ℝ))⁻¹ * (n + 1 : ℝ) =
          ((n + 1 : ℝ) / 2) * (ω ^ (1 / 2 : ℝ))⁻¹ by ring, ← Real.rpow_neg hω.1.le,
          show -(1 / 2 : ℝ) = -1 / 2 by norm_num]
      · by_cases hω1 : ω ∈ Set.Ioc (0 : ℝ) 1 <;> simp [hω, hω1]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hg_int ?_, hg_val, ENNReal.ofReal_one]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun ω hω ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg hω.1.le _)
  refine ⟨⟨hf_meas.aestronglyMeasurable,
    by rw [HasFiniteIntegral, hlin]; exact ENNReal.one_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nonneg)
      hf_meas.aestronglyMeasurable,
    lintegral_congr fun ω ↦ (Real.eNorm_of_nonneg (hf_nonneg ω)).symm, hlin, ENNReal.toReal_one]

/-- **Erratum 3**:
Even with mutually equivalent `sqrtInvProb ~ unitIntervalProb` and a single model `|Θ| = 1`,
every `erratum3VSeq n` satisfies `∫ ω, erratum3VSeq n ω ∂sqrtInvProb = !₂[1]` (so `P₀` is
`erratum3UpperImage0`), `erratum3VSeqLp → 0` in `L¹(unitIntervalProb; ℝ¹)` so `0 ∈ P₁`, yet
`sqrtInvProb[0 | ⊥] = 0 ∉ P₀`. -/
theorem erratum3_bellman_comp2_counterexample :
    sqrtInvProb ≪ unitIntervalProb ∧ unitIntervalProb ≪ sqrtInvProb ∧
      (∀ n, Integrable (erratum3VSeq n) sqrtInvProb ∧
        ∫ ω, (erratum3VSeq n ω).ofLp 0 ∂sqrtInvProb = 1 ∧
        sqrtInvProb[erratum3VSeq n | ⊥] = fun _ ↦ !₂[(1 : ℝ)]) ∧
      Tendsto erratum3VSeqLp atTop (𝓝 0) ∧
      (0 : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) ∈ erratum3UpperImage1 ∧
      sqrtInvProb[(0 : ℝ → EuclideanSpace ℝ (Fin 1)) | ⊥] = 0 ∧
      (0 : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) ∉ erratum3UpperImage0 := by
  have hcond : ∀ n, Integrable (erratum3VSeq n) sqrtInvProb ∧
      ∫ ω, (erratum3VSeq n ω).ofLp 0 ∂sqrtInvProb = 1 ∧
      sqrtInvProb[erratum3VSeq n | ⊥] = fun _ ↦ !₂[(1 : ℝ)] := fun n ↦ by
    obtain ⟨hint0, hval0⟩ := integral_erratum3VSeq_coord_sqrtInvProb n
    refine ⟨integrable_piLp_iff.mpr fun i ↦ by fin_cases i; exact hint0, hval0, ?_⟩
    rw [condExp_bot]; ext ω i; fin_cases i
    change (∫ x, erratum3VSeq n x ∂sqrtInvProb) 0 = 1
    rw [eval_integral_piLp (fun j ↦ by fin_cases j; exact hint0) 0, hval0]
  have hnot0 : (0 : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) ∉ erratum3UpperImage0 := by
    intro h0; rw [erratum3UpperImage0, Metric.mem_closure_iff] at h0
    obtain ⟨W, ⟨U, hU, Z, hZ, rfl⟩, hdist⟩ := h0 (1 / 2) (by norm_num)
    rw [Set.mem_singleton_iff.mp hU, dist_zero_left] at hdist
    have hle_ae : (fun _ : ℝ ↦ (1 : ℝ)) ≤ᵐ[unitIntervalProb]
        fun ω ↦ ‖(Lp.const 1 unitIntervalProb (!₂[(1 : ℝ)]) + Z) ω‖ := by
      filter_upwards [Lp.coeFn_const 1 unitIntervalProb (!₂[(1 : ℝ)]),
        Lp.coeFn_add (Lp.const 1 unitIntervalProb (!₂[(1 : ℝ)])) Z, hZ] with ω hc ha hz
      have hz0 : 0 ≤ (Z ω).ofLp 0 := (ProperCone.mem_nonnegOrthant_iff.mp hz) 0
      have hcomp : ((Lp.const 1 unitIntervalProb (!₂[(1 : ℝ)]) + Z) ω).ofLp 0 =
          1 + (Z ω).ofLp 0 := by rw [ha, Pi.add_apply, WithLp.ofLp_add, Pi.add_apply, hc]; simp
      calc (1 : ℝ) ≤ 1 + (Z ω).ofLp 0 := by linarith
        _ ≤ ‖((Lp.const 1 unitIntervalProb (!₂[(1 : ℝ)]) + Z) ω).ofLp 0‖ := by
            rw [hcomp, Real.norm_of_nonneg (by linarith)]
        _ ≤ ‖(Lp.const 1 unitIntervalProb (!₂[(1 : ℝ)]) + Z) ω‖ := PiLp.norm_apply_le _ 0
    have hnorm : 1 ≤ ‖Lp.const 1 unitIntervalProb (!₂[1]) + Z‖ := by
      rw [L1.norm_eq_integral_norm]
      exact (show (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂unitIntervalProb by
        rw [integral_const, probReal_univ, one_smul]).trans_le
        (integral_mono_ae (integrable_const _) (L1.integrable_coeFn _).norm hle_ae)
    linarith
  exact ⟨sqrtInvProb_absolutelyContinuous, unitIntervalProb_absolutelyContinuous_sqrtInvProb,
    hcond, tendsto_erratum3VSeqLp, zero_mem_erratum3UpperImage1, condExp_zero, hnot0⟩

/-- **Proof-gap witness**:
In `L¹(unitIntervalProb; ℝ¹)`, the nonnegative orthant cone `lpMeasCone` has empty interior,
refuting the interior-point argument `P_{t+1} + int L_{t+1}(ℝ₊) ⊆ V_{t+1} + L_{t+1}(ℝ₊)`
in the proof of `\label{prop:Bellman-comp2}`. -/
theorem interior_lpMeasCone_unitIntervalProb_empty :
    interior (lpMeasCone ⊤ unitIntervalProb
      (ProperCone.nonnegOrthant (Fin 1)).toPointedCone :
        Set (lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊤ 1 unitIntervalProb)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro X hX
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hX)
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := (X : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb)
  have hf_meas : Measurable (fun ω ↦ (f ω).ofLp 0) := (PiLp.continuous_apply 2
    (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (Lp.stronglyMeasurable _).measurable
  let A : ℕ → Set ℝ := fun m ↦ {ω : ℝ | (f ω).ofLp 0 ≤ (m : ℝ)}
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦ hf_meas measurableSet_Iic
  have hM_exists : ∃ M : ℕ, unitIntervalProb (A M) ≠ 0 := by
    by_contra hnull; push Not at hnull
    have huniv : unitIntervalProb (⋃ m : ℕ, A m) = 0 := measure_iUnion_null hnull
    rw [show (⋃ m : ℕ, A m) = Set.univ from by
      ext ω; simpa [A] using exists_nat_ge ((f ω).ofLp 0)] at huniv
    simp at huniv
  obtain ⟨M, hM_ne⟩ := hM_exists
  obtain ⟨N, hN_lt⟩ := exists_nat_gt ((M + 1 : ℝ) / ε)
  have hN0 : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos (by positivity) hε) hN_lt
  have hMN_lt : (M + 1 : ℝ) / (N : ℝ) < ε :=
    (div_lt_iff₀ hN0).mpr (by rwa [div_lt_iff₀ hε, mul_comm] at hN_lt)
  let I : Fin N → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) / (N : ℝ)) (((k : ℝ) + 1) / (N : ℝ))
  have hI_cover : Set.Ioc (0 : ℝ) 1 ⊆ ⋃ k : Fin N, I k := fun ω hω ↦ by
    have hceil_pos : 0 < Nat.ceil (ω * (N : ℝ)) := Nat.ceil_pos.mpr (mul_pos hω.1 hN0)
    have hceil_le : Nat.ceil (ω * (N : ℝ)) ≤ N :=
      Nat.ceil_le.mpr (mul_le_of_le_one_left hN0.le hω.2)
    let k : ℕ := Nat.ceil (ω * (N : ℝ)) - 1
    refine Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, ?_, ?_⟩
    · change (k : ℝ) / (N : ℝ) < ω; rw [div_lt_iff₀ hN0]; exact Nat.lt_ceil.mp (by omega)
    · change ω ≤ ((k : ℝ) + 1) / (N : ℝ); rw [le_div_iff₀ hN0]
      rw [show (k : ℝ) + 1 = Nat.ceil (ω * (N : ℝ)) by exact_mod_cast (by omega :
        k + 1 = Nat.ceil (ω * (N : ℝ)))]
      exact Nat.le_ceil _
  have h_sub_pos : ∃ k : Fin N, unitIntervalProb (A M ∩ I k) ≠ 0 := by
    by_contra hnull; push Not at hnull
    have h_eq : unitIntervalProb (A M ∩ Set.Ioc (0 : ℝ) 1) = unitIntervalProb (A M) := by
      rw [unitIntervalProb_def, Measure.restrict_apply ((hA_meas M).inter measurableSet_Ioc),
        Measure.restrict_apply (hA_meas M), Set.inter_assoc, Set.inter_self]
    refine hM_ne (h_eq ▸ measure_mono_null (fun ω ⟨hA, hI⟩ ↦ ?_) (measure_iUnion_null hnull))
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hI_cover hI); exact Set.mem_iUnion.mpr ⟨k, hA, hk⟩
  obtain ⟨k, hk_ne⟩ := h_sub_pos
  let E : Set ℝ := A M ∩ I k
  have hE_meas : MeasurableSet E := (hA_meas M).inter measurableSet_Ioc
  let Z : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb :=
    indicatorConstLp 1 hE_meas (measure_ne_top _ _) (!₂[(M + 1 : ℝ)])
  let Z_meas : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊤ 1 unitIntervalProb :=
    ⟨Z, (mem_lpMeas_iff_aestronglyMeasurable).mpr ((Lp.aestronglyMeasurable Z).mono le_top)⟩
  let Y : lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ ⊤ 1 unitIntervalProb := X - Z_meas
  let YLp : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb := Y
  have hY_ball : Y ∈ Metric.ball X ε := by
    rw [Metric.mem_ball, dist_eq_norm, show Y - X = -Z_meas by simp [Y], norm_neg]; change ‖Z‖ < ε
    rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one,
      Real.rpow_one, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp only [Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ M + 1)]
    have hE_le : unitIntervalProb.real E ≤ 1 / (N : ℝ) := by
      have h12 : unitIntervalProb E ≤ volume (I k) := (measure_mono Set.inter_subset_right).trans
        (by rw [unitIntervalProb_def]; exact Measure.restrict_le_self (I k))
      rw [Real.volume_Ioc, show ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) by
        field_simp [hN0.ne']; ring] at h12
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h12).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hE_le (by positivity))
      (by simpa [div_eq_mul_inv] using hMN_lt)
  let P : ℝ → Prop := fun ω ↦ (YLp : ℝ → _) ω ∈ ProperCone.nonnegOrthant (Fin 1) ∧
    (YLp : ℝ → _) ω = f ω - Z ω ∧ Z ω = E.indicator (fun _ ↦ !₂[(M + 1 : ℝ)]) ω
  have h_ae : ∀ᵐ ω ∂unitIntervalProb, P ω := (mem_lpMeasCone_iff.mp (hball hY_ball)).and
    ((Lp.coeFn_sub (X : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) Z).and
      (indicatorConstLp_coeFn (p := 1) (μ := unitIntervalProb) (hs := hE_meas)
        (hμs := measure_ne_top _ _) (c := !₂[(M + 1 : ℝ)])))
  have h_ex : ∃ ω ∈ E, P ω := by_contra fun hnone ↦ hk_ne
    (measure_mono_null (t := {ω | ¬ P ω}) (fun ω hω hp ↦ hnone ⟨ω, hω, hp⟩) (ae_iff.mp h_ae))
  obtain ⟨ω, hωE, hω_cone, hω_sub, hω_ind⟩ := h_ex
  have h0 : 0 ≤ ((YLp : ℝ → _) ω).ofLp 0 := (ProperCone.mem_nonnegOrthant_iff.mp hω_cone) 0
  rw [hω_sub, WithLp.ofLp_sub, Pi.sub_apply, hω_ind, Set.indicator_of_mem hωE] at h0
  have hωM : (f ω).ofLp 0 ≤ (M : ℝ) := hωE.1; norm_num at h0; linarith

/-- **Proof-gap witness**:
Although `0 ∈ erratum3UpperImage1 = cl(range erratum3VSeqLp + erratum3NonnegL1)`, the
constant shift `(1 / (n + 2)) • !₂[1]` never lies in `range erratum3VSeqLp + erratum3NonnegL1`,
refuting `P_{t+1} + (1 / n) • 1 ⊆ V_{t+1} + L_{t+1}` at l. 1191 (and similarly at l. 1202)
of `\label{prop:Bellman-comp2}`. -/
theorem erratum3_shifted_const_not_mem (n : ℕ) :
    (0 : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb) ∈ erratum3UpperImage1 ∧
      (1 / (n + 2 : ℝ)) • Lp.const 1 unitIntervalProb (!₂[(1 : ℝ)]) ∉
        Set.range erratum3VSeqLp + erratum3NonnegL1 := by
  refine ⟨zero_mem_erratum3UpperImage1, ?_⟩
  let C1 : Lp (EuclideanSpace ℝ (Fin 1)) 1 unitIntervalProb :=
    (1 / (n + 2 : ℝ)) • Lp.const 1 unitIntervalProb (!₂[(1 : ℝ)])
  rintro ⟨_, ⟨k, rfl⟩, Z, hZ, heq⟩
  change erratum3VSeqLp k + Z = C1 at heq
  let I : Set ℝ := Set.Ioc (0 : ℝ) (1 / ((k + 1 : ℝ) ^ 2))
  have hc_le : 1 / ((k + 1 : ℝ) ^ 2) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast Nat.succ_pos k)) (by positivity)
  have hI_pos : 0 < unitIntervalProb I := by
    rw [unitIntervalProb_def, Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hc_le), Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_pos]; positivity
  let P : ℝ → Prop := fun ω ↦ (Z : ℝ → _) ω ∈ ProperCone.nonnegOrthant (Fin 1) ∧
    (erratum3VSeqLp k + Z : ℝ → _) ω = (erratum3VSeqLp k : ℝ → _) ω + (Z : ℝ → _) ω ∧
    (erratum3VSeqLp k : ℝ → _) ω = I.indicator (fun _ ↦ !₂[(k + 1 : ℝ)]) ω ∧
    (C1 : ℝ → _) ω = (1 / (n + 2 : ℝ)) • (!₂[(1 : ℝ)] : EuclideanSpace ℝ (Fin 1))
  have h_ae : ∀ᵐ ω ∂unitIntervalProb, P ω := by
    filter_upwards [hZ, Lp.coeFn_add (erratum3VSeqLp k) Z,
      indicatorConstLp_coeFn (p := 1) (μ := unitIntervalProb)
        (hs := (measurableSet_Ioc : MeasurableSet I)) (hμs := measure_ne_top _ _)
        (c := !₂[(k + 1 : ℝ)]),
      Lp.coeFn_smul (1 / (n + 2 : ℝ)) (Lp.const 1 unitIntervalProb (!₂[(1 : ℝ)])),
      Lp.coeFn_const 1 unitIntervalProb (!₂[(1 : ℝ)])] with ω hz hadd hind hsmul hconst
    exact ⟨hz, hadd, hind, by dsimp [C1]; rw [hsmul, Pi.smul_apply, hconst]; rfl⟩
  have h_ex : ∃ ω ∈ I, P ω := by_contra fun hnone ↦ hI_pos.ne'
    (measure_mono_null (t := {ω | ¬ P ω}) (fun ω hω hp ↦ hnone ⟨ω, hω, hp⟩) (ae_iff.mp h_ae))
  obtain ⟨ω, hωI, hzω, hadd, hind, hsmul⟩ := h_ex
  have h0 : 0 ≤ ((Z : ℝ → _) ω).ofLp 0 := (ProperCone.mem_nonnegOrthant_iff.mp hzω) 0
  have hsum : (erratum3VSeqLp k + Z : ℝ → _) ω = (C1 : ℝ → _) ω := by rw [heq]
  rw [hadd, hind, Set.indicator_of_mem hωI, hsmul] at hsum
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) hsum
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_fin_one, mul_one] at hcoord
  have hlt : (1 : ℝ) / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  linarith

end Erratum3

end Papers.arxiv_2407_00266
