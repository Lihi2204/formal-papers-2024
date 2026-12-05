module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20934.InvGammaRodrigues
public import Papers.arxiv_2412_20934.OptimalDiffusion
public import Papers.arxiv_2412_20934.StudentRodrigues
public import TauCeti.Probability.Distributions.InverseGamma.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.InverseGamma.Moments
import TauCeti.Probability.Distributions.StudentT.Moments

/-!
# Heavy-Tailed Pearson Diffusion Processes (Table 1, Rows 5–6)

This module formalizes Section 5.1, Rows 5–6 (the heavy-tailed Pearson
diffusion processes: Student and Reciprocal Gamma; Row 7 Fisher–Snedecor is formalized in
`Papers.arxiv_2412_20934.PearsonFisherSnedecor`) of Saber Jafarizadeh, *Optimal Diffusion
Processes*, `arXiv:2412.20934v1` (`Diffusion_Process_ArXiv_Format.tex`, lines 2996–3176), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Row 5 — Student Process (`1 < α`, `I = (-∞, ∞)`)**: stationary density
   `studentDiffusionDensity α`, first moment `0`, stationary variance `1 / (2 * (α - 1))`, linear
   drift `studentDiffusionDrift α`, volatility `studentDiffusionVolatility`, reversibility,
   average variance `(2 * α - 1) / (2 * (α - 1))`, optimality (`spectralGap = 2 * α - 1`),
   Sturm–Liouville and generator eigenpairs `studentEigenfn n α` for `(n : ℝ) < α`, and
   counterexamples to the printed Table 1 average variance and eigenfunction prefactor.
2. **Row 6 — Reciprocal Gamma Process (`1 < α`, `I = (0, ∞)`)**: stationary density
   `invGammaDiffusionDensity α`, first moment `1 / (2 * α - 1)`, stationary variance
   `1 / (2 * (α - 1) * (2 * α - 1) ^ 2)`, linear drift `invGammaDiffusionDrift α`, volatility
   `invGammaDiffusionVolatility`, reversibility, average variance
   `1 / (2 * (α - 1) * (2 * α - 1))`, optimality (`spectralGap = 2 * α - 1`), Sturm–Liouville and
   generator eigenpairs `invGammaEigenfn n α` for `(n : ℝ) < α`, and a counterexample to the
   printed Table 1 variance, average variance, and drift/ODE coefficient.

## Main declarations

* **Row 5 (Student Process)**: `Papers.arxiv_2412_20934.studentDiffusionDensity`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_studentDiffusionDensity`,
  `Papers.arxiv_2412_20934.firstMoment_studentDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryVariance_studentDiffusionDensity`,
  `Papers.arxiv_2412_20934.studentDiffusionDrift`,
  `Papers.arxiv_2412_20934.studentDiffusionVolatility`,
  `Papers.arxiv_2412_20934.isReversibleDiffusionOn_studentDiffusion`,
  `Papers.arxiv_2412_20934.averageVariance_studentDiffusion`,
  `Papers.arxiv_2412_20934.studentDiffusion_optimal`,
  `Papers.arxiv_2412_20934.isSturmLiouvilleEigenpair_studentEigenfn`,
  `Papers.arxiv_2412_20934.isGeneratorEigenpair_studentEigenfn`,
  `Papers.arxiv_2412_20934.studentDiffusion_table1_avgVariance_counterexample`,
  `Papers.arxiv_2412_20934.studentDiffusion_table1_norm_counterexample`.
* **Row 6 (Reciprocal Gamma Process)**: `Papers.arxiv_2412_20934.invGammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_invGammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.firstMoment_invGammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.stationaryVariance_invGammaDiffusionDensity`,
  `Papers.arxiv_2412_20934.invGammaDiffusionDrift`,
  `Papers.arxiv_2412_20934.invGammaDiffusionVolatility`,
  `Papers.arxiv_2412_20934.isReversibleDiffusionOn_invGammaDiffusion`,
  `Papers.arxiv_2412_20934.averageVariance_invGammaDiffusion`,
  `Papers.arxiv_2412_20934.invGammaDiffusion_optimal`,
  `Papers.arxiv_2412_20934.isSturmLiouvilleEigenpair_invGammaEigenfn`,
  `Papers.arxiv_2412_20934.isGeneratorEigenpair_invGammaEigenfn`,
  `Papers.arxiv_2412_20934.invGammaDiffusion_table1_printed_counterexample`.

## Source correspondence

* `Diffusion_Process_ArXiv_Format.tex`, Section 5.1:
  - Row 5 (Student Process, lines 2996–3078)
  - Row 6 (Reciprocal Gamma Process, lines 3085–3176)

## Formalization Notes

* **Table 1, Row 5 (Student Process)**: the average variance entry is printed as
  $(\alpha - 1)/(\alpha - 1/2)$ instead of $(2\alpha - 1)/(2(\alpha - 1))$, and the eigenfunction
  prefactor omits $1/\sqrt{\Gamma(2\alpha + 1 - n)}$.
* **Table 1, Row 6 (Reciprocal Gamma Process)**: the variance is printed with $(\alpha - 1)^2$
  instead of $(2\alpha - 1)^2$, the average variance as $(2\alpha - 1)/(2\alpha - 2)$ instead of
  $1/(2(\alpha - 1)(2\alpha - 1))$, and the drift/ODE coefficient as $1 - (2\alpha + 1)x$ instead
  of $1 - (2\alpha - 1)x$.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20934

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped ContDiff ENNReal NNReal Nat Topology

/-! ### Shared Interval & Polynomial Evaluation Helpers -/

section PolyHelpers

private lemma openInterval_zero_top : openInterval 0 ⊤ = Set.Ioi (0 : ℝ) := by
  rw [← EReal.coe_zero, openInterval_coe_top]

private lemma rightFilter_zero : rightFilter 0 = nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
  rw [← EReal.coe_zero, rightFilter_coe]

private lemma zero_lt_top_ereal : (0 : EReal) < ⊤ :=
  EReal.coe_zero ▸ EReal.coe_lt_top 0

private lemma exists_poly_comp_aff (P : ℝ[X]) (p q : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree ∧ ∀ x : ℝ, P.eval (p + q * x) = Q.eval x := by
  refine ⟨P.comp (C p + C q * X), natDegree_comp_le.trans ?_, fun x ↦ ?_⟩
  · have hd : (C p + C q * X : ℝ[X]).natDegree ≤ 1 := by compute_degree!
    simpa using Nat.mul_le_mul_left P.natDegree hd
  · simp [eval_comp]

private lemma exists_poly_derivative (P : ℝ[X]) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree - 1 ∧
      ∀ x : ℝ, deriv (fun y : ℝ ↦ P.eval y) x = Q.eval x :=
  ⟨P.derivative, Polynomial.natDegree_derivative_le P, fun x ↦ (P.hasDerivAt x).deriv⟩

private lemma exists_poly_deriv_comp_aff (P : ℝ[X]) (p q : ℝ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ P.natDegree - 1 ∧
      ∀ x : ℝ, deriv (fun y : ℝ ↦ P.eval (p + q * y)) x = Q.eval x := by
  obtain ⟨R, hdeg, heval⟩ := exists_poly_comp_aff P p q
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_poly_derivative R
  exact ⟨Q, hQdeg.trans (Nat.sub_le_sub_right hdeg 1), fun x ↦ by rw [funext heval, hQeval x]⟩

private lemma abs_poly_eval_le_sum_pow (P : ℝ[X]) {d : ℕ} (hdeg : P.natDegree ≤ d) {x : ℝ}
    (hx : 0 ≤ x) :
    |P.eval x| ≤ ∑ r ∈ range (d + 1), |P.coeff r| * x ^ r := by
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ ↦ ?_)
  rw [abs_mul, abs_pow, abs_of_nonneg hx]

end PolyHelpers

/-! ### 1. Row 5: Student Diffusion Process -/

section Row5Student

/-- Stationary probability density of the Student diffusion process on `ℝ`:
$\pi(x) = \frac{(1 + x^2)^{-(\alpha + 1/2)}}{B(\alpha, 1/2)}$. -/
@[expose] def studentDiffusionDensity (α x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2)

/-- Definitional function equality for `studentDiffusionDensity`. -/
lemma studentDiffusionDensity_def (α : ℝ) :
    studentDiffusionDensity α =
      fun x ↦ (1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2) := rfl

/-- Pointwise evaluation of `studentDiffusionDensity`. -/
@[simp, grind =] lemma studentDiffusionDensity_apply (α x : ℝ) :
    studentDiffusionDensity α x =
      (1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2) := rfl

/-- Rescaled Student-$t$ density identity: for `0 < α`, `studentDiffusionDensity α` is the
pushforward density of `TauCeti.Probability.studentTPDFReal (2 * α)` under `y ↦ y / √(2α)`. -/
theorem studentDiffusionDensity_eq_studentTPDFReal {α : ℝ} (hα : 0 < α) (x : ℝ) :
    studentDiffusionDensity α x =
      Real.sqrt (2 * α) *
        TauCeti.Probability.studentTPDFReal (2 * α) (Real.sqrt (2 * α) * x) := by
  have h2α : 0 < 2 * α := by linarith
  have hsq : (Real.sqrt (2 * α) * x) ^ 2 / (2 * α) = x ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h2α.le]; field_simp [h2α.ne']
  have hroot : Real.sqrt (2 * α * Real.pi) = Real.sqrt (2 * α) * Real.sqrt Real.pi :=
    Real.sqrt_mul h2α.le Real.pi
  have hbeta : ProbabilityTheory.beta α (1 / 2) =
      Real.Gamma α * Real.sqrt Real.pi / Real.Gamma (α + 1 / 2) := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hhalf1 : (2 * α + 1) / 2 = α + 1 / 2 := by ring
  have hhalf2 : 2 * α / 2 = α := by ring
  rw [studentDiffusionDensity_apply, TauCeti.Probability.studentTPDFReal_of_pos h2α, hsq, hroot,
    hbeta, hhalf1, hhalf2]
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have hΓh : Real.Gamma (α + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsq2 : Real.sqrt (2 * α) ≠ 0 := (Real.sqrt_pos.mpr h2α).ne'
  have hsqp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hΓα, hΓh, hsq2, hsqp]

private noncomputable def studentDiffusionMeasure (α : ℝ) : Measure ℝ :=
  (TauCeti.Probability.studentTMeasure (2 * α)).map (fun y ↦ y / Real.sqrt (2 * α))

private lemma studentDiffusionMeasure_eq_withDensity {α : ℝ} (hα : 0 < α) :
    studentDiffusionMeasure α =
      volume.withDensity (fun x ↦ ENNReal.ofReal (studentDiffusionDensity α x)) := by
  let c : ℝ := Real.sqrt (2 * α)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hmeas_div : Measurable (fun y : ℝ ↦ y / c) := measurable_id.div_const c
  have hmeas_mul : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  refine Measure.ext fun s hs ↦ ?_
  rw [studentDiffusionMeasure, Measure.map_apply hmeas_div hs,
    TauCeti.Probability.studentTMeasure_def, withDensity_apply _ (hmeas_div hs),
    withDensity_apply _ hs]
  have hvol_scale : volume.map (fun x : ℝ ↦ c * x) = ENNReal.ofReal c⁻¹ • volume := by
    refine Measure.ext fun t ht ↦ ?_
    rw [Measure.map_apply hmeas_mul ht, Real.volume_preimage_mul_left hc_pos.ne',
      smul_apply, smul_eq_mul, abs_of_pos (inv_pos.mpr hc_pos)]
  let g : ℝ → ℝ≥0∞ :=
    ((fun y : ℝ ↦ y / c) ⁻¹' s).indicator (TauCeti.Probability.studentTPDF (2 * α))
  have hg_meas : Measurable g :=
    (TauCeti.Probability.measurable_studentTPDF (2 * α)).indicator (hmeas_div hs)
  have hswap : ∫⁻ y, g y = ENNReal.ofReal c * ∫⁻ x, g (c * x) := by
    have hl := lintegral_map (μ := volume) hg_meas hmeas_mul
    rw [hvol_scale, lintegral_smul_measure] at hl
    rw [← hl, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le,
      mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]
  have hgx : ∀ x : ℝ, ENNReal.ofReal c * g (c * x) =
      s.indicator (fun z ↦ ENNReal.ofReal (studentDiffusionDensity α z)) x := by
    intro x
    by_cases hx : x ∈ s
    · have hcx : c * x ∈ (fun y : ℝ ↦ y / c) ⁻¹' s := by
        simp [Set.mem_preimage, mul_div_cancel_left₀ x hc_pos.ne', hx]
      simp only [g, Set.indicator_of_mem hcx, Set.indicator_of_mem hx,
        TauCeti.Probability.studentTPDF_eq_ofReal, ← ENNReal.ofReal_mul hc_pos.le]
      dsimp only [c]
      rw [← studentDiffusionDensity_eq_studentTPDFReal hα x]
    · have hcx : c * x ∉ (fun y : ℝ ↦ y / c) ⁻¹' s := by
        simp [Set.mem_preimage, mul_div_cancel_left₀ x hc_pos.ne', hx]
      simp [g, hx, hcx]
  calc
    ∫⁻ y in (fun y : ℝ ↦ y / c) ⁻¹' s, TauCeti.Probability.studentTPDF (2 * α) y
      = ∫⁻ y, g y := (lintegral_indicator (hmeas_div hs) _).symm
    _ = ∫⁻ x, ENNReal.ofReal c * g (c * x) :=
          hswap.trans (lintegral_const_mul _ (hg_meas.comp hmeas_mul)).symm
    _ = ∫⁻ x, s.indicator (fun z ↦ ENNReal.ofReal (studentDiffusionDensity α z)) x := by
          simp_rw [hgx]
    _ = ∫⁻ x in s, ENNReal.ofReal (studentDiffusionDensity α x) := lintegral_indicator hs _

private lemma isStationaryDensityOn_and_measure_student {α : ℝ} (hα : 1 < α) :
    IsStationaryDensityOn ⊥ ⊤ (studentDiffusionDensity α) ∧
      stationaryMeasure ⊥ ⊤ (studentDiffusionDensity α) = studentDiffusionMeasure α := by
  have hα_pos : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have hc_pos : 0 < Real.sqrt (2 * α) := Real.sqrt_pos.mpr h2α
  have hmeas_div : Measurable (fun y : ℝ ↦ y / Real.sqrt (2 * α)) :=
    measurable_id.div_const (Real.sqrt (2 * α))
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure (2 * α)) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure h2α
  have : IsProbabilityMeasure (studentDiffusionMeasure α) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_div.aemeasurable).mpr inferInstance
  have hbeta_pos : 0 < ProbabilityTheory.beta α (1 / 2) :=
    ProbabilityTheory.beta_pos hα_pos (by norm_num)
  have hcont : ContinuousOn (studentDiffusionDensity α) (openInterval ⊥ ⊤) := by
    refine Continuous.continuousOn ?_
    exact (((continuous_const.add (continuous_pow 2)).rpow_const fun x ↦
      Or.inl (by positivity : 1 + x ^ 2 ≠ 0))).div_const _
  have hpos : ∀ x ∈ openInterval ⊥ ⊤, 0 < studentDiffusionDensity α x := fun x _ ↦
    div_pos (Real.rpow_pos_of_pos (by positivity) _) hbeta_pos
  have hoff : ∀ x ∉ openInterval ⊥ ⊤, studentDiffusionDensity α x = 0 := by
    intro x hx; rw [openInterval_bot_top] at hx; exact absurd (Set.mem_univ x) hx
  have hmem : MemLp id 2 (studentDiffusionMeasure α) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable, studentDiffusionMeasure,
      integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
        hmeas_div.aemeasurable]
    have hsq_int : Integrable (fun y : ℝ ↦ y ^ 2) (TauCeti.Probability.studentTMeasure (2 * α)) :=
      (TauCeti.Probability.integrable_sq_studentTMeasure_iff h2α).mpr (by linarith)
    refine (hsq_int.const_mul ((Real.sqrt (2 * α)) ^ 2)⁻¹).congr (ae_of_all _ fun y ↦ ?_)
    simp only [Function.comp_apply, id_eq]; ring
  have hlt : (⊥ : EReal) < ⊤ := (EReal.bot_lt_coe (0 : ℝ)).trans (EReal.coe_lt_top 0)
  exact isStationaryDensityOn_of_withDensity hlt
    (studentDiffusionMeasure_eq_withDensity hα_pos) hcont hpos hoff hmem

/-- For `1 < α`, `studentDiffusionDensity α` is a stationary probability density on `(-∞, ∞)`. -/
theorem isStationaryDensityOn_studentDiffusionDensity {α : ℝ} (hα : 1 < α) :
    IsStationaryDensityOn ⊥ ⊤ (studentDiffusionDensity α) :=
  (isStationaryDensityOn_and_measure_student hα).1

/-- First moment of the Student diffusion stationary density (`1 < α`): `m₁ = 0`. -/
theorem firstMoment_studentDiffusionDensity {α : ℝ} (hα : 1 < α) :
    firstMoment ⊥ ⊤ (studentDiffusionDensity α) = 0 := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_student hα
  have h2α : 0 < 2 * α := by linarith
  have hmeas_div : Measurable (fun y : ℝ ↦ y / Real.sqrt (2 * α)) :=
    measurable_id.div_const (Real.sqrt (2 * α))
  have hint_id : Integrable id (TauCeti.Probability.studentTMeasure (2 * α)) :=
    (TauCeti.Probability.integrable_id_studentTMeasure_iff h2α).mpr (by linarith)
  rw [firstMoment_eq_integral hπ, hμ, studentDiffusionMeasure,
    integral_map hmeas_div.aemeasurable measurable_id'.aestronglyMeasurable]
  simp only [integral_div, TauCeti.Probability.integral_id_studentTMeasure, zero_div]

/-- Stationary variance of the Student diffusion stationary density (`1 < α`):
`m₂ - m₁² = 1 / (2 * (α - 1))`. -/
theorem stationaryVariance_studentDiffusionDensity {α : ℝ} (hα : 1 < α) :
    stationaryVariance ⊥ ⊤ (studentDiffusionDensity α) = 1 / (2 * (α - 1)) := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_student hα
  have h2α : 0 < 2 * α := by linarith
  have hmeas_div : Measurable (fun y : ℝ ↦ y / Real.sqrt (2 * α)) :=
    measurable_id.div_const (Real.sqrt (2 * α))
  have hm₂ : secondMoment ⊥ ⊤ (studentDiffusionDensity α) = 1 / (2 * (α - 1)) := by
    rw [secondMoment_eq_integral hπ, hμ, studentDiffusionMeasure,
      integral_map hmeas_div.aemeasurable (measurable_id'.pow_const 2).aestronglyMeasurable]
    have heq : (fun y : ℝ ↦ (y / Real.sqrt (2 * α)) ^ 2) =
        fun y : ℝ ↦ (2 * α)⁻¹ * y ^ 2 := by
      ext y; rw [div_pow, Real.sq_sqrt h2α.le]; ring
    rw [heq, integral_const_mul, TauCeti.Probability.integral_sq_studentTMeasure (by linarith)]
    field_simp [show α ≠ 0 by linarith, show α - 1 ≠ 0 by linarith]
  rw [stationaryVariance_def, hm₂, firstMoment_studentDiffusionDensity hα]
  ring

/-- Drift coefficient $\mu(x) = (1 - 2\alpha)x$ of the Student diffusion process. -/
@[expose] def studentDiffusionDrift (α x : ℝ) : ℝ :=
  (1 - 2 * α) * x

/-- Definitional function equality for `studentDiffusionDrift`. -/
lemma studentDiffusionDrift_def (α : ℝ) :
    studentDiffusionDrift α = fun x ↦ (1 - 2 * α) * x := rfl

/-- Pointwise evaluation of `studentDiffusionDrift`. -/
@[simp, grind =] lemma studentDiffusionDrift_apply (α x : ℝ) :
    studentDiffusionDrift α x = (1 - 2 * α) * x := rfl

/-- Volatility coefficient $\sigma(x) = \sqrt{2(1 + x^2)}$ of the Student diffusion process. -/
@[expose] def studentDiffusionVolatility (x : ℝ) : ℝ :=
  Real.sqrt (2 * (1 + x ^ 2))

/-- Definitional function equality for `studentDiffusionVolatility`. -/
lemma studentDiffusionVolatility_def :
    studentDiffusionVolatility = fun x ↦ Real.sqrt (2 * (1 + x ^ 2)) := rfl

/-- Pointwise evaluation of `studentDiffusionVolatility`. -/
@[simp, grind =] lemma studentDiffusionVolatility_apply (x : ℝ) :
    studentDiffusionVolatility x = Real.sqrt (2 * (1 + x ^ 2)) := rfl

private lemma half_sq_studentVolatility (x : ℝ) :
    (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 = 1 + x ^ 2 := by
  rw [studentDiffusionVolatility_apply, Real.sq_sqrt (by positivity)]; ring

private lemma hasDerivAt_studentVarianceMulDensity (α x : ℝ) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * studentDiffusionVolatility y ^ 2 *
        studentDiffusionDensity α y)
      (studentDiffusionDrift α x * studentDiffusionDensity α x) x := by
  let B : ℝ := ProbabilityTheory.beta α (1 / 2)
  have hfun : (fun y ↦ (1 / 2 : ℝ) * studentDiffusionVolatility y ^ 2 *
        studentDiffusionDensity α y) =
      fun y ↦ B⁻¹ * (1 + y ^ 2) ^ (-(α - 1 / 2)) := by
    ext y
    rw [half_sq_studentVolatility, studentDiffusionDensity_apply, div_eq_mul_inv,
      show (1 + y ^ 2) * ((1 + y ^ 2) ^ (-(α + 1 / 2)) * B⁻¹) =
        B⁻¹ * ((1 + y ^ 2) * (1 + y ^ 2) ^ (-(α + 1 / 2))) by ring]
    congr 1
    conv_lhs => arg 1; rw [← Real.rpow_one (1 + y ^ 2)]
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hbase : HasDerivAt (fun y ↦ 1 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (1 : ℝ)
  have hd := ((Real.hasDerivAt_rpow_const (p := -(α - 1 / 2))
    (Or.inl (by positivity : 1 + x ^ 2 ≠ 0))).comp x hbase).const_mul B⁻¹
  rw [hfun]
  refine hd.congr_deriv ?_
  rw [show -(α - 1 / 2) - 1 = -(α + 1 / 2) by ring, studentDiffusionDrift_apply,
    studentDiffusionDensity_apply, div_eq_mul_inv]
  dsimp only [B]; ring

/-- For `1 < α`, the Student process is a reversible diffusion on `(-∞, ∞)`. -/
theorem isReversibleDiffusionOn_studentDiffusion {α : ℝ} (hα : 1 < α) :
    IsReversibleDiffusionOn ⊥ ⊤ (studentDiffusionDrift α) studentDiffusionVolatility
      (studentDiffusionDensity α) := by
  have hπ := isStationaryDensityOn_studentDiffusionDensity hα
  have hint_var : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
      studentDiffusionDensity α x) (openInterval ⊥ ⊤) := by
    have heq : (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
        studentDiffusionDensity α x) =
        fun x ↦ studentDiffusionDensity α x + x ^ 2 * studentDiffusionDensity α x := by
      ext x; rw [half_sq_studentVolatility]; ring
    rw [heq]; exact hπ.integrableOn_pi.add hπ.integrableOn_sq_mul_pi
  have hint_flux' : IntegrableOn (fun x ↦ studentDiffusionDrift α x *
      studentDiffusionDensity α x) (openInterval ⊥ ⊤) := by
    have heq : (fun x ↦ studentDiffusionDrift α x * studentDiffusionDensity α x) =
        fun x ↦ (1 - 2 * α) * (x * studentDiffusionDensity α x) := by
      ext x; rw [studentDiffusionDrift_apply]; ring
    rw [heq]; exact (integrableOn_id_mul_density hπ).const_mul (1 - 2 * α)
  rw [openInterval_bot_top] at hint_var hint_flux'
  refine ⟨hπ, Continuous.continuousOn (Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_const.add (continuous_pow 2)))),
    by rwa [openInterval_bot_top], fun x _ ↦ hasDerivAt_studentVarianceMulDensity α x, ?_, ?_⟩
  · exact tendsto_zero_rightFilter_bot_of_hasDerivAt_integrable (b := 0)
      (fun x _ ↦ hasDerivAt_studentVarianceMulDensity α x)
      (hint_var.mono_set (Set.subset_univ _)) (hint_flux'.mono_set (Set.subset_univ _))
  · exact tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
      (fun x _ ↦ hasDerivAt_studentVarianceMulDensity α x)
      (hint_var.mono_set (Set.subset_univ _)) (hint_flux'.mono_set (Set.subset_univ _))

/-- Average variance of the Student diffusion process (`1 < α`):
$\frac{1}{2}\widehat{\sigma}^2 = \frac{2\alpha - 1}{2(\alpha - 1)}$. -/
theorem averageVariance_studentDiffusion {α : ℝ} (hα : 1 < α) :
    averageVariance ⊥ ⊤ studentDiffusionVolatility (studentDiffusionDensity α) =
      (2 * α - 1) / (2 * (α - 1)) := by
  have hπ := isStationaryDensityOn_studentDiffusionDensity hα
  have heq : (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
      studentDiffusionDensity α x) =
      fun x ↦ studentDiffusionDensity α x + x ^ 2 * studentDiffusionDensity α x := by
    ext x; rw [half_sq_studentVolatility]; ring
  rw [averageVariance_def, setIntegral_congr_fun (measurableSet_openInterval ⊥ ⊤) fun x _ ↦
      congrFun heq x,
    integral_add hπ.integrableOn_pi hπ.integrableOn_sq_mul_pi, hπ.integral_eq_one,
    ← secondMoment_def]
  have hm₂ : secondMoment ⊥ ⊤ (studentDiffusionDensity α) = 1 / (2 * (α - 1)) := by
    have hv := stationaryVariance_studentDiffusionDensity hα
    rw [stationaryVariance_def, firstMoment_studentDiffusionDensity hα] at hv
    linarith
  rw [hm₂]
  field_simp [show α - 1 ≠ 0 by linarith]
  ring

/-- Optimality of the Student diffusion process (`1 < α`): spectral gap $\lambda_1^* = 2\alpha - 1$,
optimal drift $\mu^*(x) = (1 - 2\alpha)x$, and optimal variance $V^*(x) = 1 + x^2$. -/
theorem studentDiffusion_optimal {α : ℝ} (hα : 1 < α) :
    spectralGap ⊥ ⊤ studentDiffusionVolatility (studentDiffusionDensity α) = 2 * α - 1 ∧
      optimalRate ⊥ ⊤ (studentDiffusionDensity α) ((2 * α - 1) / (α - 1)) = 2 * α - 1 ∧
      (∀ x : ℝ, studentDiffusionDrift α x =
        optimalDrift ⊥ ⊤ (studentDiffusionDensity α) ((2 * α - 1) / (α - 1)) x) ∧
      (∀ x : ℝ, (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 =
        optimalVarianceFn ⊥ ⊤ (studentDiffusionDensity α) ((2 * α - 1) / (α - 1)) x) := by
  have hrev := isReversibleDiffusionOn_studentDiffusion hα
  have havg : averageVariance ⊥ ⊤ studentDiffusionVolatility (studentDiffusionDensity α) =
      ((2 * α - 1) / (α - 1)) / 2 := by
    rw [averageVariance_studentDiffusion hα]
    field_simp [show α - 1 ≠ 0 by linarith]
  have hσ : 0 < (2 * α - 1) / (α - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨_, _, hpt, hgap1, hgap2⟩ := isOptimal_of_linear_drift hrev
    (a := 1 - 2 * α) (b := 0) (fun x _ ↦ by rw [studentDiffusionDrift_apply]; ring) havg hσ
  refine ⟨by linarith, by linarith, fun x ↦ (hpt x (by simp)).1, fun x ↦ (hpt x (by simp)).2⟩

private lemma integrable_poly_mul_studentDensity (P : ℝ[X]) {m : ℕ} (hdeg : P.natDegree ≤ 2 * m)
    {α : ℝ} (hα : 0 < α) (hm : (m : ℝ) < α) :
    Integrable (fun x : ℝ ↦ P.eval x * studentDiffusionDensity α x) := by
  let C : ℝ := ∑ r ∈ range (2 * m + 1), |P.coeff r|
  have hdom : Integrable (fun x : ℝ ↦
      (C / ProbabilityTheory.beta α (1 / 2)) * (1 + x ^ 2) ^ (-((α - (m : ℝ)) + 1 / 2))) :=
    (TauCeti.integrable_one_add_sq_rpow (by linarith)).const_mul _
  have hβ_pos : 0 < ProbabilityTheory.beta α (1 / 2) :=
    ProbabilityTheory.beta_pos hα (by norm_num)
  have hcont : Continuous (fun x : ℝ ↦ P.eval x * studentDiffusionDensity α x) :=
    P.continuous.mul (((continuous_const.add (continuous_pow 2)).rpow_const
      fun x ↦ Or.inl (by dsimp; linarith [sq_nonneg x])).div_const _)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, studentDiffusionDensity_apply, ← mul_div_assoc, abs_div,
    abs_of_pos hβ_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hβ_pos, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith [sq_nonneg x]) _)]
  have h1x : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have habs_le : |x| ≤ Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hP : |P.eval x| ≤ C * (1 + x ^ 2) ^ (m : ℝ) := by
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr ↦ ?_)
    have hrd : r ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      |x| ^ r ≤ Real.sqrt (1 + x ^ 2) ^ r := pow_le_pow_left₀ (abs_nonneg x) habs_le r
      _ = (1 + x ^ 2) ^ ((r : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul (by linarith [sq_nonneg x])]
            congr 1; ring
      _ ≤ (1 + x ^ 2) ^ (m : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le h1x ?_
            have hrd' : (r : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hrd
            push_cast at hrd'
            linarith
  calc
    |P.eval x| * (1 + x ^ 2) ^ (-(α + 1 / 2))
      ≤ (C * (1 + x ^ 2) ^ (m : ℝ)) * (1 + x ^ 2) ^ (-(α + 1 / 2)) :=
          mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (by linarith [sq_nonneg x]) _)
    _ = C * (1 + x ^ 2) ^ (-((α - (m : ℝ)) + 1 / 2)) := by
          rw [mul_assoc, ← Real.rpow_add (by linarith [sq_nonneg x])]; congr 2; ring

private lemma tendsto_poly_mul_studentDensity_zero (P : ℝ[X]) {n : ℕ}
    (hdeg : P.natDegree ≤ 2 * n + 1) {α : ℝ} (hα : 0 < α) (hn : (n : ℝ) < α) {l : Filter ℝ}
    (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦ P.eval x * studentDiffusionDensity α x) l (𝓝 0) := by
  let C : ℝ := ∑ r ∈ range (2 * n + 2), |P.coeff r|
  have hβ_pos : 0 < ProbabilityTheory.beta α (1 / 2) :=
    ProbabilityTheory.beta_pos hα (by norm_num)
  have hlim_base : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) l atTop :=
    tendsto_atTop_add_const_left l (1 : ℝ) hl
  have hlim_pow : Tendsto (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(α - (n : ℝ)))) l (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hn)).comp hlim_base
  have hdom : Tendsto (fun x : ℝ ↦
      (C / ProbabilityTheory.beta α (1 / 2)) * (1 + x ^ 2) ^ (-(α - (n : ℝ)))) l (𝓝 0) := by
    simpa using hlim_pow.const_mul (C / ProbabilityTheory.beta α (1 / 2))
  refine squeeze_zero_norm (fun x ↦ ?_) hdom
  rw [Real.norm_eq_abs, studentDiffusionDensity_apply, ← mul_div_assoc, abs_div,
    abs_of_pos hβ_pos, div_mul_eq_mul_div, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by linarith [sq_nonneg x]) _)]
  refine div_le_div_of_nonneg_right ?_ hβ_pos.le
  have h1x : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
  have habs_le : |x| ≤ Real.sqrt (1 + x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hP : |P.eval x| ≤ C * (1 + x ^ 2) ^ ((n : ℝ) + 1 / 2) := by
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr ↦ ?_)
    have hrd : r ≤ 2 * n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc
      |x| ^ r ≤ Real.sqrt (1 + x ^ 2) ^ r := pow_le_pow_left₀ (abs_nonneg x) habs_le r
      _ = (1 + x ^ 2) ^ ((r : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
              ← Real.rpow_mul (by linarith [sq_nonneg x])]
            congr 1; ring
      _ ≤ (1 + x ^ 2) ^ ((n : ℝ) + 1 / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le h1x ?_
            have hrd' : (r : ℝ) ≤ (2 * n + 1 : ℕ) := by exact_mod_cast hrd
            push_cast at hrd'
            linarith
  calc
    |P.eval x| * (1 + x ^ 2) ^ (-(α + 1 / 2))
      ≤ (C * (1 + x ^ 2) ^ ((n : ℝ) + 1 / 2)) * (1 + x ^ 2) ^ (-(α + 1 / 2)) :=
          mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (by linarith [sq_nonneg x]) _)
    _ = C * (1 + x ^ 2) ^ (-(α - (n : ℝ))) := by
          rw [mul_assoc, ← Real.rpow_add (by linarith [sq_nonneg x])]; congr 2; ring

/-- For `1 < α` and `(n : ℝ) < α`, `studentEigenfn n α` is a Sturm–Liouville eigenpair on `(-∞, ∞)`
with eigenvalue `n * (2 * α - n)`. -/
theorem isSturmLiouvilleEigenpair_studentEigenfn (n : ℕ) {α : ℝ} (hα : 1 < α) (hn : (n : ℝ) < α) :
    IsSturmLiouvilleEigenpair ⊥ ⊤ studentDiffusionVolatility (studentDiffusionDensity α)
      ((n : ℝ) * (2 * α - (n : ℝ))) (studentEigenfn n α) := by
  have hα_pos : 0 < α := by linarith
  let c : ℝ := Real.sqrt ((α - (n : ℝ)) * Real.Gamma α /
      (Real.sqrt Real.pi * (n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ)) *
        Real.Gamma (α + 1 / 2))) *
    (2 ^ (α - (n : ℝ)) * Real.Gamma (α - (n : ℝ) + 1 / 2))
  obtain ⟨P, hPdeg, _, hPeval⟩ := exists_polynomial_studentRodrigues n α
  have hφ_poly : ∀ x : ℝ, studentEigenfn n α x = (C c * P).eval x := fun x ↦ by
    rw [studentEigenfn_def, hPeval x, eval_mul, eval_C]
  have hdφ_poly : ∀ x : ℝ, deriv (studentEigenfn n α) x = (C c * P.derivative).eval x := fun x ↦ by
    rw [funext hφ_poly, ((C c * P).hasDerivAt x).deriv, derivative_C_mul]
  have hcd := contDiff_studentEigenfn n α
  have hd1_diff : Differentiable ℝ (deriv (studentEigenfn n α)) := by
    rw [funext hdφ_poly]; exact (C c * P.derivative).differentiable
  have hode : ∀ x : ℝ, HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * studentDiffusionVolatility y ^ 2 *
        studentDiffusionDensity α y * deriv (studentEigenfn n α) y)
      (-((n : ℝ) * (2 * α - (n : ℝ))) * studentDiffusionDensity α x *
        studentEigenfn n α x) x := by
    intro x
    have hprod := (hasDerivAt_studentVarianceMulDensity α x).mul (hd1_diff x).hasDerivAt
    have heq : studentDiffusionDrift α x * studentDiffusionDensity α x *
          deriv (studentEigenfn n α) x +
        (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 * studentDiffusionDensity α x *
          deriv (deriv (studentEigenfn n α)) x =
        -((n : ℝ) * (2 * α - (n : ℝ))) * studentDiffusionDensity α x *
          studentEigenfn n α x := by
      rw [half_sq_studentVolatility, studentDiffusionDrift_apply]
      have hode0 := studentEigenfn_ode n α x
      linear_combination studentDiffusionDensity α x * hode0
    rwa [heq] at hprod
  have hint_sq : IntegrableOn (fun x ↦ studentDiffusionDensity α x *
      studentEigenfn n α x ^ 2) (openInterval ⊥ ⊤) := by
    have heq : (fun x ↦ studentDiffusionDensity α x * studentEigenfn n α x ^ 2) =
        fun x ↦ studentEigenfn n α x ^ 2 *
          ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2)) := by
      ext x; rw [studentDiffusionDensity_apply]; ring
    rw [heq]; exact (integrable_studentEigenfn_sq_mul_weight n hn).integrableOn
  have hint_en : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
      studentDiffusionDensity α x * deriv (studentEigenfn n α) x ^ 2) (openInterval ⊥ ⊤) := by
    let Q : ℝ[X] := (1 + X ^ 2) * (C c * P.derivative) ^ 2
    have hQdeg : Q.natDegree ≤ 2 * n := by
      cases n with
      | zero =>
        have hP0 : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hPdeg
        have hPd : P.derivative = 0 := by rw [hP0, derivative_C]
        simp [Q, hPd]
      | succ m =>
        have h1 : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
        have h2 : (C c * P.derivative : ℝ[X]).natDegree ≤ m :=
          (natDegree_C_mul_le c P.derivative).trans
            ((Polynomial.natDegree_derivative_le P).trans (by omega))
        have h3 : ((C c * P.derivative) ^ 2 : ℝ[X]).natDegree ≤ 2 * m :=
          natDegree_pow_le.trans (by omega)
        exact natDegree_mul_le.trans (by omega)
    have heq : (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
        studentDiffusionDensity α x * deriv (studentEigenfn n α) x ^ 2) =
        fun x ↦ Q.eval x * studentDiffusionDensity α x := by
      ext x
      rw [half_sq_studentVolatility, hdφ_poly x]
      simp only [Q, eval_mul, eval_add, eval_one, eval_pow, eval_X]
      ring
    rw [heq]; exact (integrable_poly_mul_studentDensity Q hQdeg hα_pos hn).integrableOn
  have hint_J : Integrable (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
      studentDiffusionDensity α x * deriv (studentEigenfn n α) x) := by
    let Q : ℝ[X] := (1 + X ^ 2) * (C c * P.derivative)
    have hQdeg : Q.natDegree ≤ 2 * n := by
      cases n with
      | zero =>
        have hP0 : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hPdeg
        have hPd : P.derivative = 0 := by rw [hP0, derivative_C]
        simp [Q, hPd]
      | succ m =>
        have h1 : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
        have h2 : (C c * P.derivative : ℝ[X]).natDegree ≤ m :=
          (natDegree_C_mul_le c P.derivative).trans
            ((Polynomial.natDegree_derivative_le P).trans (by omega))
        exact natDegree_mul_le.trans (by omega)
    have heq : (fun x ↦ (1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
        studentDiffusionDensity α x * deriv (studentEigenfn n α) x) =
        fun x ↦ Q.eval x * studentDiffusionDensity α x := by
      ext x
      rw [half_sq_studentVolatility, hdφ_poly x]
      simp only [Q, eval_mul, eval_add, eval_one, eval_pow, eval_X]
      ring
    rw [heq]; exact integrable_poly_mul_studentDensity Q hQdeg hα_pos hn
  have hint_J' : Integrable (fun x ↦ -((n : ℝ) * (2 * α - (n : ℝ))) *
      studentDiffusionDensity α x * studentEigenfn n α x) := by
    let Q : ℝ[X] := C (-((n : ℝ) * (2 * α - (n : ℝ)))) * (C c * P)
    have hQdeg : Q.natDegree ≤ 2 * n :=
      (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans (by omega))
    have heq : (fun x ↦ -((n : ℝ) * (2 * α - (n : ℝ))) *
        studentDiffusionDensity α x * studentEigenfn n α x) =
        fun x ↦ Q.eval x * studentDiffusionDensity α x := by
      ext x; rw [hφ_poly x]; simp only [Q, eval_mul, eval_C]; ring
    rw [heq]; exact integrable_poly_mul_studentDensity Q hQdeg hα_pos hn
  have hφJ_tendsto : ∀ {l : Filter ℝ}, Tendsto (fun x : ℝ ↦ x ^ 2) l atTop →
      Tendsto (fun x ↦ studentEigenfn n α x * ((1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
        studentDiffusionDensity α x * deriv (studentEigenfn n α) x)) l (nhds 0) := by
    intro l hl
    let Q : ℝ[X] := (C c * P) * ((1 + X ^ 2) * (C c * P.derivative))
    have hQdeg' : Q.natDegree ≤ 2 * n + 1 := by
      cases n with
      | zero =>
        have hP0 : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hPdeg
        have hPd : P.derivative = 0 := by rw [hP0, derivative_C]
        simp [Q, hPd]
      | succ m =>
        have h1 : (C c * P : ℝ[X]).natDegree ≤ m + 1 :=
          (natDegree_C_mul_le c P).trans hPdeg
        have h2 : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
        have h3 : (C c * P.derivative : ℝ[X]).natDegree ≤ m :=
          (natDegree_C_mul_le c P.derivative).trans
            ((Polynomial.natDegree_derivative_le P).trans (by omega))
        have h4 : ((1 + X ^ 2) * (C c * P.derivative) : ℝ[X]).natDegree ≤ 2 + m :=
          natDegree_mul_le.trans (by omega)
        exact natDegree_mul_le.trans (by omega)
    have heq : (fun x ↦ studentEigenfn n α x * ((1 / 2 : ℝ) * studentDiffusionVolatility x ^ 2 *
        studentDiffusionDensity α x * deriv (studentEigenfn n α) x)) =
        fun x ↦ Q.eval x * studentDiffusionDensity α x := by
      ext x
      rw [hφ_poly x, half_sq_studentVolatility, hdφ_poly x]
      simp only [Q, eval_mul, eval_add, eval_one, eval_pow, eval_X]
      ring
    rw [heq]; exact tendsto_poly_mul_studentDensity_zero Q hQdeg' hα_pos hn hl
  refine ⟨fun x _ ↦ (hcd.differentiable (by simp)) x, fun x _ ↦ hode x, ?_, ?_, ?_, ?_,
    hint_sq, hint_en, ?_⟩
  · exact tendsto_zero_rightFilter_bot_of_hasDerivAt_integrable (b := 0)
      (fun x _ ↦ hode x) hint_J.integrableOn hint_J'.integrableOn
  · exact tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
      (fun x _ ↦ hode x) hint_J.integrableOn hint_J'.integrableOn
  · rw [rightFilter_bot]
    refine hφJ_tendsto ?_
    have hneg : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ (-x) ^ 2 := funext fun x ↦ by ring
    rw [hneg]
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
  · rw [leftFilter_top]
    exact hφJ_tendsto (tendsto_pow_atTop (by decide : 2 ≠ 0))
  · by_contra hall; push Not at hall
    rw [openInterval_bot_top] at hall
    have hzero : ∫ x : ℝ, (studentEigenfn n α x) ^ 2 *
        ((1 + x ^ 2) ^ (-(α + 1 / 2)) / ProbabilityTheory.beta α (1 / 2)) = 0 :=
      integral_eq_zero_of_ae (ae_of_all _ fun x ↦ by simp [hall x (Set.mem_univ x)])
    linarith [integral_studentEigenfn_sq_mul_weight n hn]

/-- For `1 < α` and `(n : ℝ) < α`, `studentEigenfn n α` is a generator eigenpair on `(-∞, ∞)`
with eigenvalue `n * (2 * α - n)`. -/
theorem isGeneratorEigenpair_studentEigenfn (n : ℕ) {α : ℝ} (hα : 1 < α) (hn : (n : ℝ) < α) :
    IsGeneratorEigenpair ⊥ ⊤ (studentDiffusionDrift α) studentDiffusionVolatility
      (studentDiffusionDensity α) ((n : ℝ) * (2 * α - (n : ℝ))) (studentEigenfn n α) := by
  refine isGeneratorEigenpair_of_isSturmLiouvilleEigenpair
    (isReversibleDiffusionOn_studentDiffusion hα)
    (isSturmLiouvilleEigenpair_studentEigenfn n hα hn) fun x _ ↦ ?_
  rw [← iteratedDeriv_one]
  exact ((contDiff_studentEigenfn n α).differentiable_iteratedDeriv 1 (by norm_cast)) x

/-- Counterexample (Table 1, Row 5, Student Process): for `α = 2`, the printed average variance
`(α - 1) / (α - 1/2) = 2 / 3` is the reciprocal of the true average variance `3 / 2` and
violates $(\widehat{\sigma}^2 / 2) / (m_2 - m_1^2) = 2\alpha - 1$. -/
theorem studentDiffusion_table1_avgVariance_counterexample :
    let printedAvgVar : ℝ := (2 - 1) / (2 - 1 / 2)
    printedAvgVar = 2 / 3 ∧
      averageVariance ⊥ ⊤ studentDiffusionVolatility (studentDiffusionDensity 2) = 3 / 2 ∧
      printedAvgVar ≠ averageVariance ⊥ ⊤ studentDiffusionVolatility (studentDiffusionDensity 2) ∧
      printedAvgVar / stationaryVariance ⊥ ⊤ (studentDiffusionDensity 2) ≠ 2 * (2 : ℝ) - 1 := by
  have hα : (1 : ℝ) < 2 := by norm_num
  rw [averageVariance_studentDiffusion hα, stationaryVariance_studentDiffusionDensity hα]
  norm_num

/-- Counterexample (Table 1, Row 5, Student Process): for `α = 2, n = 0`, omitting
`1 / √(Γ(2α + 1 - n))` from the eigenfunction prefactor gives `√24` instead of `1`, so its
weighted $L^2(\mathbb{R})$ norm equals `24 ≠ 1`. -/
theorem studentDiffusion_table1_norm_counterexample :
    let printedEigenfn : ℝ → ℝ := fun x ↦
      Real.sqrt (((2 : ℝ) - 0) * Real.Gamma 2 /
        (Real.sqrt Real.pi * ((0 : ℕ)! : ℝ) * Real.Gamma (2 + 1 / 2))) *
        ((2 : ℝ) ^ ((2 : ℝ) - 0) * Real.Gamma ((2 : ℝ) - 0 + 1 / 2)) *
        studentRodrigues 0 2 x
    (∀ x : ℝ, printedEigenfn x = Real.sqrt 24) ∧
      ∫ x : ℝ, printedEigenfn x ^ 2 * studentDiffusionDensity 2 x = 24 := by
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by simp
  have hG52 : Real.Gamma ((2 : ℝ) + 1 / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have h1 : (2 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 + 1 := by ring
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hpref : Real.sqrt (((2 : ℝ) - 0) * Real.Gamma 2 /
      (Real.sqrt Real.pi * ((0 : ℕ)! : ℝ) * Real.Gamma (2 + 1 / 2))) *
      ((2 : ℝ) ^ ((2 : ℝ) - 0) * Real.Gamma ((2 : ℝ) - 0 + 1 / 2)) = Real.sqrt 24 := by
    rw [sub_zero, hG2, hG52]
    have hsimp : (2 : ℝ) * 1 /
        (Real.sqrt Real.pi * ((0 : ℕ)! : ℝ) * ((3 / 4 : ℝ) * Real.sqrt Real.pi)) =
        8 / (3 * Real.pi) := by
      have h0 : ((0 : ℕ)! : ℝ) = 1 := by norm_num
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      rw [h0]
      calc
        (2 : ℝ) * 1 / (Real.sqrt Real.pi * 1 * ((3 / 4 : ℝ) * Real.sqrt Real.pi))
          = 2 / ((3 / 4) * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by ring
        _ = 2 / ((3 / 4) * Real.pi) := by rw [hsq]
        _ = 8 / (3 * Real.pi) := by ring
    rw [hsimp]
    calc
      Real.sqrt (8 / (3 * Real.pi)) * ((2 : ℝ) ^ (2 : ℝ) * ((3 / 4 : ℝ) * Real.sqrt Real.pi))
        = Real.sqrt (8 / (3 * Real.pi)) * (3 * Real.sqrt Real.pi) := by
            congr 1; norm_num; ring
      _ = Real.sqrt (8 / (3 * Real.pi)) * Real.sqrt ((3 * Real.sqrt Real.pi) ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt ((8 / (3 * Real.pi)) * (3 * Real.sqrt Real.pi) ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt 24 := by
            congr 1
            have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
            calc
              8 / (3 * Real.pi) * (3 * Real.sqrt Real.pi) ^ 2
                = 8 / (3 * Real.pi) * (9 * Real.sqrt Real.pi ^ 2) := by ring
              _ = 8 / (3 * Real.pi) * (9 * Real.pi) := by rw [hsq]
              _ = 24 := by field_simp [Real.pi_pos.ne']; norm_num
  have hval : ∀ x : ℝ,
      Real.sqrt (((2 : ℝ) - 0) * Real.Gamma 2 /
        (Real.sqrt Real.pi * ((0 : ℕ)! : ℝ) * Real.Gamma (2 + 1 / 2))) *
        ((2 : ℝ) ^ ((2 : ℝ) - 0) * Real.Gamma ((2 : ℝ) - 0 + 1 / 2)) *
        studentRodrigues 0 2 x = Real.sqrt 24 := fun x ↦ by
    rw [hpref, studentRodrigues_zero, mul_one]
  refine ⟨hval, ?_⟩
  simp_rw [hval, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24), integral_const_mul,
    studentDiffusionDensity_apply]
  have hπ := isStationaryDensityOn_studentDiffusionDensity (by norm_num : (1 : ℝ) < 2)
  have h1 := hπ.integral_eq_one
  rw [openInterval_bot_top, setIntegral_univ] at h1
  simp_rw [studentDiffusionDensity_apply] at h1
  rw [h1, mul_one]

end Row5Student

/-! ### 2. Row 6: Reciprocal Gamma Process -/

section Row6InvGamma

/-- Stationary probability density of the Reciprocal Gamma diffusion process on `(0, ∞)`:
$\pi(x) = \frac{x^{-(2\alpha + 1)} e^{-1/x}}{\Gamma(2\alpha)}$. -/
@[expose] def invGammaDiffusionDensity (α x : ℝ) : ℝ :=
  TauCeti.Probability.inverseGammaPDFReal (2 * α) 1 x

/-- Definitional function equality for `invGammaDiffusionDensity`. -/
lemma invGammaDiffusionDensity_def (α : ℝ) :
    invGammaDiffusionDensity α = TauCeti.Probability.inverseGammaPDFReal (2 * α) 1 := rfl

/-- Pointwise evaluation of `invGammaDiffusionDensity`. -/
@[simp, grind =] lemma invGammaDiffusionDensity_apply (α x : ℝ) :
    invGammaDiffusionDensity α x = TauCeti.Probability.inverseGammaPDFReal (2 * α) 1 x := rfl

private lemma invGammaDiffusionDensity_of_pos {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    invGammaDiffusionDensity α x = x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α) := by
  rw [invGammaDiffusionDensity_apply,
    TauCeti.Probability.inverseGammaPDFReal_of_pos (by linarith) one_pos hx,
    Real.one_rpow, one_div, neg_div, one_div]
  ring_nf

private lemma isStationaryDensityOn_and_measure_invGamma {α : ℝ} (hα : 1 < α) :
    IsStationaryDensityOn 0 ⊤ (invGammaDiffusionDensity α) ∧
      stationaryMeasure 0 ⊤ (invGammaDiffusionDensity α) =
        TauCeti.Probability.inverseGammaMeasure (2 * α) 1 := by
  have hα_pos : 0 < α := by linarith
  have h2α : 0 < 2 * α := by linarith
  have : IsProbabilityMeasure (TauCeti.Probability.inverseGammaMeasure (2 * α) 1) :=
    TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure h2α one_pos
  have hμ : TauCeti.Probability.inverseGammaMeasure (2 * α) 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (invGammaDiffusionDensity α x)) := by
    rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
    congr 1; funext x; exact TauCeti.Probability.inverseGammaPDF_eq_ofReal (2 * α) 1 x
  have hcont : ContinuousOn (invGammaDiffusionDensity α) (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    refine ContinuousOn.congr ?_ (fun x hx ↦ invGammaDiffusionDensity_of_pos hα_pos hx)
    exact ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_id.inv₀ fun x hx ↦ ne_of_gt hx).neg)).div_const _
  have hpos : ∀ x ∈ openInterval 0 ⊤, 0 < invGammaDiffusionDensity α x := by
    intro x hx; rw [openInterval_zero_top] at hx
    rw [invGammaDiffusionDensity_of_pos hα_pos hx]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _))
      (Real.Gamma_pos_of_pos h2α)
  have hoff : ∀ x ∉ openInterval 0 ⊤, invGammaDiffusionDensity α x = 0 := by
    intro x hx; rw [openInterval_zero_top, Set.mem_Ioi, not_lt] at hx
    exact TauCeti.Probability.inverseGammaPDFReal_of_nonpos hx (2 * α) 1
  have hmem : MemLp id 2 (TauCeti.Probability.inverseGammaMeasure (2 * α) 1) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact (TauCeti.Probability.integrable_pow_inverseGammaMeasure_iff h2α one_pos 2).mpr
      (by norm_num; linarith)
  exact isStationaryDensityOn_of_withDensity zero_lt_top_ereal hμ hcont hpos hoff hmem

/-- For `1 < α`, `invGammaDiffusionDensity α` is a stationary probability density on `(0, ∞)`. -/
theorem isStationaryDensityOn_invGammaDiffusionDensity {α : ℝ} (hα : 1 < α) :
    IsStationaryDensityOn 0 ⊤ (invGammaDiffusionDensity α) :=
  (isStationaryDensityOn_and_measure_invGamma hα).1

/-- First moment of the Reciprocal Gamma stationary density (`1 < α`): `m₁ = 1 / (2 * α - 1)`. -/
theorem firstMoment_invGammaDiffusionDensity {α : ℝ} (hα : 1 < α) :
    firstMoment 0 ⊤ (invGammaDiffusionDensity α) = 1 / (2 * α - 1) := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_invGamma hα
  rw [firstMoment_eq_integral hπ, hμ,
    TauCeti.Probability.integral_id_inverseGammaMeasure one_pos (by linarith)]

/-- Stationary variance of the Reciprocal Gamma stationary density (`1 < α`):
`m₂ - m₁² = 1 / (2 * (α - 1) * (2 * α - 1) ^ 2)`. -/
theorem stationaryVariance_invGammaDiffusionDensity {α : ℝ} (hα : 1 < α) :
    stationaryVariance 0 ⊤ (invGammaDiffusionDensity α) =
      1 / (2 * (α - 1) * (2 * α - 1) ^ 2) := by
  obtain ⟨hπ, hμ⟩ := isStationaryDensityOn_and_measure_invGamma hα
  rw [stationaryVariance_eq_variance hπ, hμ,
    TauCeti.Probability.variance_id_inverseGammaMeasure one_pos (by linarith)]
  field_simp [show α - 1 ≠ 0 by linarith, show 2 * α - 1 ≠ 0 by linarith]

/-- Drift coefficient $\mu(x) = 1 - (2\alpha - 1)x$ of the Reciprocal Gamma process. -/
@[expose] def invGammaDiffusionDrift (α x : ℝ) : ℝ :=
  1 - (2 * α - 1) * x

/-- Definitional function equality for `invGammaDiffusionDrift`. -/
lemma invGammaDiffusionDrift_def (α : ℝ) :
    invGammaDiffusionDrift α = fun x ↦ 1 - (2 * α - 1) * x := rfl

/-- Pointwise evaluation of `invGammaDiffusionDrift`. -/
@[simp, grind =] lemma invGammaDiffusionDrift_apply (α x : ℝ) :
    invGammaDiffusionDrift α x = 1 - (2 * α - 1) * x := rfl

/-- Volatility coefficient $\sigma(x) = \sqrt{2 x^2}$ of the Reciprocal Gamma process. -/
@[expose] def invGammaDiffusionVolatility (x : ℝ) : ℝ :=
  Real.sqrt (2 * x ^ 2)

/-- Definitional function equality for `invGammaDiffusionVolatility`. -/
lemma invGammaDiffusionVolatility_def :
    invGammaDiffusionVolatility = fun x ↦ Real.sqrt (2 * x ^ 2) := rfl

/-- Pointwise evaluation of `invGammaDiffusionVolatility`. -/
@[simp, grind =] lemma invGammaDiffusionVolatility_apply (x : ℝ) :
    invGammaDiffusionVolatility x = Real.sqrt (2 * x ^ 2) := rfl

private lemma half_sq_invGammaVolatility (x : ℝ) :
    (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 = x ^ 2 := by
  rw [invGammaDiffusionVolatility_apply, Real.sq_sqrt (by positivity)]; ring

private lemma hasDerivAt_invGammaVarianceMulDensity {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    HasDerivAt (fun y ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility y ^ 2 *
        invGammaDiffusionDensity α y)
      (invGammaDiffusionDrift α x * invGammaDiffusionDensity α x) x := by
  let G : ℝ := Real.Gamma (2 * α)
  have heq : (fun y ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility y ^ 2 *
        invGammaDiffusionDensity α y) =ᶠ[𝓝 x]
      fun y ↦ G⁻¹ * (y ^ (-(2 * α - 1)) * Real.exp (-y⁻¹)) := by
    refine eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ ?_
    rw [half_sq_invGammaVolatility, invGammaDiffusionDensity_of_pos hα hy, div_eq_mul_inv,
      show y ^ 2 * (y ^ (-(2 * α + 1)) * Real.exp (-y⁻¹) * G⁻¹) =
        G⁻¹ * ((y ^ 2 * y ^ (-(2 * α + 1))) * Real.exp (-y⁻¹)) by ring]
    congr 2
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]; congr 1; push_cast; ring
  have hd_pow := Real.hasDerivAt_rpow_const (p := -(2 * α - 1)) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z⁻¹)) ((x ^ 2)⁻¹ * Real.exp (-x⁻¹)) x := by
    convert ((hasDerivAt_inv hx.ne').fun_neg).exp using 1; ring
  have hd := (hd_pow.mul hd_exp).const_mul G⁻¹
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have hp1 : x ^ (-(2 * α - 1) - 1) = x * x ^ (-(2 * α + 1)) := by
    conv_rhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; ring
  have hp2 : x ^ (-(2 * α - 1)) * (x ^ 2)⁻¹ = x ^ (-(2 * α + 1)) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
    congr 1; push_cast; ring
  rw [invGammaDiffusionDrift_apply, invGammaDiffusionDensity_of_pos hα hx, div_eq_mul_inv]
  dsimp only [G]
  calc
    G⁻¹ * ((-(2 * α - 1) * x ^ (-(2 * α - 1) - 1)) * Real.exp (-x⁻¹) +
        x ^ (-(2 * α - 1)) * ((x ^ 2)⁻¹ * Real.exp (-x⁻¹)))
      = G⁻¹ * ((-(2 * α - 1) * (x * x ^ (-(2 * α + 1))) +
          x ^ (-(2 * α - 1)) * (x ^ 2)⁻¹) * Real.exp (-x⁻¹)) := by rw [hp1]; ring
    _ = G⁻¹ * ((-(2 * α - 1) * (x * x ^ (-(2 * α + 1))) + x ^ (-(2 * α + 1))) *
          Real.exp (-x⁻¹)) := by rw [hp2]
    _ = (1 - (2 * α - 1) * x) * (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) * G⁻¹) := by ring

/-- For `1 < α`, the Reciprocal Gamma process is a reversible diffusion on `(0, ∞)`. -/
theorem isReversibleDiffusionOn_invGammaDiffusion {α : ℝ} (hα : 1 < α) :
    IsReversibleDiffusionOn 0 ⊤ (invGammaDiffusionDrift α) invGammaDiffusionVolatility
      (invGammaDiffusionDensity α) := by
  have hα_pos : 0 < α := by linarith
  have hπ := isStationaryDensityOn_invGammaDiffusionDensity hα
  have hint_var : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
      invGammaDiffusionDensity α x) (openInterval 0 ⊤) := by
    have heq : (fun x ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
        invGammaDiffusionDensity α x) =
        fun x ↦ x ^ 2 * invGammaDiffusionDensity α x := by
      ext x; rw [half_sq_invGammaVolatility]
    rw [heq]; exact hπ.integrableOn_sq_mul_pi
  have hint_flux' : IntegrableOn (fun x ↦ invGammaDiffusionDrift α x *
      invGammaDiffusionDensity α x) (openInterval 0 ⊤) := by
    have heq : (fun x ↦ invGammaDiffusionDrift α x * invGammaDiffusionDensity α x) =
        fun x ↦ invGammaDiffusionDensity α x -
          (2 * α - 1) * (x * invGammaDiffusionDensity α x) := by
      ext x; rw [invGammaDiffusionDrift_apply]; ring
    rw [heq]; exact hπ.integrableOn_pi.sub ((integrableOn_id_mul_density hπ).const_mul (2 * α - 1))
  refine ⟨hπ, Continuous.continuousOn (Real.continuous_sqrt.comp
    (continuous_const.mul (continuous_pow 2))),
    hint_var,
    fun x hx ↦ by
      rw [openInterval_zero_top] at hx
      exact hasDerivAt_invGammaVarianceMulDensity hα_pos hx,
    ?_, ?_⟩
  · rw [rightFilter_zero]
    have h0 : Tendsto (fun x : ℝ ↦ (Real.Gamma (2 * α))⁻¹ *
        ((x⁻¹) ^ (2 * α - 1) * Real.exp (-1 * x⁻¹))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * α - 1) 1 one_pos).comp
        tendsto_inv_nhdsGT_zero).const_mul (Real.Gamma (2 * α))⁻¹
    refine h0.congr' (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_)
    have hx_pos : 0 < x := hx
    dsimp only
    rw [half_sq_invGammaVolatility, invGammaDiffusionDensity_of_pos hα_pos hx_pos,
      Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, neg_one_mul, div_eq_mul_inv]
    calc
      (Real.Gamma (2 * α))⁻¹ * (x ^ (-(2 * α - 1)) * Real.exp (-x⁻¹))
        = (Real.Gamma (2 * α))⁻¹ * ((x ^ 2 * x ^ (-(2 * α + 1))) * Real.exp (-x⁻¹)) := by
            congr 2
            rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; push_cast; ring
      _ = x ^ 2 * (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) * (Real.Gamma (2 * α))⁻¹) := by ring
  · rw [openInterval_zero_top] at hint_var hint_flux'
    exact tendsto_zero_leftFilter_top_of_hasDerivAt_integrable (a := 0)
      (fun x hx ↦ hasDerivAt_invGammaVarianceMulDensity hα_pos hx) hint_var hint_flux'

/-- Average variance of the Reciprocal Gamma diffusion process (`1 < α`):
$\frac{1}{2}\widehat{\sigma}^2 = \frac{1}{2(\alpha - 1)(2\alpha - 1)}$. -/
theorem averageVariance_invGammaDiffusion {α : ℝ} (hα : 1 < α) :
    averageVariance 0 ⊤ invGammaDiffusionVolatility (invGammaDiffusionDensity α) =
      1 / (2 * (α - 1) * (2 * α - 1)) := by
  have heq : (fun x ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
      invGammaDiffusionDensity α x) =
      fun x ↦ x ^ 2 * invGammaDiffusionDensity α x := by
    ext x; rw [half_sq_invGammaVolatility]
  rw [averageVariance_def, setIntegral_congr_fun (measurableSet_openInterval 0 ⊤) fun x _ ↦
      congrFun heq x, ← secondMoment_def]
  have hv := stationaryVariance_invGammaDiffusionDensity hα
  rw [stationaryVariance_def, firstMoment_invGammaDiffusionDensity hα] at hv
  have hm₂ : secondMoment 0 ⊤ (invGammaDiffusionDensity α) =
      1 / (2 * (α - 1) * (2 * α - 1) ^ 2) + (1 / (2 * α - 1)) ^ 2 := by linarith
  rw [hm₂]
  field_simp [show α - 1 ≠ 0 by linarith, show 2 * α - 1 ≠ 0 by linarith]
  ring

/-- Optimality of the Reciprocal Gamma diffusion process (`1 < α`): spectral gap
$\lambda_1^* = 2\alpha - 1$, optimal drift $\mu^*(x) = 1 - (2\alpha - 1)x$, and optimal variance
$V^*(x) = x^2$. -/
theorem invGammaDiffusion_optimal {α : ℝ} (hα : 1 < α) :
    spectralGap 0 ⊤ invGammaDiffusionVolatility (invGammaDiffusionDensity α) = 2 * α - 1 ∧
      optimalRate 0 ⊤ (invGammaDiffusionDensity α) (1 / ((α - 1) * (2 * α - 1))) = 2 * α - 1 ∧
      (∀ x ∈ openInterval 0 ⊤, invGammaDiffusionDrift α x =
        optimalDrift 0 ⊤ (invGammaDiffusionDensity α) (1 / ((α - 1) * (2 * α - 1))) x) ∧
      (∀ x ∈ openInterval 0 ⊤, (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 =
        optimalVarianceFn 0 ⊤ (invGammaDiffusionDensity α) (1 / ((α - 1) * (2 * α - 1))) x) := by
  have hrev := isReversibleDiffusionOn_invGammaDiffusion hα
  have havg : averageVariance 0 ⊤ invGammaDiffusionVolatility (invGammaDiffusionDensity α) =
      (1 / ((α - 1) * (2 * α - 1))) / 2 := by
    rw [averageVariance_invGammaDiffusion hα]
    field_simp [show α - 1 ≠ 0 by linarith, show 2 * α - 1 ≠ 0 by linarith]
  have hσ : 0 < 1 / ((α - 1) * (2 * α - 1)) :=
    div_pos zero_lt_one (mul_pos (by linarith) (by linarith))
  obtain ⟨_, _, hpt, hgap1, hgap2⟩ := isOptimal_of_linear_drift hrev
    (a := -(2 * α - 1)) (b := 1) (fun x _ ↦ by rw [invGammaDiffusionDrift_apply]; ring) havg hσ
  refine ⟨by linarith, by linarith, fun x hx ↦ (hpt x hx).1, fun x hx ↦ (hpt x hx).2⟩

private lemma integrableOn_poly_mul_invGammaDensity (P : ℝ[X]) {m : ℕ} (hdeg : P.natDegree ≤ 2 * m)
    {α : ℝ} (hα : 1 < α) (hm : (m : ℝ) < α) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * invGammaDiffusionDensity α x) (Ioi 0) := by
  have h2α : 0 < 2 * α := by linarith
  have hsum : ∀ s : Finset ℕ, (∀ r ∈ s, r ≤ 2 * m) →
      IntegrableOn (fun x : ℝ ↦ ∑ r ∈ s, P.coeff r * (x ^ r * invGammaDiffusionDensity α x))
        (Ioi 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hle
      have har : (a : ℝ) < 2 * α := by
        have : (a : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hle a (Finset.mem_insert_self a s)
        push_cast at this; linarith
      have hint_pow : Integrable (fun x : ℝ ↦ x ^ a)
          (TauCeti.Probability.inverseGammaMeasure (2 * α) 1) :=
        (TauCeti.Probability.integrable_pow_inverseGammaMeasure_iff h2α one_pos a).mpr har
      have hdens_eq : TauCeti.Probability.inverseGammaMeasure (2 * α) 1 =
          volume.withDensity
            (fun x ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal (2 * α) 1 x)) := by
        rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
        congr 1; funext x; exact TauCeti.Probability.inverseGammaPDF_eq_ofReal (2 * α) 1 x
      rw [hdens_eq,
        TauCeti.Probability.integrable_withDensity_ofReal_iff
          (TauCeti.Probability.measurable_inverseGammaPDFReal (2 * α) 1).aemeasurable
          (ae_of_all _ (TauCeti.Probability.inverseGammaPDFReal_nonneg (2 * α) 1))] at hint_pow
      have ha_int : IntegrableOn (fun x : ℝ ↦ P.coeff a * (x ^ a * invGammaDiffusionDensity α x))
          (Ioi 0) :=
        ((hint_pow.congr (ae_of_all _ fun x ↦ mul_comm _ _)).integrableOn).const_mul (P.coeff a)
      have hs_int := ih fun r hr ↦ hle r (Finset.mem_insert_of_mem hr)
      simpa [Finset.sum_insert ha, Pi.add_def] using ha_int.add hs_int
  refine (hsum (range (2 * m + 1)) fun r hr ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).congr_fun
    (fun x _ ↦ ?_) measurableSet_Ioi
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma tendsto_poly_mul_invGammaDensity_atTop (P : ℝ[X]) {n : ℕ}
    (hdeg : P.natDegree ≤ 2 * n + 1) {α : ℝ} (hα : 0 < α) (hn : (n : ℝ) < α) :
    Tendsto (fun x : ℝ ↦ P.eval x * invGammaDiffusionDensity α x) atTop (𝓝 0) := by
  let G : ℝ := Real.Gamma (2 * α)
  have hsum : ∀ s : Finset ℕ, (∀ r ∈ s, r ≤ 2 * n + 1) →
      Tendsto (fun x : ℝ ↦ ∑ r ∈ s,
        (P.coeff r * G⁻¹) * (x ^ ((r : ℝ) - (2 * α + 1)) * Real.exp (-x⁻¹))) atTop (𝓝 0) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hle
      have har : (a : ℝ) - (2 * α + 1) < 0 := by
        have : (a : ℝ) ≤ (2 * n + 1 : ℕ) := by exact_mod_cast hle a (Finset.mem_insert_self a s)
        push_cast at this; linarith
      have hpow : Tendsto (fun x : ℝ ↦ x ^ ((a : ℝ) - (2 * α + 1))) atTop (𝓝 0) := by
        simpa [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -((a : ℝ) - (2 * α + 1)))
      have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x⁻¹)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun x : ℝ ↦ -x⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
        simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hinv
      have ha_lim : Tendsto (fun x : ℝ ↦
          (P.coeff a * G⁻¹) * (x ^ ((a : ℝ) - (2 * α + 1)) * Real.exp (-x⁻¹))) atTop (𝓝 0) := by
        simpa using (hpow.mul hexp).const_mul (P.coeff a * G⁻¹)
      have hs_lim := ih fun r hr ↦ hle r (Finset.mem_insert_of_mem hr)
      simpa [Finset.sum_insert ha] using ha_lim.add hs_lim
  refine (hsum (range (2 * n + 2)) fun r hr ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).congr'
    (eventually_of_mem (Ioi_mem_atTop 0) fun x hx ↦ ?_)
  have hx_pos : 0 < x := hx
  dsimp only
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x, invGammaDiffusionDensity_of_pos hα hx_pos,
    sum_mul]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← Real.rpow_natCast x r, div_eq_mul_inv]
  have hp : x ^ (r : ℝ) * x ^ (-(2 * α + 1)) = x ^ ((r : ℝ) - (2 * α + 1)) := by
    rw [← Real.rpow_add hx_pos, ← sub_eq_add_neg]
  calc
    (P.coeff r * G⁻¹) * (x ^ ((r : ℝ) - (2 * α + 1)) * Real.exp (-x⁻¹))
      = (P.coeff r * G⁻¹) * ((x ^ (r : ℝ) * x ^ (-(2 * α + 1))) * Real.exp (-x⁻¹)) := by rw [hp]
    _ = P.coeff r * x ^ (r : ℝ) * (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) * G⁻¹) := by ring

/-- For `1 < α` and `(n : ℝ) < α`, `invGammaEigenfn n α` is a Sturm–Liouville eigenpair on `(0, ∞)`
with eigenvalue `n * (2 * α - n)`. -/
theorem isSturmLiouvilleEigenpair_invGammaEigenfn (n : ℕ) {α : ℝ} (hα : 1 < α) (hn : (n : ℝ) < α) :
    IsSturmLiouvilleEigenpair 0 ⊤ invGammaDiffusionVolatility (invGammaDiffusionDensity α)
      ((n : ℝ) * (2 * α - (n : ℝ))) (invGammaEigenfn n α) := by
  have hα_pos : 0 < α := by linarith
  let c : ℝ := (-1) ^ n *
    Real.sqrt (2 * (α - (n : ℝ)) * Real.Gamma (2 * α) /
      ((n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ))))
  obtain ⟨Q, hQdeg, _, hQeval⟩ := exists_polynomial_invGammaRodrigues n α
  have hφ_poly : ∀ x : ℝ, 0 < x → invGammaEigenfn n α x = (C c * Q).eval x := fun x hx ↦ by
    rw [invGammaEigenfn_def, hQeval x hx, eval_mul, eval_C]
  have hdφ_poly : ∀ x : ℝ, 0 < x → deriv (invGammaEigenfn n α) x = (C c * Q.derivative).eval x := by
    intro x hx
    have heq : invGammaEigenfn n α =ᶠ[𝓝 x] fun y : ℝ ↦ (C c * Q).eval y :=
      eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hφ_poly y hy
    rw [heq.deriv_eq, ((C c * Q).hasDerivAt x).deriv, derivative_C_mul]
  have hcd := contDiffOn_invGammaEigenfn n α
  have hode : ∀ x ∈ openInterval 0 ⊤, HasDerivAt
      (fun y ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility y ^ 2 *
        invGammaDiffusionDensity α y * deriv (invGammaEigenfn n α) y)
      (-((n : ℝ) * (2 * α - (n : ℝ))) * invGammaDiffusionDensity α x *
        invGammaEigenfn n α x) x := by
    intro x hx; rw [openInterval_zero_top] at hx
    have hd1_eq : deriv (invGammaEigenfn n α) =ᶠ[𝓝 x] fun y : ℝ ↦ (C c * Q.derivative).eval y :=
      eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ hdφ_poly y hy
    have hd2_at : HasDerivAt (deriv (invGammaEigenfn n α))
        (deriv (deriv (invGammaEigenfn n α)) x) x :=
      (((C c * Q.derivative).hasDerivAt x).congr_of_eventuallyEq hd1_eq).deriv ▸
        (((C c * Q.derivative).hasDerivAt x).congr_of_eventuallyEq hd1_eq)
    have hprod := (hasDerivAt_invGammaVarianceMulDensity hα_pos hx).mul hd2_at
    have heq : invGammaDiffusionDrift α x * invGammaDiffusionDensity α x *
          deriv (invGammaEigenfn n α) x +
        (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 * invGammaDiffusionDensity α x *
          deriv (deriv (invGammaEigenfn n α)) x =
        -((n : ℝ) * (2 * α - (n : ℝ))) * invGammaDiffusionDensity α x *
          invGammaEigenfn n α x := by
      rw [half_sq_invGammaVolatility, invGammaDiffusionDrift_apply]
      have hode0 := invGammaEigenfn_ode n α hx
      linear_combination invGammaDiffusionDensity α x * hode0
    rwa [heq] at hprod
  have hint_sq : IntegrableOn (fun x ↦ invGammaDiffusionDensity α x *
      invGammaEigenfn n α x ^ 2) (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    refine (integrableOn_invGammaEigenfn_sq_mul_weight n hn).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    rw [invGammaDiffusionDensity_of_pos hα_pos hx]; ring
  have hint_en : IntegrableOn (fun x ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
      invGammaDiffusionDensity α x * deriv (invGammaEigenfn n α) x ^ 2) (openInterval 0 ⊤) := by
    rw [openInterval_zero_top]
    let P : ℝ[X] := X ^ 2 * (C c * Q.derivative) ^ 2
    have hPdeg : P.natDegree ≤ 2 * n := by
      cases n with
      | zero =>
        have hQ0 : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQdeg
        have hQd : Q.derivative = 0 := by rw [hQ0, derivative_C]
        simp [P, hQd]
      | succ m =>
        have h1 : (X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
        have h2 : (C c * Q.derivative : ℝ[X]).natDegree ≤ m :=
          (natDegree_C_mul_le c Q.derivative).trans
            ((Polynomial.natDegree_derivative_le Q).trans (by omega))
        have h3 : ((C c * Q.derivative) ^ 2 : ℝ[X]).natDegree ≤ 2 * m :=
          natDegree_pow_le.trans (by omega)
        exact natDegree_mul_le.trans (by omega)
    refine (integrableOn_poly_mul_invGammaDensity P hPdeg hα hn).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    rw [half_sq_invGammaVolatility, hdφ_poly x hx]
    simp only [P, eval_mul, eval_pow, eval_X]; ring
  have hrev := isReversibleDiffusionOn_invGammaDiffusion hα
  have hJ_right : Tendsto (fun x ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
      invGammaDiffusionDensity α x * deriv (invGammaEigenfn n α) x) (rightFilter 0) (nhds 0) := by
    have hlim : Tendsto (fun x ↦ ((1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
        invGammaDiffusionDensity α x) * (C c * Q.derivative).eval x) (rightFilter 0) (nhds 0) := by
      simpa using hrev.tendsto_right_zero.mul
        ((C c * Q.derivative).continuous.continuousAt.tendsto.mono_left
          (by rw [rightFilter_zero]; exact nhdsWithin_le_nhds))
    refine hlim.congr' ?_
    rw [rightFilter_zero]
    refine eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_
    dsimp only; rw [hdφ_poly x hx]
  have hJ_left : Tendsto (fun x ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
      invGammaDiffusionDensity α x * deriv (invGammaEigenfn n α) x) (leftFilter ⊤) (nhds 0) := by
    rw [leftFilter_top]
    let P : ℝ[X] := X ^ 2 * (C c * Q.derivative)
    have hPdeg : P.natDegree ≤ 2 * n + 1 := by
      cases n with
      | zero =>
        have hQ0 : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQdeg
        have hQd : Q.derivative = 0 := by rw [hQ0, derivative_C]
        simp [P, hQd]
      | succ m =>
        have h1 : (X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
        have h2 : (C c * Q.derivative : ℝ[X]).natDegree ≤ m :=
          (natDegree_C_mul_le c Q.derivative).trans
            ((Polynomial.natDegree_derivative_le Q).trans (by omega))
        exact natDegree_mul_le.trans (by omega)
    refine (tendsto_poly_mul_invGammaDensity_atTop P hPdeg hα_pos hn).congr'
      (eventually_of_mem (Ioi_mem_atTop 0) fun x hx ↦ ?_)
    dsimp only
    rw [half_sq_invGammaVolatility, hdφ_poly x hx]
    simp only [P, eval_mul, eval_pow, eval_X]; ring
  have hφJ_right : Tendsto (fun x ↦ invGammaEigenfn n α x *
      ((1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
        invGammaDiffusionDensity α x * deriv (invGammaEigenfn n α) x))
      (rightFilter 0) (nhds 0) := by
    have hφ0 : Tendsto (invGammaEigenfn n α) (rightFilter 0) (nhds ((C c * Q).eval 0)) := by
      rw [rightFilter_zero]
      exact ((C c * Q).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hφ_poly x hx).symm)
    simpa using hφ0.mul hJ_right
  have hφJ_left : Tendsto (fun x ↦ invGammaEigenfn n α x *
      ((1 / 2 : ℝ) * invGammaDiffusionVolatility x ^ 2 *
        invGammaDiffusionDensity α x * deriv (invGammaEigenfn n α) x)) (leftFilter ⊤) (nhds 0) := by
    rw [leftFilter_top]
    let P : ℝ[X] := (C c * Q) * (X ^ 2 * (C c * Q.derivative))
    have hPdeg : P.natDegree ≤ 2 * n + 1 := by
      cases n with
      | zero =>
        have hQ0 : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hQdeg
        have hQd : Q.derivative = 0 := by rw [hQ0, derivative_C]
        simp [P, hQd]
      | succ m =>
        have h1 : (C c * Q : ℝ[X]).natDegree ≤ m + 1 :=
          (natDegree_C_mul_le c Q).trans hQdeg
        have h2 : (X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree!
        have h3 : (C c * Q.derivative : ℝ[X]).natDegree ≤ m :=
          (natDegree_C_mul_le c Q.derivative).trans
            ((Polynomial.natDegree_derivative_le Q).trans (by omega))
        have h4 : (X ^ 2 * (C c * Q.derivative) : ℝ[X]).natDegree ≤ 2 + m :=
          natDegree_mul_le.trans (by omega)
        exact natDegree_mul_le.trans (by omega)
    refine (tendsto_poly_mul_invGammaDensity_atTop P hPdeg hα_pos hn).congr'
      (eventually_of_mem (Ioi_mem_atTop 0) fun x hx ↦ ?_)
    dsimp only
    rw [hφ_poly x hx, half_sq_invGammaVolatility, hdφ_poly x hx]
    simp only [P, eval_mul, eval_pow, eval_X]; ring
  refine ⟨fun x hx ↦ by
      rw [openInterval_zero_top] at hx
      exact (hcd.differentiableOn (by simp) x hx).differentiableAt (Ioi_mem_nhds hx),
    hode, hJ_right, hJ_left, hφJ_right, hφJ_left, hint_sq, hint_en, ?_⟩
  by_contra hall; push Not at hall
  have hzero : ∫ x in Set.Ioi (0 : ℝ), (invGammaEigenfn n α x) ^ 2 *
      (x ^ (-(2 * α + 1)) * Real.exp (-x⁻¹) / Real.Gamma (2 * α)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← openInterval_zero_top] at hx; simp [hall x hx]
  linarith [integral_invGammaEigenfn_sq_mul_weight n hn]

/-- For `1 < α` and `(n : ℝ) < α`, `invGammaEigenfn n α` is a generator eigenpair on `(0, ∞)`
with eigenvalue `n * (2 * α - n)`. -/
theorem isGeneratorEigenpair_invGammaEigenfn (n : ℕ) {α : ℝ} (hα : 1 < α) (hn : (n : ℝ) < α) :
    IsGeneratorEigenpair 0 ⊤ (invGammaDiffusionDrift α) invGammaDiffusionVolatility
      (invGammaDiffusionDensity α) ((n : ℝ) * (2 * α - (n : ℝ))) (invGammaEigenfn n α) := by
  refine isGeneratorEigenpair_of_isSturmLiouvilleEigenpair
    (isReversibleDiffusionOn_invGammaDiffusion hα)
    (isSturmLiouvilleEigenpair_invGammaEigenfn n hα hn) fun x hx ↦ ?_
  rw [openInterval_zero_top] at hx
  obtain ⟨Q, _, _, hQeval⟩ := exists_polynomial_invGammaRodrigues n α
  let c : ℝ := (-1) ^ n *
    Real.sqrt (2 * (α - (n : ℝ)) * Real.Gamma (2 * α) /
      ((n ! : ℝ) * Real.Gamma (2 * α + 1 - (n : ℝ))))
  have heq : invGammaEigenfn n α =ᶠ[𝓝 x] fun y : ℝ ↦ (C c * Q).eval y :=
    eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      rw [invGammaEigenfn_def, hQeval y hy, eval_mul, eval_C]
  have hd1 : deriv (invGammaEigenfn n α) =ᶠ[𝓝 x] fun y : ℝ ↦ (C c * Q.derivative).eval y :=
    eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦ by
      have hy_eq : invGammaEigenfn n α =ᶠ[𝓝 y] fun z : ℝ ↦ (C c * Q).eval z :=
        eventuallyEq_of_mem (Ioi_mem_nhds hy) fun z hz ↦ by
          rw [invGammaEigenfn_def, hQeval z hz, eval_mul, eval_C]
      rw [hy_eq.deriv_eq, ((C c * Q).hasDerivAt y).deriv, derivative_C_mul]
  rw [hd1.differentiableAt_iff]
  exact (C c * Q.derivative).differentiable x

/-- Counterexample (Table 1, Row 6, Reciprocal Gamma Process): for `α = 2`, the printed variance
`1 / (2 * (α - 1) * (α - 1)^2) = 1 / 2` disagrees with `1 / 18`, the printed average variance
`(2 * α - 1) / (2 * α - 2) = 3 / 2` disagrees with `1 / 6`, and the printed drift/ODE coefficient
`1 - (2 * α + 1) * x = 1 - 5 * x` violates detailed balance and the ODE for
`invGammaRodrigues 1 2`. -/
theorem invGammaDiffusion_table1_printed_counterexample :
    let printedVar : ℝ := 1 / (2 * (2 - 1) * (2 - 1) ^ 2)
    let printedAvgVar : ℝ := (2 * 2 - 1) / (2 * 2 - 2)
    let printedDrift : ℝ → ℝ := fun x ↦ 1 - (2 * 2 + 1) * x
    printedVar ≠ stationaryVariance 0 ⊤ (invGammaDiffusionDensity 2) ∧
      printedAvgVar ≠ averageVariance 0 ⊤ invGammaDiffusionVolatility
        (invGammaDiffusionDensity 2) ∧
      deriv (fun y ↦ (1 / 2 : ℝ) * invGammaDiffusionVolatility y ^ 2 *
        invGammaDiffusionDensity 2 y) 1 ≠ printedDrift 1 * invGammaDiffusionDensity 2 1 ∧
      1 ^ 2 * deriv (deriv (invGammaRodrigues 1 2)) 1 +
        printedDrift 1 * deriv (invGammaRodrigues 1 2) 1 +
        1 * (2 * 2 - 1) * invGammaRodrigues 1 2 1 ≠ 0 := by
  have hα : (1 : ℝ) < 2 := by norm_num
  have hvar := stationaryVariance_invGammaDiffusionDensity hα
  have havg := averageVariance_invGammaDiffusion hα
  have hdb := (hasDerivAt_invGammaVarianceMulDensity (by norm_num : (0 : ℝ) < 2) zero_lt_one).deriv
  have hπ1 : 0 < invGammaDiffusionDensity 2 1 :=
    (isStationaryDensityOn_invGammaDiffusionDensity hα).pos_on 1
      (by rw [mem_openInterval]; exact ⟨EReal.coe_lt_coe_iff.mpr zero_lt_one, EReal.coe_lt_top 1⟩)
  have hR1_eq : invGammaRodrigues 1 2 =ᶠ[𝓝 (1 : ℝ)] fun y : ℝ ↦ 1 - 3 * y :=
    eventuallyEq_of_mem (Ioi_mem_nhds zero_lt_one) fun y hy ↦ by
      rw [invGammaRodrigues_one 2 hy]; ring
  have hdR1 : deriv (invGammaRodrigues 1 2) =ᶠ[𝓝 (1 : ℝ)] fun _ : ℝ ↦ (-3 : ℝ) := by
    refine eventuallyEq_of_mem (Ioi_mem_nhds zero_lt_one) fun y hy ↦ ?_
    have hy_eq : invGammaRodrigues 1 2 =ᶠ[𝓝 y] fun z : ℝ ↦ 1 - 3 * z :=
      eventuallyEq_of_mem (Ioi_mem_nhds hy) fun z hz ↦ by
        rw [invGammaRodrigues_one 2 hz]; ring
    rw [hy_eq.deriv_eq]
    have hd : HasDerivAt (fun z : ℝ ↦ 1 - 3 * z) (-3) y := by
      simpa using ((hasDerivAt_id y).const_mul 3).const_sub 1
    exact hd.deriv
  have hR1_1 : invGammaRodrigues 1 2 1 = -2 := by
    rw [invGammaRodrigues_one 2 zero_lt_one]; norm_num
  have hdR1_1 : deriv (invGammaRodrigues 1 2) 1 = -3 := hdR1.eq_of_nhds
  have hddR1_1 : deriv (deriv (invGammaRodrigues 1 2)) 1 = 0 := by
    rw [hdR1.deriv_eq]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvar]; norm_num
  · rw [havg]; norm_num
  · rw [hdb, invGammaDiffusionDrift_apply]; intro h; nlinarith
  · rw [hR1_1, hdR1_1, hddR1_1]; norm_num

end Row6InvGamma

end Papers.arxiv_2412_20934
