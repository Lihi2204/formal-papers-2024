module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.RiskDualRepresentation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Coherent Risk Envelope Gradients and Saddle Witnesses (`arXiv:2405.14749v3`)

Formalization of the coherent risk-envelope gradient formula in Yu, Xiao, and Ying
(`arXiv:2405.14749v3`, Section 4.2, Remark 3, `remark:Categorical-other`, `eq:gradient-coherent`,
`root.tex:474–482`, citing Theorem 4.2 of Tamar et al. "under mild conditions"):

1. **Coherent risk envelope gradient (`remark:Categorical-other`, `eq:gradient-coherent`)**:
   Lagrangian saddle-point feasibility, complementary slackness, fixed-point parameter
   differentiation, score-function (`∇_θ log f`) identity, two-sided minimax sandwich envelope
   theorem for continuous density families, and finite-support categorical specialization.
2. **Non-vacuity and sharpness witnesses**: two-outcome logistic-Bernoulli instantiation of
   `PdfGradientBound`, `RiskEnvelopeSpec`, `IsRiskLagrangianSaddle`, and
   `hasFDerivAt_coherentRisk_of_saddleSelection`, paired with a kink witness at `θ = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Coherent Risk Envelope Gradient (`remark:Categorical-other`, `root.tex:474–482`) -/

section RiskEnvelopeGradient

/-- Lagrangian of the coherent risk dual problem (`remark:Categorical-other`, `root.tex:482`). -/
def riskLagrangian {Θ Ω E I : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] [Fintype E] [Fintype I] {μ₀ : Measure Ω}
    (R : RiskEnvelopeSpec Θ Ω E I μ₀) (Z : Ω → ℝ) (θ : Θ) (ξ : Ω → ℝ)
    (lamF : ℝ) (lamE : E → ℝ) (lamI : I → ℝ) : ℝ :=
  (∫ ω, ξ ω * R.density θ ω * Z ω ∂μ₀) -
    lamF * ((∫ ω, ξ ω * R.density θ ω ∂μ₀) - 1) -
    (∑ e : E, lamE e * R.eqCon e ξ (R.density θ)) -
    (∑ i : I, lamI i * R.ineqCon i ξ (R.density θ))

/-- Pointwise evaluation of `riskLagrangian`. -/
@[simp, grind =]
lemma riskLagrangian_apply {Θ Ω E I : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] [Fintype E] [Fintype I] {μ₀ : Measure Ω}
    (R : RiskEnvelopeSpec Θ Ω E I μ₀) (Z : Ω → ℝ) (θ : Θ) (ξ : Ω → ℝ)
    (lamF : ℝ) (lamE : E → ℝ) (lamI : I → ℝ) :
    riskLagrangian R Z θ ξ lamF lamE lamI =
      (∫ ω, ξ ω * R.density θ ω * Z ω ∂μ₀) -
        lamF * ((∫ ω, ξ ω * R.density θ ω ∂μ₀) - 1) -
        (∑ e : E, lamE e * R.eqCon e ξ (R.density θ)) -
        (∑ i : I, lamI i * R.ineqCon i ξ (R.density θ)) := by rfl

/-- Saddle-point predicate for `riskLagrangian R Z θ` (`remark:Categorical-other`,
`root.tex:482`). -/
def IsRiskLagrangianSaddle {Θ Ω E I : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] [Fintype E] [Fintype I] {μ₀ : Measure Ω}
    (R : RiskEnvelopeSpec Θ Ω E I μ₀) (Z : Ω → ℝ) (θ : Θ) (ξ : Ω → ℝ)
    (lamF : ℝ) (lamE : E → ℝ) (lamI : I → ℝ) : Prop :=
  (∀ ω, 0 ≤ ξ ω) ∧ (∀ i, 0 ≤ lamI i) ∧
    (∀ ξ' : Ω → ℝ, (∀ ω, 0 ≤ ξ' ω) →
      Integrable (fun ω ↦ ξ' ω * R.density θ ω) μ₀ →
      Integrable (fun ω ↦ ξ' ω * R.density θ ω * Z ω) μ₀ →
      riskLagrangian R Z θ ξ' lamF lamE lamI ≤ riskLagrangian R Z θ ξ lamF lamE lamI) ∧
    (∀ (lamF' : ℝ) (lamE' : E → ℝ) (lamI' : I → ℝ), (∀ i, 0 ≤ lamI' i) →
      riskLagrangian R Z θ ξ lamF lamE lamI ≤ riskLagrangian R Z θ ξ lamF' lamE' lamI')

/-- Equivalence characterization of `IsRiskLagrangianSaddle`. -/
@[simp, grind =]
lemma isRiskLagrangianSaddle_iff {Θ Ω E I : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] [Fintype E] [Fintype I] {μ₀ : Measure Ω}
    {R : RiskEnvelopeSpec Θ Ω E I μ₀} {Z : Ω → ℝ} {θ : Θ} {ξ : Ω → ℝ}
    {lamF : ℝ} {lamE : E → ℝ} {lamI : I → ℝ} :
    IsRiskLagrangianSaddle R Z θ ξ lamF lamE lamI ↔
      (∀ ω, 0 ≤ ξ ω) ∧ (∀ i, 0 ≤ lamI i) ∧
        (∀ ξ' : Ω → ℝ, (∀ ω, 0 ≤ ξ' ω) →
          Integrable (fun ω ↦ ξ' ω * R.density θ ω) μ₀ →
          Integrable (fun ω ↦ ξ' ω * R.density θ ω * Z ω) μ₀ →
          riskLagrangian R Z θ ξ' lamF lamE lamI ≤ riskLagrangian R Z θ ξ lamF lamE lamI) ∧
        (∀ (lamF' : ℝ) (lamE' : E → ℝ) (lamI' : I → ℝ), (∀ i, 0 ≤ lamI' i) →
          riskLagrangian R Z θ ξ lamF lamE lamI ≤
            riskLagrangian R Z θ ξ lamF' lamE' lamI') := by rfl

private lemma dual_min_conditions {E I : Type*} [Fintype E] [Fintype I]
    {a b : ℝ} {g : E → ℝ} {h : I → ℝ} {lamF : ℝ} {lamE : E → ℝ} {lamI : I → ℝ}
    (hlamI_nn : ∀ i, 0 ≤ lamI i)
    (hmin : ∀ (lamF' : ℝ) (lamE' : E → ℝ) (lamI' : I → ℝ), (∀ i, 0 ≤ lamI' i) →
      a - lamF * b - (∑ e : E, lamE e * g e) - (∑ i : I, lamI i * h i) ≤
        a - lamF' * b - (∑ e : E, lamE' e * g e) - (∑ i : I, lamI' i * h i)) :
    b = 0 ∧ (∀ e, g e = 0) ∧ (∀ i, h i ≤ 0) ∧ (∀ i, lamI i * h i = 0) := by
  classical
  have hb0 : b = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hmin (lamF + b) lamE lamI hlamI_nn])
      (sq_nonneg b))
  have hg0 : ∀ e₀ : E, g e₀ = 0 := fun e₀ ↦ by
    let lamE' : E → ℝ := fun e ↦ if e = e₀ then lamE e₀ + g e₀ else lamE e
    have hle := hmin lamF lamE' lamI hlamI_nn
    have hs : (∑ e : E, lamE' e * g e) - (∑ e : E, lamE e * g e) = g e₀ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have ht : ∀ e : E, lamE' e * g e - lamE e * g e =
          if e = e₀ then g e₀ ^ 2 else 0 := fun e ↦ by
        dsimp only [lamE']; split_ifs with he <;> [subst he; skip] <;> ring
      simp [ht]
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg (g e₀)))
  have hh0 : ∀ i₀ : I, h i₀ ≤ 0 := fun i₀ ↦ by
    by_contra hpos; push Not at hpos
    let lamI' : I → ℝ := fun i ↦ if i = i₀ then lamI i₀ + 1 else lamI i
    have hle := hmin lamF lamE lamI' fun i ↦ by
      dsimp only [lamI']; split_ifs <;> [linarith [hlamI_nn i₀]; exact hlamI_nn i]
    have hs : (∑ i : I, lamI' i * h i) - (∑ i : I, lamI i * h i) = h i₀ := by
      rw [← Finset.sum_sub_distrib]
      have ht : ∀ i : I, lamI' i * h i - lamI i * h i = if i = i₀ then h i₀ else 0 := fun i ↦ by
        dsimp only [lamI']; split_ifs with hi <;> [subst hi; skip] <;> ring
      simp [ht]
    linarith
  have hcs : ∀ i₀ : I, lamI i₀ * h i₀ = 0 := fun i₀ ↦ by
    refine le_antisymm (mul_nonpos_of_nonneg_of_nonpos (hlamI_nn i₀) (hh0 i₀)) ?_
    let lamI' : I → ℝ := fun i ↦ if i = i₀ then 0 else lamI i
    have hle := hmin lamF lamE lamI' fun i ↦ by
      dsimp only [lamI']; split_ifs <;> [exact le_rfl; exact hlamI_nn i]
    have hs : (∑ i : I, lamI i * h i) - (∑ i : I, lamI' i * h i) = lamI i₀ * h i₀ := by
      rw [← Finset.sum_sub_distrib]
      have ht : ∀ i : I, lamI i * h i - lamI' i * h i =
          if i = i₀ then lamI i₀ * h i₀ else 0 := fun i ↦ by
        dsimp only [lamI']; split_ifs with hi <;> [subst hi; skip] <;> ring
      simp [ht]
    linarith
  exact ⟨hb0, hg0, hh0, hcs⟩

/-- **Saddle-point primal feasibility, complementary slackness, and primal optimality**. -/
theorem saddle_mem_envelope_and_eq_risk {Θ Ω E I : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] [Fintype E] [Fintype I] {μ₀ : Measure Ω}
    {R : RiskEnvelopeSpec Θ Ω E I μ₀} {Z : Ω → ℝ} {θ : Θ} {ξ : Ω → ℝ}
    {lamF : ℝ} {lamE : E → ℝ} {lamI : I → ℝ}
    (hs : IsRiskLagrangianSaddle R Z θ ξ lamF lamE lamI) :
    ξ ∈ R.envelope (R.density θ) ∧
      (∀ i : I, lamI i * R.ineqCon i ξ (R.density θ) = 0) ∧
      riskLagrangian R Z θ ξ lamF lamE lamI = ∫ ω, ξ ω * R.density θ ω * Z ω ∂μ₀ ∧
      (Integrable (fun ω ↦ ξ ω * R.density θ ω * Z ω) μ₀ →
        IsMaxOn (fun ξ' : Ω → ℝ ↦ ∫ ω, ξ' ω * R.density θ ω * Z ω ∂μ₀)
          {ξ' ∈ R.envelope (R.density θ) |
            Integrable (fun ω ↦ ξ' ω * R.density θ ω * Z ω) μ₀} ξ) := by
  rcases hs with ⟨hξ_nn, hlamI_nn, hmax_ξ, hmin_lam⟩
  obtain ⟨hb0, heq_zero, hineq_nonpos, hcomp_slack⟩ :=
    dual_min_conditions hlamI_nn fun lamF' lamE' lamI' hnn ↦ by
      simpa only [riskLagrangian_apply] using hmin_lam lamF' lamE' lamI' hnn
  have hint_one : ∫ ω, ξ ω * R.density θ ω ∂μ₀ = 1 := sub_eq_zero.mp hb0
  have hval : riskLagrangian R Z θ ξ lamF lamE lamI = ∫ ω, ξ ω * R.density θ ω * Z ω ∂μ₀ := by
    simp [riskLagrangian_apply, hint_one, heq_zero, hcomp_slack]
  refine ⟨(RiskEnvelopeSpec.mem_envelope_iff R).mpr ⟨hξ_nn, hint_one, heq_zero, hineq_nonpos⟩,
    hcomp_slack, hval, fun _ ξ' hξ' ↦ ?_⟩
  rcases hξ' with ⟨hξ'_env, hξ'Z_int⟩
  rcases (RiskEnvelopeSpec.mem_envelope_iff R).mp hξ'_env with
    ⟨hξ'_nn, hξ'_int1, hξ'_eq, hξ'_ineq⟩
  have hineq_sum : ∑ i : I, lamI i * R.ineqCon i ξ' (R.density θ) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlamI_nn i) (hξ'_ineq i)
  have hL_ge : ∫ ω, ξ' ω * R.density θ ω * Z ω ∂μ₀ ≤ riskLagrangian R Z θ ξ' lamF lamE lamI := by
    simp only [riskLagrangian_apply, hξ'_int1, sub_self, mul_zero, hξ'_eq, Finset.sum_const_zero]
    linarith
  exact (hL_ge.trans (hmax_ξ ξ' hξ'_nn (integrable_of_integral_eq_one hξ'_int1)
    hξ'Z_int)).trans_eq hval

lemma integrable_mul_density_of_bdd {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω} (P : PdfGradientBound Θ Ω μ₀)
    (θ : Θ) {w : Ω → ℝ} (hw_meas : AEStronglyMeasurable w μ₀) {Mw : ℝ}
    (hw_bdd : ∀ᵐ ω ∂μ₀, |w ω| ≤ Mw) :
    Integrable (fun ω ↦ w ω * P.density θ ω) μ₀ := by
  refine ((integrable_of_integral_eq_one (P.integral_density θ)).const_mul (max Mw 0)).mono'
    (hw_meas.mul (P.measurable_density θ).aestronglyMeasurable) ?_
  filter_upwards [hw_bdd] with ω hω
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.density_nonneg θ ω)]
  exact mul_le_mul_of_nonneg_right (hω.trans (le_max_left Mw 0)) (P.density_nonneg θ ω)

theorem hasFDerivAt_integral_weight_mul_density {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    (P : PdfGradientBound Θ Ω μ₀) {w : Ω → ℝ} (hw_meas : AEStronglyMeasurable w μ₀)
    {Mw : ℝ} (hw_bdd : ∀ᵐ ω ∂μ₀, |w ω| ≤ Mw) {θ₀ : Θ}
    (hgrad_meas : AEStronglyMeasurable (P.gradDensity θ₀) μ₀) :
    Integrable (fun ω ↦ w ω • P.gradDensity θ₀ ω) μ₀ ∧
      HasFDerivAt (fun θ ↦ ∫ ω, w ω * P.density θ ω ∂μ₀)
        (∫ ω, w ω • P.gradDensity θ₀ ω ∂μ₀) θ₀ := by
  have hF'_meas : AEStronglyMeasurable (fun ω ↦ w ω • P.gradDensity θ₀ ω) μ₀ :=
    hw_meas.smul hgrad_meas
  have hbound_int : Integrable (fun _ : Ω ↦ max Mw 0 * P.bound) μ₀ := integrable_const _
  have hF'_int : Integrable (fun ω ↦ w ω • P.gradDensity θ₀ ω) μ₀ := by
    refine hbound_int.mono' hF'_meas ?_
    filter_upwards [hw_bdd, P.norm_gradDensity_le] with ω hω hg
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hω.trans (le_max_left Mw 0)) (hg θ₀) (norm_nonneg _) (le_max_right Mw 0)
  refine ⟨hF'_int, hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Set.univ) (F' := fun θ ω ↦ w ω • P.gradDensity θ ω) univ_mem
    (Eventually.of_forall fun θ ↦ hw_meas.mul (P.measurable_density θ).aestronglyMeasurable)
    (integrable_mul_density_of_bdd P θ₀ hw_meas hw_bdd) hF'_meas ?_ hbound_int ?_⟩
  · filter_upwards [hw_bdd, P.norm_gradDensity_le] with ω hω hg θ _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hω.trans (le_max_left Mw 0)) (hg θ) (norm_nonneg _) (le_max_right Mw 0)
  · filter_upwards [P.hasFDerivAt_density] with ω hω θ _
    simpa [mul_comm (w ω)] using (hω θ).mul_const (w ω)

/-- **Fixed-point parameter Fréchet derivative of `riskLagrangian`** (`remark:Categorical-other`,
`root.tex:478–482`). -/
theorem hasFDerivAt_riskLagrangian_of_measurable {Θ Ω E I : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] [Fintype E] [Fintype I] {μ₀ : Measure Ω}
    [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀) (R : RiskEnvelopeSpec Θ Ω E I μ₀)
    (hR : R.density = P.density) {Z ξ : Ω → ℝ}
    (hZ_meas : AEStronglyMeasurable Z μ₀) (hZ_bdd : ∃ MZ, ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    (hξ_meas : AEStronglyMeasurable ξ μ₀) (hξ_bdd : ∃ Mξ, ∀ᵐ ω ∂μ₀, |ξ ω| ≤ Mξ)
    {θ₀ : Θ} (hξ_env : ξ ∈ R.envelope (R.density θ₀))
    (hgrad_meas : AEStronglyMeasurable (P.gradDensity θ₀) μ₀)
    (lamF : ℝ) (lamE : E → ℝ) (lamI : I → ℝ) :
    HasFDerivAt (fun θ ↦ riskLagrangian R Z θ ξ lamF lamE lamI)
      ((∫ ω, (ξ ω * (Z ω - lamF)) • P.gradDensity θ₀ ω ∂μ₀) -
        (∑ e : E, lamE e • R.gradEqCon e ξ θ₀) -
        (∑ i : I, lamI i • R.gradIneqCon i ξ θ₀)) θ₀ := by
  obtain ⟨MZ, hMZ⟩ := hZ_bdd; obtain ⟨Mξ, hMξ⟩ := hξ_bdd
  have hξ_env' := (RiskEnvelopeSpec.mem_envelope_iff R).mp hξ_env
  have hξZ := hasFDerivAt_integral_weight_mul_density P (w := fun ω ↦ ξ ω * Z ω)
    (hw_meas := hξ_meas.mul hZ_meas) (Mw := max Mξ 0 * max MZ 0)
    (hw_bdd := by
      filter_upwards [hMξ, hMZ] with ω h1 h2; rw [abs_mul]
      exact mul_le_mul (h1.trans (le_max_left Mξ 0)) (h2.trans (le_max_left MZ 0))
        (abs_nonneg _) (le_max_right Mξ 0)) hgrad_meas
  have hξ1 := hasFDerivAt_integral_weight_mul_density P (hw_meas := hξ_meas)
    (Mw := Mξ) (hw_bdd := hMξ) hgrad_meas
  have hfirst : HasFDerivAt
      (fun θ ↦ (∫ ω, ξ ω * R.density θ ω * Z ω ∂μ₀) -
        lamF * ((∫ ω, ξ ω * R.density θ ω ∂μ₀) - 1))
      (∫ ω, (ξ ω * (Z ω - lamF)) • P.gradDensity θ₀ ω ∂μ₀) θ₀ := by
    have hrew : (fun θ ↦ (∫ ω, ξ ω * R.density θ ω * Z ω ∂μ₀) -
        lamF * ((∫ ω, ξ ω * R.density θ ω ∂μ₀) - 1)) =
        fun θ ↦ (∫ ω, (ξ ω * Z ω) * P.density θ ω ∂μ₀) -
          lamF * ((∫ ω, ξ ω * P.density θ ω ∂μ₀) - 1) := by
      ext θ; simp only [hR]; congr 2; ext ω; ring
    rw [hrew]
    have hd := hξZ.2.sub (((hξ1.2.sub_const 1).const_mul lamF))
    have hlin : (∫ ω, (ξ ω * Z ω) • P.gradDensity θ₀ ω ∂μ₀) -
        lamF • (∫ ω, ξ ω • P.gradDensity θ₀ ω ∂μ₀) =
        ∫ ω, (ξ ω * (Z ω - lamF)) • P.gradDensity θ₀ ω ∂μ₀ := by
      rw [← integral_smul]
      refine (integral_sub hξZ.1 (hξ1.1.smul lamF)).symm.trans
        (integral_congr_ae (ae_of_all _ ?_))
      intro ω; ext v; simp only [sub_apply, Pi.smul_apply, smul_apply, smul_eq_mul]; ring
    exact hlin ▸ hd
  exact (hfirst.sub (HasFDerivAt.fun_sum fun e _ ↦
    (R.hasFDerivAt_eqCon e ξ θ₀ hξ_env'.1 hξ_env'.2.1).const_mul (lamE e))).sub
    (HasFDerivAt.fun_sum fun i _ ↦
      (R.hasFDerivAt_ineqCon i ξ θ₀ hξ_env'.1 hξ_env'.2.1).const_mul (lamI i))

/-- Finite-dimensional specialization of `hasFDerivAt_riskLagrangian_of_measurable`. -/
theorem hasFDerivAt_riskLagrangian {Θ Ω E I : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Ω] [Fintype E] [Fintype I]
    {μ₀ : Measure Ω} [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀)
    (R : RiskEnvelopeSpec Θ Ω E I μ₀) (hR : R.density = P.density) {Z ξ : Ω → ℝ}
    (hZ_meas : AEStronglyMeasurable Z μ₀) (hZ_bdd : ∃ MZ, ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    (hξ_meas : AEStronglyMeasurable ξ μ₀) (hξ_bdd : ∃ Mξ, ∀ᵐ ω ∂μ₀, |ξ ω| ≤ Mξ)
    {θ₀ : Θ} (hξ_env : ξ ∈ R.envelope (R.density θ₀))
    (lamF : ℝ) (lamE : E → ℝ) (lamI : I → ℝ) :
    HasFDerivAt (fun θ ↦ riskLagrangian R Z θ ξ lamF lamE lamI)
      ((∫ ω, (ξ ω * (Z ω - lamF)) • P.gradDensity θ₀ ω ∂μ₀) -
        (∑ e : E, lamE e • R.gradEqCon e ξ θ₀) -
        (∑ i : I, lamI i • R.gradIneqCon i ξ θ₀)) θ₀ :=
  hasFDerivAt_riskLagrangian_of_measurable P R hR hZ_meas hZ_bdd hξ_meas hξ_bdd hξ_env
    (P.aestronglyMeasurable_gradDensity θ₀) lamF lamE lamI

/-- Pointwise log-likelihood score `∇_θ log f_{Z_θ}(ω) = f_{Z_θ}(ω)⁻¹ • ∇_θ f_{Z_θ}(ω)`. -/
theorem hasFDerivAt_log_density {Θ Ω : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [MeasurableSpace Ω] {μ₀ : Measure Ω} (P : PdfGradientBound Θ Ω μ₀) (θ₀ : Θ) :
    ∀ᵐ ω ∂μ₀, 0 < P.density θ₀ ω →
      HasFDerivAt (fun θ ↦ Real.log (P.density θ ω))
        ((P.density θ₀ ω)⁻¹ • P.gradDensity θ₀ ω) θ₀ := by
  filter_upwards [P.hasFDerivAt_density] with ω hω hpos
  exact (hω θ₀).log hpos.ne'

/-- **Score-function (`log`-trick) identity** (Section 2.2, `root.tex:214`): rewrites the
density-gradient integral in `E_ξ[∇_θ log f (Z - λf)]` form when `P.density θ₀ ≠ 0` a.e. on
`{ξ ≠ 0}`. -/
theorem gradDensity_eq_density_smul_gradLog {Θ Ω : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [MeasurableSpace Ω] {μ₀ : Measure Ω}
    (P : PdfGradientBound Θ Ω μ₀) (ξ Z : Ω → ℝ) (lamF : ℝ) (θ₀ : Θ)
    (hpos : ∀ᵐ ω ∂μ₀, ξ ω ≠ 0 → P.density θ₀ ω ≠ 0) :
    ∫ ω, (ξ ω * (Z ω - lamF)) • P.gradDensity θ₀ ω ∂μ₀ =
      ∫ ω, (ξ ω * P.density θ₀ ω * (Z ω - lamF)) •
        ((P.density θ₀ ω)⁻¹ • P.gradDensity θ₀ ω) ∂μ₀ := by
  refine integral_congr_ae (hpos.mono fun ω hω ↦ ?_); dsimp only
  by_cases hξ : ξ ω = 0
  · simp [hξ]
  · rw [smul_smul, show (ξ ω * P.density θ₀ ω * (Z ω - lamF)) * (P.density θ₀ ω)⁻¹ =
        ξ ω * (Z ω - lamF) * (P.density θ₀ ω * (P.density θ₀ ω)⁻¹) by ring,
      mul_inv_cancel₀ (hω hξ), mul_one]

private lemma hasFDerivAt_of_twoSided_sandwich {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {ρ low up : Θ → ℝ} {D : Θ →L[ℝ] ℝ} {θ₀ : Θ}
    (hsand : ∀ᶠ θ in 𝓝 θ₀, low θ ≤ ρ θ - ρ θ₀ ∧ ρ θ - ρ θ₀ ≤ up θ)
    (hlow : (fun θ ↦ low θ - D (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀))
    (hup : (fun θ ↦ up θ - D (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀)) :
    HasFDerivAt ρ D θ₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [hsand, (Asymptotics.isLittleO_iff.mp hlow) hε,
    (Asymptotics.isLittleO_iff.mp hup) hε] with θ hs hl hu
  rw [Real.norm_eq_abs] at hl hu ⊢
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hl).1, hs.1], by linarith [(abs_le.mp hu).2, hs.2]⟩

private lemma isLittleO_mul_diff_of_continuousAt {Θ : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] {a b : Θ → ℝ} {θ₀ : Θ} (ha : ContinuousAt a θ₀)
    (hb : DifferentiableAt ℝ b θ₀) :
    (fun θ ↦ (a θ - a θ₀) * (b θ - b θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) := by
  rw [Asymptotics.isLittleO_iff]; obtain ⟨C, hC_ev⟩ := hb.isBigO_sub.bound
  set K := max C 0 + 1; have hK_pos : 0 < K := by positivity
  intro ε hε
  have ha_ev : ∀ᶠ θ in 𝓝 θ₀, |a θ - a θ₀| < ε / K := by
    filter_upwards [(Metric.tendsto_nhds.mp ha) (ε / K) (div_pos hε hK_pos)] with θ hθ
    rwa [Real.dist_eq] at hθ
  filter_upwards [ha_ev, hC_ev] with θ haθ hbθ
  rw [Real.norm_eq_abs, abs_mul]; rw [Real.norm_eq_abs] at hbθ
  calc |a θ - a θ₀| * |b θ - b θ₀|
      ≤ (ε / K) * (C * ‖θ - θ₀‖) := mul_le_mul haθ.le hbθ (abs_nonneg _) (div_pos hε hK_pos).le
    _ ≤ (ε / K) * (K * ‖θ - θ₀‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (norm_nonneg _))
        (div_pos hε hK_pos).le
    _ = ε * ‖θ - θ₀‖ := by field_simp [hK_pos.ne']

private lemma integrable_mul_Z_of_bdd {Ω : Type*} [MeasurableSpace Ω] {μ₀ : Measure Ω}
    {g Z : Ω → ℝ} (hg : Integrable g μ₀) (hZ_meas : AEStronglyMeasurable Z μ₀) {MZ : ℝ}
    (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ) : Integrable (fun ω ↦ g ω * Z ω) μ₀ := by
  refine (hg.norm.const_mul (max MZ 0)).mono' (hg.aestronglyMeasurable.mul hZ_meas) ?_
  filter_upwards [hZ_bdd] with ω hZω; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hZω.trans (le_max_left MZ 0)) (abs_nonneg _)

/-- **Tamar–Chow–Ghavamzadeh–Mannor Coherent Risk Envelope Gradient Theorem**
(`remark:Categorical-other`, `eq:gradient-coherent`, `root.tex:474–482`): formalizes the "mild
conditions" (locally saddle-selecting map `(ξ θ, lamF θ, lamE θ, lamI θ)` with `ξ θ → ξ θ₀` in
`L¹(μ₀)`, `(lamF, lamE, lamI)` continuous at `θ₀`, and uniform first-order constraint Taylor
remainder) under which `θ ↦ ∫ ω, ξ θ ω * R.density θ ω * Z ω ∂μ₀` is Fréchet differentiable at
`θ₀`. -/
theorem hasFDerivAt_coherentRisk_of_saddleSelection_of_measurable {Θ Ω E I : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [MeasurableSpace Ω] [Fintype E] [Fintype I]
    {μ₀ : Measure Ω} [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀)
    (R : RiskEnvelopeSpec Θ Ω E I μ₀) (hR : R.density = P.density)
    {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ₀) {MZ : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    {ξ : Θ → Ω → ℝ} {lamF : Θ → ℝ} {lamE : Θ → E → ℝ} {lamI : Θ → I → ℝ} {θ₀ : Θ}
    (hsaddle : ∀ᶠ θ in 𝓝 θ₀, IsRiskLagrangianSaddle R Z θ (ξ θ) (lamF θ) (lamE θ) (lamI θ))
    (hξ_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (ξ θ) μ₀)
    (hξ₀_bdd : ∃ Mξ, ∀ᵐ ω ∂μ₀, |ξ θ₀ ω| ≤ Mξ)
    (hξ_int : ∀ᶠ θ in 𝓝 θ₀, Integrable (ξ θ) μ₀)
    (hξ_l1 : Tendsto (fun θ ↦ ∫ ω, |ξ θ ω - ξ θ₀ ω| ∂μ₀) (𝓝 θ₀) (𝓝 0))
    (hlamF_cont : ContinuousAt lamF θ₀)
    (hlamE_cont : ∀ e, ContinuousAt (fun θ ↦ lamE θ e) θ₀)
    (hlamI_cont : ∀ i, ContinuousAt (fun θ ↦ lamI θ i) θ₀)
    (hEq_rem : ∀ e, (fun θ ↦ R.eqCon e (ξ θ) (R.density θ) - R.eqCon e (ξ θ) (R.density θ₀) -
      R.gradEqCon e (ξ θ₀) θ₀ (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀))
    (hIneq_rem : ∀ i, (fun θ ↦ R.ineqCon i (ξ θ) (R.density θ) -
      R.ineqCon i (ξ θ) (R.density θ₀) -
      R.gradIneqCon i (ξ θ₀) θ₀ (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀))
    (hgrad_meas : AEStronglyMeasurable (P.gradDensity θ₀) μ₀) :
    HasFDerivAt (fun θ ↦ ∫ ω, ξ θ ω * R.density θ ω * Z ω ∂μ₀)
      ((∫ ω, (ξ θ₀ ω * (Z ω - lamF θ₀)) • P.gradDensity θ₀ ω ∂μ₀) -
        (∑ e : E, lamE θ₀ e • R.gradEqCon e (ξ θ₀) θ₀) -
        (∑ i : I, lamI θ₀ i • R.gradIneqCon i (ξ θ₀) θ₀)) θ₀ := by
  set D : Θ →L[ℝ] ℝ := (∫ ω, (ξ θ₀ ω * (Z ω - lamF θ₀)) • P.gradDensity θ₀ ω ∂μ₀) -
    (∑ e : E, lamE θ₀ e • R.gradEqCon e (ξ θ₀) θ₀) -
    (∑ i : I, lamI θ₀ i • R.gradIneqCon i (ξ θ₀) θ₀)
  have hs₀ := hsaddle.self_of_nhds
  have hξ₀_meas := hξ_meas.self_of_nhds; have hξ₀_int := hξ_int.self_of_nhds
  have hξ₀_env := (saddle_mem_envelope_and_eq_risk hs₀).1
  have hξ₀_env' := (RiskEnvelopeSpec.mem_envelope_iff R).mp hξ₀_env
  obtain ⟨Mξ, hMξ⟩ := hξ₀_bdd
  have hL₀ := hasFDerivAt_riskLagrangian_of_measurable P R hR hZ_meas ⟨MZ, hZ_bdd⟩
    hξ₀_meas ⟨Mξ, hMξ⟩ hξ₀_env hgrad_meas (lamF θ₀) (lamE θ₀) (lamI θ₀)
  have hB := hasFDerivAt_integral_weight_mul_density P hξ₀_meas hMξ hgrad_meas
  have hG_deriv : ∀ e : E, HasFDerivAt (fun θ ↦ R.eqCon e (ξ θ₀) (R.density θ))
      (R.gradEqCon e (ξ θ₀) θ₀) θ₀ :=
    fun e ↦ R.hasFDerivAt_eqCon e (ξ θ₀) θ₀ hξ₀_env'.1 hξ₀_env'.2.1
  have hH_deriv : ∀ i : I, HasFDerivAt (fun θ ↦ R.ineqCon i (ξ θ₀) (R.density θ))
      (R.gradIneqCon i (ξ θ₀) θ₀) θ₀ :=
    fun i ↦ R.hasFDerivAt_ineqCon i (ξ θ₀) θ₀ hξ₀_env'.1 hξ₀_env'.2.1
  have hlow_o : (fun θ ↦ riskLagrangian R Z θ (ξ θ₀) (lamF θ) (lamE θ) (lamI θ) -
      riskLagrangian R Z θ₀ (ξ θ₀) (lamF θ) (lamE θ) (lamI θ) - D (θ - θ₀)) =o[𝓝 θ₀]
      (fun θ ↦ θ - θ₀) := by
    have hB_prod : (fun θ ↦ (lamF θ - lamF θ₀) * ((∫ ω, ξ θ₀ ω * R.density θ ω ∂μ₀) -
        ∫ ω, ξ θ₀ ω * R.density θ₀ ω ∂μ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) := by
      simpa only [hR] using isLittleO_mul_diff_of_continuousAt hlamF_cont hB.2.differentiableAt
    have hE_sum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun e _ ↦
      isLittleO_mul_diff_of_continuousAt (hlamE_cont e) (hG_deriv e).differentiableAt
    have hI_sum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun i _ ↦
      isLittleO_mul_diff_of_continuousAt (hlamI_cont i) (hH_deriv i).differentiableAt
    refine ((((hasFDerivAt_iff_isLittleO.mp hL₀).sub hB_prod).sub hE_sum).sub hI_sum).congr'
      (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
    simp only [riskLagrangian_apply, Finset.sum_apply]
    have hsE : (∑ e : E, lamE θ e * R.eqCon e (ξ θ₀) (R.density θ)) -
        (∑ e : E, lamE θ e * R.eqCon e (ξ θ₀) (R.density θ₀)) =
        ((∑ e : E, lamE θ₀ e * R.eqCon e (ξ θ₀) (R.density θ)) -
          (∑ e : E, lamE θ₀ e * R.eqCon e (ξ θ₀) (R.density θ₀))) +
        ∑ e : E, (lamE θ e - lamE θ₀ e) *
          (R.eqCon e (ξ θ₀) (R.density θ) - R.eqCon e (ξ θ₀) (R.density θ₀)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsI : (∑ i : I, lamI θ i * R.ineqCon i (ξ θ₀) (R.density θ)) -
        (∑ i : I, lamI θ i * R.ineqCon i (ξ θ₀) (R.density θ₀)) =
        ((∑ i : I, lamI θ₀ i * R.ineqCon i (ξ θ₀) (R.density θ)) -
          (∑ i : I, lamI θ₀ i * R.ineqCon i (ξ θ₀) (R.density θ₀))) +
        ∑ i : I, (lamI θ i - lamI θ₀ i) *
          (R.ineqCon i (ξ θ₀) (R.density θ) - R.ineqCon i (ξ θ₀) (R.density θ₀)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hsE, hsI]
  have hξθ_f₀_int : ∀ᶠ θ in 𝓝 θ₀, Integrable (fun ω ↦ ξ θ ω * P.density θ₀ ω) μ₀ := by
    filter_upwards [hsaddle, hξ_int] with θ hsθ hξθ_int
    have hξθ_env' :=
      (RiskEnvelopeSpec.mem_envelope_iff R).mp (saddle_mem_envelope_and_eq_risk hsθ).1
    have hξθ_fθ_int : Integrable (fun ω ↦ ξ θ ω * P.density θ ω) μ₀ :=
      hR ▸ integrable_of_integral_eq_one hξθ_env'.2.1
    have hstep : Integrable (fun ω ↦ (ξ θ ω - ξ θ₀ ω) * (P.density θ ω - P.density θ₀ ω)) μ₀ := by
      refine ((hξθ_int.sub hξ₀_int).abs.const_mul (P.bound * ‖θ - θ₀‖)).mono'
        ((hξθ_int.aestronglyMeasurable.sub hξ₀_meas).mul
          ((P.measurable_density θ).sub (P.measurable_density θ₀)).aestronglyMeasurable) ?_
      filter_upwards [P.ae_abs_density_sub_le θ θ₀] with ω hdens
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hdens (abs_nonneg _)
    have hdiff_fθ : Integrable (fun ω ↦ (ξ θ ω - ξ θ₀ ω) * P.density θ ω) μ₀ :=
      (hξθ_fθ_int.sub (integrable_mul_density_of_bdd P θ hξ₀_meas hMξ)).congr
        (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
    have hdiff_f₀ : Integrable (fun ω ↦ (ξ θ ω - ξ θ₀ ω) * P.density θ₀ ω) μ₀ :=
      (hdiff_fθ.sub hstep).congr (ae_of_all _ fun ω ↦ by simp only [Pi.sub_apply]; ring)
    exact (hdiff_f₀.add (integrable_mul_density_of_bdd P θ₀ hξ₀_meas hMξ)).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply]; ring)
  have hup_o : (fun θ ↦ riskLagrangian R Z θ (ξ θ) (lamF θ₀) (lamE θ₀) (lamI θ₀) -
      riskLagrangian R Z θ₀ (ξ θ) (lamF θ₀) (lamE θ₀) (lamI θ₀) - D (θ - θ₀)) =o[𝓝 θ₀]
      (fun θ ↦ θ - θ₀) := by
    set B := max MZ 0 + |lamF θ₀|
    have hint_diff_o : (fun θ ↦ ∫ ω, (ξ θ ω - ξ θ₀ ω) * (P.density θ ω - P.density θ₀ ω) *
        (Z ω - lamF θ₀) ∂μ₀) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) := by
      rw [Asymptotics.isLittleO_iff]; intro ε hε
      set K := B * P.bound + 1; have hK_pos : 0 < K := by positivity [P.bound_nonneg]
      have hl1_ev : ∀ᶠ θ in 𝓝 θ₀, ∫ ω, |ξ θ ω - ξ θ₀ ω| ∂μ₀ < ε / K := by
        filter_upwards [(Metric.tendsto_nhds.mp hξ_l1) (ε / K) (div_pos hε hK_pos)] with θ hθ
        rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hθ
      filter_upwards [hl1_ev, hξ_int] with θ hl1 hξθ_int
      have hdiff_int := (hξθ_int.sub hξ₀_int).abs
      have hpt_le : ∀ᵐ ω ∂μ₀, ‖(ξ θ ω - ξ θ₀ ω) * (P.density θ ω - P.density θ₀ ω) *
          (Z ω - lamF θ₀)‖ ≤ (B * P.bound * ‖θ - θ₀‖) * |ξ θ ω - ξ θ₀ ω| := by
        filter_upwards [P.ae_abs_density_sub_le θ θ₀, hZ_bdd] with ω hdens hZω
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hZlam : |Z ω - lamF θ₀| ≤ B :=
          (abs_sub (Z ω) (lamF θ₀)).trans (add_le_add (hZω.trans (le_max_left MZ 0)) le_rfl)
        have hprod := mul_le_mul
          (mul_le_mul_of_nonneg_left hdens (abs_nonneg (ξ θ ω - ξ θ₀ ω))) hZlam
          (abs_nonneg (Z ω - lamF θ₀))
          (mul_nonneg (abs_nonneg (ξ θ ω - ξ θ₀ ω))
            (mul_nonneg P.bound_nonneg (norm_nonneg (θ - θ₀))))
        linarith
      have hnorm_int := (hdiff_int.const_mul (B * P.bound * ‖θ - θ₀‖)).mono'
        (((hξθ_int.aestronglyMeasurable.sub hξ₀_meas).mul
          ((P.measurable_density θ).sub (P.measurable_density θ₀)).aestronglyMeasurable).mul
          (hZ_meas.sub aestronglyMeasurable_const)) hpt_le
      have hK_le : B * P.bound * ∫ ω, |ξ θ ω - ξ θ₀ ω| ∂μ₀ ≤ K * (ε / K) :=
        (mul_le_mul_of_nonneg_right (by simp [K]) (integral_nonneg fun _ ↦ abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hl1.le hK_pos.le)
      calc ‖∫ ω, (ξ θ ω - ξ θ₀ ω) * (P.density θ ω - P.density θ₀ ω) * (Z ω - lamF θ₀) ∂μ₀‖
          ≤ ∫ ω, ‖(ξ θ ω - ξ θ₀ ω) * (P.density θ ω - P.density θ₀ ω) *
              (Z ω - lamF θ₀)‖ ∂μ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ ω, (B * P.bound * ‖θ - θ₀‖) * |ξ θ ω - ξ θ₀ ω| ∂μ₀ :=
            integral_mono_ae hnorm_int.norm (hdiff_int.const_mul _) hpt_le
        _ = (B * P.bound * ∫ ω, |ξ θ ω - ξ θ₀ ω| ∂μ₀) * ‖θ - θ₀‖ := by
            rw [integral_const_mul]; ring
        _ ≤ (K * (ε / K)) * ‖θ - θ₀‖ := mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)
        _ = ε * ‖θ - θ₀‖ := by rw [mul_div_cancel₀ _ hK_pos.ne']
    have hE₀_o := hasFDerivAt_iff_isLittleO.mp
      (HasFDerivAt.fun_sum (u := Finset.univ) fun e _ ↦ (hG_deriv e).const_mul (lamE θ₀ e))
    have hI₀_o := hasFDerivAt_iff_isLittleO.mp
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hH_deriv i).const_mul (lamI θ₀ i))
    have hE_sum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun e _ ↦
      (hEq_rem e).const_mul_left (lamE θ₀ e)
    have hI_sum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun i _ ↦
      (hIneq_rem i).const_mul_left (lamI θ₀ i)
    refine ((((((hasFDerivAt_iff_isLittleO.mp hL₀).add hE₀_o).add hI₀_o).add hint_diff_o).sub
      hE_sum).sub hI_sum).congr' ?_ EventuallyEq.rfl
    filter_upwards [hsaddle, hξθ_f₀_int] with θ hsθ h2_int
    have hξθ_env' :=
      (RiskEnvelopeSpec.mem_envelope_iff R).mp (saddle_mem_envelope_and_eq_risk hsθ).1
    have h1_int : Integrable (fun ω ↦ ξ θ ω * P.density θ ω) μ₀ :=
      hR ▸ integrable_of_integral_eq_one hξθ_env'.2.1
    have h3_int := integrable_mul_density_of_bdd P θ hξ₀_meas hMξ
    have h4_int := integrable_mul_density_of_bdd P θ₀ hξ₀_meas hMξ
    have hi1 : Integrable (fun ω ↦ ξ θ ω * P.density θ ω * Z ω -
        lamF θ₀ * (ξ θ ω * P.density θ ω)) μ₀ :=
      (integrable_mul_Z_of_bdd h1_int hZ_meas hZ_bdd).sub (h1_int.const_mul (lamF θ₀))
    have hi2 : Integrable (fun ω ↦ ξ θ ω * P.density θ₀ ω * Z ω -
        lamF θ₀ * (ξ θ ω * P.density θ₀ ω)) μ₀ :=
      (integrable_mul_Z_of_bdd h2_int hZ_meas hZ_bdd).sub (h2_int.const_mul (lamF θ₀))
    have hi3 : Integrable (fun ω ↦ ξ θ₀ ω * P.density θ ω * Z ω -
        lamF θ₀ * (ξ θ₀ ω * P.density θ ω)) μ₀ :=
      (integrable_mul_Z_of_bdd h3_int hZ_meas hZ_bdd).sub (h3_int.const_mul (lamF θ₀))
    have hi4 : Integrable (fun ω ↦ ξ θ₀ ω * P.density θ₀ ω * Z ω -
        lamF θ₀ * (ξ θ₀ ω * P.density θ₀ ω)) μ₀ :=
      (integrable_mul_Z_of_bdd h4_int hZ_meas hZ_bdd).sub (h4_int.const_mul (lamF θ₀))
    have hrw : ∀ {u : Ω → ℝ}, Integrable u μ₀ →
        (∫ ω, u ω * Z ω ∂μ₀) - lamF θ₀ * (∫ ω, u ω ∂μ₀) =
          ∫ ω, (u ω * Z ω - lamF θ₀ * u ω) ∂μ₀ := fun hu ↦ by
      rw [integral_sub (integrable_mul_Z_of_bdd hu hZ_meas hZ_bdd) (hu.const_mul (lamF θ₀)),
        integral_const_mul]
    have hi12 : Integrable (fun ω ↦
        (ξ θ ω * P.density θ ω * Z ω - lamF θ₀ * (ξ θ ω * P.density θ ω)) -
        (ξ θ ω * P.density θ₀ ω * Z ω - lamF θ₀ * (ξ θ ω * P.density θ₀ ω))) μ₀ := hi1.sub hi2
    have hi34 : Integrable (fun ω ↦
        (ξ θ₀ ω * P.density θ ω * Z ω - lamF θ₀ * (ξ θ₀ ω * P.density θ ω)) -
        (ξ θ₀ ω * P.density θ₀ ω * Z ω - lamF θ₀ * (ξ θ₀ ω * P.density θ₀ ω))) μ₀ := hi3.sub hi4
    have hint_id : (∫ ω, (ξ θ ω - ξ θ₀ ω) * (P.density θ ω - P.density θ₀ ω) *
        (Z ω - lamF θ₀) ∂μ₀) =
        ((∫ ω, ξ θ ω * P.density θ ω * Z ω ∂μ₀) - lamF θ₀ * (∫ ω, ξ θ ω * P.density θ ω ∂μ₀)) -
        ((∫ ω, ξ θ ω * P.density θ₀ ω * Z ω ∂μ₀) - lamF θ₀ * (∫ ω, ξ θ ω * P.density θ₀ ω ∂μ₀)) -
        (((∫ ω, ξ θ₀ ω * P.density θ ω * Z ω ∂μ₀) - lamF θ₀ * (∫ ω, ξ θ₀ ω * P.density θ ω ∂μ₀)) -
         ((∫ ω, ξ θ₀ ω * P.density θ₀ ω * Z ω ∂μ₀) -
           lamF θ₀ * (∫ ω, ξ θ₀ ω * P.density θ₀ ω ∂μ₀))) := by
      rw [hrw h1_int, hrw h2_int, hrw h3_int, hrw h4_int,
        ← integral_sub hi1 hi2, ← integral_sub hi3 hi4, ← integral_sub hi12 hi34]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
    simp only [riskLagrangian_apply, hR, D, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul]
    have hsE : ∑ e : E, lamE θ₀ e * (R.eqCon e (ξ θ) (P.density θ) -
        R.eqCon e (ξ θ) (P.density θ₀) - R.gradEqCon e (ξ θ₀) θ₀ (θ - θ₀)) =
        (∑ e : E, lamE θ₀ e * R.eqCon e (ξ θ) (P.density θ)) -
        (∑ e : E, lamE θ₀ e * R.eqCon e (ξ θ) (P.density θ₀)) -
        (∑ e : E, lamE θ₀ e * R.gradEqCon e (ξ θ₀) θ₀ (θ - θ₀)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hsI : ∑ i : I, lamI θ₀ i * (R.ineqCon i (ξ θ) (P.density θ) -
        R.ineqCon i (ξ θ) (P.density θ₀) - R.gradIneqCon i (ξ θ₀) θ₀ (θ - θ₀)) =
        (∑ i : I, lamI θ₀ i * R.ineqCon i (ξ θ) (P.density θ)) -
        (∑ i : I, lamI θ₀ i * R.ineqCon i (ξ θ) (P.density θ₀)) -
        (∑ i : I, lamI θ₀ i * R.gradIneqCon i (ξ θ₀) θ₀ (θ - θ₀)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith [hint_id, hsE, hsI]
  refine hasFDerivAt_of_twoSided_sandwich ?_ hlow_o hup_o
  filter_upwards [hsaddle, hξθ_f₀_int] with θ hsθ hξθ_f₀
  have hvθ := (saddle_mem_envelope_and_eq_risk hsθ).2.2.1
  have hv0 := (saddle_mem_envelope_and_eq_risk hs₀).2.2.1
  have hξ₀_fθ : Integrable (fun ω ↦ ξ θ₀ ω * R.density θ ω) μ₀ :=
    hR ▸ integrable_mul_density_of_bdd P θ hξ₀_meas hMξ
  have hξθ_f₀' : Integrable (fun ω ↦ ξ θ ω * R.density θ₀ ω) μ₀ := hR ▸ hξθ_f₀
  exact ⟨by linarith [(hsθ.2.2.1 (ξ θ₀) hs₀.1 hξ₀_fθ
      (integrable_mul_Z_of_bdd hξ₀_fθ hZ_meas hZ_bdd)).trans_eq hvθ,
      hv0.symm.trans_le (hs₀.2.2.2 (lamF θ) (lamE θ) (lamI θ) hsθ.2.1)],
    by linarith [hvθ.symm.trans_le (hsθ.2.2.2 (lamF θ₀) (lamE θ₀) (lamI θ₀) hs₀.2.1),
      (hs₀.2.2.1 (ξ θ) hsθ.1 hξθ_f₀'
        (integrable_mul_Z_of_bdd hξθ_f₀' hZ_meas hZ_bdd)).trans_eq hv0]⟩

/-- Finite-dimensional specialization of
`hasFDerivAt_coherentRisk_of_saddleSelection_of_measurable` (`remark:Categorical-other`). -/
theorem hasFDerivAt_coherentRisk_of_saddleSelection {Θ Ω E I : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Ω] [Fintype E] [Fintype I]
    {μ₀ : Measure Ω} [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀)
    (R : RiskEnvelopeSpec Θ Ω E I μ₀) (hR : R.density = P.density)
    {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ₀) {MZ : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    {ξ : Θ → Ω → ℝ} {lamF : Θ → ℝ} {lamE : Θ → E → ℝ} {lamI : Θ → I → ℝ} {θ₀ : Θ}
    (hsaddle : ∀ᶠ θ in 𝓝 θ₀, IsRiskLagrangianSaddle R Z θ (ξ θ) (lamF θ) (lamE θ) (lamI θ))
    (hξ_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (ξ θ) μ₀)
    (hξ₀_bdd : ∃ Mξ, ∀ᵐ ω ∂μ₀, |ξ θ₀ ω| ≤ Mξ)
    (hξ_int : ∀ᶠ θ in 𝓝 θ₀, Integrable (ξ θ) μ₀)
    (hξ_l1 : Tendsto (fun θ ↦ ∫ ω, |ξ θ ω - ξ θ₀ ω| ∂μ₀) (𝓝 θ₀) (𝓝 0))
    (hlamF_cont : ContinuousAt lamF θ₀)
    (hlamE_cont : ∀ e, ContinuousAt (fun θ ↦ lamE θ e) θ₀)
    (hlamI_cont : ∀ i, ContinuousAt (fun θ ↦ lamI θ i) θ₀)
    (hEq_rem : ∀ e, (fun θ ↦ R.eqCon e (ξ θ) (R.density θ) - R.eqCon e (ξ θ) (R.density θ₀) -
      R.gradEqCon e (ξ θ₀) θ₀ (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀))
    (hIneq_rem : ∀ i, (fun θ ↦ R.ineqCon i (ξ θ) (R.density θ) -
      R.ineqCon i (ξ θ) (R.density θ₀) -
      R.gradIneqCon i (ξ θ₀) θ₀ (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀)) :
    HasFDerivAt (fun θ ↦ ∫ ω, ξ θ ω * R.density θ ω * Z ω ∂μ₀)
      ((∫ ω, (ξ θ₀ ω * (Z ω - lamF θ₀)) • P.gradDensity θ₀ ω ∂μ₀) -
        (∑ e : E, lamE θ₀ e • R.gradEqCon e (ξ θ₀) θ₀) -
        (∑ i : I, lamI θ₀ i • R.gradIneqCon i (ξ θ₀) θ₀)) θ₀ :=
  hasFDerivAt_coherentRisk_of_saddleSelection_of_measurable P R hR hZ_meas hZ_bdd hsaddle hξ_meas
    hξ₀_bdd hξ_int hξ_l1 hlamF_cont hlamE_cont hlamI_cont hEq_rem hIneq_rem
    (P.aestronglyMeasurable_gradDensity θ₀)

/-- Direct envelope-supremum form of `remark:Categorical-other` (`eq:gradient-coherent`):
under the hypotheses of `hasFDerivAt_coherentRisk_of_saddleSelection`, the coherent risk
functional
`θ ↦ densityEnvelopeRisk μ₀ (R.density θ) {ξ' ∈ R.envelope (R.density θ) | Integrable ...} Z`
has the exact Lagrangian Fréchet derivative at `θ₀`. -/
theorem hasFDerivAt_densityEnvelopeRisk_of_saddleSelection {Θ Ω E I : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Ω] [Fintype E] [Fintype I]
    {μ₀ : Measure Ω} [IsFiniteMeasure μ₀] (P : PdfGradientBound Θ Ω μ₀)
    (R : RiskEnvelopeSpec Θ Ω E I μ₀) (hR : R.density = P.density)
    {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ₀) {MZ : ℝ} (hZ_bdd : ∀ᵐ ω ∂μ₀, |Z ω| ≤ MZ)
    {ξ : Θ → Ω → ℝ} {lamF : Θ → ℝ} {lamE : Θ → E → ℝ} {lamI : Θ → I → ℝ} {θ₀ : Θ}
    (hsaddle : ∀ᶠ θ in 𝓝 θ₀, IsRiskLagrangianSaddle R Z θ (ξ θ) (lamF θ) (lamE θ) (lamI θ))
    (hξ_meas : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (ξ θ) μ₀)
    (hξ₀_bdd : ∃ Mξ, ∀ᵐ ω ∂μ₀, |ξ θ₀ ω| ≤ Mξ)
    (hξ_int : ∀ᶠ θ in 𝓝 θ₀, Integrable (ξ θ) μ₀)
    (hξ_l1 : Tendsto (fun θ ↦ ∫ ω, |ξ θ ω - ξ θ₀ ω| ∂μ₀) (𝓝 θ₀) (𝓝 0))
    (hlamF_cont : ContinuousAt lamF θ₀)
    (hlamE_cont : ∀ e, ContinuousAt (fun θ ↦ lamE θ e) θ₀)
    (hlamI_cont : ∀ i, ContinuousAt (fun θ ↦ lamI θ i) θ₀)
    (hEq_rem : ∀ e, (fun θ ↦ R.eqCon e (ξ θ) (R.density θ) - R.eqCon e (ξ θ) (R.density θ₀) -
      R.gradEqCon e (ξ θ₀) θ₀ (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀))
    (hIneq_rem : ∀ i, (fun θ ↦ R.ineqCon i (ξ θ) (R.density θ) -
      R.ineqCon i (ξ θ) (R.density θ₀) -
      R.gradIneqCon i (ξ θ₀) θ₀ (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀)) :
    HasFDerivAt (fun θ ↦ densityEnvelopeRisk μ₀ (R.density θ)
        {ξ' ∈ R.envelope (R.density θ) | Integrable (fun ω ↦ ξ' ω * R.density θ ω * Z ω) μ₀} Z)
      ((∫ ω, (ξ θ₀ ω * (Z ω - lamF θ₀)) • P.gradDensity θ₀ ω ∂μ₀) -
        (∑ e : E, lamE θ₀ e • R.gradEqCon e (ξ θ₀) θ₀) -
        (∑ i : I, lamI θ₀ i • R.gradIneqCon i (ξ θ₀) θ₀)) θ₀ := by
  have hbase := hasFDerivAt_coherentRisk_of_saddleSelection P R hR hZ_meas hZ_bdd hsaddle hξ_meas
    hξ₀_bdd hξ_int hξ_l1 hlamF_cont hlamE_cont hlamI_cont hEq_rem hIneq_rem
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [hsaddle] with θ hsθ
  obtain ⟨hmem, _, _, hmax_fn⟩ := saddle_mem_envelope_and_eq_risk hsθ
  have hξ_env := (RiskEnvelopeSpec.mem_envelope_iff R).mp hmem
  have hξ_f_int : Integrable (fun ω ↦ ξ θ ω * R.density θ ω) μ₀ :=
    integrable_of_integral_eq_one hξ_env.2.1
  have hξ_Z_int : Integrable (fun ω ↦ ξ θ ω * R.density θ ω * Z ω) μ₀ :=
    integrable_mul_Z_of_bdd hξ_f_int hZ_meas hZ_bdd
  have hmax : IsMaxOn (fun ξ' : Ω → ℝ ↦ ∫ ω, ξ' ω * R.density θ ω * Z ω ∂μ₀)
      {ξ' ∈ R.envelope (R.density θ) | Integrable (fun ω ↦ ξ' ω * R.density θ ω * Z ω) μ₀}
      (ξ θ) := hmax_fn hξ_Z_int
  have hgr : IsGreatest ((fun ξ' : Ω → ℝ ↦ ∫ ω, ξ' ω * R.density θ ω * Z ω ∂μ₀) ''
      {ξ' ∈ R.envelope (R.density θ) | Integrable (fun ω ↦ ξ' ω * R.density θ ω * Z ω) μ₀})
      (∫ ω, ξ θ ω * R.density θ ω * Z ω ∂μ₀) :=
    ⟨⟨ξ θ, ⟨hmem, hξ_Z_int⟩, rfl⟩, fun y ⟨ξ', hξ', hy⟩ ↦ hy ▸ hmax hξ'⟩
  rw [densityEnvelopeRisk_apply, hgr.csSup_eq]

/-- Finite-support categorical risk-envelope Lagrangian (`remark:Categorical-other`,
`root.tex:474–482`). -/
def finRiskLagrangian {Ω E I : Type*} [Fintype Ω] [Fintype E] [Fintype I]
    (eqCon : E → (Ω → ℝ) → (Ω → ℝ) → ℝ) (ineqCon : I → (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (Z p ξ : Ω → ℝ) (lamF : ℝ) (lamE : E → ℝ) (lamI : I → ℝ) : ℝ :=
  (∑ ω : Ω, ξ ω * p ω * Z ω) - lamF * ((∑ ω : Ω, ξ ω * p ω) - 1) -
    (∑ e : E, lamE e * eqCon e ξ p) - (∑ i : I, lamI i * ineqCon i ξ p)

/-- Pointwise evaluation of `finRiskLagrangian`. -/
@[simp, grind =]
lemma finRiskLagrangian_apply {Ω E I : Type*} [Fintype Ω] [Fintype E] [Fintype I]
    (eqCon : E → (Ω → ℝ) → (Ω → ℝ) → ℝ) (ineqCon : I → (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (Z p ξ : Ω → ℝ) (lamF : ℝ) (lamE : E → ℝ) (lamI : I → ℝ) :
    finRiskLagrangian eqCon ineqCon Z p ξ lamF lamE lamI =
      (∑ ω : Ω, ξ ω * p ω * Z ω) - lamF * ((∑ ω : Ω, ξ ω * p ω) - 1) -
        (∑ e : E, lamE e * eqCon e ξ p) - (∑ i : I, lamI i * ineqCon i ξ p) := by rfl

/-- Saddle-point predicate for `finRiskLagrangian` on a finite support `Ω`. -/
def IsFinRiskLagrangianSaddle {Ω E I : Type*} [Fintype Ω] [Fintype E] [Fintype I]
    (eqCon : E → (Ω → ℝ) → (Ω → ℝ) → ℝ) (ineqCon : I → (Ω → ℝ) → (Ω → ℝ) → ℝ)
    (Z p ξ : Ω → ℝ) (lamF : ℝ) (lamE : E → ℝ) (lamI : I → ℝ) : Prop :=
  (∀ ω, 0 ≤ ξ ω) ∧ (∀ i, 0 ≤ lamI i) ∧
    (∀ ξ' : Ω → ℝ, (∀ ω, 0 ≤ ξ' ω) →
      finRiskLagrangian eqCon ineqCon Z p ξ' lamF lamE lamI ≤
        finRiskLagrangian eqCon ineqCon Z p ξ lamF lamE lamI) ∧
    (∀ (lamF' : ℝ) (lamE' : E → ℝ) (lamI' : I → ℝ), (∀ i, 0 ≤ lamI' i) →
      finRiskLagrangian eqCon ineqCon Z p ξ lamF lamE lamI ≤
        finRiskLagrangian eqCon ineqCon Z p ξ lamF' lamE' lamI')

/-- Equivalence characterization of `IsFinRiskLagrangianSaddle`. -/
@[simp, grind =]
lemma isFinRiskLagrangianSaddle_iff {Ω E I : Type*} [Fintype Ω] [Fintype E] [Fintype I]
    {eqCon : E → (Ω → ℝ) → (Ω → ℝ) → ℝ} {ineqCon : I → (Ω → ℝ) → (Ω → ℝ) → ℝ}
    {Z p ξ : Ω → ℝ} {lamF : ℝ} {lamE : E → ℝ} {lamI : I → ℝ} :
    IsFinRiskLagrangianSaddle eqCon ineqCon Z p ξ lamF lamE lamI ↔
      (∀ ω, 0 ≤ ξ ω) ∧ (∀ i, 0 ≤ lamI i) ∧
        (∀ ξ' : Ω → ℝ, (∀ ω, 0 ≤ ξ' ω) →
          finRiskLagrangian eqCon ineqCon Z p ξ' lamF lamE lamI ≤
            finRiskLagrangian eqCon ineqCon Z p ξ lamF lamE lamI) ∧
        (∀ (lamF' : ℝ) (lamE' : E → ℝ) (lamI' : I → ℝ), (∀ i, 0 ≤ lamI' i) →
          finRiskLagrangian eqCon ineqCon Z p ξ lamF lamE lamI ≤
            finRiskLagrangian eqCon ineqCon Z p ξ lamF' lamE' lamI') := by rfl

/-- Primal feasibility and value identity for a finite-support categorical saddle point. -/
theorem finSaddle_mem_and_eq_risk {Ω E I : Type*} [Fintype Ω] [Fintype E] [Fintype I]
    {eqCon : E → (Ω → ℝ) → (Ω → ℝ) → ℝ} {ineqCon : I → (Ω → ℝ) → (Ω → ℝ) → ℝ}
    {Z p ξ : Ω → ℝ} {lamF : ℝ} {lamE : E → ℝ} {lamI : I → ℝ}
    (hs : IsFinRiskLagrangianSaddle eqCon ineqCon Z p ξ lamF lamE lamI) :
    (∑ ω : Ω, ξ ω * p ω = 1) ∧ (∀ e : E, eqCon e ξ p = 0) ∧ (∀ i : I, ineqCon i ξ p ≤ 0) ∧
      (∀ i : I, lamI i * ineqCon i ξ p = 0) ∧
      finRiskLagrangian eqCon ineqCon Z p ξ lamF lamE lamI = ∑ ω : Ω, ξ ω * p ω * Z ω := by
  rcases hs with ⟨_, hlamI_nn, _, hmin_lam⟩
  obtain ⟨hb0, heq0, hineq0, hcs⟩ := dual_min_conditions hlamI_nn fun lamF' lamE' lamI' hnn ↦ by
    simpa only [finRiskLagrangian_apply] using hmin_lam lamF' lamE' lamI' hnn
  have hsum1 : ∑ ω : Ω, ξ ω * p ω = 1 := sub_eq_zero.mp hb0
  exact ⟨hsum1, heq0, hineq0, hcs, by simp [finRiskLagrangian_apply, hsum1, heq0, hcs]⟩

/-- **Discrete Categorical Risk Envelope Gradient (`remark:Categorical-other`,
`eq:gradient-coherent`, `root.tex:474–482`)**: on finite `Ω`, differentiability of `p θ ω` and
saddle continuity yield the exact categorical risk gradient formula in Remark 3. -/
theorem hasFDerivAt_finCoherentRisk_of_saddleSelection {Θ Ω E I : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype Ω] [Fintype E] [Fintype I]
    {eqCon : E → (Ω → ℝ) → (Ω → ℝ) → ℝ} {ineqCon : I → (Ω → ℝ) → (Ω → ℝ) → ℝ}
    {gradEq : E → Θ →L[ℝ] ℝ} {gradIneq : I → Θ →L[ℝ] ℝ}
    {Z : Ω → ℝ} {p : Θ → Ω → ℝ} {dp : Ω → Θ →L[ℝ] ℝ}
    {ξ : Θ → Ω → ℝ} {lamF : Θ → ℝ} {lamE : Θ → E → ℝ} {lamI : Θ → I → ℝ} {θ₀ : Θ}
    (hp_deriv : ∀ ω, HasFDerivAt (fun θ ↦ p θ ω) (dp ω) θ₀)
    (hsaddle : ∀ᶠ θ in 𝓝 θ₀,
      IsFinRiskLagrangianSaddle eqCon ineqCon Z (p θ) (ξ θ) (lamF θ) (lamE θ) (lamI θ))
    (hξ_cont : ∀ ω, ContinuousAt (fun θ ↦ ξ θ ω) θ₀)
    (hlamF_cont : ContinuousAt lamF θ₀)
    (hlamE_cont : ∀ e, ContinuousAt (fun θ ↦ lamE θ e) θ₀)
    (hlamI_cont : ∀ i, ContinuousAt (fun θ ↦ lamI θ i) θ₀)
    (hEq₀_deriv : ∀ e, HasFDerivAt (fun θ ↦ eqCon e (ξ θ₀) (p θ)) (gradEq e) θ₀)
    (hIneq₀_deriv : ∀ i, HasFDerivAt (fun θ ↦ ineqCon i (ξ θ₀) (p θ)) (gradIneq i) θ₀)
    (hEq_rem : ∀ e, (fun θ ↦ eqCon e (ξ θ) (p θ) - eqCon e (ξ θ) (p θ₀) -
      gradEq e (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀))
    (hIneq_rem : ∀ i, (fun θ ↦ ineqCon i (ξ θ) (p θ) - ineqCon i (ξ θ) (p θ₀) -
      gradIneq i (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀)) :
    HasFDerivAt (fun θ ↦ ∑ ω : Ω, ξ θ ω * p θ ω * Z ω)
      ((∑ ω : Ω, (ξ θ₀ ω * (Z ω - lamF θ₀)) • dp ω) -
        (∑ e : E, lamE θ₀ e • gradEq e) -
        (∑ i : I, lamI θ₀ i • gradIneq i)) θ₀ := by
  set D : Θ →L[ℝ] ℝ := (∑ ω : Ω, (ξ θ₀ ω * (Z ω - lamF θ₀)) • dp ω) -
    (∑ e : E, lamE θ₀ e • gradEq e) - (∑ i : I, lamI θ₀ i • gradIneq i)
  have hs₀ := hsaddle.self_of_nhds
  have h1_sum : HasFDerivAt (fun θ ↦ ∑ ω : Ω, ξ θ₀ ω * p θ ω)
      (∑ ω : Ω, ξ θ₀ ω • dp ω) θ₀ :=
    HasFDerivAt.fun_sum fun ω _ ↦ (hp_deriv ω).const_mul (ξ θ₀ ω)
  have hL₀ : HasFDerivAt
      (fun θ ↦ finRiskLagrangian eqCon ineqCon Z (p θ) (ξ θ₀) (lamF θ₀) (lamE θ₀) (lamI θ₀))
      D θ₀ := by
    have hZ_sum : HasFDerivAt (fun θ ↦ ∑ ω : Ω, ξ θ₀ ω * p θ ω * Z ω)
        (∑ ω : Ω, (ξ θ₀ ω * Z ω) • dp ω) θ₀ := HasFDerivAt.fun_sum fun ω _ ↦ by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hp_deriv ω).const_mul (ξ θ₀ ω * Z ω)
    have hfirst : HasFDerivAt
        (fun θ ↦ (∑ ω : Ω, ξ θ₀ ω * p θ ω * Z ω) -
          lamF θ₀ * ((∑ ω : Ω, ξ θ₀ ω * p θ ω) - 1))
        (∑ ω : Ω, (ξ θ₀ ω * (Z ω - lamF θ₀)) • dp ω) θ₀ := by
      have hd := hZ_sum.sub ((h1_sum.sub_const 1).const_mul (lamF θ₀))
      have hlin : (∑ ω : Ω, (ξ θ₀ ω * Z ω) • dp ω) - lamF θ₀ • (∑ ω : Ω, ξ θ₀ ω • dp ω) =
          ∑ ω : Ω, (ξ θ₀ ω * (Z ω - lamF θ₀)) • dp ω := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun ω _ ↦ by
          ext v; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
      exact hlin ▸ hd
    exact (hfirst.sub (HasFDerivAt.fun_sum fun e _ ↦ (hEq₀_deriv e).const_mul (lamE θ₀ e))).sub
      (HasFDerivAt.fun_sum fun i _ ↦ (hIneq₀_deriv i).const_mul (lamI θ₀ i))
  have hlow_o : (fun θ ↦
      finRiskLagrangian eqCon ineqCon Z (p θ) (ξ θ₀) (lamF θ) (lamE θ) (lamI θ) -
      finRiskLagrangian eqCon ineqCon Z (p θ₀) (ξ θ₀) (lamF θ) (lamE θ) (lamI θ) -
      D (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) := by
    have hB_prod := isLittleO_mul_diff_of_continuousAt hlamF_cont h1_sum.differentiableAt
    have hE_sum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun e _ ↦
      isLittleO_mul_diff_of_continuousAt (hlamE_cont e) (hEq₀_deriv e).differentiableAt
    have hI_sum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun i _ ↦
      isLittleO_mul_diff_of_continuousAt (hlamI_cont i) (hIneq₀_deriv i).differentiableAt
    refine ((((hasFDerivAt_iff_isLittleO.mp hL₀).sub hB_prod).sub hE_sum).sub hI_sum).congr'
      (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
    simp only [finRiskLagrangian_apply, Finset.sum_apply]
    have hsE : (∑ e : E, lamE θ e * eqCon e (ξ θ₀) (p θ)) -
        (∑ e : E, lamE θ e * eqCon e (ξ θ₀) (p θ₀)) =
        ((∑ e : E, lamE θ₀ e * eqCon e (ξ θ₀) (p θ)) -
          (∑ e : E, lamE θ₀ e * eqCon e (ξ θ₀) (p θ₀))) +
        ∑ e : E, (lamE θ e - lamE θ₀ e) * (eqCon e (ξ θ₀) (p θ) - eqCon e (ξ θ₀) (p θ₀)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsI : (∑ i : I, lamI θ i * ineqCon i (ξ θ₀) (p θ)) -
        (∑ i : I, lamI θ i * ineqCon i (ξ θ₀) (p θ₀)) =
        ((∑ i : I, lamI θ₀ i * ineqCon i (ξ θ₀) (p θ)) -
          (∑ i : I, lamI θ₀ i * ineqCon i (ξ θ₀) (p θ₀))) +
        ∑ i : I, (lamI θ i - lamI θ₀ i) *
          (ineqCon i (ξ θ₀) (p θ) - ineqCon i (ξ θ₀) (p θ₀)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [hsE, hsI]
  have hup_o : (fun θ ↦
      finRiskLagrangian eqCon ineqCon Z (p θ) (ξ θ) (lamF θ₀) (lamE θ₀) (lamI θ₀) -
      finRiskLagrangian eqCon ineqCon Z (p θ₀) (ξ θ) (lamF θ₀) (lamE θ₀) (lamI θ₀) -
      D (θ - θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) := by
    have hdiff_sum : (fun θ ↦ ∑ ω : Ω, (ξ θ ω - ξ θ₀ ω) * (p θ ω - p θ₀ ω) *
        (Z ω - lamF θ₀)) =o[𝓝 θ₀] (fun θ ↦ θ - θ₀) := by
      have hs := Asymptotics.IsLittleO.sum (s := Finset.univ) fun ω _ ↦
        (isLittleO_mul_diff_of_continuousAt (hξ_cont ω)
          (hp_deriv ω).differentiableAt).const_mul_left (Z ω - lamF θ₀)
      refine hs.congr' (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
      simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hE₀_der : HasFDerivAt (fun θ ↦ ∑ e : E, lamE θ₀ e * eqCon e (ξ θ₀) (p θ))
        (∑ e : E, lamE θ₀ e • gradEq e) θ₀ :=
      HasFDerivAt.fun_sum fun e _ ↦ (hEq₀_deriv e).const_mul (lamE θ₀ e)
    have hI₀_der : HasFDerivAt (fun θ ↦ ∑ i : I, lamI θ₀ i * ineqCon i (ξ θ₀) (p θ))
        (∑ i : I, lamI θ₀ i • gradIneq i) θ₀ :=
      HasFDerivAt.fun_sum fun i _ ↦ (hIneq₀_deriv i).const_mul (lamI θ₀ i)
    have hE_sum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun e _ ↦
      (hEq_rem e).const_mul_left (lamE θ₀ e)
    have hI_sum := Asymptotics.IsLittleO.sum (s := Finset.univ) fun i _ ↦
      (hIneq_rem i).const_mul_left (lamI θ₀ i)
    refine ((((((hasFDerivAt_iff_isLittleO.mp hL₀).add
      (hasFDerivAt_iff_isLittleO.mp hE₀_der)).add
      (hasFDerivAt_iff_isLittleO.mp hI₀_der)).add hdiff_sum).sub
      hE_sum).sub hI_sum).congr' (Eventually.of_forall fun θ ↦ ?_) EventuallyEq.rfl
    simp only [finRiskLagrangian_apply, D, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul]
    have hsum_id : ∑ ω : Ω, (ξ θ ω - ξ θ₀ ω) * (p θ ω - p θ₀ ω) * (Z ω - lamF θ₀) =
        ((∑ ω : Ω, ξ θ ω * p θ ω * Z ω) - lamF θ₀ * (∑ ω : Ω, ξ θ ω * p θ ω)) -
        ((∑ ω : Ω, ξ θ ω * p θ₀ ω * Z ω) - lamF θ₀ * (∑ ω : Ω, ξ θ ω * p θ₀ ω)) -
        (((∑ ω : Ω, ξ θ₀ ω * p θ ω * Z ω) - lamF θ₀ * (∑ ω : Ω, ξ θ₀ ω * p θ ω)) -
         ((∑ ω : Ω, ξ θ₀ ω * p θ₀ ω * Z ω) - lamF θ₀ * (∑ ω : Ω, ξ θ₀ ω * p θ₀ ω))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsE : ∑ e : E, lamE θ₀ e *
        (eqCon e (ξ θ) (p θ) - eqCon e (ξ θ) (p θ₀) - gradEq e (θ - θ₀)) =
        (∑ e : E, lamE θ₀ e * eqCon e (ξ θ) (p θ)) -
        (∑ e : E, lamE θ₀ e * eqCon e (ξ θ) (p θ₀)) -
        (∑ e : E, lamE θ₀ e * gradEq e (θ - θ₀)) := by simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hsI : ∑ i : I, lamI θ₀ i *
        (ineqCon i (ξ θ) (p θ) - ineqCon i (ξ θ) (p θ₀) - gradIneq i (θ - θ₀)) =
        (∑ i : I, lamI θ₀ i * ineqCon i (ξ θ) (p θ)) -
        (∑ i : I, lamI θ₀ i * ineqCon i (ξ θ) (p θ₀)) -
        (∑ i : I, lamI θ₀ i * gradIneq i (θ - θ₀)) := by simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith [hsum_id, hsE, hsI]
  refine hasFDerivAt_of_twoSided_sandwich ?_ hlow_o hup_o
  filter_upwards [hsaddle] with θ hsθ
  have hvθ := (finSaddle_mem_and_eq_risk hsθ).2.2.2.2
  have hv0 := (finSaddle_mem_and_eq_risk hs₀).2.2.2.2
  exact ⟨by linarith [(hsθ.2.2.1 (ξ θ₀) hs₀.1).trans_eq hvθ,
      hv0.symm.trans_le (hs₀.2.2.2 (lamF θ) (lamE θ) (lamI θ) hsθ.2.1)],
    by linarith [hvθ.symm.trans_le (hsθ.2.2.2 (lamF θ₀) (lamE θ₀) (lamI θ₀) hs₀.2.1),
      (hs₀.2.2.1 (ξ θ) hsθ.1).trans_eq hv0]⟩

end RiskEnvelopeGradient

/-! ### 2. Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

private lemma sig_pos (θ : ℝ) : 0 < (1 + Real.exp (-θ))⁻¹ := by positivity

private lemma sig_lt_one (θ : ℝ) : (1 + Real.exp (-θ))⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-θ)])

private lemma sig_lt_half {θ : ℝ} (hθ : θ < 0) : (1 + Real.exp (-θ))⁻¹ < 1 / 2 := by
  have h1 : 1 < Real.exp (-θ) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hθ)
  rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]; linarith

private lemma hasDerivAt_sig (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹)
      (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-θ)) θ := by
    simpa using ((hasDerivAt_id θ).neg.exp).const_add 1
  convert h1.inv (by positivity : 1 + Real.exp (-θ) ≠ 0) using 1; ring

/-- Local logistic-Bernoulli `PdfGradientBound` on `Bool` (counting measure). -/
def logisticPdfGradientBound : PdfGradientBound ℝ Bool Measure.count where
  density θ b := if b then (1 + Real.exp (-θ))⁻¹ else 1 - (1 + Real.exp (-θ))⁻¹
  gradDensity θ b := ContinuousLinearMap.toSpanSingleton ℝ
    ((if b then 1 else (-1 : ℝ)) * (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2))
  bound := 1; bound_nonneg := zero_le_one; measurable_density _ := measurable_of_countable _
  density_nonneg θ b := by
    cases b <;> [exact sub_nonneg.mpr (sig_lt_one θ).le; exact (sig_pos θ).le]
  integral_density θ := by rw [integral_fintype Integrable.of_finite]; simp
  hasFDerivAt_density := ae_of_all _ fun b θ ↦ by
    cases b
    · simpa using (hasDerivAt_sig θ).const_sub 1 |>.hasFDerivAt
    · simpa using (hasDerivAt_sig θ).hasFDerivAt
  norm_gradDensity_le := ae_of_all _ fun b θ ↦ by
    rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, abs_mul]
    have hsign : |if b then (1 : ℝ) else -1| = 1 := by cases b <;> norm_num
    rw [hsign, one_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      div_le_one (sq_pos_of_pos (by positivity))]
    nlinarith [Real.exp_pos (-θ)]

@[simp, grind =]
lemma logisticPdfGradientBound_density (θ : ℝ) (b : Bool) :
    logisticPdfGradientBound.density θ b =
      if b then (1 + Real.exp (-θ))⁻¹ else 1 - (1 + Real.exp (-θ))⁻¹ := by
  simp [logisticPdfGradientBound]

@[simp, grind =]
lemma logisticPdfGradientBound_gradDensity (θ : ℝ) (b : Bool) :
    logisticPdfGradientBound.gradDensity θ b = ContinuousLinearMap.toSpanSingleton ℝ
      ((if b then 1 else (-1 : ℝ)) * (Real.exp (-θ) / (1 + Real.exp (-θ)) ^ 2)) := by
  simp [logisticPdfGradientBound]

/-- Local CVaR (`α = 1 / 2`) `RiskEnvelopeSpec` on `logisticPdfGradientBound`. -/
def logisticCvarEnvelopeSpec : RiskEnvelopeSpec ℝ Bool Empty Bool Measure.count where
  density := logisticPdfGradientBound.density
  eqCon e _ _ := Empty.elim e; ineqCon b ξ _ := ξ b - 2
  gradEqCon e _ _ := Empty.elim e; gradIneqCon _ _ _ := 0
  gradBound := 1; gradBound_pos := zero_lt_one; eqCon_affine e := Empty.elim e
  ineqCon_convex b _ ξ₁ ξ₂ a b' _ _ hab := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (calc a * ξ₁ b + b' * ξ₂ b - 2
        = a * ξ₁ b + b' * ξ₂ b - (a + b') * 2 := by rw [hab, one_mul]
      _ = a * (ξ₁ b - 2) + b' * (ξ₂ b - 2) := by ring).le
  exists_slater θ := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one,
    by simp,
    fun e ↦ Empty.elim e, fun _ ↦ by norm_num⟩
  hasFDerivAt_eqCon e := Empty.elim e; hasFDerivAt_ineqCon _ _ θ _ _ := hasFDerivAt_const _ θ
  norm_gradEqCon_le e := Empty.elim e; norm_gradIneqCon_le _ _ _ _ _ := by simp

/-- Two-outcome loss `Z false = 20`, `Z true = 60` (`twoStateMDP` return range). -/
def concreteTwoOutcomeLoss : Bool → ℝ := fun b ↦ if b then 60 else 20

/-- Explicit CVaR (`α = 1 / 2`) saddle weight for `logisticCvarEnvelopeSpec` when `θ < 0`. -/
def concreteSaddleXi (θ : ℝ) (b : Bool) : ℝ :=
  if b then 2 else 2 * (1 / 2 - (1 + Real.exp (-θ))⁻¹) / (1 - (1 + Real.exp (-θ))⁻¹)

/-- Explicit inequality multiplier `lamI(true) = 40 * σ(θ)`, `lamI(false) = 0`. -/
def concreteSaddleLamI (θ : ℝ) (b : Bool) : ℝ :=
  if b then 40 * (1 + Real.exp (-θ))⁻¹ else 0

/-- Exact saddle-point verification on `logisticCvarEnvelopeSpec` for every `θ < 0`. -/
theorem concreteSaddle_isSaddle {θ : ℝ} (hθ : θ < 0) :
    IsRiskLagrangianSaddle logisticCvarEnvelopeSpec concreteTwoOutcomeLoss θ
      (concreteSaddleXi θ) 20 (Empty.elim) (concreteSaddleLamI θ) := by
  set p := (1 + Real.exp (-θ))⁻¹
  have hp_pos : 0 < p := sig_pos θ
  have hp_half : p < 1 / 2 := sig_lt_half hθ
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (sig_lt_one θ)
  have hxi_nn : ∀ b, 0 ≤ concreteSaddleXi θ b := fun b ↦ by
    cases b
    · simp only [concreteSaddleXi, Bool.false_eq_true, ↓reduceIte]
      exact div_nonneg (mul_nonneg zero_le_two (by linarith)) h1p_pos.le
    · simp [concreteSaddleXi]
  have hlamI_nn : ∀ b, 0 ≤ concreteSaddleLamI θ b := fun b ↦ by
    cases b <;> [simp [concreteSaddleLamI]; exact mul_nonneg (by norm_num) hp_pos.le]
  have hL_const : ∀ ξ' : Bool → ℝ,
      riskLagrangian logisticCvarEnvelopeSpec concreteTwoOutcomeLoss θ ξ' 20 Empty.elim
        (concreteSaddleLamI θ) = 20 + 80 * p := fun ξ' ↦ by
    rw [riskLagrangian_apply, integral_count, integral_count]
    simp only [Fintype.sum_bool, Fintype.sum_empty, logisticCvarEnvelopeSpec,
      logisticPdfGradientBound, concreteTwoOutcomeLoss, concreteSaddleLamI, ↓reduceIte,
      Bool.false_eq_true]
    change _ = 20 + 80 * (1 + Real.exp (-θ))⁻¹
    ring
  refine ⟨hxi_nn, hlamI_nn, fun ξ' _ _ _ ↦ by rw [hL_const ξ', hL_const _],
    fun lamF' lamE' lamI' hlamI'_nn ↦ ?_⟩
  rw [hL_const _, riskLagrangian_apply, integral_count, integral_count]
  simp only [Fintype.sum_bool, Fintype.sum_empty, logisticCvarEnvelopeSpec,
    logisticPdfGradientBound, concreteTwoOutcomeLoss, concreteSaddleXi, ↓reduceIte,
    Bool.false_eq_true]
  have hcancel : 2 * (1 / 2 - p) / (1 - p) * (1 - p) = 1 - 2 * p := by
    rw [div_mul_cancel₀ _ h1p_pos.ne']; ring
  have hxi_f_le : 2 * (1 / 2 - p) / (1 - p) ≤ 2 := by rw [div_le_iff₀ h1p_pos]; linarith
  have hpen : lamI' false * (2 * (1 / 2 - p) / (1 - p) - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hlamI'_nn false) (sub_nonpos.mpr hxi_f_le)
  have heq : 2 * p * 60 + 2 * (1 / 2 - p) / (1 - p) * (1 - p) * 20 -
      lamF' * (2 * p + 2 * (1 / 2 - p) / (1 - p) * (1 - p) - 1) - 0 -
      (lamI' true * (2 - 2) + lamI' false * (2 * (1 / 2 - p) / (1 - p) - 2)) =
      20 + 80 * p - lamI' false * (2 * (1 / 2 - p) / (1 - p) - 2) := by
    linear_combination (20 - lamF') * hcancel
  linarith

/-- **Witness of `hasFDerivAt_coherentRisk_of_saddleSelection` (`remark:Categorical-other`)**:
on `logisticCvarEnvelopeSpec` at `θ₀ = -Real.log 3`, the envelope derivative is `15`. -/
theorem logisticRiskEnvelopeSpec_grad_witness :
    HasDerivAt (fun θ ↦ ∫ b, concreteSaddleXi θ b * logisticCvarEnvelopeSpec.density θ b *
      concreteTwoOutcomeLoss b ∂Measure.count) 15 (-Real.log 3) := by
  set θ₀ : ℝ := -Real.log 3
  have hθ₀_neg : θ₀ < 0 := neg_lt_zero.mpr (Real.log_pos (by norm_num))
  have hexp : Real.exp (-θ₀) = 3 := by
    simp only [θ₀, neg_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hcont_sig : Continuous (fun θ : ℝ ↦ (1 + Real.exp (-θ))⁻¹) :=
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      fun θ ↦ (by positivity : (1 + Real.exp (-θ)) ≠ 0)
  have hcont_xi : ∀ b : Bool, ContinuousAt (fun θ ↦ concreteSaddleXi θ b) θ₀ := fun b ↦ by
    cases b
    · simp only [concreteSaddleXi, Bool.false_eq_true, ↓reduceIte]
      exact (continuous_const.mul (continuous_const.sub hcont_sig)).continuousAt.div
        (continuous_const.sub hcont_sig).continuousAt (sub_pos.mpr (sig_lt_one θ₀)).ne'
    · simp only [concreteSaddleXi, ↓reduceIte]; exact continuousAt_const
  have hξ_l1 : Tendsto
      (fun θ ↦ ∫ b, |concreteSaddleXi θ b - concreteSaddleXi θ₀ b| ∂Measure.count)
      (𝓝 θ₀) (𝓝 0) := by
    have hfun : (fun θ ↦ ∫ b, |concreteSaddleXi θ b - concreteSaddleXi θ₀ b| ∂Measure.count) =
        fun θ ↦ |concreteSaddleXi θ true - concreteSaddleXi θ₀ true| +
          |concreteSaddleXi θ false - concreteSaddleXi θ₀ false| := by
      ext θ; rw [integral_count]; simp [add_comm]
    rw [hfun]
    have hlim : ∀ b, Tendsto (fun θ ↦ |concreteSaddleXi θ b - concreteSaddleXi θ₀ b|)
        (𝓝 θ₀) (𝓝 0) := fun b ↦ by
      have h1 : Tendsto (fun θ ↦ |concreteSaddleXi θ b - concreteSaddleXi θ₀ b|)
          (𝓝 θ₀) (𝓝 |concreteSaddleXi θ₀ b - concreteSaddleXi θ₀ b|) :=
        ((hcont_xi b).sub continuousAt_const).abs.tendsto
      simpa only [sub_self, abs_zero] using h1
    simpa only [add_zero] using (hlim true).add (hlim false)
  have hgrad := hasFDerivAt_coherentRisk_of_saddleSelection logisticPdfGradientBound
    logisticCvarEnvelopeSpec rfl (Z := concreteTwoOutcomeLoss) (MZ := 60)
    (measurable_of_countable _).aestronglyMeasurable
    (ae_of_all _ fun b ↦ by cases b <;> norm_num [concreteTwoOutcomeLoss])
    (ξ := concreteSaddleXi) (lamF := fun _ ↦ 20) (lamE := fun _ ↦ Empty.elim)
    (lamI := concreteSaddleLamI) (θ₀ := θ₀)
    (by filter_upwards [Iio_mem_nhds hθ₀_neg] with θ hθ; exact concreteSaddle_isSaddle hθ)
    (Eventually.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    ⟨2 + |concreteSaddleXi θ₀ false|, ae_of_all _ fun b ↦ by
      cases b <;> [linarith [abs_nonneg (concreteSaddleXi θ₀ false)]; simp [concreteSaddleXi]]⟩
    (Eventually.of_forall fun _ ↦ Integrable.of_finite)
    hξ_l1 continuousAt_const (fun e ↦ Empty.elim e) (fun b ↦ by
      cases b
      · exact continuousAt_const
      · exact (continuous_const.mul hcont_sig).continuousAt)
    (fun e ↦ Empty.elim e)
    (fun b ↦ by
      simp only [logisticCvarEnvelopeSpec, sub_self, zero_apply]
      exact Asymptotics.isLittleO_zero _ _)
  have hval : ((∫ b, (concreteSaddleXi θ₀ b * (concreteTwoOutcomeLoss b - 20)) •
      logisticPdfGradientBound.gradDensity θ₀ b ∂Measure.count) -
      (∑ e : Empty, (Empty.elim e : ℝ) •
        logisticCvarEnvelopeSpec.gradEqCon e (concreteSaddleXi θ₀) θ₀) -
      (∑ b : Bool, concreteSaddleLamI θ₀ b •
        logisticCvarEnvelopeSpec.gradIneqCon b (concreteSaddleXi θ₀) θ₀)) 1 = 15 := by
    simp only [Fintype.sum_empty, logisticCvarEnvelopeSpec, smul_zero, Finset.sum_const_zero,
      sub_zero]
    rw [integral_count]
    simp only [Fintype.sum_bool, add_apply, smul_apply, smul_eq_mul, concreteSaddleXi,
      concreteTwoOutcomeLoss, logisticPdfGradientBound, ContinuousLinearMap.toSpanSingleton_apply,
      hexp, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have hd : HasDerivAt (fun θ ↦ ∫ b, concreteSaddleXi θ b * logisticCvarEnvelopeSpec.density θ b *
      concreteTwoOutcomeLoss b ∂Measure.count)
      (((∫ b, (concreteSaddleXi θ₀ b * (concreteTwoOutcomeLoss b - 20)) •
        logisticPdfGradientBound.gradDensity θ₀ b ∂Measure.count) -
        (∑ e : Empty, Empty.elim e •
          logisticCvarEnvelopeSpec.gradEqCon e (concreteSaddleXi θ₀) θ₀) -
        (∑ b : Bool, concreteSaddleLamI θ₀ b •
          logisticCvarEnvelopeSpec.gradIneqCon b (concreteSaddleXi θ₀) θ₀)) 1) θ₀ :=
    hgrad.hasDerivAt
  rw [hval] at hd
  exact hd

/-- **Kink witness at `θ = 0`** (`remark:Categorical-other`, necessity of "mild conditions" /
saddle continuity). -/
theorem logisticSaddle_kink_at_zero_witness :
    ¬ DifferentiableAt ℝ
      (fun θ ↦ finUpperTailCVaR (logisticPdfGradientBound.density θ) (1 / 2)
        concreteTwoOutcomeLoss) 0 := by
  let g : ℝ → ℝ := fun θ ↦
    finUpperTailCVaR (logisticPdfGradientBound.density θ) (1 / 2) concreteTwoOutcomeLoss
  have hprob : ∀ θ, IsProbDist (logisticPdfGradientBound.density θ) := fun θ ↦
    ⟨logisticPdfGradientBound.density_nonneg θ, by simp [logisticPdfGradientBound]⟩
  have hval_ge : ∀ {θ : ℝ}, 0 ≤ θ → g θ = 60 := fun {θ} hθ ↦ by
    have hp_ge : 1 / 2 ≤ (1 + Real.exp (-θ))⁻¹ := by
      have he : Real.exp (-θ) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hθ)
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; linarith
    have hru := finUpperTailCVaR_eq_sInf_rockafellarUryasev (hprob θ)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) concreteTwoOutcomeLoss
    change finUpperTailCVaR (logisticPdfGradientBound.density θ) (1 / 2)
      concreteTwoOutcomeLoss = _
    rw [hru]; refine le_antisymm ?_ ?_
    · refine csInf_le ⟨20, by
        rintro _ ⟨t, rfl⟩
        simp only [Fintype.sum_bool, logisticPdfGradientBound, concreteTwoOutcomeLoss, ↓reduceIte,
          Bool.false_eq_true]
        rcases le_total t 20 with ht | ht
        · have h1 : (1 - (1 + Real.exp (-θ))⁻¹) * (20 - t) + (1 + Real.exp (-θ))⁻¹ * (20 - t) ≤
              (1 - (1 + Real.exp (-θ))⁻¹) * max (20 - t) 0 +
              (1 + Real.exp (-θ))⁻¹ * max (60 - t) 0 := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr (sig_lt_one θ).le))
            (mul_le_mul_of_nonneg_left ((by linarith : 20 - t ≤ 60 - t).trans (le_max_left _ _))
              (sig_pos θ).le)
          have _h2 : (1 - (1 + Real.exp (-θ))⁻¹) * (20 - t) + (1 + Real.exp (-θ))⁻¹ * (20 - t) =
              20 - t := by ring
          linarith
        · have h1 : 0 ≤ (1 - (1 + Real.exp (-θ))⁻¹) * max (20 - t) 0 :=
            mul_nonneg (sub_nonneg.mpr (sig_lt_one θ).le) (le_max_right _ _)
          have h2 : 0 ≤ (1 + Real.exp (-θ))⁻¹ * max (60 - t) 0 :=
            mul_nonneg (sig_pos θ).le (le_max_right _ _)
          linarith⟩ ⟨60, by simp [logisticPdfGradientBound, concreteTwoOutcomeLoss]; norm_num⟩
    · refine le_csInf ⟨60, 60, by
        simp [logisticPdfGradientBound, concreteTwoOutcomeLoss]; norm_num⟩ ?_
      rintro _ ⟨t, rfl⟩
      simp only [Fintype.sum_bool, logisticPdfGradientBound, concreteTwoOutcomeLoss, ↓reduceIte,
        Bool.false_eq_true]
      have h1 : 0 ≤ (1 - (1 + Real.exp (-θ))⁻¹) * max (20 - t) 0 :=
        mul_nonneg (sub_nonneg.mpr (sig_lt_one θ).le) (le_max_right _ _)
      have h2 : (1 / 2 : ℝ) * (60 - t) ≤ (1 + Real.exp (-θ))⁻¹ * max (60 - t) 0 := by
        rcases le_total (60 - t) 0 with h | h
        · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h).trans
            (mul_nonneg (sig_pos θ).le (le_max_right _ _))
        · rw [max_eq_left h]; exact mul_le_mul_of_nonneg_right hp_ge h
      linarith
  have hval_lt : ∀ {θ : ℝ}, θ < 0 → g θ = 20 + 80 * (1 + Real.exp (-θ))⁻¹ := fun {θ} hθ ↦ by
    have hp_lt : (1 + Real.exp (-θ))⁻¹ < 1 / 2 := sig_lt_half hθ
    have hru := finUpperTailCVaR_eq_sInf_rockafellarUryasev (hprob θ)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) concreteTwoOutcomeLoss
    change finUpperTailCVaR (logisticPdfGradientBound.density θ) (1 / 2)
      concreteTwoOutcomeLoss = _
    rw [hru]; refine le_antisymm ?_ ?_
    · refine csInf_le ⟨20, by
        rintro _ ⟨t, rfl⟩
        simp only [Fintype.sum_bool, logisticPdfGradientBound, concreteTwoOutcomeLoss, ↓reduceIte,
          Bool.false_eq_true]
        rcases le_total t 20 with ht | ht
        · have h1 : (1 - (1 + Real.exp (-θ))⁻¹) * (20 - t) + (1 + Real.exp (-θ))⁻¹ * (20 - t) ≤
              (1 - (1 + Real.exp (-θ))⁻¹) * max (20 - t) 0 +
              (1 + Real.exp (-θ))⁻¹ * max (60 - t) 0 := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr (sig_lt_one θ).le))
            (mul_le_mul_of_nonneg_left ((by linarith : 20 - t ≤ 60 - t).trans (le_max_left _ _))
              (sig_pos θ).le)
          have _h2 : (1 - (1 + Real.exp (-θ))⁻¹) * (20 - t) + (1 + Real.exp (-θ))⁻¹ * (20 - t) =
              20 - t := by ring
          linarith
        · have h1 : 0 ≤ (1 - (1 + Real.exp (-θ))⁻¹) * max (20 - t) 0 :=
            mul_nonneg (sub_nonneg.mpr (sig_lt_one θ).le) (le_max_right _ _)
          have h2 : 0 ≤ (1 + Real.exp (-θ))⁻¹ * max (60 - t) 0 :=
            mul_nonneg (sig_pos θ).le (le_max_right _ _)
          linarith⟩ ⟨20, by
          simp only [Fintype.sum_bool, logisticPdfGradientBound, concreteTwoOutcomeLoss,
            ↓reduceIte, Bool.false_eq_true]
          norm_num; ring⟩
    · refine le_csInf ⟨60, 60, by
        simp [logisticPdfGradientBound, concreteTwoOutcomeLoss]; norm_num⟩ ?_
      rintro _ ⟨t, rfl⟩
      simp only [Fintype.sum_bool, logisticPdfGradientBound, concreteTwoOutcomeLoss, ↓reduceIte,
        Bool.false_eq_true]
      rcases le_total t 20 with ht | ht
      · have h1 := mul_le_mul_of_nonneg_left (le_max_left (20 - t) 0)
          (sub_nonneg.mpr (sig_lt_one θ).le)
        have h2 := mul_le_mul_of_nonneg_left (le_max_left (60 - t) 0) (sig_pos θ).le
        linarith
      · have h1 : 0 ≤ (1 - (1 + Real.exp (-θ))⁻¹) * max (20 - t) 0 :=
          mul_nonneg (sub_nonneg.mpr (sig_lt_one θ).le) (le_max_right _ _)
        have h2 := mul_le_mul_of_nonneg_left (le_max_left (60 - t) 0) (sig_pos θ).le
        nlinarith
  intro hdiff; have h0 : HasDerivAt g (deriv g 0) 0 := hdiff.hasDerivAt
  have hright : HasDerivWithinAt g 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const 0 (Set.Ici 0) (60 : ℝ)).congr (fun _ hx ↦ hval_ge hx) (hval_ge le_rfl)
  have hleft : HasDerivWithinAt g 20 (Set.Iio 0) 0 := by
    have hsig0 : HasDerivAt (fun θ ↦ 20 + 80 * (1 + Real.exp (-θ))⁻¹) 20 0 := by
      convert ((hasDerivAt_sig 0).const_mul 80).const_add 20 using 1; simp; norm_num
    exact hsig0.hasDerivWithinAt.congr (fun _ hθ ↦ hval_lt hθ)
      (by rw [hval_ge le_rfl]; simp; norm_num)
  have hL0 : deriv g 0 = 0 :=
    UniqueDiffWithinAt.eq_deriv (Set.Ici 0) (uniqueDiffWithinAt_Ici 0) h0.hasDerivWithinAt hright
  have hL20 : deriv g 0 = 20 :=
    UniqueDiffWithinAt.eq_deriv (Set.Iio 0) (uniqueDiffWithinAt_Iio 0) h0.hasDerivWithinAt hleft
  linarith

end ConcreteWitnesses

end Papers.arxiv_2405_14749

end
