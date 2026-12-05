module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "Stochastic
   Optimization Schemes for Performative Prediction with Nonconvex Loss", arXiv:2405.17922,
   https://arxiv.org/abs/2405.17922. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2405_17922.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Greedy Deployment SGD (SGD-GD) for Nonconvex Performative Prediction

Formalization of the greedy deployment stochastic gradient descent scheme (`SGD-GD`,
`\eqref{algo:sgd1}`), its time-varying Lyapunov one-step recursion (`\eqref{eq:decompose}`,
`\eqref{eq:residual}`), non-asymptotic stationarity convergence under Wasserstein-1 and total
variation sensitivity (Theorem 1, and Corollary 1), and
non-vacuity / non-gradient vector-field witnesses from Qiang Li and Hoi-To Wai, *"Stochastic
Optimization Schemes for Performative Prediction with Nonconvex Loss"* (`arXiv:2405.17922`).

## Main declarations

* `Papers.arxiv_2405_17922.IsSGDGDStep`, `Papers.arxiv_2405_17922.IsSGDGDTrajectory`:
  one-step and filtered-trajectory definitions of the greedy deployment SGD scheme
  $\theta_{t+1} = \theta_t - \gamma_{t+1} \nabla \ell(\theta_t; Z_{t+1})$ with
  $Z_{t+1} \mid \mathcal{F}_t \sim \mathcal{D}(\theta_t)$.
* `Papers.arxiv_2405_17922.integral_one_step_lyapunov_le`: expected one-step time-varying
  Lyapunov inequality bounding
  $\frac{\gamma_{t+1}}{4} \mathbb{E}[\|\nabla J(\theta_t; \theta_t)\|^2]$ via the decoupled-risk
  residual decomposition.
* `Papers.arxiv_2405_17922.sgdgd_convergence_of_lip`,
  `Papers.arxiv_2405_17922.sgdgd_convergence_w1`,
  `Papers.arxiv_2405_17922.sgdgd_convergence_tv`: Theorem 1 (`\label{thm1}`, `\eqref{eq:thm}`) in
  general Lipschitz form and instantiated under **(W1 + W2)** ($\tilde{L} = L_0$) and
  **(C1 + C2)** ($\tilde{L} = 2\ell_{\max}$).
* `Papers.arxiv_2405_17922.sgdgd_const_step_of_lip`,
  `Papers.arxiv_2405_17922.sgdgd_const_step_w1`,
  `Papers.arxiv_2405_17922.sgdgd_const_step_tv`,
  `Papers.arxiv_2405_17922.sgdgd_const_step_deterministic`,
  `Papers.arxiv_2405_17922.sgdgd_arbitrary_sensitivity_regime`: Corollary 1 (`\label{cor1}`,
  `\eqref{eq:bias}`) for constant step size $\gamma = 1/\sqrt{T}$ and randomized stopping
  $\mathsf{T} \sim \mathrm{Unif}\{0, \dots, T - 1\}$, together with its exact-gradient
  $\mathcal{O}(\epsilon^2)$ specialization and arbitrary-$\epsilon$ regime remark.
* `Papers.arxiv_2405_17922.not_exists_potential_asymmetric_jac`,
  `Papers.arxiv_2405_17922.exists_nonconvex_sgdgd_witness`: asymmetric-Jacobian non-gradient
  mean-field example (Remark L226) and non-vacuous smooth nonconvex synthetic witness
  (`\eqref{simu:loss}`).

## Source correspondence

Compiled source `main_noncvx.tex` (`arXiv:2405.17922`):
* Eq. `\eqref{algo:sgd1}`: `IsSGDGDStep`, `IsSGDGDTrajectory`.
* Remark (L226): `not_exists_potential_asymmetric_jac`.
* Eq. `\eqref{eq:decompose}`, `\eqref{eq:residual}`, and Appendix D:
  `integral_one_step_lyapunov_le`.
* Theorem 1 (`\label{thm1}`, `\eqref{eq:thm}`): `sgdgd_convergence_of_lip`,
  `sgdgd_convergence_w1`, `sgdgd_convergence_tv`.
* Corollary 1 (`\label{cor1}`, `\eqref{eq:bias}`) and Remarks (L470, L474):
  `sgdgd_const_step_of_lip`, `sgdgd_const_step_w1`, `sgdgd_const_step_tv`,
  `sgdgd_const_step_deterministic`, `sgdgd_arbitrary_sensitivity_regime`.
* Section 5 (`\eqref{simu:loss}`): `exists_nonconvex_sgdgd_witness`.

## Formalization Notes

None in Section 3 or Appendix D.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2405_17922

/-! ### Greedy Deployment SGD Recursion (`\eqref{algo:sgd1}`) -/

section Algorithm

variable {Ω E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Z]

/-- A single **greedy deployment SGD (`SGD-GD`) step** (`\eqref{algo:sgd1}`) adapted to a
sub-$\sigma$-algebra $m_0$: $\theta_{t+1} = \theta_t - \gamma_{t+1} \nabla \ell(\theta_t; Z_{t+1})$
with $0 \le \gamma_{t+1}$ and $Z_{t+1} \mid m_0 \sim \mathcal{D}(\theta_t)$. -/
@[expose] def IsSGDGDStep (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (D : E → Measure Z) (gradℓ : E → Z → E) (θ_t θ_next : Ω → E)
    (Z_next : Ω → Z) (γ_next : ℝ) : Prop :=
  StronglyMeasurable[m₀] θ_t ∧
    Measurable Z_next ∧
    HasCondLaw m₀ P (fun ω ↦ D (θ_t ω)) Z_next ∧
    0 ≤ γ_next ∧
    ∀ ω : Ω, θ_next ω = θ_t ω - γ_next • gradℓ (θ_t ω) (Z_next ω)

/-- Definitional unfolding of `IsSGDGDStep`. -/
theorem isSGDGDStep_def (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (D : E → Measure Z) (gradℓ : E → Z → E) (θ_t θ_next : Ω → E)
    (Z_next : Ω → Z) (γ_next : ℝ) :
    IsSGDGDStep m₀ P D gradℓ θ_t θ_next Z_next γ_next =
      (StronglyMeasurable[m₀] θ_t ∧
        Measurable Z_next ∧
        HasCondLaw m₀ P (fun ω ↦ D (θ_t ω)) Z_next ∧
        0 ≤ γ_next ∧
        ∀ ω : Ω, θ_next ω = θ_t ω - γ_next • gradℓ (θ_t ω) (Z_next ω)) :=
  rfl

/-- Characterization of `IsSGDGDStep`. -/
@[simp, grind =]
theorem isSGDGDStep_iff {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {D : E → Measure Z} {gradℓ : E → Z → E} {θ_t θ_next : Ω → E}
    {Z_next : Ω → Z} {γ_next : ℝ} :
    IsSGDGDStep m₀ P D gradℓ θ_t θ_next Z_next γ_next ↔
      StronglyMeasurable[m₀] θ_t ∧
        Measurable Z_next ∧
        HasCondLaw m₀ P (fun ω ↦ D (θ_t ω)) Z_next ∧
        0 ≤ γ_next ∧
        ∀ ω : Ω, θ_next ω = θ_t ω - γ_next • gradℓ (θ_t ω) (Z_next ω) :=
  Iff.rfl

/-- A filtered **greedy deployment SGD (`SGD-GD`) trajectory** (`\eqref{algo:sgd1}`) over a
filtration $\{\mathcal{F}_t\}_{t \ge 0}$. -/
@[expose] def IsSGDGDTrajectory [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (D : E → Measure Z) (gradℓ : E → Z → E) (θ : ℕ → Ω → E)
    (Z_rv : ℕ → Ω → Z) (γ : ℕ → ℝ) : Prop :=
  (∀ t : ℕ, StronglyMeasurable[ℱ t] (θ t)) ∧
    ∀ t : ℕ, IsSGDGDStep (ℱ t) P D gradℓ (θ t) (θ (t + 1)) (Z_rv (t + 1)) (γ (t + 1))

/-- Definitional unfolding of `IsSGDGDTrajectory`. -/
theorem isSGDGDTrajectory_def [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (D : E → Measure Z) (gradℓ : E → Z → E) (θ : ℕ → Ω → E)
    (Z_rv : ℕ → Ω → Z) (γ : ℕ → ℝ) :
    IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv γ =
      ((∀ t : ℕ, StronglyMeasurable[ℱ t] (θ t)) ∧
        ∀ t : ℕ, IsSGDGDStep (ℱ t) P D gradℓ (θ t) (θ (t + 1)) (Z_rv (t + 1)) (γ (t + 1))) :=
  rfl

/-- Characterization of `IsSGDGDTrajectory`. -/
@[simp, grind =]
theorem isSGDGDTrajectory_iff [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {D : E → Measure Z} {gradℓ : E → Z → E} {θ : ℕ → Ω → E}
    {Z_rv : ℕ → Ω → Z} {γ : ℕ → ℝ} :
    IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv γ ↔
      (∀ t : ℕ, StronglyMeasurable[ℱ t] (θ t)) ∧
        ∀ t : ℕ, IsSGDGDStep (ℱ t) P D gradℓ (θ t) (θ (t + 1)) (Z_rv (t + 1)) (γ (t + 1)) :=
  Iff.rfl

end Algorithm

/-! ### One-Step Time-Varying Lyapunov Recursion (`\eqref{eq:decompose}`, `\eqref{eq:residual}`) -/

section OneStepLyapunov

variable {Ω E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

omit [CompleteSpace E] in
private lemma integrable_decoupledGrad_sq {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    {θ_t : Ω → E} (hθ_meas : StronglyMeasurable[m₀] θ_t)
    (hJ_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω)) P) :
    Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2) P := by
  let Dκ : Kernel E Z := ⟨D, hD_meas⟩
  have hDκ_markov : IsMarkovKernel Dκ := ⟨fun _ ↦ inferInstance⟩
  have hgradJ_sm : StronglyMeasurable[m₀] (fun ω ↦ decoupledGrad D gradℓ (θ_t ω) (θ_t ω)) :=
    (hgrad_sm.integral_kernel_prod_right (κ := Dκ)).comp_measurable hθ_meas.measurable
  refine ((hJ_int.sub (integrable_const lStar)).const_mul (2 * L)).mono'
    ((hgradJ_sm.norm.pow 2).mono hm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_decoupledGrad_sq_le_two_mul_sub_lStar hA1 hA2 (hℓ_int (θ_t ω))

private lemma memLp_step_grad {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    {θ_t : Ω → E} {Z_next : Ω → Z}
    (hθ_meas : StronglyMeasurable[m₀] θ_t) (hZ_meas : Measurable Z_next)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ_t ω)) Z_next)
    (hJ_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω)) P) :
    MemLp (fun ω ↦ gradℓ (θ_t ω) (Z_next ω)) 2 P := by
  have hgradJ_sq_int := integrable_decoupledGrad_sq hm hD_meas hA1 hA2 hgrad_sm hℓ_int hθ_meas
    hJ_int
  have hbound_le : ∀ᵐ ω ∂P,
      ∫ z, ‖gradℓ (θ_t ω) z‖ ^ 2 ∂(D (θ_t ω)) ≤
        σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 :=
    Eventually.of_forall fun ω ↦ integral_norm_grad_sq_le hA2 (θ_t ω) (θ_t ω)
  have hbound_int :
      Integrable (fun ω ↦ σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2)
        P :=
    (integrable_const _).add (hgradJ_sq_int.const_mul _)
  exact memLp_grad_of_condLaw hm hD_meas hθ_meas.measurable hZ_meas hZ_law hgrad_sm
    (fun x ↦ (hA2.2.2 x x).1) hbound_int hbound_le

private lemma integral_norm_step_grad_le {m₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    {θ_t : Ω → E} {Z_next : Ω → Z}
    (hθ_meas : StronglyMeasurable[m₀] θ_t) (hZ_meas : Measurable Z_next)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ_t ω)) Z_next)
    (hJ_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω)) P) :
    ∫ ω, ‖gradℓ (θ_t ω) (Z_next ω)‖ ∂P ≤
      σ₀ + Real.sqrt (1 + σ₁ ^ 2) *
        Real.sqrt (∫ ω, ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 ∂P) := by
  have hgradJ_sq_int := integrable_decoupledGrad_sq hm hD_meas hA1 hA2 hgrad_sm hℓ_int hθ_meas
    hJ_int
  have hg_mem := memLp_step_grad hm hD_meas hA1 hA2 hgrad_sm hℓ_int hθ_meas hZ_meas hZ_law hJ_int
  have hg_norm_int : Integrable (fun ω ↦ ‖gradℓ (θ_t ω) (Z_next ω)‖) P :=
    hg_mem.norm.integrable one_le_two
  have hg_sq_int : Integrable (fun ω ↦ ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2) P :=
    hg_mem.integrable_norm_pow (by norm_num)
  let c : ℝ := ∫ ω, ‖gradℓ (θ_t ω) (Z_next ω)‖ ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun _ ↦ norm_nonneg _
  have hc_sq : c ^ 2 ≤ ∫ ω, ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 ∂P := by
    have hvar : 0 ≤ ∫ ω, (‖gradℓ (θ_t ω) (Z_next ω)‖ - c) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (‖gradℓ (θ_t ω) (Z_next ω)‖ - c) ^ 2) =
        fun ω ↦ (‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 - 2 * c * ‖gradℓ (θ_t ω) (Z_next ω)‖) + c ^ 2 := by
      ext ω; ring
    have hsub_int :
        Integrable (fun ω ↦ ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 - 2 * c * ‖gradℓ (θ_t ω) (Z_next ω)‖)
          P :=
      hg_sq_int.sub (hg_norm_int.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hg_sq_int (hg_norm_int.const_mul (2 * c)), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hvar
    linarith
  have hbound_le : ∀ᵐ ω ∂P,
      ∫ z, ‖gradℓ (θ_t ω) z‖ ^ 2 ∂(D (θ_t ω)) ≤
        σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 :=
    Eventually.of_forall fun ω ↦ integral_norm_grad_sq_le hA2 (θ_t ω) (θ_t ω)
  have hbound_int :
      Integrable (fun ω ↦ σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2)
        P :=
    (integrable_const _).add (hgradJ_sq_int.const_mul _)
  have hdis := condExp_norm_sq_disintegrate hm hD_meas hθ_meas.measurable hZ_meas hZ_law hgrad_sm
    (fun x ↦ (hA2.2.2 x x).1) hbound_int hbound_le
  have hsq_le : ∫ ω, ‖gradℓ (θ_t ω) (Z_next ω)‖ ^ 2 ∂P ≤
      σ₀ ^ 2 + (1 + σ₁ ^ 2) * ∫ ω, ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 ∂P := by
    rw [← integral_condExp hm, integral_congr_ae hdis]
    refine (integral_mono_ae (integrable_condExp.congr hdis) hbound_int hbound_le).trans_eq ?_
    rw [integral_add (integrable_const _) (hgradJ_sq_int.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
  let G2 : ℝ := ∫ ω, ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 ∂P
  have hG2_nn : 0 ≤ G2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hs1_nn : 0 ≤ 1 + σ₁ ^ 2 := by positivity
  let rhs : ℝ := σ₀ + Real.sqrt (1 + σ₁ ^ 2) * Real.sqrt G2
  have hrhs_nn : 0 ≤ rhs := add_nonneg hA2.1 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hrhs_sq : σ₀ ^ 2 + (1 + σ₁ ^ 2) * G2 ≤ rhs ^ 2 := by
    have h1 : (Real.sqrt (1 + σ₁ ^ 2) * Real.sqrt G2) ^ 2 = (1 + σ₁ ^ 2) * G2 := by
      rw [mul_pow, Real.sq_sqrt hs1_nn, Real.sq_sqrt hG2_nn]
    have h2 : 0 ≤ 2 * σ₀ * (Real.sqrt (1 + σ₁ ^ 2) * Real.sqrt G2) :=
      mul_nonneg (mul_nonneg zero_le_two hA2.1)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    dsimp only [rhs]; nlinarith
  nlinarith [hc_sq.trans (hsq_le.trans hrhs_sq)]

private lemma integrable_decoupledRisk_cross {m₀ m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm₀ : m₀ ≤ mΩ) (hm₁ : m₁ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ L_tilde ε γ_next : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    (hLipJ : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    {θ_t θ_next : Ω → E} {Z_next : Ω → Z}
    (hθ₁_meas : StronglyMeasurable[m₁] θ_next)
    (hstep : IsSGDGDStep m₀ P D gradℓ θ_t θ_next Z_next γ_next)
    (hJt_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω)) P)
    (hJnext_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_next ω)) P) :
    Integrable (fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_t ω)) P := by
  rcases hstep with ⟨hθ_meas, hZ_meas, hZ_law, hγ_nn, hupd⟩
  let Dκ : Kernel E Z := ⟨D, hD_meas⟩
  have hDκ_markov : IsMarkovKernel Dκ := ⟨fun _ ↦ inferInstance⟩
  have hcross_sm : StronglyMeasurable (fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_t ω)) := by
    have hℓ'_sm : StronglyMeasurable (Function.uncurry (fun (p : E × E) (z : Z) ↦ ℓ p.1 z)) :=
      hℓ_sm.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
    let Dκ' : Kernel (E × E) Z := Dκ.comap Prod.snd measurable_snd
    have hk : StronglyMeasurable (fun p : E × E ↦ ∫ z, ℓ p.1 z ∂(D p.2)) :=
      hℓ'_sm.integral_kernel_prod_right (κ := Dκ')
    exact hk.comp_measurable ((hθ₁_meas.mono hm₁).measurable.prodMk
      (hθ_meas.mono hm₀).measurable)
  have hg_norm_int : Integrable (fun ω ↦ ‖gradℓ (θ_t ω) (Z_next ω)‖) P :=
    (memLp_step_grad hm₀ hD_meas hA1 hA2 hgrad_sm hℓ_int hθ_meas hZ_meas hZ_law
      hJt_int).norm.integrable one_le_two
  refine (hJnext_int.norm.add (hg_norm_int.const_mul (L_tilde * ε * γ_next))).mono'
    hcross_sm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hdiff := hLipJ (θ_next ω) (θ_next ω) (θ_t ω)
  rw [hupd ω, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ_nn, ← hupd ω]
    at hdiff
  have habs := abs_sub_abs_le_abs_sub (decoupledRisk D ℓ (θ_next ω) (θ_t ω))
    (decoupledRisk D ℓ (θ_next ω) (θ_next ω))
  rw [abs_sub_comm] at habs
  have hprod : L_tilde * ε * (γ_next * ‖gradℓ (θ_t ω) (Z_next ω)‖) =
      L_tilde * ε * γ_next * ‖gradℓ (θ_t ω) (Z_next ω)‖ := by ring
  linarith

/-- **One-step time-varying Lyapunov inequality** (`\eqref{eq:decompose}`, `\eqref{eq:residual}`,
and Appendix D): under A1, A2, $L(1 + \sigma_1^2)\gamma_{t+1} \le 1$, and decoupled-risk
sensitivity $|J(\theta; \theta_1) - J(\theta; \theta_2)| \le \tilde{L}\epsilon
\|\theta_1 - \theta_2\|$, one `SGD-GD` step satisfies
$$
\frac{\gamma_{t+1}}{4}\,\mathbb{E}[\|\nabla J(\theta_t; \theta_t)\|^2]
\le \mathbb{E}[J(\theta_t; \theta_t)] - \mathbb{E}[J(\theta_{t+1}; \theta_{t+1})]
+ \gamma_{t+1}\tilde{L}\epsilon\bigl(\sigma_0 + (1 + \sigma_1^2)\tilde{L}\epsilon\bigr)
+ \frac{L}{2}\sigma_0^2\gamma_{t+1}^2.
$$ -/
theorem integral_one_step_lyapunov_le {m₀ m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm₀ : m₀ ≤ mΩ) (hm₁ : m₁ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ L_tilde ε γ_next : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    (hγ_le : L * (1 + σ₁ ^ 2) * γ_next ≤ 1)
    (hL_tilde : 0 ≤ L_tilde) (hε : 0 ≤ ε)
    (hLipJ : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    {θ_t θ_next : Ω → E} {Z_next : Ω → Z}
    (hθ₁_meas : StronglyMeasurable[m₁] θ_next)
    (hstep : IsSGDGDStep m₀ P D gradℓ θ_t θ_next Z_next γ_next)
    (hJt_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω)) P)
    (hJnext_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_next ω)) P) :
    (γ_next / 4) * ∫ ω, ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 ∂P ≤
      (∫ ω, decoupledRisk D ℓ (θ_t ω) (θ_t ω) ∂P -
        ∫ ω, decoupledRisk D ℓ (θ_next ω) (θ_next ω) ∂P) +
        γ_next * L_tilde * ε * (σ₀ + (1 + σ₁ ^ 2) * L_tilde * ε) +
        (L / 2) * σ₀ ^ 2 * γ_next ^ 2 := by
  have hstep_copy := hstep
  rcases hstep with ⟨hθ_meas, hZ_meas, hZ_law, hγ_nn, hupd⟩
  have hcross_int := integrable_decoupledRisk_cross hm₀ hm₁ hD_meas hA1 hA2 hℓ_sm hgrad_sm
    hℓ_int hLipJ hθ₁_meas hstep_copy hJt_int hJnext_int
  have hgradJ_sq_int := integrable_decoupledGrad_sq hm₀ hD_meas hA1 hA2 hgrad_sm hℓ_int hθ_meas
    hJt_int
  have hcond := condExp_one_step_descent hm₀ hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int hγ_nn hγ_le
    hθ_meas hZ_meas hZ_law hupd hJt_int hcross_int
  have hint1 : ∫ ω, (γ_next / 2) * ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 ∂P ≤
      ∫ ω, (decoupledRisk D ℓ (θ_t ω) (θ_t ω) -
        P[fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_t ω) | m₀] ω +
        (L / 2) * σ₀ ^ 2 * γ_next ^ 2) ∂P := by
    refine integral_mono_ae (hgradJ_sq_int.const_mul _)
      ((hJt_int.sub integrable_condExp).add (integrable_const _)) ?_
    filter_upwards [hcond] with ω hω
    simpa only [Pi.add_apply, Pi.sub_apply] using hω
  rw [integral_const_mul] at hint1
  have hrhs_eq :
      ∫ ω, (decoupledRisk D ℓ (θ_t ω) (θ_t ω) -
        P[fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_t ω) | m₀] ω +
        (L / 2) * σ₀ ^ 2 * γ_next ^ 2) ∂P =
      ∫ ω, decoupledRisk D ℓ (θ_t ω) (θ_t ω) ∂P -
        ∫ ω, decoupledRisk D ℓ (θ_next ω) (θ_t ω) ∂P +
        (L / 2) * σ₀ ^ 2 * γ_next ^ 2 := by
    have hsub_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_t ω) (θ_t ω) -
        P[fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_t ω) | m₀] ω) P :=
      hJt_int.sub integrable_condExp
    rw [integral_add hsub_int (integrable_const _),
      integral_sub hJt_int integrable_condExp, integral_condExp hm₀, integral_const,
      probReal_univ, one_smul]
  rw [hrhs_eq] at hint1
  have hg_norm_int : Integrable (fun ω ↦ ‖gradℓ (θ_t ω) (Z_next ω)‖) P :=
    (memLp_step_grad hm₀ hD_meas hA1 hA2 hgrad_sm hℓ_int hθ_meas hZ_meas hZ_law
      hJt_int).norm.integrable one_le_two
  have hres_le :
      ∫ ω, decoupledRisk D ℓ (θ_next ω) (θ_next ω) ∂P -
        ∫ ω, decoupledRisk D ℓ (θ_next ω) (θ_t ω) ∂P ≤
      γ_next * L_tilde * ε * ∫ ω, ‖gradℓ (θ_t ω) (Z_next ω)‖ ∂P := by
    rw [← integral_sub hJnext_int hcross_int]
    refine (integral_mono (hJnext_int.sub hcross_int)
      (hg_norm_int.const_mul (γ_next * L_tilde * ε)) fun ω ↦ ?_).trans_eq ?_
    · simp only [Pi.sub_apply]
      have h1 := (le_abs_self _).trans (hLipJ (θ_next ω) (θ_next ω) (θ_t ω))
      rw [hupd ω, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hγ_nn, ← hupd ω]
        at h1
      calc
        decoupledRisk D ℓ (θ_next ω) (θ_next ω) - decoupledRisk D ℓ (θ_next ω) (θ_t ω)
            ≤ L_tilde * ε * (γ_next * ‖gradℓ (θ_t ω) (Z_next ω)‖) := h1
        _ = γ_next * L_tilde * ε * ‖gradℓ (θ_t ω) (Z_next ω)‖ := by ring
    · rw [integral_const_mul]
  have hgnorm_le := integral_norm_step_grad_le hm₀ hD_meas hA1 hA2 hgrad_sm hℓ_int hθ_meas
    hZ_meas hZ_law hJt_int
  let G2 : ℝ := ∫ ω, ‖decoupledGrad D gradℓ (θ_t ω) (θ_t ω)‖ ^ 2 ∂P
  have hG2_nn : 0 ≤ G2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hs1_nn : 0 ≤ 1 + σ₁ ^ 2 := by positivity
  have hyoung :
      L_tilde * ε * (Real.sqrt (1 + σ₁ ^ 2) * Real.sqrt G2) ≤
        (1 + σ₁ ^ 2) * (L_tilde * ε) ^ 2 + (1 / 4) * G2 := by
    have hsq : 0 ≤ (L_tilde * ε * Real.sqrt (1 + σ₁ ^ 2) - (1 / 2) * Real.sqrt G2) ^ 2 :=
      sq_nonneg _
    have h_s1 : Real.sqrt (1 + σ₁ ^ 2) ^ 2 = 1 + σ₁ ^ 2 := Real.sq_sqrt hs1_nn
    have h_g2 : Real.sqrt G2 ^ 2 = G2 := Real.sq_sqrt hG2_nn
    nlinarith
  have hcoef_nn : 0 ≤ γ_next * L_tilde * ε := mul_nonneg (mul_nonneg hγ_nn hL_tilde) hε
  have hmul_gnorm :
      γ_next * L_tilde * ε * ∫ ω, ‖gradℓ (θ_t ω) (Z_next ω)‖ ∂P ≤
        γ_next * L_tilde * ε * (σ₀ + (1 + σ₁ ^ 2) * L_tilde * ε) + (γ_next / 4) * G2 := by
    have h1 := mul_le_mul_of_nonneg_left hgnorm_le hcoef_nn
    have h2 := mul_le_mul_of_nonneg_left hyoung hγ_nn
    nlinarith
  change (γ_next / 2) * G2 ≤
    ∫ ω, decoupledRisk D ℓ (θ_t ω) (θ_t ω) ∂P -
      ∫ ω, decoupledRisk D ℓ (θ_next ω) (θ_t ω) ∂P +
      (L / 2) * σ₀ ^ 2 * γ_next ^ 2 at hint1
  linarith

end OneStepLyapunov

/-! ### Theorem 1 (`\label{thm1}`, `\eqref{eq:thm}`) -/

section Theorem1

variable {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

/-- **Theorem 1 (general Lipschitz form, `\eqref{eq:thm}`)**: under A1, A2,
step-size bound $L(1 + \sigma_1^2)\gamma_{t+1} \le 1$, and decoupled-risk sensitivity
$|J(\theta; \theta_1) - J(\theta; \theta_2)| \le \tilde{L}\epsilon \|\theta_1 - \theta_2\|$,
for any horizon $T$ and $\Delta_0 := \mathbb{E}[J(\theta_0; \theta_0)] - \ell^\star$,
$$
\sum_{t=0}^{T-1} \frac{\gamma_{t+1}}{4}\,\mathbb{E}[\|\nabla J(\theta_t; \theta_t)\|^2]
\le \Delta_0 + \tilde{L}\epsilon\bigl(\sigma_0 + (1 + \sigma_1^2)\tilde{L}\epsilon\bigr)
\sum_{t=0}^{T-1} \gamma_{t+1} + \frac{L}{2}\sigma_0^2 \sum_{t=0}^{T-1} \gamma_{t+1}^2.
$$ -/
theorem sgdgd_convergence_of_lip {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ L_tilde ε : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    (hL_tilde : 0 ≤ L_tilde) (hε : 0 ≤ ε)
    (hLipJ : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    {θ : ℕ → Ω → E} {Z_rv : ℕ → Ω → Z} {γ : ℕ → ℝ}
    (htraj : IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv γ)
    (hγ_le : ∀ t : ℕ, L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1)
    (hJ_int : ∀ t : ℕ, Integrable (fun ω ↦ decoupledRisk D ℓ (θ t ω) (θ t ω)) P)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (γ (t + 1) / 4) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) +
        L_tilde * ε * (σ₀ + (1 + σ₁ ^ 2) * L_tilde * ε) * (∑ t ∈ Finset.range T, γ (t + 1)) +
        (L / 2) * σ₀ ^ 2 * (∑ t ∈ Finset.range T, (γ (t + 1)) ^ 2) := by
  let J_exp : ℕ → ℝ := fun t ↦ ∫ ω, decoupledRisk D ℓ (θ t ω) (θ t ω) ∂P
  let B : ℝ := L_tilde * ε * (σ₀ + (1 + σ₁ ^ 2) * L_tilde * ε)
  have hstep_sum :
      ∑ t ∈ Finset.range T,
        (γ (t + 1) / 4) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      ∑ t ∈ Finset.range T,
        ((J_exp t - J_exp (t + 1)) + B * γ (t + 1) + (L / 2) * σ₀ ^ 2 * (γ (t + 1)) ^ 2) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have h1 := integral_one_step_lyapunov_le (ℱ.le t) (ℱ.le (t + 1)) hD_meas hA1 hA2
      hℓ_sm hgrad_sm hℓ_int (hγ_le t) hL_tilde hε hLipJ (htraj.1 (t + 1)) (htraj.2 t)
      (hJ_int t) (hJ_int (t + 1))
    dsimp only [J_exp, B]; linarith
  have htele :
      ∑ t ∈ Finset.range T,
        ((J_exp t - J_exp (t + 1)) + B * γ (t + 1) + (L / 2) * σ₀ ^ 2 * (γ (t + 1)) ^ 2) =
      (J_exp 0 - J_exp T) + B * (∑ t ∈ Finset.range T, γ (t + 1)) +
        (L / 2) * σ₀ ^ 2 * (∑ t ∈ Finset.range T, (γ (t + 1)) ^ 2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_range_sub' J_exp T, Finset.mul_sum]
  have hJT_ge : lStar ≤ J_exp T := by
    have hpw : ∀ ω : Ω, lStar ≤ decoupledRisk D ℓ (θ T ω) (θ T ω) := fun ω ↦ by
      have hm := integral_mono (integrable_const lStar) (hℓ_int (θ T ω))
        (fun z ↦ hA1.2 (θ T ω) z)
      simpa only [integral_const, probReal_univ, one_smul, decoupledRisk_def] using hm
    have hm := integral_mono (integrable_const lStar) (hJ_int T) hpw
    simpa only [integral_const, probReal_univ, one_smul, J_exp] using hm
  dsimp only [J_exp, B] at hstep_sum htele hJT_ge
  linarith

/-- **Theorem 1 under Wasserstein-1 sensitivity and Lipschitz loss (`\label{thm1}`, W1 + W2)**:
specialization of `sgdgd_convergence_of_lip` with $\tilde{L} = L_0$ via Lemma 2. -/
theorem sgdgd_convergence_w1
    [PseudoMetricSpace Z] [OpensMeasurableSpace Z]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ ε L₀ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hW1 : Performative.IsEpsilonSensitive D ε)
    (hW2 : HasLipschitzLossInData ℓ L₀)
    (hMom : ∀ θ : E, TauCeti.HasFiniteMoment 1 (D θ))
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {θ : ℕ → Ω → E} {Z_rv : ℕ → Ω → Z} {γ : ℕ → ℝ}
    (htraj : IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv γ)
    (hγ_le : ∀ t : ℕ, L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1)
    (hJ_int : ∀ t : ℕ, Integrable (fun ω ↦ decoupledRisk D ℓ (θ t ω) (θ t ω)) P)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (γ (t + 1) / 4) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) +
        L₀ * ε * (σ₀ + (1 + σ₁ ^ 2) * L₀ * ε) * (∑ t ∈ Finset.range T, γ (t + 1)) +
        (L / 2) * σ₀ ^ 2 * (∑ t ∈ Finset.range T, (γ (t + 1)) ^ 2) := by
  have hℓ_int : ∀ θ₀ : E, Integrable (ℓ θ₀) (D θ₀) := fun θ₀ ↦ by
    let K : ℝ≥0 := ⟨L₀, hW2.1⟩
    refine (hMom θ₀).integrable_of_lipschitzWith (K := K)
      (LipschitzWith.of_dist_le_mul fun z z' ↦ ?_)
    dsimp only [K]; rw [Real.dist_eq]; exact hW2.2 θ₀ z z'
  exact sgdgd_convergence_of_lip hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int hW2.1 hW1.nonneg
    (abs_decoupledRisk_sub_le_of_w1 hW1 hW2 hMom hd) htraj hγ_le hJ_int T

/-- **Theorem 1 under TV sensitivity and bounded loss (`\label{thm1}`, C1 + C2)**:
specialization of `sgdgd_convergence_of_lip` with $\tilde{L} = 2 \ell_{\max}$ via Lemma 3. -/
theorem sgdgd_convergence_tv
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ ε lMax : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hC1 : IsTVSensitive D ε)
    (hC2 : HasBoundedLoss ℓ lMax)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {θ : ℕ → Ω → E} {Z_rv : ℕ → Ω → Z} {γ : ℕ → ℝ}
    (htraj : IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv γ)
    (hγ_le : ∀ t : ℕ, L * (1 + σ₁ ^ 2) * γ (t + 1) ≤ 1)
    (hJ_int : ∀ t : ℕ, Integrable (fun ω ↦ decoupledRisk D ℓ (θ t ω) (θ t ω)) P)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        (γ (t + 1) / 4) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) +
        (2 * lMax) * ε * (σ₀ + (1 + σ₁ ^ 2) * (2 * lMax) * ε) *
          (∑ t ∈ Finset.range T, γ (t + 1)) +
        (L / 2) * σ₀ ^ 2 * (∑ t ∈ Finset.range T, (γ (t + 1)) ^ 2) := by
  have hℓ_meas : ∀ θ₀ : E, Measurable (ℓ θ₀) := fun θ₀ ↦
    hℓ_sm.measurable.comp (measurable_const.prodMk measurable_id)
  have hℓ_int : ∀ θ₀ : E, Integrable (ℓ θ₀) (D θ₀) := fun θ₀ ↦
    Integrable.of_bound (hℓ_meas θ₀).aestronglyMeasurable lMax
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC2.2 θ₀ z)
  exact sgdgd_convergence_of_lip hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int
    (mul_nonneg zero_le_two hC2.1) hC1.1
    (fun θ₀ θ₁ θ₂ ↦ abs_decoupledRisk_sub_le_of_tv hC1 hC2 (hℓ_meas θ₀) θ₁ θ₂)
    htraj hγ_le hJ_int T

end Theorem1

/-! ### Corollary 1 (`\label{cor1}`, `\eqref{eq:bias}`) and Sensitivity Remarks -/

section Corollary1

variable {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]

private lemma step_bound_of_horizon_ge {L σ₁ : ℝ} {T : ℕ}
    (hL : 0 ≤ L) (hT : 1 ≤ T) (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 ≤ (T : ℝ)) :
    L * (1 + σ₁ ^ 2) * (1 / Real.sqrt T) ≤ 1 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hprod_nn : 0 ≤ L * (1 + σ₁ ^ 2) := mul_nonneg hL (by positivity)
  have hsq : (L * (1 + σ₁ ^ 2)) ^ 2 ≤ (T : ℝ) := by
    calc
      (L * (1 + σ₁ ^ 2)) ^ 2 = L ^ 2 * (1 + σ₁ ^ 2) ^ 2 := by ring
      _ ≤ (T : ℝ) := hT_large
  have hle_sqrt : L * (1 + σ₁ ^ 2) ≤ Real.sqrt T := Real.le_sqrt_of_sq_le hsq
  calc
    L * (1 + σ₁ ^ 2) * (1 / Real.sqrt T) = (L * (1 + σ₁ ^ 2)) / Real.sqrt T := by ring
    _ ≤ Real.sqrt T / Real.sqrt T := div_le_div_of_nonneg_right hle_sqrt hsqrt_pos.le
    _ = 1 := div_self hsqrt_pos.ne'

/-- **Corollary 1 (general Lipschitz form, `\eqref{eq:bias}`)**: for horizon
$T \ge \max\{1, L^2(1 + \sigma_1^2)^2\}$, constant step size $\gamma_t = 1/\sqrt{T}$, and an
independent uniform stopping index $\mathsf{T} \sim \mathrm{Unif}\{0, \dots, T - 1\}$,
$$
\mathbb{E}\bigl[\|\nabla J(\theta_{\mathsf{T}}; \theta_{\mathsf{T}})\|^2\bigr]
\le \frac{4(\Delta_0 + \tfrac{L}{2}\sigma_0^2)}{\sqrt{T}}
+ 4\tilde{L}\epsilon\bigl(\sigma_0 + (1 + \sigma_1^2)\tilde{L}\epsilon\bigr).
$$ -/
theorem sgdgd_const_step_of_lip {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ L_tilde ε : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    (hL_tilde : 0 ≤ L_tilde) (hε : 0 ≤ ε)
    (hLipJ : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    {T : ℕ} {θ : ℕ → Ω → E} {Z_rv : ℕ → Ω → Z}
    (htraj : IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv (fun _ ↦ 1 / Real.sqrt T))
    (hJ_int : ∀ t : ℕ, Integrable (fun ω ↦ decoupledRisk D ℓ (θ t ω) (θ t ω)) P)
    (hT : 1 ≤ T) (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 ≤ (T : ℝ)) :
    ∫ p : Ω × Fin T,
        ‖decoupledGrad D gradℓ (θ p.2.val p.1) (θ p.2.val p.1)‖ ^ 2
        ∂(P.prod (uniformFinMeasure T hT)) ≤
      4 * (((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) + (L / 2) * σ₀ ^ 2) /
          Real.sqrt T +
        4 * L_tilde * ε * (σ₀ + (1 + σ₁ ^ 2) * L_tilde * ε) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure (D (θ 0 ω₀))
  have hL_nn : 0 ≤ L := (hA1.1 z₀).nonneg
  have hγ_le : ∀ t : ℕ, L * (1 + σ₁ ^ 2) * (1 / Real.sqrt T) ≤ 1 := fun _ ↦
    step_bound_of_horizon_ge hL_nn hT hT_large
  have hthm := sgdgd_convergence_of_lip hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int hL_tilde hε
    hLipJ htraj hγ_le hJ_int T
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsum_gamma : ∑ _ ∈ Finset.range T, (1 / Real.sqrt T) = Real.sqrt T := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div,
      div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hT_pos.le]
  have hsum_gamma_sq : ∑ _ ∈ Finset.range T, (1 / Real.sqrt T) ^ 2 = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div_pow,
      Real.sq_sqrt hT_pos.le, mul_one_div, div_self hT_pos.ne']
  rw [hsum_gamma, hsum_gamma_sq, ← Finset.mul_sum] at hthm
  have hgradJ_int : ∀ t < T,
      Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2) P := fun t _ ↦
    integrable_decoupledGrad_sq (ℱ.le t) hD_meas hA1 hA2 hgrad_sm hℓ_int (htraj.1 t) (hJ_int t)
  rw [integral_prod_uniformFinMeasure hT hgradJ_int]
  have hscale : 0 ≤ 4 / Real.sqrt T := div_nonneg (by norm_num) hsqrt_pos.le
  have hmul := mul_le_mul_of_nonneg_left hthm hscale
  have hlhs_eq :
      (4 / Real.sqrt T) *
        ((1 / Real.sqrt T / 4) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P := by
    have h4 : (4 / Real.sqrt T) * (1 / Real.sqrt T / 4) = (T : ℝ)⁻¹ := by
      calc
        (4 / Real.sqrt T) * (1 / Real.sqrt T / 4) = (Real.sqrt T * Real.sqrt T)⁻¹ := by
          field_simp [hsqrt_pos.ne']
        _ = (T : ℝ)⁻¹ := by rw [Real.mul_self_sqrt hT_pos.le]
    rw [← mul_assoc, h4]
  have hrhs_eq :
      (4 / Real.sqrt T) *
        (((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) +
          L_tilde * ε * (σ₀ + (1 + σ₁ ^ 2) * L_tilde * ε) * Real.sqrt T +
          (L / 2) * σ₀ ^ 2 * 1) =
      4 * (((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) + (L / 2) * σ₀ ^ 2) /
          Real.sqrt T +
        4 * L_tilde * ε * (σ₀ + (1 + σ₁ ^ 2) * L_tilde * ε) := by
    field_simp [hsqrt_pos.ne']; ring
  linarith

/-- **Corollary 1 under Wasserstein-1 sensitivity and Lipschitz loss (`\label{cor1}`, W1 + W2)**:
specialization of `sgdgd_const_step_of_lip` with $\tilde{L} = L_0$. -/
theorem sgdgd_const_step_w1
    [PseudoMetricSpace Z] [OpensMeasurableSpace Z]
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ ε L₀ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hW1 : Performative.IsEpsilonSensitive D ε)
    (hW2 : HasLipschitzLossInData ℓ L₀)
    (hMom : ∀ θ : E, TauCeti.HasFiniteMoment 1 (D θ))
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {T : ℕ} {θ : ℕ → Ω → E} {Z_rv : ℕ → Ω → Z}
    (htraj : IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv (fun _ ↦ 1 / Real.sqrt T))
    (hJ_int : ∀ t : ℕ, Integrable (fun ω ↦ decoupledRisk D ℓ (θ t ω) (θ t ω)) P)
    (hT : 1 ≤ T) (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 ≤ (T : ℝ)) :
    ∫ p : Ω × Fin T,
        ‖decoupledGrad D gradℓ (θ p.2.val p.1) (θ p.2.val p.1)‖ ^ 2
        ∂(P.prod (uniformFinMeasure T hT)) ≤
      4 * (((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) + (L / 2) * σ₀ ^ 2) /
          Real.sqrt T +
        4 * L₀ * ε * (σ₀ + (1 + σ₁ ^ 2) * L₀ * ε) := by
  have hℓ_int : ∀ θ₀ : E, Integrable (ℓ θ₀) (D θ₀) := fun θ₀ ↦ by
    let K : ℝ≥0 := ⟨L₀, hW2.1⟩
    refine (hMom θ₀).integrable_of_lipschitzWith (K := K)
      (LipschitzWith.of_dist_le_mul fun z z' ↦ ?_)
    dsimp only [K]; rw [Real.dist_eq]; exact hW2.2 θ₀ z z'
  exact sgdgd_const_step_of_lip hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int hW2.1 hW1.nonneg
    (abs_decoupledRisk_sub_le_of_w1 hW1 hW2 hMom hd) htraj hJ_int hT hT_large

/-- **Corollary 1 under TV sensitivity and bounded loss (`\label{cor1}`, C1 + C2)**:
specialization of `sgdgd_const_step_of_lip` with $\tilde{L} = 2\ell_{\max}$. -/
theorem sgdgd_const_step_tv
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ ε lMax : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hC1 : IsTVSensitive D ε)
    (hC2 : HasBoundedLoss ℓ lMax)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {T : ℕ} {θ : ℕ → Ω → E} {Z_rv : ℕ → Ω → Z}
    (htraj : IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv (fun _ ↦ 1 / Real.sqrt T))
    (hJ_int : ∀ t : ℕ, Integrable (fun ω ↦ decoupledRisk D ℓ (θ t ω) (θ t ω)) P)
    (hT : 1 ≤ T) (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 ≤ (T : ℝ)) :
    ∫ p : Ω × Fin T,
        ‖decoupledGrad D gradℓ (θ p.2.val p.1) (θ p.2.val p.1)‖ ^ 2
        ∂(P.prod (uniformFinMeasure T hT)) ≤
      4 * (((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) + (L / 2) * σ₀ ^ 2) /
          Real.sqrt T +
        4 * (2 * lMax) * ε * (σ₀ + (1 + σ₁ ^ 2) * (2 * lMax) * ε) := by
  have hℓ_meas : ∀ θ₀ : E, Measurable (ℓ θ₀) := fun θ₀ ↦
    hℓ_sm.measurable.comp (measurable_const.prodMk measurable_id)
  have hℓ_int : ∀ θ₀ : E, Integrable (ℓ θ₀) (D θ₀) := fun θ₀ ↦
    Integrable.of_bound (hℓ_meas θ₀).aestronglyMeasurable lMax
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC2.2 θ₀ z)
  exact sgdgd_const_step_of_lip hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int
    (mul_nonneg zero_le_two hC2.1) hC1.1
    (fun θ₀ θ₁ θ₂ ↦ abs_decoupledRisk_sub_le_of_tv hC1 hC2 (hℓ_meas θ₀) θ₁ θ₂)
    htraj hJ_int hT hT_large

/-- **Deterministic/exact-gradient specialization (Remark L470)**: when $\sigma_0 = 0$ and
$\sigma_1 = 0$, the asymptotic bias improves from $\mathcal{O}(\epsilon)$ to
$4(\tilde{L}\epsilon)^2 = \mathcal{O}(\epsilon^2)$. -/
theorem sgdgd_const_step_deterministic {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar L_tilde ε : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ 0 0)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    (hL_tilde : 0 ≤ L_tilde) (hε : 0 ≤ ε)
    (hLipJ : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    {T : ℕ} {θ : ℕ → Ω → E} {Z_rv : ℕ → Ω → Z}
    (htraj : IsSGDGDTrajectory ℱ P D gradℓ θ Z_rv (fun _ ↦ 1 / Real.sqrt T))
    (hJ_int : ∀ t : ℕ, Integrable (fun ω ↦ decoupledRisk D ℓ (θ t ω) (θ t ω)) P)
    (hT : 1 ≤ T) (hT_large : L ^ 2 ≤ (T : ℝ)) :
    ∫ p : Ω × Fin T,
        ‖decoupledGrad D gradℓ (θ p.2.val p.1) (θ p.2.val p.1)‖ ^ 2
        ∂(P.prod (uniformFinMeasure T hT)) ≤
      4 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T +
        4 * (L_tilde * ε) ^ 2 := by
  have hT_large' : L ^ 2 * (1 + (0 : ℝ) ^ 2) ^ 2 ≤ (T : ℝ) := by simpa using hT_large
  have hcor := sgdgd_const_step_of_lip hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int hL_tilde hε
    hLipJ htraj hJ_int hT hT_large'
  have hrhs :
      4 * (((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) + (L / 2) * (0 : ℝ) ^ 2) /
          Real.sqrt T +
        4 * L_tilde * ε * (0 + (1 + (0 : ℝ) ^ 2) * L_tilde * ε) =
      4 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T +
        4 * (L_tilde * ε) ^ 2 := by
    ring
  linarith

/-- **Arbitrary-sensitivity regime (Remark L474)**: unlike strongly convex analyses requiring
$\epsilon < \mu / L$, Theorem 1 and Corollary 1 hold for **every** $\epsilon \ge 0$ (with no upper
threshold on $\epsilon$) by choosing $T := \max\{1, \lceil L^2 (1 + \sigma_1^2)^2 \rceil\}$. -/
theorem sgdgd_arbitrary_sensitivity_regime {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ L_tilde ε : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ : E, Integrable (ℓ θ) (D θ))
    (hL_tilde : 0 ≤ L_tilde) (hε : 0 ≤ ε)
    (hLipJ : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    (traj : ℕ → (ℕ → Ω → E) × (ℕ → Ω → Z))
    (htraj : ∀ T : ℕ,
      IsSGDGDTrajectory ℱ P D gradℓ (traj T).1 (traj T).2 (fun _ ↦ 1 / Real.sqrt T))
    (hJ_int : ∀ T t : ℕ,
      Integrable (fun ω ↦ decoupledRisk D ℓ ((traj T).1 t ω) ((traj T).1 t ω)) P) :
    ∃ T : ℕ, ∃ hT : 1 ≤ T,
      ∫ p : Ω × Fin T,
          ‖decoupledGrad D gradℓ ((traj T).1 p.2.val p.1) ((traj T).1 p.2.val p.1)‖ ^ 2
          ∂(P.prod (uniformFinMeasure T hT)) ≤
        4 * (((∫ ω, decoupledRisk D ℓ ((traj T).1 0 ω) ((traj T).1 0 ω) ∂P) - lStar) +
            (L / 2) * σ₀ ^ 2) / Real.sqrt T +
          4 * L_tilde * ε * (σ₀ + (1 + σ₁ ^ 2) * L_tilde * ε) := by
  let T : ℕ := max 1 ⌈L ^ 2 * (1 + σ₁ ^ 2) ^ 2⌉₊
  have hT : 1 ≤ T := le_max_left 1 _
  have hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  exact ⟨T, hT, sgdgd_const_step_of_lip hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int hL_tilde hε
    hLipJ (htraj T) (hJ_int T) hT hT_large⟩

end Corollary1

/-! ### Asymmetric Jacobian Example (Remark L226) and Synthetic Witness (`\eqref{simu:loss}`) -/

section ExamplesAndWitnesses

/-- **Asymmetric Jacobian non-gradient vector field (Remark L226)**: on $\mathbb{R}^2$ with
$\ell(\theta; z) = \frac{1}{2}\|\theta - z\|^2$ and $\mathcal{D}(\theta) = \delta_{A\theta}$ for
$A = \bigl[\begin{smallmatrix} 0 & 1 \\ 0 & 0 \end{smallmatrix}\bigr]$, the decoupled partial
gradient $\nabla J(\theta; \theta) = (I - A)\theta$ is **not** the gradient of any everywhere
differentiable scalar potential $\Phi : \mathbb{R}^2 \to \mathbb{R}$. -/
theorem not_exists_potential_asymmetric_jac :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let _ : MeasurableSpace E2 := borel E2
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let D : E2 → Measure E2 := fun θ ↦ Measure.dirac (WithLp.toLp 2 (A.mulVec θ.ofLp))
    let ℓ : E2 → E2 → ℝ := fun θ z ↦ (1 / 2) * ‖θ - z‖ ^ 2
    let gradℓ : E2 → E2 → E2 := fun θ z ↦ θ - z
    (∀ θ z : E2, HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (gradℓ θ z)) θ) ∧
      (∀ θ : E2, decoupledGrad D gradℓ θ θ = θ - WithLp.toLp 2 (A.mulVec θ.ofLp)) ∧
      ¬ ∃ Φ : E2 → ℝ, ∀ θ : E2, HasFDerivAt Φ (innerSL ℝ (decoupledGrad D gradℓ θ θ)) θ := by
  intro E2 mE2 A D ℓ gradℓ
  have _ : BorelSpace E2 := ⟨rfl⟩
  have hloss_grad : ∀ θ z : E2, HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (gradℓ θ z)) θ := by
    intro θ z
    have hsub : HasFDerivAt (fun x : E2 ↦ x - z) (ContinuousLinearMap.id ℝ E2) θ :=
      (hasFDerivAt_id (𝕜 := ℝ) θ).sub_const z
    have hinner := hsub.inner (𝕜 := ℝ) hsub
    have hcomp :=
      ((hasDerivAt_id (inner ℝ (θ - z) (θ - z))).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt θ hinner
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · simp [ℓ]
    · ext v
      simp only [one_div, mul_one, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        smul_eq_mul, coe_innerSL_apply]
      rw [inner_sub_right, inner_sub_left, real_inner_comm v θ, real_inner_comm v z,
        real_inner_comm θ v, real_inner_comm z v]
      ring
  have hgradJ : ∀ θ : E2, decoupledGrad D gradℓ θ θ = θ - WithLp.toLp 2 (A.mulVec θ.ofLp) := by
    intro θ
    rw [decoupledGrad_def, integral_dirac]
  refine ⟨hloss_grad, hgradJ, ?_⟩
  rintro ⟨Φ, hΦ⟩
  let Fₗ : E2 →ₗ[ℝ] E2 :=
    { toFun := fun θ ↦ θ - WithLp.toLp 2 (A.mulVec θ.ofLp)
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · change (x.ofLp 0 + y.ofLp 0) - (A.mulVec (x.ofLp + y.ofLp)) 0 =
            (x.ofLp 0 - (A.mulVec x.ofLp) 0) + (y.ofLp 0 - (A.mulVec y.ofLp) 0)
          simp [A, dotProduct]; ring
        · change (x.ofLp 1 + y.ofLp 1) - (A.mulVec (x.ofLp + y.ofLp)) 1 =
            (x.ofLp 1 - (A.mulVec x.ofLp) 1) + (y.ofLp 1 - (A.mulVec y.ofLp) 1)
          simp [A, dotProduct]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · change (c * x.ofLp 0) - (A.mulVec (c • x.ofLp)) 0 =
            c * (x.ofLp 0 - (A.mulVec x.ofLp) 0)
          simp [A, dotProduct]; ring
        · change (c * x.ofLp 1) - (A.mulVec (c • x.ofLp)) 1 =
            c * (x.ofLp 1 - (A.mulVec x.ofLp) 1)
          simp [A, dotProduct] }
  let F : E2 →L[ℝ] E2 := Fₗ.toContinuousLinearMap
  have hF_eq : ∀ θ : E2, decoupledGrad D gradℓ θ θ = F θ := fun θ ↦ hgradJ θ
  let G : E2 →L[ℝ] (E2 →L[ℝ] ℝ) := (innerSL ℝ).comp F
  have hG_eq : ∀ θ : E2, innerSL ℝ (decoupledGrad D gradℓ θ θ) = G θ := fun θ ↦ by
    simp [G, hF_eq]
  have hΦ' : ∀ θ : E2, HasFDerivAt Φ (G θ) θ := fun θ ↦ by
    rw [← hG_eq θ]; exact hΦ θ
  have hsymm := Convex.second_derivative_within_at_symmetric convex_univ
    (by rw [interior_univ]; exact univ_nonempty)
    (fun θ _ ↦ hΦ' θ) (mem_univ (0 : E2)) G.hasFDerivAt.hasFDerivWithinAt
  let e₀ : E2 := WithLp.toLp 2 ![1, 0]
  let e₁ : E2 := WithLp.toLp 2 ![0, 1]
  have h01 := hsymm e₀ e₁
  simp only [G, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h01
  have hFe₀ : F e₀ = e₀ := by
    ext i; fin_cases i
    · change e₀.ofLp 0 - (A.mulVec e₀.ofLp) 0 = e₀.ofLp 0
      simp [e₀, A]
    · change e₀.ofLp 1 - (A.mulVec e₀.ofLp) 1 = e₀.ofLp 1
      simp [e₀, A]
  have hFe₁ : F e₁ = WithLp.toLp 2 ![-1, 1] := by
    ext i; fin_cases i
    · change e₁.ofLp 0 - (A.mulVec e₁.ofLp) 0 = -1
      simp [e₁, A]
    · change e₁.ofLp 1 - (A.mulVec e₁.ofLp) 1 = 1
      simp [e₁, A]
  rw [hFe₀, hFe₁, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
  simp [e₀, e₁] at h01

/-- **Synthetic nonconvex non-vacuity witness (`\eqref{simu:loss}`)**: for every $\epsilon > 0$,
the bounded smooth nonconvex sigmoid loss $\ell(\theta; z) = (1 + \exp(\sin \theta \sin z))^{-1}$
with shifted Dirac distribution $\mathcal{D}(\theta) = \delta_{-\epsilon\theta}$ satisfies A1
($L = 2 > 0$, $\ell^\star = 0$), A2 ($\sigma_0 = \sigma_1 = 0$), W1 ($\epsilon$-sensitivity),
W2 ($L_0 = 1$), and C2 ($\ell_{\max} = 1$) jointly, and admits a deterministic `SGD-GD`
trajectory realizing the guarantees of Theorem 1 and Corollary 1. -/
theorem exists_nonconvex_sgdgd_witness {ε : ℝ} (hε : 0 < ε) :
    let ℓ : ℝ → ℝ → ℝ := fun θ z ↦ Real.sigmoid (-(Real.sin θ * Real.sin z))
    let gradℓ : ℝ → ℝ → ℝ := fun θ z ↦
      -(Real.cos θ * Real.sin z) * ℓ θ z * (1 - ℓ θ z)
    let D : ℝ → Measure ℝ := fun θ ↦ Measure.dirac (-ε * θ)
    ¬ ConvexOn ℝ univ (fun θ ↦ ℓ θ (Real.pi / 2)) ∧
      HasSmoothBoundedBelowLoss ℓ gradℓ 2 0 ∧
      HasGradVarianceBound D gradℓ 0 0 ∧
      Performative.IsEpsilonSensitive D ε ∧
      HasLipschitzLossInData ℓ 1 ∧
      HasBoundedLoss ℓ 1 ∧
      ∀ T : ℕ, ∃ (hT : 1 ≤ max 1 T) (θ : ℕ → Unit → ℝ) (Z_rv : ℕ → Unit → ℝ),
        IsSGDGDTrajectory (⊥ : Filtration ℕ inferInstance) (Measure.dirac ())
          D gradℓ θ Z_rv (fun _ ↦ 1 / Real.sqrt (max 1 T)) ∧
        (4 ≤ ((max 1 T : ℕ) : ℝ) →
          ∫ p : Unit × Fin (max 1 T),
              ‖decoupledGrad D gradℓ (θ p.2.val p.1) (θ p.2.val p.1)‖ ^ 2
              ∂((Measure.dirac ()).prod (uniformFinMeasure (max 1 T) hT)) ≤
            4 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂(Measure.dirac ())) - 0) /
                Real.sqrt (max 1 T) +
              4 * (1 * ε) ^ 2) := by
  intro ℓ gradℓ D
  have hunit_mul : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 :=
    fun a b ha0 ha1 hb0 hb1 ↦ by nlinarith
  have hℓ_range : ∀ θ z : ℝ, 0 ≤ ℓ θ z ∧ ℓ θ z ≤ 1 := fun θ z ↦
    ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩
  have hncvx : ¬ ConvexOn ℝ univ (fun θ ↦ ℓ θ (Real.pi / 2)) := by
    intro hconv
    have hmid := (hconv.2 (mem_univ Real.pi) (mem_univ (2 * Real.pi)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have h12 : (1 / 2 : ℝ) * Real.pi + (1 / 2 : ℝ) * (2 * Real.pi) = 3 * Real.pi / 2 := by ring
    have hsin32 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
      rw [this, Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
      ring
    simp only [smul_eq_mul] at hmid
    rw [h12] at hmid
    dsimp only [ℓ] at hmid
    simp only [Real.sin_pi_div_two, mul_one, Real.sin_pi, Real.sin_two_pi, neg_zero,
      Real.sigmoid_zero, hsin32, neg_neg] at hmid
    norm_num at hmid
    have hgt : (2 : ℝ)⁻¹ < Real.sigmoid 1 := by
      rw [← Real.sigmoid_zero]
      exact Real.sigmoid_lt zero_lt_one
    linarith
  have hfderiv_ℓ : ∀ θ z : ℝ, HasFDerivAt (fun x ↦ ℓ x z) (innerSL ℝ (gradℓ θ z)) θ := by
    intro θ z
    have h1 : HasDerivAt (fun x ↦ -(Real.sin x * Real.sin z)) (-(Real.cos θ * Real.sin z)) θ :=
      ((Real.hasDerivAt_sin θ).mul_const (Real.sin z)).fun_neg
    have h2 : HasDerivAt (fun x ↦ ℓ x z) (gradℓ θ z) θ := by
      have hc := (Real.hasDerivAt_sigmoid (-(Real.sin θ * Real.sin z))).comp θ h1
      have hfn : (Real.sigmoid ∘ fun x ↦ -(Real.sin x * Real.sin z)) = fun x ↦ ℓ x z := rfl
      rw [hfn] at hc
      convert hc using 1
      dsimp only [gradℓ, ℓ]; ring
    rw [hasFDerivAt_iff_hasDerivAt]
    simpa [innerSL_apply_apply] using h2
  have hgrad_lip : ∀ z θ₁ θ₂ : ℝ, |gradℓ θ₁ z - gradℓ θ₂ z| ≤ 2 * |θ₁ - θ₂| := by
    intro z θ₁ θ₂
    let g : ℝ → ℝ := fun x ↦ gradℓ x z
    let g' : ℝ → ℝ := fun x ↦
      Real.sin x * Real.sin z * ℓ x z * (1 - ℓ x z) +
        (Real.cos x * Real.sin z) ^ 2 * ℓ x z * (1 - ℓ x z) * (1 - 2 * ℓ x z)
    have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
      have hℓd : HasDerivAt (fun t ↦ ℓ t z) (gradℓ x z) x := by
        have h := hasFDerivAt_iff_hasDerivAt.mp (hfderiv_ℓ x z)
        simpa [innerSL_apply_apply] using h
      have h1 : HasDerivAt (fun t ↦ -(Real.cos t * Real.sin z)) (Real.sin x * Real.sin z) x := by
        simpa using (((Real.hasDerivAt_cos x).mul_const (Real.sin z)).fun_neg)
      have h2 := (h1.mul hℓd).mul (hℓd.const_sub (1 : ℝ))
      convert h2 using 1
      simp only [Pi.mul_apply]
      dsimp only [g', gradℓ]; ring
    have hg'_bd : ∀ x : ℝ, ‖g' x‖ ≤ 2 := fun x ↦ by
      rw [Real.norm_eq_abs]
      obtain ⟨hs0, hs1⟩ := hℓ_range x z
      have hs_prod : 0 ≤ ℓ x z * (1 - ℓ x z) ∧ ℓ x z * (1 - ℓ x z) ≤ 1 :=
        ⟨mul_nonneg hs0 (by linarith), by nlinarith⟩
      have h12s : |1 - 2 * ℓ x z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsin_prod : |Real.sin x * Real.sin z| ≤ 1 := by
        rw [abs_mul]; exact hunit_mul _ _ (abs_nonneg _) (Real.abs_sin_le_one x)
          (abs_nonneg _) (Real.abs_sin_le_one z)
      have hcos_prod : |Real.cos x * Real.sin z| ≤ 1 := by
        rw [abs_mul]; exact hunit_mul _ _ (abs_nonneg _) (Real.abs_cos_le_one x)
          (abs_nonneg _) (Real.abs_sin_le_one z)
      have ht1 : |Real.sin x * Real.sin z * ℓ x z * (1 - ℓ x z)| ≤ 1 := by
        have habs : |Real.sin x * Real.sin z * ℓ x z * (1 - ℓ x z)| =
            |Real.sin x * Real.sin z| * (ℓ x z * (1 - ℓ x z)) := by
          rw [mul_assoc (Real.sin x * Real.sin z), abs_mul, abs_of_nonneg hs_prod.1]
        rw [habs]; exact hunit_mul _ _ (abs_nonneg _) hsin_prod hs_prod.1 hs_prod.2
      have ht2 : |(Real.cos x * Real.sin z) ^ 2 * ℓ x z * (1 - ℓ x z) * (1 - 2 * ℓ x z)| ≤ 1 := by
        have hsq_le : (Real.cos x * Real.sin z) ^ 2 ≤ 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos x * Real.sin z)]
        have habs : |(Real.cos x * Real.sin z) ^ 2 * ℓ x z * (1 - ℓ x z) * (1 - 2 * ℓ x z)| =
            ((Real.cos x * Real.sin z) ^ 2 * (ℓ x z * (1 - ℓ x z))) * |1 - 2 * ℓ x z| := by
          rw [mul_assoc ((Real.cos x * Real.sin z) ^ 2), abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg _), abs_of_nonneg hs_prod.1]
        have hmid_le : (Real.cos x * Real.sin z) ^ 2 * (ℓ x z * (1 - ℓ x z)) ≤ 1 :=
          hunit_mul _ _ (sq_nonneg _) hsq_le hs_prod.1 hs_prod.2
        rw [habs]
        exact hunit_mul _ _ (mul_nonneg (sq_nonneg _) hs_prod.1) hmid_le (abs_nonneg _) h12s
      dsimp only [g']
      have htri := abs_add_le (Real.sin x * Real.sin z * ℓ x z * (1 - ℓ x z))
        ((Real.cos x * Real.sin z) ^ 2 * ℓ x z * (1 - ℓ x z) * (1 - 2 * ℓ x z))
      linarith
    have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hg_deriv x).hasDerivWithinAt) (fun x _ ↦ hg'_bd x)
      (mem_univ θ₂) (mem_univ θ₁)
    simpa [g, Real.norm_eq_abs] using hlip
  have hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ 2 0 :=
    ⟨fun z ↦ ⟨by norm_num, fun θ ↦ hfderiv_ℓ θ z, fun θ₁ θ₂ ↦ hgrad_lip z θ₁ θ₂⟩,
      fun θ z ↦ (hℓ_range θ z).1⟩
  have hA2 : HasGradVarianceBound D gradℓ 0 0 := by
    refine ⟨le_rfl, le_rfl, fun θ₁ θ₂ ↦ ?_⟩
    have hdg : decoupledGrad D gradℓ θ₁ θ₂ = gradℓ θ₁ (-ε * θ₂) := by
      rw [decoupledGrad_def, integral_dirac]
    refine ⟨memLp_dirac (by simp), ?_⟩
    rw [integral_dirac, hdg, sub_self, norm_zero]; simp
  have hW1 : Performative.IsEpsilonSensitive D ε := by
    rw [Performative.isEpsilonSensitive_dirac_iff]
    refine ⟨hε.le, fun θ₁ θ₂ ↦ ?_⟩
    rw [Real.dist_eq, show -ε * θ₁ - -ε * θ₂ = -ε * (θ₁ - θ₂) by ring, abs_mul, abs_neg,
      abs_of_pos hε, Real.dist_eq]
  have hW2 : HasLipschitzLossInData ℓ 1 := by
    refine ⟨zero_le_one, fun θ z₁ z₂ ↦ ?_⟩
    have hsym : ∀ z : ℝ, ℓ θ z = ℓ z θ := fun z ↦ by
      dsimp only [ℓ]; rw [mul_comm (Real.sin θ) (Real.sin z)]
    have hf : ∀ z : ℝ, HasDerivAt (fun x ↦ ℓ x θ) (gradℓ z θ) z := fun z ↦ by
      have h := hasFDerivAt_iff_hasDerivAt.mp (hfderiv_ℓ z θ)
      simpa [innerSL_apply_apply] using h
    have hf' : ∀ z : ℝ, ‖gradℓ z θ‖ ≤ 1 := fun z ↦ by
      rw [Real.norm_eq_abs]
      obtain ⟨hs0, hs1⟩ := hℓ_range z θ
      have hs_prod : 0 ≤ ℓ z θ * (1 - ℓ z θ) ∧ ℓ z θ * (1 - ℓ z θ) ≤ 1 :=
        ⟨mul_nonneg hs0 (by linarith), by nlinarith⟩
      have hcs : |Real.cos z * Real.sin θ| ≤ 1 := by
        rw [abs_mul]; exact hunit_mul _ _ (abs_nonneg _) (Real.abs_cos_le_one z)
          (abs_nonneg _) (Real.abs_sin_le_one θ)
      dsimp only [gradℓ]
      rw [mul_assoc (-(Real.cos z * Real.sin θ)), abs_mul, abs_neg, abs_of_nonneg hs_prod.1]
      exact hunit_mul _ _ (abs_nonneg _) hcs hs_prod.1 hs_prod.2
    have hlip := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hf z).hasDerivWithinAt) (fun z _ ↦ hf' z)
      (mem_univ z₂) (mem_univ z₁)
    rw [hsym z₁, hsym z₂]
    simpa [Real.dist_eq, Real.norm_eq_abs] using hlip
  have hC2 : HasBoundedLoss ℓ 1 :=
    ⟨zero_le_one, fun θ z ↦ abs_le.mpr ⟨by linarith [(hℓ_range θ z).1], (hℓ_range θ z).2⟩⟩
  refine ⟨hncvx, hA1, hA2, hW1, hW2, hC2, fun T ↦ ?_⟩
  let θ_seq : ℕ → ℝ :=
    Nat.rec 1 (fun _ prev ↦ prev - (1 / Real.sqrt (max 1 T)) * gradℓ prev (-ε * prev))
  let θ : ℕ → Unit → ℝ := fun t _ ↦ θ_seq t
  let Z_rv : ℕ → Unit → ℝ := fun t _ ↦ -ε * θ_seq (t - 1)
  have hD_meas : Measurable D :=
    Measure.measurable_dirac.comp (measurable_const.mul measurable_id)
  have hsig_cont : Continuous Real.sigmoid :=
    Differentiable.continuous fun x ↦ (Real.hasDerivAt_sigmoid x).differentiableAt
  have hℓ_cont : Continuous (Function.uncurry ℓ) :=
    hsig_cont.comp ((Real.continuous_sin.comp continuous_fst).mul
      (Real.continuous_sin.comp continuous_snd)).neg
  have hgrad_cont : Continuous (Function.uncurry gradℓ) :=
    (((Real.continuous_cos.comp continuous_fst).mul
      (Real.continuous_sin.comp continuous_snd)).neg.mul hℓ_cont).mul
        (continuous_const.sub hℓ_cont)
  have htraj : IsSGDGDTrajectory (⊥ : Filtration ℕ inferInstance) (Measure.dirac ())
      D gradℓ θ Z_rv (fun _ ↦ 1 / Real.sqrt (max 1 T)) := by
    refine ⟨fun _ ↦ stronglyMeasurable_const, fun t ↦ ?_⟩
    refine ⟨stronglyMeasurable_const, measurable_const, fun B _ ↦ ?_,
      div_nonneg zero_le_one (Real.sqrt_nonneg _), fun _ ↦ rfl⟩
    change (Measure.dirac ())[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Z_rv (t + 1) ω) | ⊥] =ᵐ[
      Measure.dirac ()] fun ω ↦ (D (θ t ω)).real B
    rw [condExp_bot]
    refine ae_of_all _ fun u ↦ ?_
    cases u
    rw [integral_dirac]
    simp only [D, θ, Z_rv, Nat.add_sub_cancel, Measure.real, Set.indicator, neg_mul]
    by_cases hm : -(ε * θ_seq t) ∈ B <;> simp [hm]
  refine ⟨le_max_left 1 T, θ, Z_rv, htraj, fun hN4 ↦ ?_⟩
  have hℓ_int : ∀ θ₀ : ℝ, Integrable (ℓ θ₀) (D θ₀) := fun _ ↦ integrable_dirac (by simp)
  have hJ_int : ∀ t : ℕ, Integrable (fun ω ↦ decoupledRisk D ℓ (θ t ω) (θ t ω))
      (Measure.dirac ()) := fun _ ↦ integrable_dirac (by simp)
  have hLipJ : ∀ θ₀ θ₁ θ₂ : ℝ,
      |decoupledRisk D ℓ θ₀ θ₁ - decoupledRisk D ℓ θ₀ θ₂| ≤ 1 * ε * ‖θ₁ - θ₂‖ :=
    abs_decoupledRisk_sub_le_of_w1 hW1 hW2
      (fun θ₀ ↦ TauCeti.hasFiniteMoment_dirac 1 (-ε * θ₀)) measurable_edist
  have hN4' : (2 : ℝ) ^ 2 ≤ ((max 1 T : ℕ) : ℝ) := by norm_num at hN4 ⊢; exact hN4
  have htraj' : IsSGDGDTrajectory (⊥ : Filtration ℕ inferInstance) (Measure.dirac ())
      D gradℓ θ Z_rv (fun _ ↦ 1 / Real.sqrt ((max 1 T : ℕ) : ℝ)) := by
    simpa [Nat.cast_max] using htraj
  simpa only [Nat.cast_max, Nat.cast_one] using
    sgdgd_const_step_deterministic (T := max 1 T) hD_meas hA1 hA2 hℓ_cont.stronglyMeasurable
      hgrad_cont.stronglyMeasurable hℓ_int zero_le_one hε.le hLipJ htraj' hJ_int (le_max_left 1 T)
      hN4'

end ExamplesAndWitnesses

end Papers.arxiv_2405_17922

end
