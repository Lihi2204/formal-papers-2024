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

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Papers.arxiv_2405_17922.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Lazy Deployment Scheme with Stochastic Gradient Descent

Convergence analysis for the double-loop lazy deployment SGD scheme (`\eqref{algo:sgdld}`) in
nonconvex performative prediction from Section 4 and Appendix E of Qiang Li and Hoi-To Wai,
*"Stochastic Optimization Schemes for Performative Prediction with Nonconvex Loss"*
(`arXiv:2405.17922`).

## Main declarations

* `Papers.arxiv_2405_17922.inner_loop_descent`: inner-epoch descent bound (`\eqref{eq:dd}`) across
  $K$ SGD updates performed against a fixed deployed distribution $\mathcal{D}(\theta_t)$.
* `Papers.arxiv_2405_17922.lazy_epoch_descent_of_risk_lip`: per-deployment descent bound
  (`\eqref{eq:ee}`) combining inner-loop descent with martingale-difference cumulative drift
  control.
* `Papers.arxiv_2405_17922.sum_inner_grad_norm_sq_ge`: inner-to-outer stationary gradient lower
  bound (Appendix E, repaired with the $L^2 G^2$ factor).
* `Papers.arxiv_2405_17922.lazyDeployment_avg_grad_sq_le_of_risk_lip`,
  `Papers.arxiv_2405_17922.lazyDeployment_prod_rate_of_risk_lip`,
  `Papers.arxiv_2405_17922.lazyDeployment_prod_rate_of_w1`,
  `Papers.arxiv_2405_17922.lazyDeployment_prod_rate_of_tv`,
  `Papers.arxiv_2405_17922.lazyDeployment_stopping_rate_of_w1`,
  `Papers.arxiv_2405_17922.lazyDeployment_stopping_rate_of_tv`: Theorem 2 (`\label{thm2}`,
  `\eqref{eq:lazydeploy}`) for constant step size $\gamma = 1 / (K \sqrt{T})$ under both the
  Wasserstein (`W1 + W2`) and total-variation (`C1 + C2`) sensitivity regimes.

## Source correspondence

Compiled source `main_noncvx.tex` (`arXiv:2405.17922`):
* Section `\label{sec:lazy}`, Eq. `\eqref{algo:sgdld}`, Assumption `\label{assu:bd_grd}`,
  Theorem `\label{thm2}`, and Eq. `\eqref{eq:lazydeploy}`.
* Appendix `\label{app:lazy}`, Eq. `\eqref{eq:dd}` and Eq. `\eqref{eq:ee}`.

## Formalization Notes

In Appendix E (`main_noncvx.tex`, line 974) and Theorem 2 (`\eqref{eq:lazydeploy}`, line 547),
squaring $\|\nabla J(\theta_{t,k}; \theta_t) - \nabla J(\theta_t; \theta_t)\| \le
L \|\theta_{t,k} - \theta_t\|$ omitted the square on the smoothness modulus $L$, writing
$\frac{2 L G^2}{3 T}$ instead of $\frac{2 L^2 G^2}{3 T}$. All results below state and prove the
corrected bound with $L^2 G^2$.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2405_17922

/-! ### Inner-Loop Descent with Frozen Deployed Distribution -/

section InnerLoopDescent

private lemma stronglyMeasurable_decoupledGrad {Ω E Z : Type*} {m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {gradℓ : E → Z → E} (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {θ₁ θ₂ : Ω → E} (hθ₁ : StronglyMeasurable[m₀] θ₁) (hθ₂ : StronglyMeasurable[m₀] θ₂) :
    StronglyMeasurable[m₀] (fun ω ↦ decoupledGrad D gradℓ (θ₁ ω) (θ₂ ω)) := by
  let Dκ : Kernel E Z := ⟨D, hD_meas⟩
  have hDκ_markov : IsMarkovKernel Dκ := ⟨fun x ↦ inferInstance⟩
  have hDκ_sfin : IsSFiniteKernel Dκ := inferInstance
  have h1 : StronglyMeasurable (fun p : E × E ↦ decoupledGrad D gradℓ p.1 p.2) := by
    have hgrad'_sm :
        StronglyMeasurable (Function.uncurry (fun (p : E × E) (z : Z) ↦ gradℓ p.1 z)) :=
      hgrad_sm.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
    let Dκ' : Kernel (E × E) Z := Dκ.comap Prod.snd measurable_snd
    exact hgrad'_sm.integral_kernel_prod_right (κ := Dκ')
  exact h1.comp_measurable (hθ₁.measurable.prodMk hθ₂.measurable)

private lemma memLp_decoupledGrad_of_risk_int {Ω E Z : Type*} {m₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    {θ₁ θ₂ : Ω → E} (hθ₁ : StronglyMeasurable[m₀] θ₁) (hθ₂ : StronglyMeasurable[m₀] θ₂)
    (hJ_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ₁ ω) (θ₂ ω)) P) :
    MemLp (fun ω ↦ decoupledGrad D gradℓ (θ₁ ω) (θ₂ ω)) 2 P := by
  have hsm := stronglyMeasurable_decoupledGrad hD_meas hgrad_sm hθ₁ hθ₂
  refine (memLp_two_iff_integrable_sq_norm (hsm.mono hm).aestronglyMeasurable).mpr ?_
  refine ((hJ_int.sub (integrable_const lStar)).const_mul (2 * L)).mono'
    ((hsm.norm.pow 2).mono hm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_decoupledGrad_sq_le_two_mul_sub_lStar hA1 hA2 (hℓ_int (θ₁ ω) (θ₂ ω))

private lemma condExp_one_step_descent_frozen {Ω E Z : Type*} {m₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ γ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    (hγ_nn : 0 ≤ γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1)
    {θ_cur θ_dep θ_next : Ω → E} {Z_next : Ω → Z}
    (hθ_cur : StronglyMeasurable[m₀] θ_cur) (hθ_dep : StronglyMeasurable[m₀] θ_dep)
    (hZ_meas : Measurable Z_next)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ_dep ω)) Z_next)
    (hstep : ∀ ω, θ_next ω = θ_cur ω - γ • gradℓ (θ_cur ω) (Z_next ω))
    (hJ_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_cur ω) (θ_dep ω)) P)
    (hJnext_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_dep ω)) P) :
    (fun ω ↦ (γ / 2) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2) ≤ᵐ[P]
      (fun ω ↦ decoupledRisk D ℓ (θ_cur ω) (θ_dep ω)) -
        P[fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_dep ω) | m₀] +
        fun _ ↦ (L / 2) * σ₀ ^ 2 * γ ^ 2 := by
  let Dκ : Kernel E Z := ⟨D, hD_meas⟩
  have hDκ_markov : IsMarkovKernel Dκ := ⟨fun x ↦ inferInstance⟩
  have hDκ_sfin : IsSFiniteKernel Dκ := inferInstance
  let θ_pair : Ω → E × E := fun ω ↦ (θ_cur ω, θ_dep ω)
  have hpair_meas : Measurable[m₀] θ_pair := hθ_cur.measurable.prodMk hθ_dep.measurable
  let D_pair : E × E → Measure Z := fun p ↦ D p.2
  have hD_pair_meas : Measurable D_pair := hD_meas.comp measurable_snd
  let grad_pair : E × E → Z → E := fun p z ↦ gradℓ p.1 z
  have hgrad_pair_sm : StronglyMeasurable (Function.uncurry grad_pair) :=
    hgrad_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hgradJ_sm := stronglyMeasurable_decoupledGrad hD_meas hgrad_sm hθ_cur hθ_dep
  have hgradJ_mem := memLp_decoupledGrad_of_risk_int hm hD_meas hA1 hA2 hgrad_sm hℓ_int
    hθ_cur hθ_dep hJ_int
  have hgradJ_sq_int :
      Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2) P :=
    hgradJ_mem.integrable_norm_pow (by norm_num)
  have hbound_le : ∀ᵐ ω ∂P,
      ∫ z, ‖gradℓ (θ_cur ω) z‖ ^ 2 ∂(D (θ_dep ω)) ≤
        σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 :=
    Eventually.of_forall fun ω ↦ integral_norm_grad_sq_le hA2 (θ_cur ω) (θ_dep ω)
  have hbound_int :
      Integrable (fun ω ↦ σ₀ ^ 2 + (1 + σ₁ ^ 2) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2)
        P :=
    (integrable_const _).add (hgradJ_sq_int.const_mul _)
  have hg_mem : MemLp (fun ω ↦ gradℓ (θ_cur ω) (Z_next ω)) 2 P :=
    memLp_grad_of_condLaw (D := D_pair) (f := grad_pair) hm hD_pair_meas hpair_meas hZ_meas
      hZ_law hgrad_pair_sm (fun p ↦ (hA2.2.2 p.1 p.2).1) hbound_int hbound_le
  have hg_sq_int : Integrable (fun ω ↦ ‖gradℓ (θ_cur ω) (Z_next ω)‖ ^ 2) P :=
    hg_mem.integrable_norm_pow (by norm_num)
  have hg_int : Integrable (fun ω ↦ gradℓ (θ_cur ω) (Z_next ω)) P := hg_mem.integrable one_le_two
  have hinner_int :
      Integrable (fun ω ↦ ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω),
        gradℓ (θ_cur ω) (Z_next ω)⟫) P := by
    refine ((hgradJ_sq_int.add hg_sq_int).div_const 2).mono'
      (hgradJ_mem.aestronglyMeasurable.inner hg_mem.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc
      |⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω), gradℓ (θ_cur ω) (Z_next ω)⟫|
          ≤ ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ * ‖gradℓ (θ_cur ω) (Z_next ω)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 +
            ‖gradℓ (θ_cur ω) (Z_next ω)‖ ^ 2) / 2 := by
        linarith [two_mul_le_add_sq ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖
          ‖gradℓ (θ_cur ω) (Z_next ω)‖]
  let rhs : Ω → ℝ := fun ω ↦
    decoupledRisk D ℓ (θ_cur ω) (θ_dep ω) -
      γ * ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω), gradℓ (θ_cur ω) (Z_next ω)⟫ +
      (L / 2) * γ ^ 2 * ‖gradℓ (θ_cur ω) (Z_next ω)‖ ^ 2
  have hrhs_int : Integrable rhs P :=
    (hJ_int.sub (hinner_int.const_mul γ)).add (hg_sq_int.const_mul ((L / 2) * γ ^ 2))
  have hpw_le : ∀ ω, decoupledRisk D ℓ (θ_next ω) (θ_dep ω) ≤ rhs ω := fun ω ↦ by
    let g_vec : E := gradℓ (θ_cur ω) (Z_next ω)
    have hdesc : ∀ z : Z, ℓ (θ_next ω) z ≤
        ℓ (θ_cur ω) z - γ * ⟪gradℓ (θ_cur ω) z, g_vec⟫ + (L / 2) * γ ^ 2 * ‖g_vec‖ ^ 2 := fun z ↦ by
      have h1 := (hA1.1 z).apply_le_add_inner_add_div_norm_sq (θ_cur ω) (θ_next ω)
      rw [hstep ω, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg,
        norm_smul, Real.norm_of_nonneg hγ_nn, mul_pow] at h1
      rw [hstep ω]
      dsimp only [g_vec] at *
      linarith
    have hgrad_z_int : Integrable (fun z ↦ gradℓ (θ_cur ω) z) (D (θ_dep ω)) :=
      (hA2.2.2 (θ_cur ω) (θ_dep ω)).1.integrable one_le_two
    have hinner_z_int : Integrable (fun z ↦ ⟪gradℓ (θ_cur ω) z, g_vec⟫) (D (θ_dep ω)) := by
      simpa [real_inner_comm] using (innerSL ℝ g_vec).integrable_comp hgrad_z_int
    have hℓ_next_int : Integrable (fun z ↦ ℓ (θ_next ω) z) (D (θ_dep ω)) := by
      have hsm_next : StronglyMeasurable (fun z ↦ ℓ (θ_next ω) z) :=
        hℓ_sm.comp_measurable (measurable_const.prodMk measurable_id)
      refine ((integrable_const (2 * |lStar|)).add
        (((hℓ_int (θ_cur ω) (θ_dep ω)).sub (hinner_z_int.const_mul γ)).add
          (integrable_const ((L / 2) * γ ^ 2 * ‖g_vec‖ ^ 2)))).mono'
          hsm_next.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
      simp only [Real.norm_eq_abs, abs_le, Pi.add_apply, Pi.sub_apply]
      refine ⟨?_, ?_⟩
      · have h_nn : 0 ≤ ℓ (θ_cur ω) z - γ * ⟪gradℓ (θ_cur ω) z, g_vec⟫ +
            (L / 2) * γ ^ 2 * ‖g_vec‖ ^ 2 - lStar := sub_nonneg.mpr ((hA1.2 _ z).trans (hdesc z))
        linarith [neg_abs_le lStar, hA1.2 (θ_next ω) z]
      · linarith [hdesc z, abs_nonneg lStar]
    have hint_mono := integral_mono hℓ_next_int
      (((hℓ_int (θ_cur ω) (θ_dep ω)).sub (hinner_z_int.const_mul γ)).add (integrable_const _)) hdesc
    simp only [Pi.add_apply, Pi.sub_apply] at hint_mono
    refine hint_mono.trans_eq ?_
    have hadd := integral_add ((hℓ_int (θ_cur ω) (θ_dep ω)).sub (hinner_z_int.const_mul γ))
        (integrable_const ((L / 2) * γ ^ 2 * ‖g_vec‖ ^ 2)) (μ := D (θ_dep ω))
    have hsub := integral_sub (hℓ_int (θ_cur ω) (θ_dep ω)) (hinner_z_int.const_mul γ)
        (μ := D (θ_dep ω))
    simp only [Pi.sub_apply] at hadd hsub
    rw [hadd, hsub, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp only [rhs]
    rw [decoupledRisk_def]
    have hcomm : ∫ z, ⟪gradℓ (θ_cur ω) z, g_vec⟫ ∂(D (θ_dep ω)) =
        ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω), g_vec⟫ := by
      have h1 : ∀ z, ⟪gradℓ (θ_cur ω) z, g_vec⟫ =
          (innerSL ℝ g_vec) (gradℓ (θ_cur ω) z) := fun z ↦ by
        rw [innerSL_apply_apply, real_inner_comm]
      simp_rw [h1]
      rw [(innerSL ℝ g_vec).integral_comp_comm hgrad_z_int, innerSL_apply_apply,
        real_inner_comm, decoupledGrad_def]
    rw [hcomm]
  have hcond_mono := condExp_mono hJnext_int hrhs_int (Eventually.of_forall hpw_le) (m := m₀)
  have hcond_J : P[fun ω ↦ decoupledRisk D ℓ (θ_cur ω) (θ_dep ω) | m₀] =
      fun ω ↦ decoupledRisk D ℓ (θ_cur ω) (θ_dep ω) := by
    have hJ_sm : StronglyMeasurable[m₀] (fun ω ↦ decoupledRisk D ℓ (θ_cur ω) (θ_dep ω)) := by
      have hℓ'_sm :
          StronglyMeasurable (Function.uncurry (fun (p : E × E) (z : Z) ↦ ℓ p.1 z)) :=
        hℓ_sm.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
      let Dκ' : Kernel (E × E) Z := Dκ.comap Prod.snd measurable_snd
      exact (hℓ'_sm.integral_kernel_prod_right (κ := Dκ')).comp_measurable hpair_meas
    exact condExp_of_stronglyMeasurable hm hJ_sm hJ_int
  have hcond_grad := condExp_disintegrate (D := D_pair) (f := grad_pair) hm hD_pair_meas hpair_meas
    hZ_meas hZ_law hgrad_pair_sm hg_int
  have hcond_inner :
      P[fun ω ↦ γ * ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω), gradℓ (θ_cur ω) (Z_next ω)⟫ | m₀]
        =ᵐ[P] fun ω ↦ γ * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 := by
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgradJ_sm
      hinner_int hg_int (m := m₀)
    filter_upwards [condExp_smul γ (fun ω ↦ ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω),
      gradℓ (θ_cur ω) (Z_next ω)⟫) m₀, hpull, hcond_grad] with ω hs hp hgω
    change P[γ • fun ω ↦ ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω),
      gradℓ (θ_cur ω) (Z_next ω)⟫ | m₀] ω = _
    rw [hs, Pi.smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply] at hp
    have hp' : P[fun ω ↦ ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω),
        gradℓ (θ_cur ω) (Z_next ω)⟫ | m₀] ω =
        ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω), P[fun ω ↦ gradℓ (θ_cur ω) (Z_next ω) | m₀] ω⟫ :=
      hp
    rw [hp', hgω]
    change γ * ⟪decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω),
      decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)⟫ = _
    rw [real_inner_self_eq_norm_sq]
  have hcond_sq :
      P[fun ω ↦ (L / 2) * γ ^ 2 * ‖gradℓ (θ_cur ω) (Z_next ω)‖ ^ 2 | m₀] =ᵐ[P]
        fun ω ↦ (L / 2) * γ ^ 2 * ∫ z, ‖gradℓ (θ_cur ω) z‖ ^ 2 ∂(D (θ_dep ω)) := by
    have hdis := condExp_norm_sq_disintegrate (D := D_pair) (f := grad_pair) hm hD_pair_meas
      hpair_meas hZ_meas hZ_law hgrad_pair_sm (fun p ↦ (hA2.2.2 p.1 p.2).1) hbound_int hbound_le
    filter_upwards [condExp_smul ((L / 2) * γ ^ 2)
      (fun ω ↦ ‖gradℓ (θ_cur ω) (Z_next ω)‖ ^ 2) m₀, hdis] with ω hs hd
    change P[((L / 2) * γ ^ 2) • fun ω ↦ ‖gradℓ (θ_cur ω) (Z_next ω)‖ ^ 2 | m₀] ω = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hd]
  have hadd_ce := condExp_add (hJ_int.sub (hinner_int.const_mul γ))
    (hg_sq_int.const_mul ((L / 2) * γ ^ 2)) m₀
  have hsub_ce := condExp_sub hJ_int (hinner_int.const_mul γ) m₀
  filter_upwards [hcond_mono, hadd_ce, hsub_ce, hcond_inner, hcond_sq, hbound_le] with
    ω hmω ha hs hin hsq hb
  simp only [Pi.add_apply, Pi.sub_apply] at hmω ha hs ⊢
  have hrhs_fn :
      P[rhs | m₀] ω =
        P[((fun ω ↦ decoupledRisk D ℓ (θ_cur ω) (θ_dep ω)) - fun x ↦
              γ * ⟪decoupledGrad D gradℓ (θ_cur x) (θ_dep x), gradℓ (θ_cur x) (Z_next x)⟫) +
            fun x ↦ L / 2 * γ ^ 2 * ‖gradℓ (θ_cur x) (Z_next x)‖ ^ 2 |
          m₀] ω := rfl
  rw [hrhs_fn, ha, hs, hcond_J, hin, hsq] at hmω
  have hL_nn : 0 ≤ L := (hA1.1 (Z_next ω)).nonneg
  have hmul_b : (L / 2) * γ ^ 2 * ∫ z, ‖gradℓ (θ_cur ω) z‖ ^ 2 ∂(D (θ_dep ω)) ≤
      (L / 2) * σ₀ ^ 2 * γ ^ 2 +
        ((L / 2) * γ ^ 2 * (1 + σ₁ ^ 2)) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (L / 2) * γ ^ 2)
    have h2 : (L / 2) * γ ^ 2 * (σ₀ ^ 2 + (1 + σ₁ ^ 2) *
        ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2) =
        (L / 2) * σ₀ ^ 2 * γ ^ 2 +
          ((L / 2) * γ ^ 2 * (1 + σ₁ ^ 2)) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 := by
      ring
    linarith
  have hcoef : (γ / 2) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 ≤
      γ * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 -
        ((L / 2) * γ ^ 2 * (1 + σ₁ ^ 2)) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 := by
    have h1 : (γ / 2) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 ≤
        (γ - (L / 2) * γ ^ 2 * (1 + σ₁ ^ 2)) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hstep_b : (L / 2) * γ ^ 2 * (1 + σ₁ ^ 2) = (L * (1 + σ₁ ^ 2) * γ) * (γ / 2) := by ring
      rw [hstep_b]
      nlinarith [mul_le_mul_of_nonneg_right hγ_le (div_nonneg hγ_nn zero_le_two)]
    have h2 : (γ - (L / 2) * γ ^ 2 * (1 + σ₁ ^ 2)) *
        ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 =
        γ * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 -
          ((L / 2) * γ ^ 2 * (1 + σ₁ ^ 2)) * ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 := by
      ring
    linarith
  linarith

private lemma integral_one_step_descent_frozen {Ω E Z : Type*} {m₀ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ γ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    (hγ_nn : 0 ≤ γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1)
    {θ_cur θ_dep θ_next : Ω → E} {Z_next : Ω → Z}
    (hθ_cur : StronglyMeasurable[m₀] θ_cur) (hθ_dep : StronglyMeasurable[m₀] θ_dep)
    (hZ_meas : Measurable Z_next)
    (hZ_law : HasCondLaw m₀ P (fun ω ↦ D (θ_dep ω)) Z_next)
    (hstep : ∀ ω, θ_next ω = θ_cur ω - γ • gradℓ (θ_cur ω) (Z_next ω))
    (hJ_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_cur ω) (θ_dep ω)) P)
    (hJnext_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_dep ω)) P) :
    (γ / 2) * ∫ ω, ‖decoupledGrad D gradℓ (θ_cur ω) (θ_dep ω)‖ ^ 2 ∂P ≤
      (∫ ω, decoupledRisk D ℓ (θ_cur ω) (θ_dep ω) ∂P -
        ∫ ω, decoupledRisk D ℓ (θ_next ω) (θ_dep ω) ∂P) +
      (L / 2) * σ₀ ^ 2 * γ ^ 2 := by
  have hae := condExp_one_step_descent_frozen hm hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int
    hγ_nn hγ_le hθ_cur hθ_dep hZ_meas hZ_law hstep hJ_int hJnext_int
  have hgradJ_sq_int := (memLp_decoupledGrad_of_risk_int hm hD_meas hA1 hA2 hgrad_sm hℓ_int
    hθ_cur hθ_dep hJ_int).integrable_norm_pow (by norm_num)
  have hint := integral_mono_ae (hgradJ_sq_int.const_mul (γ / 2))
    ((hJ_int.sub integrable_condExp).add (integrable_const _)) hae
  simp only [Pi.add_apply, Pi.sub_apply] at hint
  rw [integral_const_mul] at hint
  refine hint.trans_eq ?_
  change ∫ x, ((fun ω ↦ decoupledRisk D ℓ (θ_cur ω) (θ_dep ω)) -
      P[fun ω ↦ decoupledRisk D ℓ (θ_next ω) (θ_dep ω) | m₀]) x +
    (L / 2) * σ₀ ^ 2 * γ ^ 2 ∂P = _
  rw [integral_add (hJ_int.sub integrable_condExp) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub hJ_int integrable_condExp, integral_condExp hm, integral_const, probReal_univ,
    one_smul]

/-- **Inner-loop descent** (`\eqref{eq:dd}`): across $K$ inner SGD steps performed with step size
$\gamma \ge 0$ ($L(1 + \sigma_1^2)\gamma \le 1$) while holding the deployed distribution fixed at
$\mathcal{D}(\theta_t)$, the cumulative expected inner gradient norm squared satisfies
$\frac{\gamma}{2}\sum_{k=0}^{K-1}\mathbb{E}[\|\nabla J(\theta_{t,k}; \theta_t)\|^2] \le
\mathbb{E}[J(\theta_t; \theta_t) - J(\theta_{t+1}; \theta_t)] + \frac{L K}{2}\sigma_0^2\gamma^2$. -/
theorem inner_loop_descent {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ γ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    (hγ_nn : 0 ≤ γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1)
    {T K : ℕ} {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (hθ_init : ∀ t < T, θ_in t 0 = θ t)
    (hθ_epoch : ∀ t < T, θ (t + 1) = θ_in t K)
    (hθ_in_meas : ∀ t < T, ∀ k ≤ K, StronglyMeasurable[ℱ t k] (θ_in t k))
    (hZ_in_meas : ∀ t < T, ∀ k < K, Measurable[ℱ t (k + 1)] (Z_in t (k + 1)))
    (hZ_in_law : ∀ t < T, ∀ k < K, HasCondLaw (ℱ t k) P (fun ω ↦ D (θ t ω)) (Z_in t (k + 1)))
    (hstep : ∀ t < T, ∀ k < K, ∀ ω,
      θ_in t (k + 1) ω = θ_in t k ω - γ • gradℓ (θ_in t k ω) (Z_in t (k + 1) ω))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    {t : ℕ} (ht : t < T) :
    (γ / 2) * ∑ k ∈ Finset.range K, ∫ ω, ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 ∂P ≤
      (∫ ω, decoupledRisk D ℓ (θ t ω) (θ t ω) ∂P -
        ∫ ω, decoupledRisk D ℓ (θ (t + 1) ω) (θ t ω) ∂P) +
      (L * K / 2) * σ₀ ^ 2 * γ ^ 2 := by
  have hℱ_monot : Monotone (ℱ t) := monotone_nat_of_le_succ (hℱ_mono t)
  have hθ_dep_meas : ∀ k, StronglyMeasurable[ℱ t k] (θ t) := fun k ↦ by
    rw [← hθ_init t ht]
    exact (hθ_in_meas t ht 0 (Nat.zero_le K)).mono (hℱ_monot (Nat.zero_le k))
  have hsum :
      ∑ k ∈ Finset.range K, (γ / 2) * ∫ ω, ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 ∂P ≤
        ∑ k ∈ Finset.range K,
          ((∫ ω, decoupledRisk D ℓ (θ_in t k ω) (θ t ω) ∂P -
            ∫ ω, decoupledRisk D ℓ (θ_in t (k + 1) ω) (θ t ω) ∂P) +
          (L / 2) * σ₀ ^ 2 * γ ^ 2) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < K := Finset.mem_range.mp hk
    exact integral_one_step_descent_frozen (hℱ_le t k) hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int
      hγ_nn hγ_le (hθ_in_meas t ht k hk_lt.le) (hθ_dep_meas k)
      ((hZ_in_meas t ht k hk_lt).mono (hℱ_le t (k + 1)) le_rfl) (hZ_in_law t ht k hk_lt)
      (hstep t ht k hk_lt) (hJ_in_int t ht k hk_lt.le) (hJ_in_int t ht (k + 1) hk_lt)
  rw [← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_range_sub' (fun k ↦ ∫ ω, decoupledRisk D ℓ (θ_in t k ω) (θ t ω) ∂P) K,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hθ_init t ht, ← hθ_epoch t ht] at hsum
  refine hsum.trans_eq ?_
  ring

end InnerLoopDescent

/-! ### Martingale-Difference Cumulative Drift Bound -/

section MartingaleDrift

private def innerFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : ℕ → ℕ → MeasurableSpace Ω)
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1))
    (hℱ_le : ∀ t k, ℱ t k ≤ mΩ) (t : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ t k
  mono' := monotone_nat_of_le_succ (hℱ_mono t)
  le' k := hℱ_le t k

private lemma sigmaFiniteFiltration_inner {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : ℕ → ℕ → MeasurableSpace Ω)
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1))
    (hℱ_le : ∀ t k, ℱ t k ≤ mΩ) (t : ℕ) :
    SigmaFiniteFiltration P (innerFiltration ℱ hℱ_mono hℱ_le t) where
  SigmaFinite k := by
    have : @IsProbabilityMeasure Ω (ℱ t k) (P.trim (hℱ_le t k)) :=
      ⟨by rw [trim_measurableSet_eq (hℱ_le t k) .univ, measure_univ]⟩
    infer_instance

private lemma inner_iterate_sub_eq_neg_smul_sum {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gradℓ : E → Z → E} {γ : ℝ} {θ : E} {θ_in : ℕ → E} {Z_in : ℕ → Z} {K : ℕ}
    (h0 : θ_in 0 = θ)
    (hstep : ∀ k < K, θ_in (k + 1) = θ_in k - γ • gradℓ (θ_in k) (Z_in (k + 1)))
    {k : ℕ} (hk : k ≤ K) :
    θ_in k - θ = -γ • ∑ j ∈ Finset.range k, gradℓ (θ_in j) (Z_in (j + 1)) := by
  induction k with
  | zero => simp [h0]
  | succ m ih =>
    have hm : m < K := Nat.lt_of_succ_le hk
    calc
      θ_in (m + 1) - θ
          = (θ_in m - θ) - γ • gradℓ (θ_in m) (Z_in (m + 1)) := by
            rw [hstep m hm, sub_right_comm]
      _ = -γ • ∑ j ∈ Finset.range m, gradℓ (θ_in j) (Z_in (j + 1)) +
            (-γ) • gradℓ (θ_in m) (Z_in (m + 1)) := by
            rw [ih hm.le, sub_eq_add_neg]
            congr 1
            exact (neg_smul γ (gradℓ (θ_in m) (Z_in (m + 1)))).symm
      _ = -γ • (∑ j ∈ Finset.range m, gradℓ (θ_in j) (Z_in (j + 1)) +
            gradℓ (θ_in m) (Z_in (m + 1))) := (smul_add (-γ) _ _).symm
      _ = -γ • ∑ j ∈ Finset.range (m + 1), gradℓ (θ_in j) (Z_in (j + 1)) := by
            rw [Finset.sum_range_succ]

private lemma gradNoise_memLp_and_isMartingaleDifference {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    {T K : ℕ} {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (hθ_init : ∀ t < T, θ_in t 0 = θ t)
    (hθ_in_meas : ∀ t < T, ∀ k ≤ K, StronglyMeasurable[ℱ t k] (θ_in t k))
    (hZ_in_meas : ∀ t < T, ∀ k < K, Measurable[ℱ t (k + 1)] (Z_in t (k + 1)))
    (hZ_in_law : ∀ t < T, ∀ k < K, HasCondLaw (ℱ t k) P (fun ω ↦ D (θ t ω)) (Z_in t (k + 1)))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    {t : ℕ} (ht : t < T) :
    let d : ℕ → Ω → E := fun k ω ↦
      if k < K then gradℓ (θ_in t k ω) (Z_in t (k + 1) ω) -
        decoupledGrad D gradℓ (θ_in t k ω) (θ t ω) else 0
    (∀ k, MemLp (d k) 2 P) ∧
      IsMartingaleDifference d (innerFiltration ℱ hℱ_mono hℱ_le t) P := by
  intro d
  let D_pair : E × E → Measure Z := fun p ↦ D p.2
  have hD_pair_meas : Measurable D_pair := hD_meas.comp measurable_snd
  let grad_pair : E × E → Z → E := fun p z ↦ gradℓ p.1 z
  have hgrad_pair_sm : StronglyMeasurable (Function.uncurry grad_pair) :=
    hgrad_sm.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hℱ_monot : Monotone (ℱ t) := monotone_nat_of_le_succ (hℱ_mono t)
  have hθ_dep_meas : ∀ k, StronglyMeasurable[ℱ t k] (θ t) := fun k ↦ by
    rw [← hθ_init t ht]
    exact (hθ_in_meas t ht 0 (Nat.zero_le K)).mono (hℱ_monot (Nat.zero_le k))
  have hm_sm : ∀ k < K,
      StronglyMeasurable[ℱ t k] (fun ω ↦ decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)) :=
    fun k hk ↦ stronglyMeasurable_decoupledGrad hD_meas hgrad_sm
      (hθ_in_meas t ht k hk.le) (hθ_dep_meas k)
  have hm_L2 : ∀ k < K, MemLp (fun ω ↦ decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)) 2 P :=
    fun k hk ↦ memLp_decoupledGrad_of_risk_int (hℱ_le t k) hD_meas hA1 hA2 hgrad_sm hℓ_int
      (hθ_in_meas t ht k hk.le) (hθ_dep_meas k) (hJ_in_int t ht k hk.le)
  have hg_L2 : ∀ k < K, MemLp (fun ω ↦ gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)) 2 P := by
    intro k hk
    have hpair_meas : Measurable[ℱ t k] (fun ω ↦ (θ_in t k ω, θ t ω)) :=
      (hθ_in_meas t ht k hk.le).measurable.prodMk (hθ_dep_meas k).measurable
    have hm_sq : Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2) P :=
      (hm_L2 k hk).integrable_norm_pow (by norm_num)
    exact memLp_grad_of_condLaw (D := D_pair) (f := grad_pair) (hℱ_le t k) hD_pair_meas
      hpair_meas ((hZ_in_meas t ht k hk).mono (hℱ_le t (k + 1)) le_rfl) (hZ_in_law t ht k hk)
      hgrad_pair_sm (fun p ↦ (hA2.2.2 p.1 p.2).1)
      ((integrable_const _).add (hm_sq.const_mul _))
      (Eventually.of_forall fun ω ↦ integral_norm_grad_sq_le hA2 (θ_in t k ω) (θ t ω))
  have hd_L2 : ∀ k, MemLp (d k) 2 P := fun k ↦ by
    by_cases hk : k < K
    · have heq : d k = fun ω ↦ gradℓ (θ_in t k ω) (Z_in t (k + 1) ω) -
          decoupledGrad D gradℓ (θ_in t k ω) (θ t ω) :=
        funext fun ω ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [heq]
      exact (hg_L2 k hk).sub (hm_L2 k hk)
    · have heq : d k = 0 := funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
      rw [heq]
      exact MemLp.zero
  refine ⟨hd_L2, isMartingaleDifference_iff.mpr
    ⟨fun k ↦ ?_, fun k ↦ (hd_L2 k).integrable one_le_two, fun k ↦ ?_⟩⟩
  · by_cases hk : k < K
    · have heq : d k = fun ω ↦ gradℓ (θ_in t k ω) (Z_in t (k + 1) ω) -
          decoupledGrad D gradℓ (θ_in t k ω) (θ t ω) :=
        funext fun ω ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [heq]
      have hg_sm : StronglyMeasurable[ℱ t (k + 1)]
          (fun ω ↦ gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)) :=
        hgrad_sm.comp_measurable
          (((hθ_in_meas t ht k hk.le).mono (hℱ_mono t k)).measurable.prodMk
            (hZ_in_meas t ht k hk))
      exact hg_sm.sub ((hm_sm k hk).mono (hℱ_mono t k))
    · have heq : d k = 0 := funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
      rw [heq]
      exact stronglyMeasurable_zero
  · by_cases hk : k < K
    · have heq : d k = fun ω ↦ gradℓ (θ_in t k ω) (Z_in t (k + 1) ω) -
          decoupledGrad D gradℓ (θ_in t k ω) (θ t ω) :=
        funext fun ω ↦ ite_eq_left_iff.mpr fun h ↦ absurd hk h
      rw [heq]
      have hpair_meas : Measurable[ℱ t k] (fun ω ↦ (θ_in t k ω, θ t ω)) :=
        (hθ_in_meas t ht k hk.le).measurable.prodMk (hθ_dep_meas k).measurable
      have hdis := condExp_disintegrate (D := D_pair) (f := grad_pair) (hℱ_le t k) hD_pair_meas
        hpair_meas ((hZ_in_meas t ht k hk).mono (hℱ_le t (k + 1)) le_rfl) (hZ_in_law t ht k hk)
        hgrad_pair_sm ((hg_L2 k hk).integrable one_le_two)
      have hm_ce : P[fun ω ↦ decoupledGrad D gradℓ (θ_in t k ω) (θ t ω) | ℱ t k] =
          fun ω ↦ decoupledGrad D gradℓ (θ_in t k ω) (θ t ω) :=
        condExp_of_stronglyMeasurable (hℱ_le t k) (hm_sm k hk)
          ((hm_L2 k hk).integrable one_le_two)
      filter_upwards [condExp_sub ((hg_L2 k hk).integrable one_le_two)
        ((hm_L2 k hk).integrable one_le_two) (ℱ t k), hdis] with ω hsub hdω
      have hsubω :
          P[(fun ω' ↦ gradℓ (θ_in t k ω') (Z_in t (k + 1) ω')) -
            fun ω' ↦ decoupledGrad D gradℓ (θ_in t k ω') (θ t ω') | ℱ t k] ω =
          (P[fun ω' ↦ gradℓ (θ_in t k ω') (Z_in t (k + 1) ω') | ℱ t k] -
            P[fun ω' ↦ decoupledGrad D gradℓ (θ_in t k ω') (θ t ω') | ℱ t k]) ω := hsub
      change P[(fun ω' ↦ gradℓ (θ_in t k ω') (Z_in t (k + 1) ω')) -
        fun ω' ↦ decoupledGrad D gradℓ (θ_in t k ω') (θ t ω') | ℱ t k] ω = 0
      rw [hsubω, Pi.sub_apply, hdω, hm_ce]
      exact sub_self _
    · have heq : d k = 0 := funext fun ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk
      rw [heq]
      change P[(0 : Ω → E) | ℱ t k] =ᵐ[P] 0
      rw [condExp_zero]

private lemma integrable_and_integral_norm_sum_grad_le {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    {T K : ℕ} {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (hθ_init : ∀ t < T, θ_in t 0 = θ t)
    (hθ_in_meas : ∀ t < T, ∀ k ≤ K, StronglyMeasurable[ℱ t k] (θ_in t k))
    (hZ_in_meas : ∀ t < T, ∀ k < K, Measurable[ℱ t (k + 1)] (Z_in t (k + 1)))
    (hZ_in_law : ∀ t < T, ∀ k < K, HasCondLaw (ℱ t k) P (fun ω ↦ D (θ t ω)) (Z_in t (k + 1)))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    {t : ℕ} (ht : t < T) :
    Integrable (fun ω ↦ ‖∑ k ∈ Finset.range K, gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)‖) P ∧
      ∫ ω, ‖∑ k ∈ Finset.range K, gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)‖ ∂P ≤
        Real.sqrt (2 * K) * σ₀ +
          Real.sqrt (2 * (K + σ₁ ^ 2)) *
            Real.sqrt (∑ k ∈ Finset.range K,
              ∫ ω, ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 ∂P) := by
  let d : ℕ → Ω → E := fun k ω ↦
    if k < K then gradℓ (θ_in t k ω) (Z_in t (k + 1) ω) -
      decoupledGrad D gradℓ (θ_in t k ω) (θ t ω) else 0
  let m : ℕ → Ω → E := fun k ω ↦ decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)
  obtain ⟨hd_L2, hd_md⟩ := gradNoise_memLp_and_isMartingaleDifference hℱ_mono hℱ_le hD_meas
    hA1 hA2 hgrad_sm hℓ_int hθ_init hθ_in_meas hZ_in_meas hZ_in_law hJ_in_int ht
  let _ : SigmaFiniteFiltration P (innerFiltration ℱ hℱ_mono hℱ_le t) :=
    sigmaFiniteFiltration_inner P ℱ hℱ_mono hℱ_le t
  let Dκ : Kernel E Z := ⟨D, hD_meas⟩
  have hDκ_markov : IsMarkovKernel Dκ := ⟨fun x ↦ inferInstance⟩
  have hDκ_sfin : IsSFiniteKernel Dκ := inferInstance
  let D_pair : E × E → Measure Z := fun p ↦ D p.2
  have hD_pair_meas : Measurable D_pair := hD_meas.comp measurable_snd
  have hℱ_monot : Monotone (ℱ t) := monotone_nat_of_le_succ (hℱ_mono t)
  have hθ_dep_meas : ∀ k, StronglyMeasurable[ℱ t k] (θ t) := fun k ↦ by
    rw [← hθ_init t ht]
    exact (hθ_in_meas t ht 0 (Nat.zero_le K)).mono (hℱ_monot (Nat.zero_le k))
  have hm_L2 : ∀ k < K, MemLp (m k) 2 P := fun k hk ↦
    memLp_decoupledGrad_of_risk_int (hℱ_le t k) hD_meas hA1 hA2 hgrad_sm hℓ_int
      (hθ_in_meas t ht k hk.le) (hθ_dep_meas k) (hJ_in_int t ht k hk.le)
  have hd_pyth := hd_md.integral_norm_martingaleSum_sq_eq hd_L2 K
  simp_rw [martingaleSum_def] at hd_pyth
  have hd_term_le : ∀ k < K, ∫ ω, ‖d k ω‖ ^ 2 ∂P ≤ σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖m k ω‖ ^ 2 ∂P := by
    intro k hk
    let f_diff : E × E → Z → E := fun p z ↦ gradℓ p.1 z - decoupledGrad D gradℓ p.1 p.2
    have hf_diff_sm : StronglyMeasurable (Function.uncurry f_diff) := by
      have hgrad'_sm :
          StronglyMeasurable (Function.uncurry (fun (p : E × E) (z : Z) ↦ gradℓ p.1 z)) :=
        hgrad_sm.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
      let Dκ' : Kernel (E × E) Z := Dκ.comap Prod.snd measurable_snd
      exact (hgrad_sm.comp_measurable
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
        ((hgrad'_sm.integral_kernel_prod_right (κ := Dκ')).comp_measurable measurable_fst)
    have hpair_meas : Measurable[ℱ t k] (fun ω ↦ (θ_in t k ω, θ t ω)) :=
      (hθ_in_meas t ht k hk.le).measurable.prodMk (hθ_dep_meas k).measurable
    have hm_sq : Integrable (fun ω ↦ ‖m k ω‖ ^ 2) P :=
      (hm_L2 k hk).integrable_norm_pow (by norm_num)
    have hdis := condExp_norm_sq_disintegrate (D := D_pair) (f := f_diff) (hℱ_le t k)
      hD_pair_meas hpair_meas ((hZ_in_meas t ht k hk).mono (hℱ_le t (k + 1)) le_rfl)
      (hZ_in_law t ht k hk) hf_diff_sm
      (fun p ↦ (hA2.2.2 p.1 p.2).1.sub (memLp_const _))
      ((integrable_const (σ₀ ^ 2)).add (hm_sq.const_mul (σ₁ ^ 2)))
      (Eventually.of_forall fun ω ↦ (hA2.2.2 (θ_in t k ω) (θ t ω)).2)
    have heq_fn : (fun ω ↦ ‖d k ω‖ ^ 2) =
        fun ω ↦ ‖f_diff (θ_in t k ω, θ t ω) (Z_in t (k + 1) ω)‖ ^ 2 := by
      ext ω; simp [d, f_diff, hk]
    rw [heq_fn, ← integral_condExp (hℱ_le t k)]
    have hae :
        P[fun ω ↦ ‖f_diff (θ_in t k ω, θ t ω) (Z_in t (k + 1) ω)‖ ^ 2 | ℱ t k] ≤ᵐ[P]
          (fun _ ↦ σ₀ ^ 2) + fun ω ↦ σ₁ ^ 2 * ‖m k ω‖ ^ 2 := by
      filter_upwards [hdis] with ω hdω
      rw [hdω]
      exact (hA2.2.2 (θ_in t k ω) (θ t ω)).2
    have hmono := integral_mono_ae integrable_condExp
      ((integrable_const (σ₀ ^ 2)).add (hm_sq.const_mul (σ₁ ^ 2))) hae
    simp only [Pi.add_apply] at hmono
    rw [integral_condExp (hℱ_le t k)] at hmono ⊢
    refine hmono.trans_eq ?_
    rw [integral_add (integrable_const (σ₀ ^ 2)) (hm_sq.const_mul (σ₁ ^ 2)),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hd_sum_le : ∫ ω, ‖∑ k ∈ Finset.range K, d k ω‖ ^ 2 ∂P ≤
      (K : ℝ) * σ₀ ^ 2 + σ₁ ^ 2 * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P := by
    rw [hd_pyth]
    calc ∑ k ∈ Finset.range K, ∫ ω, ‖d k ω‖ ^ 2 ∂P
        ≤ ∑ k ∈ Finset.range K, (σ₀ ^ 2 + σ₁ ^ 2 * ∫ ω, ‖m k ω‖ ^ 2 ∂P) :=
          Finset.sum_le_sum fun k hk ↦ hd_term_le k (Finset.mem_range.mp hk)
      _ = (K : ℝ) * σ₀ ^ 2 + σ₁ ^ 2 * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum]
  have hm_sum_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.range K, m k ω) 2 P :=
    memLp_finsetSum (Finset.range K) fun k hk ↦ hm_L2 k (Finset.mem_range.mp hk)
  have hm_sum_sq_le : ∫ ω, ‖∑ k ∈ Finset.range K, m k ω‖ ^ 2 ∂P ≤
      (K : ℝ) * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P := by
    have hpt : ∀ ω, ‖∑ k ∈ Finset.range K, m k ω‖ ^ 2 ≤
        (K : ℝ) * ∑ k ∈ Finset.range K, ‖m k ω‖ ^ 2 := fun ω ↦ by
      have hcs : ∀ s : Finset ℕ, (∑ k ∈ s, ‖m k ω‖) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, ‖m k ω‖ ^ 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ihs =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx,
            Nat.cast_add, Nat.cast_one]
          have hcross : 2 * ‖m x ω‖ * ∑ k ∈ s, ‖m k ω‖ ≤
              (s.card : ℝ) * ‖m x ω‖ ^ 2 + ∑ k ∈ s, ‖m k ω‖ ^ 2 := by
            calc
              2 * ‖m x ω‖ * ∑ k ∈ s, ‖m k ω‖
                  = ∑ k ∈ s, 2 * ‖m x ω‖ * ‖m k ω‖ := by
                    rw [Finset.mul_sum]
              _ ≤ ∑ k ∈ s, (‖m x ω‖ ^ 2 + ‖m k ω‖ ^ 2) :=
                    Finset.sum_le_sum fun k _ ↦ two_mul_le_add_sq _ _
              _ = (s.card : ℝ) * ‖m x ω‖ ^ 2 + ∑ k ∈ s, ‖m k ω‖ ^ 2 := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          nlinarith
      have h2 := hcs (Finset.range K)
      rw [Finset.card_range] at h2
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, ‖m k ω‖ :=
        Finset.sum_nonneg fun k _ ↦ norm_nonneg (m k ω)
      exact (sq_le_sq' (by linarith [norm_nonneg (∑ k ∈ Finset.range K, m k ω)])
        (norm_sum_le _ _)).trans h2
    have hsum_int : Integrable (fun ω ↦ (K : ℝ) * ∑ k ∈ Finset.range K, ‖m k ω‖ ^ 2) P :=
      (integrable_finsetSum _ fun k hk ↦
        (hm_L2 k (Finset.mem_range.mp hk)).integrable_norm_pow (by norm_num)).const_mul _
    refine (integral_mono (hm_sum_L2.integrable_norm_pow (by norm_num)) hsum_int hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun k hk ↦
      (hm_L2 k (Finset.mem_range.mp hk)).integrable_norm_pow (by norm_num)]
  let d_sum : Ω → E := fun ω ↦ ∑ k ∈ Finset.range K, d k ω
  let m_sum : Ω → E := fun ω ↦ ∑ k ∈ Finset.range K, m k ω
  have hd_sum_L2 : MemLp d_sum 2 P := memLp_finsetSum (Finset.range K) fun k _ ↦ hd_L2 k
  have hS_eq : (fun ω ↦ ∑ k ∈ Finset.range K, gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)) =
      fun ω ↦ d_sum ω + m_sum ω := by
    ext ω; dsimp only [d_sum, m_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [d, m, Finset.mem_range.mp hk]
  have hS_norm_eq :
      (fun ω ↦ ‖∑ k ∈ Finset.range K, gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)‖) =
        fun ω ↦ ‖d_sum ω + m_sum ω‖ :=
    funext fun ω ↦ congrArg norm (congrFun hS_eq ω)
  have hS_L2 : MemLp (fun ω ↦ d_sum ω + m_sum ω) 2 P := hd_sum_L2.add hm_sum_L2
  refine ⟨hS_norm_eq ▸ (hS_L2.integrable one_le_two).norm, ?_⟩
  have hS_sq_le : ∫ ω, ‖d_sum ω + m_sum ω‖ ^ 2 ∂P ≤
      2 * (K : ℝ) * σ₀ ^ 2 +
        2 * ((K : ℝ) + σ₁ ^ 2) * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P := by
    have hpt : ∀ ω, ‖d_sum ω + m_sum ω‖ ^ 2 ≤ 2 * ‖d_sum ω‖ ^ 2 + 2 * ‖m_sum ω‖ ^ 2 := fun ω ↦ by
      have hnn : -(‖d_sum ω‖ + ‖m_sum ω‖) ≤ ‖d_sum ω + m_sum ω‖ := by
        linarith [norm_nonneg (d_sum ω + m_sum ω), norm_nonneg (d_sum ω), norm_nonneg (m_sum ω)]
      have h2 := sq_le_sq' hnn (norm_add_le _ _)
      nlinarith [sq_nonneg (‖d_sum ω‖ - ‖m_sum ω‖)]
    have hdom_int : Integrable (fun ω ↦ 2 * ‖d_sum ω‖ ^ 2 + 2 * ‖m_sum ω‖ ^ 2) P :=
      ((hd_sum_L2.integrable_norm_pow (by norm_num)).const_mul 2).add
        ((hm_sum_L2.integrable_norm_pow (by norm_num)).const_mul 2)
    have hint := integral_mono (hS_L2.integrable_norm_pow (by norm_num)) hdom_int hpt
    rw [integral_add ((hd_sum_L2.integrable_norm_pow (by norm_num)).const_mul 2)
      ((hm_sum_L2.integrable_norm_pow (by norm_num)).const_mul 2),
      integral_const_mul, integral_const_mul] at hint
    linarith [hd_sum_le, hm_sum_sq_le]
  have hjensen : (∫ ω, ‖d_sum ω + m_sum ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖d_sum ω + m_sum ω‖ ^ 2 ∂P := by
    set c : ℝ := ∫ ω, ‖d_sum ω + m_sum ω‖ ∂P
    have hvar : 0 ≤ ∫ ω, (‖d_sum ω + m_sum ω‖ - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ω ↦ (‖d_sum ω + m_sum ω‖ - c) ^ 2) =
        fun ω ↦ ((fun x ↦ ‖d_sum x + m_sum x‖ ^ 2) - fun x ↦ 2 * c * ‖d_sum x + m_sum x‖) ω +
          c ^ 2 := by
      ext ω; simp only [Pi.sub_apply]; ring
    have hsq_int := hS_L2.integrable_norm_pow (by norm_num)
    have hn_int := (hS_L2.integrable one_le_two).norm
    rw [hexp, integral_add (hsq_int.sub (hn_int.const_mul (2 * c))) (integrable_const (c ^ 2))]
      at hvar
    simp only [Pi.sub_apply] at hvar
    rw [integral_sub hsq_int (hn_int.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hvar
    linarith
  rw [hS_norm_eq]
  have hsqrt1 : ∫ ω, ‖d_sum ω + m_sum ω‖ ∂P ≤
      Real.sqrt (2 * (K : ℝ) * σ₀ ^ 2 +
        2 * ((K : ℝ) + σ₁ ^ 2) * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P) :=
    Real.le_sqrt_of_sq_le (hjensen.trans hS_sq_le)
  have hsqrt2 :
      Real.sqrt (2 * (K : ℝ) * σ₀ ^ 2 +
        2 * ((K : ℝ) + σ₁ ^ 2) * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P) ≤
      Real.sqrt (2 * (K : ℝ)) * σ₀ +
        Real.sqrt (2 * ((K : ℝ) + σ₁ ^ 2)) *
          Real.sqrt (∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P) := by
    have hsubadd :
        Real.sqrt (2 * (K : ℝ) * σ₀ ^ 2 +
          2 * ((K : ℝ) + σ₁ ^ 2) * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P) ≤
        Real.sqrt (2 * (K : ℝ) * σ₀ ^ 2) +
          Real.sqrt (2 * ((K : ℝ) + σ₁ ^ 2) * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have ha : 0 ≤ 2 * (K : ℝ) * σ₀ ^ 2 := by positivity
      have hb : 0 ≤ 2 * ((K : ℝ) + σ₁ ^ 2) * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg (2 * (K : ℝ) * σ₀ ^ 2),
        Real.sqrt_nonneg (2 * ((K : ℝ) + σ₁ ^ 2) * ∑ k ∈ Finset.range K, ∫ ω, ‖m k ω‖ ^ 2 ∂P)]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ)), Real.sqrt_sq hA2.1,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * ((K : ℝ) + σ₁ ^ 2))] at hsubadd
    exact hsubadd
  exact hsqrt1.trans hsqrt2

/-- **Per-epoch descent bound** (`\eqref{eq:ee}`): combining inner-loop descent with the
martingale-difference cumulative drift estimate when $|J(\theta; \theta_1) - J(\theta; \theta_2)|
\le \tilde{L}\varepsilon \|\theta_1 - \theta_2\|$. -/
theorem lazy_epoch_descent_of_risk_lip {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ L_tilde ε γ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hL_tilde : 0 ≤ L_tilde) (hε : 0 ≤ ε)
    (hJ_lip : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    (hγ_nn : 0 ≤ γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1)
    {T K : ℕ} {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (hθ_init : ∀ t < T, θ_in t 0 = θ t)
    (hθ_epoch : ∀ t < T, θ (t + 1) = θ_in t K)
    (hθ_in_meas : ∀ t < T, ∀ k ≤ K, StronglyMeasurable[ℱ t k] (θ_in t k))
    (hZ_in_meas : ∀ t < T, ∀ k < K, Measurable[ℱ t (k + 1)] (Z_in t (k + 1)))
    (hZ_in_law : ∀ t < T, ∀ k < K, HasCondLaw (ℱ t k) P (fun ω ↦ D (θ t ω)) (Z_in t (k + 1)))
    (hstep : ∀ t < T, ∀ k < K, ∀ ω,
      θ_in t (k + 1) ω = θ_in t k ω - γ • gradℓ (θ_in t k ω) (Z_in t (k + 1) ω))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    (hV_succ_int : ∀ t < T, Integrable (fun ω ↦ performativeRisk D ℓ (θ (t + 1) ω)) P)
    {t : ℕ} (ht : t < T) :
    (γ / 4) * ∑ k ∈ Finset.range K, ∫ ω, ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 ∂P ≤
      (∫ ω, decoupledRisk D ℓ (θ t ω) (θ t ω) ∂P -
        ∫ ω, decoupledRisk D ℓ (θ (t + 1) ω) (θ (t + 1) ω) ∂P) +
      γ * L_tilde * ε * (Real.sqrt (2 * K) * σ₀ + 2 * (K + σ₁ ^ 2) * L_tilde * ε) +
      (L * K / 2) * σ₀ ^ 2 * γ ^ 2 := by
  have hdd := inner_loop_descent hℱ_mono hℱ_le hD_meas hA1 hA2 hℓ_sm hgrad_sm hℓ_int
    hγ_nn hγ_le hθ_init hθ_epoch hθ_in_meas hZ_in_meas hZ_in_law hstep hJ_in_int ht
  obtain ⟨hS_int, hS_le⟩ := integrable_and_integral_norm_sum_grad_le hℱ_mono hℱ_le hD_meas
    hA1 hA2 hgrad_sm hℓ_int hθ_init hθ_in_meas hZ_in_meas hZ_in_law hJ_in_int ht
  have hJ_next_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ (t + 1) ω) (θ t ω)) P := by
    rw [hθ_epoch t ht]; exact hJ_in_int t ht K le_rfl
  have hV_next_int : Integrable (fun ω ↦ decoupledRisk D ℓ (θ (t + 1) ω) (θ (t + 1) ω)) P :=
    hV_succ_int t ht
  have hdrift_eq : ∀ ω, ‖θ (t + 1) ω - θ t ω‖ =
      γ * ‖∑ k ∈ Finset.range K, gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)‖ := fun ω ↦ by
    have hsub := inner_iterate_sub_eq_neg_smul_sum (θ := θ t ω) (θ_in := fun k ↦ θ_in t k ω)
      (Z_in := fun k ↦ Z_in t k ω) (congrFun (hθ_init t ht) ω)
      (fun k hk ↦ hstep t ht k hk ω) (le_rfl : K ≤ K)
    rw [hθ_epoch t ht, hsub, norm_smul, norm_neg, Real.norm_of_nonneg hγ_nn]
  have hJ_shift :
      ∫ ω, decoupledRisk D ℓ (θ (t + 1) ω) (θ (t + 1) ω) ∂P -
        ∫ ω, decoupledRisk D ℓ (θ (t + 1) ω) (θ t ω) ∂P ≤
      γ * L_tilde * ε * ∫ ω, ‖∑ k ∈ Finset.range K, gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)‖ ∂P := by
    rw [← integral_sub hV_next_int hJ_next_int]
    have h1 : ∫ ω, (decoupledRisk D ℓ (θ (t + 1) ω) (θ (t + 1) ω) -
        decoupledRisk D ℓ (θ (t + 1) ω) (θ t ω)) ∂P ≤
        ∫ ω, (L_tilde * ε * γ) *
          ‖∑ k ∈ Finset.range K, gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)‖ ∂P := by
      refine integral_mono (hV_next_int.sub hJ_next_int) (hS_int.const_mul _) fun ω ↦ ?_
      refine (le_abs_self _).trans ((hJ_lip _ _ _).trans_eq ?_)
      rw [hdrift_eq ω]; ring
    rw [integral_const_mul] at h1
    refine h1.trans_eq ?_
    ring
  set M : ℝ := ∑ k ∈ Finset.range K, ∫ ω, ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 ∂P
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hyoung :
      γ * L_tilde * ε * (Real.sqrt (2 * (K + σ₁ ^ 2)) * Real.sqrt M) ≤
        γ * L_tilde * ε * (2 * (K + σ₁ ^ 2) * L_tilde * ε) + (γ / 4) * M := by
    have h2ab := two_mul_le_add_sq (Real.sqrt (2 * ((K : ℝ) + σ₁ ^ 2)) * L_tilde * ε)
      (Real.sqrt M / 2)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * ((K : ℝ) + σ₁ ^ 2)),
      div_pow, Real.sq_sqrt hM_nn] at h2ab
    have hmul := mul_le_mul_of_nonneg_left h2ab hγ_nn
    linarith
  have hdrift_mul := mul_le_mul_of_nonneg_left hS_le (by positivity : 0 ≤ γ * L_tilde * ε)
  linarith

end MartingaleDrift

/-! ### Inner-to-Outer Gradient Lower Bound (Repaired with $L^2 G^2$) -/

section InnerOuterGradientLowerBound

private lemma norm_inner_iterate_sub_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gradℓ : E → Z → E} {G γ : ℝ} (hA3 : HasBoundedGrad gradℓ G) (hγ_nn : 0 ≤ γ)
    {θ : E} {θ_in : ℕ → E} {Z_in : ℕ → Z} {K : ℕ}
    (h0 : θ_in 0 = θ)
    (hstep : ∀ k < K, θ_in (k + 1) = θ_in k - γ • gradℓ (θ_in k) (Z_in (k + 1)))
    {k : ℕ} (hk : k ≤ K) :
    ‖θ_in k - θ‖ ≤ (k : ℝ) * γ * G := by
  induction k with
  | zero => simp [h0]
  | succ m ih =>
    have hm : m < K := Nat.lt_of_succ_le hk
    rw [hstep m hm, sub_right_comm]
    have htri : ‖(θ_in m - θ) - γ • gradℓ (θ_in m) (Z_in (m + 1))‖ ≤
        ‖θ_in m - θ‖ + ‖γ • gradℓ (θ_in m) (Z_in (m + 1))‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg hγ_nn] at htri
    have hg_bd : γ * ‖gradℓ (θ_in m) (Z_in (m + 1))‖ ≤ γ * G :=
      mul_le_mul_of_nonneg_left (hA3.2 _ _) hγ_nn
    push_cast
    linarith [ih hm.le]

private lemma sum_range_sq_le_cube_div_three (K : ℕ) :
    ∑ k ∈ Finset.range K, (k : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 / 3 := by
  induction K with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Inner-to-outer stationary gradient lower bound** (Appendix E, repaired with $L^2 G^2$):
under A1, A2, and A3,
$\sum_{k=0}^{K-1} \mathbb{E}[\|\nabla J(\theta_{t,k}; \theta_t)\|^2] \ge
\frac{K}{2} \mathbb{E}[\|\nabla J(\theta_t; \theta_t)\|^2] - L^2 G^2 \gamma^2 \frac{K^3}{3}$. -/
theorem sum_inner_grad_norm_sq_ge {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ G γ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hA3 : HasBoundedGrad gradℓ G)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    (hγ_nn : 0 ≤ γ)
    {T K : ℕ} {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (hθ_init : ∀ t < T, θ_in t 0 = θ t)
    (hθ_in_meas : ∀ t < T, ∀ k ≤ K, StronglyMeasurable[ℱ t k] (θ_in t k))
    (hstep : ∀ t < T, ∀ k < K, ∀ ω,
      θ_in t (k + 1) ω = θ_in t k ω - γ • gradℓ (θ_in t k ω) (Z_in t (k + 1) ω))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    {t : ℕ} (ht : t < T) :
    ((K : ℝ) / 2) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P -
        L ^ 2 * G ^ 2 * γ ^ 2 * ((K : ℝ) ^ 3 / 3) ≤
      ∑ k ∈ Finset.range K, ∫ ω, ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 ∂P := by
  have hθ_meas : StronglyMeasurable[ℱ t 0] (θ t) := by
    rw [← hθ_init t ht]; exact hθ_in_meas t ht 0 (Nat.zero_le K)
  have hV_int : Integrable (fun ω ↦ performativeRisk D ℓ (θ t ω)) P := by
    have h0 := hJ_in_int t ht 0 (Nat.zero_le K)
    rw [hθ_init t ht] at h0
    exact h0
  have houter_sq_int : Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2) P :=
    (memLp_decoupledGrad_of_risk_int (hℱ_le t 0) hD_meas hA1 hA2 hgrad_sm hℓ_int
      hθ_meas hθ_meas hV_int).integrable_norm_pow (by norm_num)
  have hk_term : ∀ k < K,
      (1 / 2 : ℝ) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P -
          L ^ 2 * G ^ 2 * γ ^ 2 * (k : ℝ) ^ 2 ≤
        ∫ ω, ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 ∂P := by
    intro k hk
    have hinner_sq_int :
        Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2) P :=
      (memLp_decoupledGrad_of_risk_int le_rfl hD_meas hA1 hA2 hgrad_sm hℓ_int
        ((hθ_in_meas t ht k hk.le).mono (hℱ_le t k)) (hθ_meas.mono (hℱ_le t 0))
        (hJ_in_int t ht k hk.le)).integrable_norm_pow (by norm_num)
    have hpt : ∀ ω,
        (1 / 2 : ℝ) * ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 -
            L ^ 2 * G ^ 2 * γ ^ 2 * (k : ℝ) ^ 2 ≤
          ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 := by
      intro ω
      set u := decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)
      set v := decoupledGrad D gradℓ (θ t ω) (θ t ω)
      have hv_split : ‖v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖u - v‖ ^ 2 := by
        have htri : ‖v‖ ≤ ‖u‖ + ‖u - v‖ := by
          calc
            ‖v‖ = ‖u - (u - v)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖u‖ + ‖u - v‖ := norm_sub_le _ _
        have hsq := sq_le_sq' (by linarith [norm_nonneg v, norm_nonneg u, norm_nonneg (u - v)]) htri
        nlinarith [sq_nonneg (‖u‖ - ‖u - v‖)]
      have huv_lip : ‖u - v‖ ≤ L * ‖θ_in t k ω - θ t ω‖ :=
        norm_decoupledGrad_sub_le hA1 hA2 (θ_in t k ω) (θ t ω) (θ t ω)
      have hiter_bd : ‖θ_in t k ω - θ t ω‖ ≤ (k : ℝ) * γ * G :=
        norm_inner_iterate_sub_le (θ := θ t ω) (θ_in := fun j ↦ θ_in t j ω)
          (Z_in := fun j ↦ Z_in t j ω) hA3 hγ_nn (congrFun (hθ_init t ht) ω)
          (fun j hj ↦ hstep t ht j hj ω) hk.le
      have hL_nn : 0 ≤ L := (hA1.1 (Z_in t (k + 1) ω)).nonneg
      have huv_le : ‖u - v‖ ≤ L * ((k : ℝ) * γ * G) :=
        huv_lip.trans (mul_le_mul_of_nonneg_left hiter_bd hL_nn)
      have huv_sq : ‖u - v‖ ^ 2 ≤ L ^ 2 * G ^ 2 * γ ^ 2 * (k : ℝ) ^ 2 := by
        calc
          ‖u - v‖ ^ 2 ≤ (L * ((k : ℝ) * γ * G)) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (u - v)]) huv_le
          _ = L ^ 2 * G ^ 2 * γ ^ 2 * (k : ℝ) ^ 2 := by ring
      linarith
    have hint := integral_mono ((houter_sq_int.const_mul (1 / 2 : ℝ)).sub (integrable_const _))
      hinner_sq_int hpt
    simp only [Pi.sub_apply] at hint
    rw [integral_sub (houter_sq_int.const_mul (1 / 2 : ℝ)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hint
    exact hint
  have hsum_ge :
      ∑ k ∈ Finset.range K,
          ((1 / 2 : ℝ) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P -
            L ^ 2 * G ^ 2 * γ ^ 2 * (k : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.range K, ∫ ω, ‖decoupledGrad D gradℓ (θ_in t k ω) (θ t ω)‖ ^ 2 ∂P :=
    Finset.sum_le_sum fun k hk ↦ hk_term k (Finset.mem_range.mp hk)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_ge
  have hcube := mul_le_mul_of_nonneg_left (sum_range_sq_le_cube_div_three K)
    (by positivity : 0 ≤ L ^ 2 * G ^ 2 * γ ^ 2)
  linarith

end InnerOuterGradientLowerBound

/-! ### Theorem 2 (`\label{thm2}`, `\eqref{eq:lazydeploy}`): Lazy Deployment Convergence -/

section Theorem2

/-- Double-loop lazy deployment SGD trajectory (`\eqref{algo:sgdld}`): for $T$ outer deployments
and $K$ inner updates per deployment with step size $\gamma \ge 0$,
$\theta_{t,0} = \theta_t$,
$\theta_{t,k+1} = \theta_{t,k} - \gamma \nabla\ell(\theta_{t,k}; Z_{t,k+1})$ with
$Z_{t,k+1} \mid \mathcal{F}_{t,k} \sim \mathcal{D}(\theta_t)$, and
$\theta_{t+1} = \theta_{t,K}$. -/
def IsLazyDeploymentTrajectory {Ω E Z : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Module ℝ E] [MeasurableSpace Z]
    (ℱ : ℕ → ℕ → MeasurableSpace Ω) (P : Measure Ω)
    (D : E → Measure Z) (gradℓ : E → Z → E)
    (T K : ℕ) (θ : ℕ → Ω → E) (θ_in : ℕ → ℕ → Ω → E) (Z_in : ℕ → ℕ → Ω → Z)
    (γ : ℝ) : Prop :=
  (∀ t < T, θ_in t 0 = θ t) ∧
  (∀ t < T, θ (t + 1) = θ_in t K) ∧
  (∀ t < T, ∀ k ≤ K, StronglyMeasurable[ℱ t k] (θ_in t k)) ∧
  (∀ t < T, ∀ k < K, Measurable[ℱ t (k + 1)] (Z_in t (k + 1))) ∧
  (∀ t < T, ∀ k < K, HasCondLaw (ℱ t k) P (fun ω ↦ D (θ t ω)) (Z_in t (k + 1))) ∧
  (0 ≤ γ) ∧
  (∀ t < T, ∀ k < K, ∀ ω,
    θ_in t (k + 1) ω = θ_in t k ω - γ • gradℓ (θ_in t k ω) (Z_in t (k + 1) ω))

/-- Unfolding lemma for `IsLazyDeploymentTrajectory`. -/
@[simp]
theorem isLazyDeploymentTrajectory_iff {Ω E Z : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [Module ℝ E] [MeasurableSpace Z]
    (ℱ : ℕ → ℕ → MeasurableSpace Ω) (P : Measure Ω)
    (D : E → Measure Z) (gradℓ : E → Z → E)
    (T K : ℕ) (θ : ℕ → Ω → E) (θ_in : ℕ → ℕ → Ω → E) (Z_in : ℕ → ℕ → Ω → Z)
    (γ : ℝ) :
    IsLazyDeploymentTrajectory ℱ P D gradℓ T K θ θ_in Z_in γ ↔
      (∀ t < T, θ_in t 0 = θ t) ∧
      (∀ t < T, θ (t + 1) = θ_in t K) ∧
      (∀ t < T, ∀ k ≤ K, StronglyMeasurable[ℱ t k] (θ_in t k)) ∧
      (∀ t < T, ∀ k < K, Measurable[ℱ t (k + 1)] (Z_in t (k + 1))) ∧
      (∀ t < T, ∀ k < K, HasCondLaw (ℱ t k) P (fun ω ↦ D (θ t ω)) (Z_in t (k + 1))) ∧
      (0 ≤ γ) ∧
      (∀ t < T, ∀ k < K, ∀ ω,
        θ_in t (k + 1) ω = θ_in t k ω - γ • gradℓ (θ_in t k ω) (Z_in t (k + 1) ω)) :=
  Iff.rfl

private lemma step_bound_lazy_of_horizon_ge {L σ₁ : ℝ} {T K : ℕ}
    (_hL : 0 ≤ L) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 / (K : ℝ) ^ 2 ≤ (T : ℝ)) :
    L * (1 + σ₁ ^ 2) * (1 / ((K : ℝ) * Real.sqrt T)) ≤ 1 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hdenom_pos : 0 < (K : ℝ) * Real.sqrt T := mul_pos hK_pos hsqrt_pos
  have hsq : (L * (1 + σ₁ ^ 2)) ^ 2 ≤ ((K : ℝ) * Real.sqrt T) ^ 2 := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hK_pos)).mp hT_large
    calc
      (L * (1 + σ₁ ^ 2)) ^ 2 = L ^ 2 * (1 + σ₁ ^ 2) ^ 2 := by ring
      _ ≤ (T : ℝ) * (K : ℝ) ^ 2 := h1
      _ = (K : ℝ) ^ 2 * (Real.sqrt T) ^ 2 := by rw [Real.sq_sqrt hT_pos.le]; ring
      _ = ((K : ℝ) * Real.sqrt T) ^ 2 := by ring
  have hle : L * (1 + σ₁ ^ 2) ≤ (K : ℝ) * Real.sqrt T := by
    simpa [Real.sqrt_sq hdenom_pos.le] using Real.le_sqrt_of_sq_le hsq
  calc
    L * (1 + σ₁ ^ 2) * (1 / ((K : ℝ) * Real.sqrt T))
        = (L * (1 + σ₁ ^ 2)) / ((K : ℝ) * Real.sqrt T) := by ring
    _ ≤ ((K : ℝ) * Real.sqrt T) / ((K : ℝ) * Real.sqrt T) :=
        div_le_div_of_nonneg_right hle hdenom_pos.le
    _ = 1 := div_self hdenom_pos.ne'

/-- **General-step-size outer average convergence for lazy deployment** (Appendix E, line 1000,
repaired with $L^2 G^2$): for any $\gamma > 0$ satisfying $L(1 + \sigma_1^2)\gamma \le 1$,
$K \ge 1$, and $T \ge 1$,
$$
\frac{1}{T}\sum_{t=0}^{T-1}\mathbb{E}\bigl[\|\nabla J(\theta_t; \theta_t)\|^2\bigr]
\le \frac{8\Delta_0}{\gamma K T} + 4 L \sigma_0^2 \gamma + \frac{2}{3}\gamma^2 L^2 G^2 K^2
  + \frac{8\tilde{L}\epsilon}{K}\Bigl(\sqrt{2K}\sigma_0 + 2(K + \sigma_1^2)\tilde{L}\epsilon\Bigr).
$$ -/
theorem lazyDeployment_avg_grad_sq_le_of_risk_lip {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ G L_tilde ε γ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hA3 : HasBoundedGrad gradℓ G)
    (hL_tilde : 0 ≤ L_tilde) (hε : 0 ≤ ε)
    (hJ_lip : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    (hγ_pos : 0 < γ) (hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1)
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K)
    {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (htraj : IsLazyDeploymentTrajectory ℱ P D gradℓ T K θ θ_in Z_in γ)
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    (hV_int : ∀ t ≤ T, Integrable (fun ω ↦ performativeRisk D ℓ (θ t ω)) P) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / (γ * (K : ℝ) * (T : ℝ)) +
        4 * L * σ₀ ^ 2 * γ +
        (2 / 3 : ℝ) * γ ^ 2 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 2 +
        (8 * L_tilde * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * L_tilde * ε) := by
  rcases htraj with ⟨hθ_init, hθ_epoch, hθ_in_meas, hZ_in_meas, hZ_in_law, hγ_nn, hstep⟩
  set C_bias : ℝ :=
    γ * L_tilde * ε * (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * L_tilde * ε) +
      (L * (K : ℝ) / 2) * σ₀ ^ 2 * γ ^ 2
  have h_epoch : ∀ t < T,
      (γ * (K : ℝ) / 8) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
        (∫ ω, decoupledRisk D ℓ (θ t ω) (θ t ω) ∂P -
          ∫ ω, decoupledRisk D ℓ (θ (t + 1) ω) (θ (t + 1) ω) ∂P) +
        (1 / 12 : ℝ) * γ ^ 3 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 3 + C_bias := by
    intro t ht
    have hee := lazy_epoch_descent_of_risk_lip hℱ_mono hℱ_le hD_meas hA1 hA2 hL_tilde hε hJ_lip
      hℓ_sm hgrad_sm hℓ_int hγ_nn hγ_le hθ_init hθ_epoch hθ_in_meas hZ_in_meas hZ_in_law hstep
      hJ_in_int (fun s hs ↦ hV_int (s + 1) (Nat.succ_le_of_lt hs)) ht
    have hlow := sum_inner_grad_norm_sq_ge hℱ_le hD_meas hA1 hA2 hA3 hgrad_sm hℓ_int hγ_nn
      hθ_init hθ_in_meas hstep hJ_in_int ht
    have hlow_mul := mul_le_mul_of_nonneg_left hlow (div_nonneg hγ_nn (by norm_num : (0 : ℝ) ≤ 4))
    have hlow_alg :
        (γ * (K : ℝ) / 8) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P -
          (1 / 12 : ℝ) * γ ^ 3 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 3 =
        (γ / 4) *
          (((K : ℝ) / 2) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P -
            L ^ 2 * G ^ 2 * γ ^ 2 * ((K : ℝ) ^ 3 / 3)) := by ring
    dsimp only [C_bias]
    linarith
  have hsum :
      ∑ t ∈ Finset.range T,
          (γ * (K : ℝ) / 8) * ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
        ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) -
          ∫ ω, decoupledRisk D ℓ (θ T ω) (θ T ω) ∂P) +
        (T : ℝ) * ((1 / 12 : ℝ) * γ ^ 3 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 3 + C_bias) := by
    have hs := Finset.sum_le_sum fun t ht ↦ h_epoch t (Finset.mem_range.mp ht)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_sub',
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hs
    linarith
  have hlStar_le : lStar ≤ ∫ ω, decoupledRisk D ℓ (θ T ω) (θ T ω) ∂P := by
    have hpt : ∀ ω, lStar ≤ decoupledRisk D ℓ (θ T ω) (θ T ω) := fun ω ↦ by
      have h1 : ∫ _, lStar ∂(D (θ T ω)) ≤ ∫ z, ℓ (θ T ω) z ∂(D (θ T ω)) :=
        integral_mono (integrable_const lStar) (hℓ_int (θ T ω) (θ T ω)) fun z ↦
          hA1.2 (θ T ω) z
      simpa [decoupledRisk_def] using h1
    have hi := integral_mono (integrable_const lStar) (hV_int T le_rfl) hpt
    simpa using hi
  rw [← Finset.mul_sum] at hsum
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hscale_pos : 0 < 8 / (γ * (K : ℝ) * (T : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (by linarith :
    (γ * (K : ℝ) / 8) * ∑ t ∈ Finset.range T, ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P ≤
      ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) +
      (T : ℝ) * ((1 / 12 : ℝ) * γ ^ 3 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 3 + C_bias)) hscale_pos.le
  have hlhs_eq :
      (8 / (γ * (K : ℝ) * (T : ℝ))) *
        ((γ * (K : ℝ) / 8) *
          ∑ t ∈ Finset.range T, ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2 ∂P := by
    field_simp [hγ_pos.ne', hK_pos.ne', hT_pos.ne']
  have hrhs_eq :
      (8 / (γ * (K : ℝ) * (T : ℝ))) *
        (((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) +
          (T : ℝ) * ((1 / 12 : ℝ) * γ ^ 3 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 3 + C_bias)) =
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / (γ * (K : ℝ) * (T : ℝ)) +
        4 * L * σ₀ ^ 2 * γ +
        (2 / 3 : ℝ) * γ ^ 2 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 2 +
        (8 * L_tilde * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * L_tilde * ε) := by
    dsimp only [C_bias]
    field_simp [hγ_pos.ne', hK_pos.ne', hT_pos.ne']
    ring
  linarith

private lemma lazyDeployment_integrable_outer_grad_sq {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ γ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    {T K : ℕ} {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (htraj : IsLazyDeploymentTrajectory ℱ P D gradℓ T K θ θ_in Z_in γ)
    (hV_int : ∀ t ≤ T, Integrable (fun ω ↦ performativeRisk D ℓ (θ t ω)) P)
    {t : ℕ} (ht : t < T) :
    Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2) P := by
  have hθ_meas : StronglyMeasurable[ℱ t 0] (θ t) := by
    rw [← htraj.1 t ht]; exact htraj.2.2.1 t ht 0 (Nat.zero_le K)
  exact (memLp_decoupledGrad_of_risk_int (hℱ_le t 0) hD_meas hA1 hA2 hgrad_sm hℓ_int
    hθ_meas hθ_meas (hV_int t ht.le)).integrable_norm_pow (by norm_num)

/-- **Theorem 2 (`\label{thm2}`, `\eqref{eq:lazydeploy}`, general Lipschitz form)**: with
constant step size $\gamma = 1 / (K\sqrt{T})$, $K \ge 1$,
$T \ge \max\{1, L^2(1 + \sigma_1^2)^2 / K^2\}$,
and an independent uniform stopping index $\mathsf{T} \sim \mathrm{Unif}\{0, \dots, T - 1\}$,
$$
\mathbb{E}\bigl[\|\nabla J(\theta_{\mathsf{T}}; \theta_{\mathsf{T}})\|^2\bigr]
\le \frac{8\Delta_0}{\sqrt{T}} + \frac{4 L \sigma_0^2}{K \sqrt{T}} + \frac{2 L^2 G^2}{3 T}
  + \frac{8\tilde{L}\epsilon}{K}\Bigl(\sqrt{2K}\sigma_0 + 2(K + \sigma_1^2)\tilde{L}\epsilon\Bigr).
$$ -/
theorem lazyDeployment_prod_rate_of_risk_lip {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ G L_tilde ε : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hA3 : HasBoundedGrad gradℓ G)
    (hL_tilde : 0 ≤ L_tilde) (hε : 0 ≤ ε)
    (hJ_lip : ∀ θ θ₁ θ₂ : E,
      |decoupledRisk D ℓ θ θ₁ - decoupledRisk D ℓ θ θ₂| ≤ L_tilde * ε * ‖θ₁ - θ₂‖)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    (hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 / (K : ℝ) ^ 2 ≤ (T : ℝ))
    {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (htraj : IsLazyDeploymentTrajectory ℱ P D gradℓ T K θ θ_in Z_in
      (1 / ((K : ℝ) * Real.sqrt T)))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    (hV_int : ∀ t ≤ T, Integrable (fun ω ↦ performativeRisk D ℓ (θ t ω)) P) :
    ∫ p : Ω × Fin T,
        ‖decoupledGrad D gradℓ (θ p.2.val p.1) (θ p.2.val p.1)‖ ^ 2
        ∂(P.prod (uniformFinMeasure T hT)) ≤
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T +
        4 * L * σ₀ ^ 2 / ((K : ℝ) * Real.sqrt T) +
        2 * L ^ 2 * G ^ 2 / (3 * (T : ℝ)) +
        (8 * L_tilde * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * L_tilde * ε) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure (D (θ 0 ω₀))
  have hL_nn : 0 ≤ L := (hA1.1 z₀).nonneg
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  set γ : ℝ := 1 / ((K : ℝ) * Real.sqrt T)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le : L * (1 + σ₁ ^ 2) * γ ≤ 1 :=
    step_bound_lazy_of_horizon_ge hL_nn hT hK hT_large
  have havg := lazyDeployment_avg_grad_sq_le_of_risk_lip hℱ_mono hℱ_le hD_meas hA1 hA2 hA3
    hL_tilde hε hJ_lip hℓ_sm hgrad_sm hℓ_int hγ_pos hγ_le hT hK htraj hJ_in_int hV_int
  have hgradJ_int : ∀ t < T,
      Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2) P :=
    fun t ht ↦ lazyDeployment_integrable_outer_grad_sq hℱ_le hD_meas hA1 hA2 hgrad_sm hℓ_int
      htraj hV_int ht
  rw [integral_prod_uniformFinMeasure hT hgradJ_int]
  have hrhs_eq :
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / (γ * (K : ℝ) * (T : ℝ)) +
        4 * L * σ₀ ^ 2 * γ +
        (2 / 3 : ℝ) * γ ^ 2 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 2 +
        (8 * L_tilde * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * L_tilde * ε) =
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T +
        4 * L * σ₀ ^ 2 / ((K : ℝ) * Real.sqrt T) +
        2 * L ^ 2 * G ^ 2 / (3 * (T : ℝ)) +
        (8 * L_tilde * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * L_tilde * ε) := by
    dsimp only [γ]
    have h1 :
        8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) /
            (1 / ((K : ℝ) * Real.sqrt T) * (K : ℝ) * (T : ℝ)) =
          8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T := by
      have hd : 1 / ((K : ℝ) * Real.sqrt T) * (K : ℝ) * (T : ℝ) = Real.sqrt T := by
        calc
          1 / ((K : ℝ) * Real.sqrt T) * (K : ℝ) * (T : ℝ)
              = ((K : ℝ) / (K : ℝ)) * ((Real.sqrt T * Real.sqrt T) / Real.sqrt T) := by
                rw [Real.mul_self_sqrt hT_pos.le]; ring
          _ = 1 * Real.sqrt T := by
                rw [div_self hK_pos.ne', mul_div_cancel_right₀ _ hsqrt_pos.ne']
          _ = Real.sqrt T := one_mul _
      rw [hd]
    have h2 :
        4 * L * σ₀ ^ 2 * (1 / ((K : ℝ) * Real.sqrt T)) =
          4 * L * σ₀ ^ 2 / ((K : ℝ) * Real.sqrt T) := by ring
    have h3 :
        (2 / 3 : ℝ) * (1 / ((K : ℝ) * Real.sqrt T)) ^ 2 * L ^ 2 * G ^ 2 * (K : ℝ) ^ 2 =
          2 * L ^ 2 * G ^ 2 / (3 * (T : ℝ)) := by
      rw [one_div_pow, mul_pow, Real.sq_sqrt hT_pos.le]
      field_simp [hK_pos.ne', hT_pos.ne']
    rw [h1, h2, h3]
  linarith

/-- **Theorem 2 under Wasserstein sensitivity (`\label{thm2}`, `\eqref{eq:lazydeploy}`, W1 + W2)**:
specialization of `lazyDeployment_prod_rate_of_risk_lip` with $\tilde{L} = L_0$ via Lemma 2. -/
theorem lazyDeployment_prod_rate_of_w1 {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ G ε L₀ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hA3 : HasBoundedGrad gradℓ G)
    (hW1 : Performative.IsEpsilonSensitive D ε)
    (hW2 : HasLipschitzLossInData ℓ L₀)
    (hMom : ∀ θ : E, TauCeti.HasFiniteMoment 1 (D θ))
    (hd : Measurable (Function.uncurry (edist : Z → Z → ℝ≥0∞)))
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 / (K : ℝ) ^ 2 ≤ (T : ℝ))
    {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (htraj : IsLazyDeploymentTrajectory ℱ P D gradℓ T K θ θ_in Z_in
      (1 / ((K : ℝ) * Real.sqrt T)))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    (hV_int : ∀ t ≤ T, Integrable (fun ω ↦ performativeRisk D ℓ (θ t ω)) P) :
    ∫ p : Ω × Fin T,
        ‖decoupledGrad D gradℓ (θ p.2.val p.1) (θ p.2.val p.1)‖ ^ 2
        ∂(P.prod (uniformFinMeasure T hT)) ≤
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T +
        4 * L * σ₀ ^ 2 / ((K : ℝ) * Real.sqrt T) +
        2 * L ^ 2 * G ^ 2 / (3 * (T : ℝ)) +
        (8 * L₀ * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * L₀ * ε) := by
  have hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂) := fun θ₁ θ₂ ↦ by
    let Lip : ℝ≥0 := ⟨L₀, hW2.1⟩
    refine (hMom θ₂).integrable_of_lipschitzWith (K := Lip)
      (LipschitzWith.of_dist_le_mul fun z z' ↦ ?_)
    dsimp only [Lip]; rw [Real.dist_eq]; exact hW2.2 θ₁ z z'
  exact lazyDeployment_prod_rate_of_risk_lip hℱ_mono hℱ_le hD_meas hA1 hA2 hA3 hW2.1 hW1.nonneg
    (abs_decoupledRisk_sub_le_of_w1 hW1 hW2 hMom hd) hℓ_sm hgrad_sm hℓ_int hT hK hT_large
    htraj hJ_in_int hV_int

/-- **Theorem 2 under TV sensitivity and bounded loss (`\label{thm2}`, `\eqref{eq:lazydeploy}`,
C1 + C2)**: specialization of `lazyDeployment_prod_rate_of_risk_lip` with
$\tilde{L} = 2\ell_{\max}$ via Lemma 3. -/
theorem lazyDeployment_prod_rate_of_tv {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ G ε lMax : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hA3 : HasBoundedGrad gradℓ G)
    (hC1 : IsTVSensitive D ε)
    (hC2 : HasBoundedLoss ℓ lMax)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 / (K : ℝ) ^ 2 ≤ (T : ℝ))
    {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (htraj : IsLazyDeploymentTrajectory ℱ P D gradℓ T K θ θ_in Z_in
      (1 / ((K : ℝ) * Real.sqrt T)))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    (hV_int : ∀ t ≤ T, Integrable (fun ω ↦ performativeRisk D ℓ (θ t ω)) P) :
    ∫ p : Ω × Fin T,
        ‖decoupledGrad D gradℓ (θ p.2.val p.1) (θ p.2.val p.1)‖ ^ 2
        ∂(P.prod (uniformFinMeasure T hT)) ≤
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T +
        4 * L * σ₀ ^ 2 / ((K : ℝ) * Real.sqrt T) +
        2 * L ^ 2 * G ^ 2 / (3 * (T : ℝ)) +
        (8 * (2 * lMax) * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * (2 * lMax) * ε) := by
  have hℓ_meas : ∀ θ₀ : E, Measurable (ℓ θ₀) := fun θ₀ ↦
    hℓ_sm.measurable.comp (measurable_const.prodMk measurable_id)
  have hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂) := fun θ₁ θ₂ ↦
    Integrable.of_bound (hℓ_meas θ₁).aestronglyMeasurable lMax
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC2.2 θ₁ z)
  exact lazyDeployment_prod_rate_of_risk_lip hℱ_mono hℱ_le hD_meas hA1 hA2 hA3
    (mul_nonneg zero_le_two hC2.1) hC1.1
    (fun θ₀ θ₁ θ₂ ↦ abs_decoupledRisk_sub_le_of_tv hC1 hC2 (hℓ_meas θ₀) θ₁ θ₂)
    hℓ_sm hgrad_sm hℓ_int hT hK hT_large htraj hJ_in_int hV_int

/-- **Theorem 2 with explicit uniform stopping index $\mathsf{T} : \Omega \to \mathrm{Fin}\,T$
(W1 + W2)**: evaluates $\mathbb{E}[\|\nabla J(\theta_{\mathsf{T}}; \theta_{\mathsf{T}})\|^2]$
for any independent measurable stopping variable $\mathsf{T}$ with uniform law on
$\{0, \dots, T - 1\}$. -/
theorem lazyDeployment_stopping_rate_of_w1 {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ G ε L₀ : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hA3 : HasBoundedGrad gradℓ G)
    (hW1 : Performative.IsEpsilonSensitive D ε)
    (hW2 : HasLipschitzLossInData ℓ L₀)
    (hMom : ∀ θ : E, TauCeti.HasFiniteMoment 1 (D θ))
    (hd : Measurable (Function.uncurry (edist : Z → Z → ℝ≥0∞)))
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 / (K : ℝ) ^ 2 ≤ (T : ℝ))
    {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (htraj : IsLazyDeploymentTrajectory ℱ P D gradℓ T K θ θ_in Z_in
      (1 / ((K : ℝ) * Real.sqrt T)))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    (hV_int : ∀ t ≤ T, Integrable (fun ω ↦ performativeRisk D ℓ (θ t ω)) P)
    {R : Ω → Fin T} (hR : Measurable R)
    (hR_law : ∀ k : Fin T, P {ω | R ω = k} = ENNReal.ofReal ((T : ℝ)⁻¹))
    (hR_indep : ∀ k : Fin T,
      R ⟂ᵢ[P] fun ω ↦ ‖decoupledGrad D gradℓ (θ k.val ω) (θ k.val ω)‖ ^ 2) :
    ∫ ω, ‖decoupledGrad D gradℓ (θ (R ω).val ω) (θ (R ω).val ω)‖ ^ 2 ∂P ≤
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T +
        4 * L * σ₀ ^ 2 / ((K : ℝ) * Real.sqrt T) +
        2 * L ^ 2 * G ^ 2 / (3 * (T : ℝ)) +
        (8 * L₀ * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * L₀ * ε) := by
  have hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂) := fun θ₁ θ₂ ↦ by
    let Lip : ℝ≥0 := ⟨L₀, hW2.1⟩
    refine (hMom θ₂).integrable_of_lipschitzWith (K := Lip)
      (LipschitzWith.of_dist_le_mul fun z z' ↦ ?_)
    dsimp only [Lip]; rw [Real.dist_eq]; exact hW2.2 θ₁ z z'
  have hgradJ_int : ∀ t < T,
      Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2) P :=
    fun t ht ↦ lazyDeployment_integrable_outer_grad_sq hℱ_le hD_meas hA1 hA2 hgrad_sm hℓ_int
      htraj hV_int ht
  have hstop := integral_stopping_eq_weighted_avg
    (V := fun t ω ↦ ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2)
    hR (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg T)) hR_law hgradJ_int hR_indep
  have hprod := lazyDeployment_prod_rate_of_w1 hℱ_mono hℱ_le hD_meas hA1 hA2 hA3 hW1 hW2 hMom hd
    hℓ_sm hgrad_sm hT hK hT_large htraj hJ_in_int hV_int
  rw [integral_prod_uniformFinMeasure hT hgradJ_int] at hprod
  rw [hstop, ← Finset.mul_sum]
  exact hprod

/-- **Theorem 2 with explicit uniform stopping index $\mathsf{T} : \Omega \to \mathrm{Fin}\,T$
(C1 + C2)**: evaluates $\mathbb{E}[\|\nabla J(\theta_{\mathsf{T}}; \theta_{\mathsf{T}})\|^2]$
for any independent measurable stopping variable $\mathsf{T}$ with uniform law on
$\{0, \dots, T - 1\}$. -/
theorem lazyDeployment_stopping_rate_of_tv {Ω E Z : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω}
    (hℱ_mono : ∀ t k, ℱ t k ≤ ℱ t (k + 1)) (hℱ_le : ∀ t k, ℱ t k ≤ mΩ)
    {D : E → Measure Z} [∀ θ, IsProbabilityMeasure (D θ)] (hD_meas : Measurable D)
    {ℓ : E → Z → ℝ} {gradℓ : E → Z → E} {L lStar σ₀ σ₁ G ε lMax : ℝ}
    (hA1 : HasSmoothBoundedBelowLoss ℓ gradℓ L lStar)
    (hA2 : HasGradVarianceBound D gradℓ σ₀ σ₁)
    (hA3 : HasBoundedGrad gradℓ G)
    (hC1 : IsTVSensitive D ε)
    (hC2 : HasBoundedLoss ℓ lMax)
    (hℓ_sm : StronglyMeasurable (Function.uncurry ℓ))
    (hgrad_sm : StronglyMeasurable (Function.uncurry gradℓ))
    {T K : ℕ} (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hT_large : L ^ 2 * (1 + σ₁ ^ 2) ^ 2 / (K : ℝ) ^ 2 ≤ (T : ℝ))
    {θ : ℕ → Ω → E} {θ_in : ℕ → ℕ → Ω → E} {Z_in : ℕ → ℕ → Ω → Z}
    (htraj : IsLazyDeploymentTrajectory ℱ P D gradℓ T K θ θ_in Z_in
      (1 / ((K : ℝ) * Real.sqrt T)))
    (hJ_in_int : ∀ t < T, ∀ k ≤ K, Integrable (fun ω ↦ decoupledRisk D ℓ (θ_in t k ω) (θ t ω)) P)
    (hV_int : ∀ t ≤ T, Integrable (fun ω ↦ performativeRisk D ℓ (θ t ω)) P)
    {R : Ω → Fin T} (hR : Measurable R)
    (hR_law : ∀ k : Fin T, P {ω | R ω = k} = ENNReal.ofReal ((T : ℝ)⁻¹))
    (hR_indep : ∀ k : Fin T,
      R ⟂ᵢ[P] fun ω ↦ ‖decoupledGrad D gradℓ (θ k.val ω) (θ k.val ω)‖ ^ 2) :
    ∫ ω, ‖decoupledGrad D gradℓ (θ (R ω).val ω) (θ (R ω).val ω)‖ ^ 2 ∂P ≤
      8 * ((∫ ω, decoupledRisk D ℓ (θ 0 ω) (θ 0 ω) ∂P) - lStar) / Real.sqrt T +
        4 * L * σ₀ ^ 2 / ((K : ℝ) * Real.sqrt T) +
        2 * L ^ 2 * G ^ 2 / (3 * (T : ℝ)) +
        (8 * (2 * lMax) * ε / (K : ℝ)) *
          (Real.sqrt (2 * (K : ℝ)) * σ₀ + 2 * ((K : ℝ) + σ₁ ^ 2) * (2 * lMax) * ε) := by
  have hℓ_meas : ∀ θ₀ : E, Measurable (ℓ θ₀) := fun θ₀ ↦
    hℓ_sm.measurable.comp (measurable_const.prodMk measurable_id)
  have hℓ_int : ∀ θ₁ θ₂ : E, Integrable (ℓ θ₁) (D θ₂) := fun θ₁ θ₂ ↦
    Integrable.of_bound (hℓ_meas θ₁).aestronglyMeasurable lMax
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC2.2 θ₁ z)
  have hgradJ_int : ∀ t < T,
      Integrable (fun ω ↦ ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2) P :=
    fun t ht ↦ lazyDeployment_integrable_outer_grad_sq hℱ_le hD_meas hA1 hA2 hgrad_sm hℓ_int
      htraj hV_int ht
  have hstop := integral_stopping_eq_weighted_avg
    (V := fun t ω ↦ ‖decoupledGrad D gradℓ (θ t ω) (θ t ω)‖ ^ 2)
    hR (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg T)) hR_law hgradJ_int hR_indep
  have hprod := lazyDeployment_prod_rate_of_tv hℱ_mono hℱ_le hD_meas hA1 hA2 hA3 hC1 hC2
    hℓ_sm hgrad_sm hT hK hT_large htraj hJ_in_int hV_int
  rw [integral_prod_uniformFinMeasure hT hgradJ_int] at hprod
  rw [hstop, ← Finset.mul_sum]
  exact hprod

end Theorem2

end Papers.arxiv_2405_17922

end
