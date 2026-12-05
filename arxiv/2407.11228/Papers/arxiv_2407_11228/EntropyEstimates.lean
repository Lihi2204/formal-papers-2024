module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Jan-Frederik
   Pietschmann, Markus Schmidtchen, "Existence of weak solutions for a volume-filling model of
   cell invasion into extracellular matrix", arXiv:2407.11228v2, https://arxiv.org/abs/2407.11228v2,
   DOI: https://doi.org/10.1016/j.jde.2025.02.023. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_11228.Defs
public import Papers.arxiv_2407_11228.TimePartition
public import Papers.arxiv_2407_11228.WeakSolution

import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete Entropy Dissipation and Conditional ECM Gradient Estimates

Formalizes the discrete entropy dissipation inequality, the step-wise bound on `‖∇u_k‖_{L²(Ω)}²`
in terms of entropy dissipation and `‖∇m_k‖_{L²(Ω)}²`, the uniform `τ^{1/2} L²(0, T; H¹(Ω))`
bound on the piecewise-constant entropy-variable interpolation `w_τ`, and the conditional
macro-step bound on `‖∇m_{n l}‖_{L²(Ω)}²` for the implicit Euler scheme of Crossley,
Pietschmann, and Schmidtchen (`arXiv:2407.11228`).

## Main declarations

* Single-step discrete entropy dissipation and cell-gradient control:
  `Papers.«arxiv-2407.11228».discrete_entropy_dissipation`,
  `Papers.«arxiv-2407.11228».discrete_entropy_dissipation_norm`,
  `Papers.«arxiv-2407.11228».grad_u_sq_le_of_isDiscreteEulerStep`.
* Regularizing `L²(0, T; H¹(Ω))` estimate for the entropy-variable interpolation:
  `Papers.«arxiv-2407.11228».tau_mul_norm_piecewiseConst_w_sq_le`,
  `Papers.«arxiv-2407.11228».sqrt_tau_mul_norm_piecewiseConst_w_le`.
* Macro-block cell-gradient energy and conditional ECM gradient bounds:
  `Papers.«arxiv-2407.11228».macroBlockGradUSq`, `Papers.«arxiv-2407.11228».macroBlockGradUSq_def`,
  `Papers.«arxiv-2407.11228».macroBlockGradUSq_nonneg`,
  `Papers.«arxiv-2407.11228».norm_grad_m_step_le`, `Papers.«arxiv-2407.11228».norm_grad_m_add_le`,
  `Papers.«arxiv-2407.11228».norm_grad_m_block_sq_le`,
  `Papers.«arxiv-2407.11228».conditional_grad_m_sq_le`.

## Source correspondence

* `arxiv-update.tex` (`arXiv:2407.11228`):
  * Proposition `\label{prop:discrete-entropy}` (`\label{eq:entropy-dissipation-discrete}`,
    `\label{eq:grad-u-by-grad-m}`): `discrete_entropy_dissipation`,
    `discrete_entropy_dissipation_norm`, `grad_u_sq_le_of_isDiscreteEulerStep`.
  * Corollary `\label{cor:L2H1-estimate-w}`: `tau_mul_norm_piecewiseConst_w_sq_le`,
    `sqrt_tau_mul_norm_piecewiseConst_w_le`.
  * Lemma `\label{lem:conditional-grad-m}` (`\label{eq:phi}`, `\label{eq:grad_mjr}`,
    `\label{eq:sup-grad-m}`, `\label{eq:sup_discretised_m3}`, `\label{eq:normm_nl}`):
    `macroBlockGradUSq`, `norm_grad_m_step_le`, `norm_grad_m_add_le`,
    `norm_grad_m_block_sq_le`, `conditional_grad_m_sq_le`.

## Formalization notes

* In Lemma `\label{lem:conditional-grad-m}` (`\label{eq:normm_nl}`) and
  Eq. `\label{eq:sup_discretised_m3}`, because `\phi_k = \sum_i \tau \|\nabla u_i\|_{L^2}^2`
  (`\label{eq:phi}`) already incorporates one factor of `\tau`, rewriting
  `\tau^2 \lambda^2 \ell \sum_i \|\nabla u_i\|_{L^2}^2` (`\label{eq:sup-grad-m}`) in terms of
  `\phi_k` leaves a single prefactor `\tau \lambda^2 \ell \phi_k` rather than
  `\tau^2 \lambda^2 \ell \phi_k`. Both `norm_grad_m_block_sq_le` and `conditional_grad_m_sq_le`
  establish the sharp single-`\tau` bound; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_11228

/-! ### 1. Discrete Entropy Dissipation and Cell-Gradient Control -/

section DiscreteEntropy

private lemma norm_sub_sq_le_weighted_norm_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (gu gm : F) :
    ‖gu‖ ^ 2 - ‖gm‖ ^ 2 ≤ a * b * ‖a⁻¹ • gu + b⁻¹ • (gu + gm)‖ ^ 2 := by
  set gs : F := gu + gm
  have hexp : a * b * ‖a⁻¹ • gu + b⁻¹ • gs‖ ^ 2 =
      (b / a) * ‖gu‖ ^ 2 + 2 * ⟪gu, gs⟫_ℝ + (a / b) * ‖gs‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), Real.norm_of_nonneg (inv_nonneg.mpr hb.le),
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
    field_simp [ha.ne', hb.ne']
  have hinner : ‖gu‖ ^ 2 - ‖gm‖ ^ 2 ≤ 2 * ⟪gu, gs⟫_ℝ := by
    have hsq : 0 ≤ ‖gu + gm‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hsq
    have hgs : 2 * ⟪gu, gs⟫_ℝ = 2 * ‖gu‖ ^ 2 + 2 * ⟪gu, gm⟫_ℝ := by
      rw [inner_add_right, real_inner_self_eq_norm_sq]; ring
    linarith
  have h1 : 0 ≤ (b / a) * ‖gu‖ ^ 2 := by positivity
  have h2 : 0 ≤ (a / b) * ‖gs‖ ^ 2 := by positivity
  linarith

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]
variable {Ω : Opens E}

private lemma integrable_value_sq (w : W1p volume Ω 2) :
    Integrable (fun x ↦ (W1p.value w x) ^ 2) (volume.restrict (Ω : Set E)) :=
  (Lp.memLp (W1p.value w)).norm.integrable_sq.congr
    (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])

private lemma aestronglyMeasurable_mobility (u m : W1p volume Ω 2) :
    AEStronglyMeasurable
      (fun x ↦ W1p.value u x * (1 - (W1p.value u x + W1p.value m x)))
      (volume.restrict (Ω : Set E)) :=
  (Lp.aestronglyMeasurable (W1p.value u)).mul
    (aestronglyMeasurable_const.sub
      ((Lp.aestronglyMeasurable (W1p.value u)).add (Lp.aestronglyMeasurable (W1p.value m))))

private lemma integrable_mobility_norm_gradient_sq {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    Integrable
      (fun x ↦
        W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * ‖W1p.gradient w_k x‖ ^ 2)
      (volume.restrict (Ω : Set E)) := by
  refine (Lp.memLp (W1p.gradient w_k)).norm.integrable_sq.mono'
    ((aestronglyMeasurable_mobility u_k m_k).mul
      (Lp.memLp (W1p.gradient w_k)).norm.integrable_sq.aestronglyMeasurable) ?_
  filter_upwards [(inStrictAdmissibleBox_def Ω _ _).mp hstep.inStrictAdmissibleBox] with x hx
  have hu1 : W1p.value u_k x ≤ 1 := by linarith [hx.2.1, hx.2.2]
  have hρ0 : 0 ≤ 1 - (W1p.value u_k x + W1p.value m_k x) := sub_nonneg.mpr hx.2.2.le
  have hρ1 : 1 - (W1p.value u_k x + W1p.value m_k x) ≤ 1 := by linarith [hx.1, hx.2.1]
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx.1.le hρ0) (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)

variable [IsFiniteMeasure (volume.restrict (Ω : Set E))]

private lemma integrable_mobility_mul_value {τ lam : ℝ}
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))} {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    Integrable
      (fun x ↦ W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value w_k x)
      (volume.restrict (Ω : Set E)) := by
  refine ((Lp.memLp (W1p.value w_k)).norm.integrable one_le_two).mono'
    ((aestronglyMeasurable_mobility u_k m_k).mul (Lp.aestronglyMeasurable (W1p.value w_k))) ?_
  filter_upwards [(inStrictAdmissibleBox_def Ω _ _).mp hstep.inStrictAdmissibleBox] with x hx
  have hu1 : W1p.value u_k x ≤ 1 := by linarith [hx.2.1, hx.2.2]
  have hρ0 : 0 ≤ 1 - (W1p.value u_k x + W1p.value m_k x) := sub_nonneg.mpr hx.2.2.le
  have hρ1 : 1 - (W1p.value u_k x + W1p.value m_k x) ≤ 1 := by linarith [hx.1, hx.2.1]
  have hprod_le : ‖W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg hx.1.le hρ0)]; nlinarith
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hprod_le

/-- Single-step discrete entropy dissipation inequality for the regularized implicit Euler scheme:
for `τ > 0` and `lam ≥ 0`, testing the discrete cell equation against the entropy variable `w_k`
and using joint convexity of the volume-filling entropy density together with nonpositivity of
`m_k - m_prev` yields an upper bound on the discrete entropy difference quotient plus regularizing
`H¹(Ω)` dissipation and mobility-weighted gradient dissipation. -/
theorem discrete_entropy_dissipation {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hprev : InAdmissibleBox Ω u_prev m_prev)
    {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    (entropyFunctional Ω (W1p.value u_k) (W1p.value m_k) -
        entropyFunctional Ω u_prev m_prev) / τ +
      τ * ∫ x in (Ω : Set E), (‖W1p.gradient w_k x‖ ^ 2 + (W1p.value w_k x) ^ 2) ≤
    volume.real (Ω : Set E) -
      ∫ x in (Ω : Set E),
        W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) *
          ‖W1p.gradient w_k x‖ ^ 2 := by
  rcases (isDiscreteEulerStep_iff Ω τ lam u_prev m_prev u_k m_k w_k).mp hstep with
    ⟨_, hw_ae, hpde, hm_ae⟩
  have hk_strict := (inStrictAdmissibleBox_def Ω _ _).mp hstep.inStrictAdmissibleBox
  have hint_k :=
    integrable_entropyDensity_of_inAdmissibleBox Ω hstep.inStrictAdmissibleBox.inAdmissibleBox
  have hint_prev := integrable_entropyDensity_of_inAdmissibleBox Ω hprev
  have hint_diff_w : Integrable
      (fun x ↦ ((W1p.value u_k x - u_prev x) / τ) * W1p.value w_k x)
      (volume.restrict (Ω : Set E)) :=
    ((((Lp.memLp (W1p.value u_k)).sub (Lp.memLp u_prev)).integrable_mul
      (Lp.memLp (W1p.value w_k))).div_const τ).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hae_ent : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ((entropyTerm (W1p.value u_k x) + entropyTerm (1 - (W1p.value u_k x + W1p.value m_k x))) -
        (entropyTerm (u_prev x) + entropyTerm (1 - (u_prev x + m_prev x)))) / τ ≤
      ((W1p.value u_k x - u_prev x) / τ) * W1p.value w_k x := by
    filter_upwards [hk_strict, (inAdmissibleBox_def Ω _ _).mp hprev, hw_ae, hm_ae]
      with x hkx hpx hwx hmx
    have hconv := entropyDensity_sub_le hkx.1 hkx.2.2 hpx.1 hpx.2.2
    have hlog_np : Real.log (1 - (W1p.value u_k x + W1p.value m_k x)) ≤ 0 :=
      Real.log_nonpos (sub_pos.mpr hkx.2.2).le (by linarith [hkx.1, hkx.2.1])
    have hm_np : W1p.value m_k x - m_prev x ≤ 0 := by
      rw [(div_eq_iff hτ.ne').mp hmx]
      linarith [mul_nonneg (mul_nonneg (mul_nonneg hlam hkx.2.1.le) hkx.1.le) hτ.le]
    have hm_term := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hlog_np) hm_np
    have hstep_le :
        (entropyTerm (W1p.value u_k x) + entropyTerm (1 - (W1p.value u_k x + W1p.value m_k x))) -
          (entropyTerm (u_prev x) + entropyTerm (1 - (u_prev x + m_prev x))) ≤
        W1p.value w_k x * (W1p.value u_k x - u_prev x) := by
      rw [hwx, entropyVar_def]; linarith
    exact (div_le_div_of_nonneg_right hstep_le hτ.le).trans_eq (by ring)
  have hent_div_le :
      (entropyFunctional Ω (W1p.value u_k) (W1p.value m_k) - entropyFunctional Ω u_prev m_prev) /
          τ ≤ ∫ x in (Ω : Set E), ((W1p.value u_k x - u_prev x) / τ) * W1p.value w_k x := by
    rw [entropyFunctional_def, entropyFunctional_def, ← integral_sub hint_k hint_prev,
      ← integral_div]
    exact integral_mono_ae (hint_k.sub hint_prev |>.div_const τ) hint_diff_w hae_ent
  have hint_reg : Integrable (fun x ↦ ‖W1p.gradient w_k x‖ ^ 2 + (W1p.value w_k x) ^ 2)
      (volume.restrict (Ω : Set E)) :=
    (Lp.memLp (W1p.gradient w_k)).norm.integrable_sq.add (integrable_value_sq w_k)
  have hint_mob := integrable_mobility_norm_gradient_sq hstep
  have hint_reac := integrable_mobility_mul_value hstep
  have hpde_w := hpde w_k
  have hlhs_eq :
      (∫ x in (Ω : Set E),
          ((τ + W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))) *
              ⟪W1p.gradient w_k x, W1p.gradient w_k x⟫_ℝ +
            τ * W1p.value w_k x * W1p.value w_k x)) =
        τ * (∫ x in (Ω : Set E), (‖W1p.gradient w_k x‖ ^ 2 + (W1p.value w_k x) ^ 2)) +
          ∫ x in (Ω : Set E), W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) *
            ‖W1p.gradient w_k x‖ ^ 2 := by
    rw [show (fun x ↦
          (τ + W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x))) *
              ⟪W1p.gradient w_k x, W1p.gradient w_k x⟫_ℝ +
            τ * W1p.value w_k x * W1p.value w_k x) =
        fun x ↦ τ * (‖W1p.gradient w_k x‖ ^ 2 + (W1p.value w_k x) ^ 2) +
          W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * ‖W1p.gradient w_k x‖ ^ 2
        by ext x; rw [real_inner_self_eq_norm_sq]; ring,
      integral_add (hint_reg.const_mul τ) hint_mob, integral_const_mul]
  have hrhs_eq :
      (∫ x in (Ω : Set E),
          (W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) -
              (W1p.value u_k x - u_prev x) / τ) * W1p.value w_k x) =
        (∫ x in (Ω : Set E),
            W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value w_k x) -
          ∫ x in (Ω : Set E), ((W1p.value u_k x - u_prev x) / τ) * W1p.value w_k x := by
    rw [show (fun x ↦
          (W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) -
              (W1p.value u_k x - u_prev x) / τ) * W1p.value w_k x) =
        fun x ↦ W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value w_k x -
          ((W1p.value u_k x - u_prev x) / τ) * W1p.value w_k x by ext x; ring,
      integral_sub hint_reac hint_diff_w]
  have hreac_le :
      (∫ x in (Ω : Set E),
          W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) * W1p.value w_k x) ≤
        volume.real (Ω : Set E) := by
    refine (integral_mono_ae hint_reac (integrable_const 1) ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one])
    filter_upwards [hk_strict, hw_ae] with x hkx hwx
    rw [hwx, mul_comm]
    exact entropyVar_mul_reaction_le hkx.1 hkx.2.1.le hkx.2.2
  rw [hlhs_eq, hrhs_eq] at hpde_w
  linarith

/-- Norm form of `discrete_entropy_dissipation`, expressing the regularizing dissipation term as
`τ * ‖w_k‖ ^ 2` via the Hilbert `H¹(Ω)` graph norm identity. -/
theorem discrete_entropy_dissipation_norm {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hprev : InAdmissibleBox Ω u_prev m_prev)
    {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    (entropyFunctional Ω (W1p.value u_k) (W1p.value m_k) -
        entropyFunctional Ω u_prev m_prev) / τ + τ * ‖w_k‖ ^ 2 ≤
      volume.real (Ω : Set E) -
        ∫ x in (Ω : Set E),
          W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) *
            ‖W1p.gradient w_k x‖ ^ 2 := by
  have hdiss := discrete_entropy_dissipation hτ hlam hprev hstep
  have hnorm_eq :
      (∫ x in (Ω : Set E), (‖W1p.gradient w_k x‖ ^ 2 + (W1p.value w_k x) ^ 2)) = ‖w_k‖ ^ 2 := by
    rw [integral_add (Lp.memLp (W1p.gradient w_k)).norm.integrable_sq (integrable_value_sq w_k),
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, W1p.integral_value_sq_eq_norm_value_sq,
      add_comm, ← W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  rwa [hnorm_eq] at hdiss

/-- Single-step cell-gradient estimate controlling `‖∇u_k‖_{L²(Ω)}²` by the domain measure, the
discrete entropy dissipation quotient, and `‖∇m_k‖_{L²(Ω)}²`. -/
theorem grad_u_sq_le_of_isDiscreteEulerStep {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    {u_prev m_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hprev : InAdmissibleBox Ω u_prev m_prev)
    {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev m_prev u_k m_k w_k) :
    ‖W1p.gradient u_k‖ ^ 2 ≤
      volume.real (Ω : Set E) +
        (entropyFunctional Ω u_prev m_prev -
          entropyFunctional Ω (W1p.value u_k) (W1p.value m_k)) / τ +
        ‖W1p.gradient m_k‖ ^ 2 := by
  have hdiss := discrete_entropy_dissipation_norm hτ hlam hprev hstep
  have hae_mob : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      ‖W1p.gradient u_k x‖ ^ 2 - ‖W1p.gradient m_k x‖ ^ 2 ≤
        W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) *
          ‖W1p.gradient w_k x‖ ^ 2 := by
    filter_upwards [(inStrictAdmissibleBox_def Ω _ _).mp hstep.inStrictAdmissibleBox,
      hstep.gradient_w_ae] with x hkx hgw
    rw [hgw]
    exact norm_sub_sq_le_weighted_norm_sq hkx.1 (sub_pos.mpr hkx.2.2) _ _
  have hmob_ge :
      ‖W1p.gradient u_k‖ ^ 2 - ‖W1p.gradient m_k‖ ^ 2 ≤
        ∫ x in (Ω : Set E),
          W1p.value u_k x * (1 - (W1p.value u_k x + W1p.value m_k x)) *
            ‖W1p.gradient w_k x‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u_k,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq m_k,
      ← integral_sub (Lp.memLp (W1p.gradient u_k)).norm.integrable_sq
        (Lp.memLp (W1p.gradient m_k)).norm.integrable_sq]
    exact integral_mono_ae
      ((Lp.memLp (W1p.gradient u_k)).norm.integrable_sq.sub
        (Lp.memLp (W1p.gradient m_k)).norm.integrable_sq)
      (integrable_mobility_norm_gradient_sq hstep) hae_mob
  have hreg_nn : 0 ≤ τ * ‖w_k‖ ^ 2 := by positivity
  have hflip :
      (entropyFunctional Ω u_prev m_prev -
          entropyFunctional Ω (W1p.value u_k) (W1p.value m_k)) / τ =
        -((entropyFunctional Ω (W1p.value u_k) (W1p.value m_k) -
            entropyFunctional Ω u_prev m_prev) / τ) := by ring
  linarith

/-! ### 2. Regularizing `L²(0, T; H¹(Ω))` Estimate for the Entropy Variable -/

/-- Squared `L²(0, T; H¹(Ω))` estimate `(T / N) * ‖w_τ‖² ≤ |Ω| * (T + 2)` for the
piecewise-constant interpolation of the entropy variables of an implicit Euler sequence. -/
theorem tau_mul_norm_piecewiseConst_w_sq_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 ≤ lam) {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {m₀ : W1p volume Ω 2} {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    (T / N) * ‖piecewiseConstLp hT hN wSeq‖ ^ 2 ≤ volume.real (Ω : Set E) * (T + 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set τ : ℝ := T / N
  have hτ : 0 < τ := div_pos hT hN_pos
  rcases (isImplicitEulerSeq_iff Ω τ lam u₀ m₀ uSeq mSeq wSeq).mp hSeq with ⟨_, _, hsteps⟩
  let ESeq : ℕ → ℝ := fun j ↦ entropyFunctional Ω (uValSeq Ω u₀ uSeq j) (W1p.value (mSeq j))
  have hstep_bound : ∀ k : ℕ,
      τ * (τ * ‖wSeq (k + 1)‖ ^ 2) ≤ τ * volume.real (Ω : Set E) + (ESeq k - ESeq (k + 1)) :=
    fun k ↦ by
      have hdiss := discrete_entropy_dissipation_norm hτ hlam (hSeq.inAdmissibleBox_step k)
        (hsteps k)
      have hmob_nn : 0 ≤ ∫ x in (Ω : Set E),
          W1p.value (uSeq (k + 1)) x *
            (1 - (W1p.value (uSeq (k + 1)) x + W1p.value (mSeq (k + 1)) x)) *
            ‖W1p.gradient (wSeq (k + 1)) x‖ ^ 2 := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [(inStrictAdmissibleBox_def Ω _ _).mp (hsteps k).inStrictAdmissibleBox]
          with x hkx
        exact mul_nonneg (mul_nonneg hkx.1.le (sub_nonneg.mpr hkx.2.2.le)) (sq_nonneg _)
      have hdiss' : (ESeq (k + 1) - ESeq k) / τ + τ * ‖wSeq (k + 1)‖ ^ 2 ≤
          volume.real (Ω : Set E) := by
        dsimp only [ESeq]; rw [uValSeq_succ]; linarith
      have hmul := mul_le_mul_of_nonneg_left hdiss' hτ.le
      rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at hmul
      linarith
  have hsum_le :
      (∑ k ∈ Finset.range N, τ * (τ * ‖wSeq (k + 1)‖ ^ 2)) ≤
        (∑ _ ∈ Finset.range N, τ * volume.real (Ω : Set E)) +
          ∑ k ∈ Finset.range N, (ESeq k - ESeq (k + 1)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ ↦ hstep_bound k
  have hconst_sum :
      (∑ _ ∈ Finset.range N, τ * volume.real (Ω : Set E)) = T * volume.real (Ω : Set E) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ T hN_pos.ne']
  have htele := Finset.sum_range_sub' ESeq N
  have hE0_nonpos := entropyFunctional_nonpos Ω (hSeq.inAdmissibleBox_step 0)
  have hEN_ge : -2 * volume.real (Ω : Set E) ≤ ESeq N :=
    (abs_le.mp (abs_entropyFunctional_le Ω (hSeq.inAdmissibleBox_step N))).1.trans_eq' (by ring)
  rw [norm_piecewiseConstLp_sq hT hN wSeq, Finset.mul_sum, Finset.mul_sum]
  linarith

/-- Square-root `L²(0, T; H¹(Ω))` estimate `√(T / N) * ‖w_τ‖ ≤ √(|Ω| * (T + 2))` for the
piecewise-constant interpolation of the entropy variables of an implicit Euler sequence. -/
theorem sqrt_tau_mul_norm_piecewiseConst_w_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 ≤ lam) {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    {m₀ : W1p volume Ω 2} {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω (T / N) lam u₀ m₀ uSeq mSeq wSeq) :
    Real.sqrt (T / N) * ‖piecewiseConstLp hT hN wSeq‖ ≤
      Real.sqrt (volume.real (Ω : Set E) * (T + 2)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (div_nonneg hT.le (Nat.cast_nonneg N))]
  exact tau_mul_norm_piecewiseConst_w_sq_le hT hN hlam hSeq

end DiscreteEntropy

/-! ### 3. Conditional Macro-Block ECM Gradient Estimates -/

section ConditionalGradM

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Macro-block cell-gradient energy
`φ_k = ∑_{i=0}^{l-1} τ * ‖∇u_{k * l + i + 1}‖_{L²(Ω)}²` on the `k`-th block of `l` implicit
Euler steps. -/
def macroBlockGradUSq (Ω : Opens E) (τ : ℝ) (uSeq : ℕ → W1p volume Ω 2) (l k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range l, τ * ‖W1p.gradient (uSeq (k * l + i + 1))‖ ^ 2

/-- Unfolding identity for `macroBlockGradUSq`. -/
theorem macroBlockGradUSq_def (Ω : Opens E) (τ : ℝ) (uSeq : ℕ → W1p volume Ω 2) (l k : ℕ) :
    macroBlockGradUSq Ω τ uSeq l k =
      ∑ i ∈ Finset.range l, τ * ‖W1p.gradient (uSeq (k * l + i + 1))‖ ^ 2 := by rfl

/-- Nonnegativity of `macroBlockGradUSq` for `0 ≤ τ`. -/
theorem macroBlockGradUSq_nonneg {Ω : Opens E} {τ : ℝ} (hτ : 0 ≤ τ)
    (uSeq : ℕ → W1p volume Ω 2) (l k : ℕ) :
    0 ≤ macroBlockGradUSq Ω τ uSeq l k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

section FiniteMeasureDomain

variable {Ω : Opens E} [IsFiniteMeasure (volume.restrict (Ω : Set E))]

/-- Single-step ECM gradient inequality: across one implicit Euler step with `0 < τ`, `0 ≤ lam`,
and `0 ≤ m_prev ≤ 1` a.e. on `Ω`, the weak gradient satisfies
`‖∇m_k‖_{L²(Ω)} ≤ ‖∇m_prev‖_{L²(Ω)} + τ * lam * ‖∇u_k‖_{L²(Ω)}`. -/
theorem norm_grad_m_step_le {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    {u_prev : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m_prev : W1p volume Ω 2}
    (hm_prev_box : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      0 ≤ W1p.value m_prev x ∧ W1p.value m_prev x ≤ 1)
    {u_k m_k w_k : W1p volume Ω 2}
    (hstep : IsDiscreteEulerStep Ω τ lam u_prev (W1p.value m_prev) u_k m_k w_k) :
    ‖W1p.gradient m_k‖ ≤ ‖W1p.gradient m_prev‖ + τ * lam * ‖W1p.gradient u_k‖ := by
  have hc_nn : 0 ≤ τ * lam := mul_nonneg hτ.le hlam
  have hk_strict := (inStrictAdmissibleBox_def Ω _ _).mp hstep.inStrictAdmissibleBox
  have hm_ode :=
    ((isDiscreteEulerStep_iff Ω τ lam u_prev (W1p.value m_prev) u_k m_k w_k).mp hstep).2.2.2
  let q : W1p volume Ω 2 := (τ * lam) • u_k + W1p.const 1
  have hq_val : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.value q x = 1 + τ * lam * W1p.value u_k x := by
    filter_upwards [W1p.value_add_const_ae ((τ * lam) • u_k) 1,
      W1p.value_smul_ae (τ * lam) u_k] with x hadd hsmul
    simp only [q, Pi.smul_apply, smul_eq_mul] at hadd hsmul ⊢; linarith
  have hq_ge_one : ∀ᵐ x ∂volume.restrict (Ω : Set E), 1 ≤ W1p.value q x := by
    filter_upwards [hq_val, hk_strict] with x hqx hkx
    linarith [mul_nonneg hc_nn hkx.1.le]
  have hq_grad : ∀ᵐ x ∂volume.restrict (Ω : Set E),
      W1p.gradient q x = (τ * lam) • W1p.gradient u_k x := by
    have hgrad_eq : W1p.gradient q = (τ * lam) • W1p.gradient u_k := by
      dsimp only [q]
      rw [W1p.gradient_add_const, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
    exact hgrad_eq ▸ Lp.coeFn_smul (τ * lam) (W1p.gradient u_k)
  obtain ⟨rInv, hr_val, hr_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_rpow (p := 2) ENNReal.ofNat_ne_top one_pos (r := -1)
      (by norm_num) hq_ge_one
  have hr_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value rInv x| ≤ 1 := by
    filter_upwards [hr_val, hq_ge_one] with x hrx hqx
    rw [hrx, Real.rpow_neg_one, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hqx))]
    exact inv_le_one_of_one_le₀ hqx
  have hm_prev_abs : ∀ᵐ x ∂volume.restrict (Ω : Set E), |W1p.value m_prev x| ≤ 1 :=
    hm_prev_box.mono fun _ hmx ↦ abs_le.mpr ⟨by linarith [hmx.1], hmx.2⟩
  obtain ⟨prod, hprod_val, hprod_grad⟩ :=
    exists_w1p_mul_of_ae_abs_le Ω zero_le_one hm_prev_abs hr_abs
  have hmk_eq : m_k = prod := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [hm_ode, hq_val, hq_ge_one, hr_val, hprod_val] with x hode hqx hqx1 hrx hpx
    have hq_pos : 0 < 1 + τ * lam * W1p.value u_k x := by linarith
    have hdiff := (div_eq_iff hτ.ne').mp hode
    have hmk_val : W1p.value m_k x =
        W1p.value m_prev x * (1 + τ * lam * W1p.value u_k x)⁻¹ := by
      field_simp [hq_pos.ne']; linarith
    rw [hmk_val, hpx, hrx, Real.rpow_neg_one, hqx]
  rw [hmk_eq]
  have hnorm_bound := Lp.norm_le_add_of_ae_norm_le (f := W1p.gradient prod)
    (g := W1p.gradient m_prev) (h := W1p.gradient u_k) zero_le_one hc_nn ?_
  · simpa only [one_mul] using hnorm_bound
  · filter_upwards [hprod_grad, hr_abs, hm_prev_abs, hr_grad, hq_grad, hq_ge_one]
      with x hpg hr1 hm1 hrg hqg hqx1
    rw [hpg]
    have h1 : ‖W1p.value rInv x • W1p.gradient m_prev x‖ ≤ 1 * ‖W1p.gradient m_prev x‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
    have hq_pos : 0 < W1p.value q x := zero_lt_one.trans_le hqx1
    have hrpow_le : (W1p.value q x) ^ ((-1 : ℝ) - 1) ≤ 1 := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℝ) by ring, Real.rpow_neg hq_pos.le, Real.rpow_two]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hrpow_nn : 0 ≤ (W1p.value q x) ^ ((-1 : ℝ) - 1) := Real.rpow_nonneg hq_pos.le _
    have h2 : ‖W1p.value m_prev x • W1p.gradient rInv x‖ ≤
        (τ * lam) * ‖W1p.gradient u_k x‖ := by
      rw [hrg, hqg, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg hrpow_nn,
        abs_of_nonneg hc_nn]
      have hfac_le := (mul_le_mul hm1 hrpow_le hrpow_nn zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac_le hc_nn)
        (norm_nonneg _)).trans_eq (by rw [one_mul])
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Multi-step ECM gradient bound across `r` consecutive implicit Euler steps starting at index
`j`. -/
theorem norm_grad_m_add_le {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω τ lam u₀ m₀ uSeq mSeq wSeq) (j r : ℕ) :
    ‖W1p.gradient (mSeq (j + r))‖ ≤
      ‖W1p.gradient (mSeq j)‖ +
        τ * lam * ∑ i ∈ Finset.range r, ‖W1p.gradient (uSeq (j + i + 1))‖ := by
  rcases (isImplicitEulerSeq_iff Ω τ lam u₀ m₀ uSeq mSeq wSeq).mp hSeq with ⟨_, _, hsteps⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have hm_box : ∀ᵐ x ∂volume.restrict (Ω : Set E),
        0 ≤ W1p.value (mSeq (j + r)) x ∧ W1p.value (mSeq (j + r)) x ≤ 1 := by
      filter_upwards [(inAdmissibleBox_def Ω _ _).mp (hSeq.inAdmissibleBox_step (j + r))]
        with x hx
      exact ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩
    have hstep := norm_grad_m_step_le hτ hlam hm_box (hsteps (j + r))
    rw [show j + (r + 1) = j + r + 1 by omega, Finset.sum_range_succ, mul_add]
    linarith

/-- Squared ECM gradient bound at any sub-step `n * l + r` (`r ≤ l`) within macro-block `n` in
terms of `‖∇m_{n l}‖_{L²(Ω)}²` and `macroBlockGradUSq Ω τ uSeq l n`. -/
theorem norm_grad_m_block_sq_le {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω τ lam u₀ m₀ uSeq mSeq wSeq) (n l : ℕ) {r : ℕ} (hr : r ≤ l) :
    ‖W1p.gradient (mSeq (n * l + r))‖ ^ 2 ≤
      2 * ‖W1p.gradient (mSeq (n * l))‖ ^ 2 +
        2 * τ * lam ^ 2 * (l : ℝ) * macroBlockGradUSq Ω τ uSeq l n := by
  have hadd := norm_grad_m_add_le hτ hlam hSeq (n * l) r
  set A : ℝ := ‖W1p.gradient (mSeq (n * l))‖
  set Sr : ℝ := ∑ i ∈ Finset.range r, ‖W1p.gradient (uSeq (n * l + i + 1))‖
  have hsq1 : ‖W1p.gradient (mSeq (n * l + r))‖ ^ 2 ≤ 2 * A ^ 2 + 2 * (τ * lam * Sr) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hadd 2, sq_nonneg (A - τ * lam * Sr)]
  have hcs : Sr ^ 2 ≤ (r : ℝ) * ∑ i ∈ Finset.range r, ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2 :=
    by simpa [Sr] using sq_sum_le_card_mul_sum_sq (s := Finset.range r)
        (f := fun i ↦ ‖W1p.gradient (uSeq (n * l + i + 1))‖)
  have hsub_sum :
      (∑ i ∈ Finset.range r, ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2) ≤
        ∑ i ∈ Finset.range l, ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) fun _ _ _ ↦ sq_nonneg _
  have hcs_l : Sr ^ 2 ≤ (l : ℝ) * ∑ i ∈ Finset.range l, ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2 :=
    hcs.trans (mul_le_mul (Nat.cast_le.mpr hr) hsub_sum
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg l))
  have hterm2 : 2 * (τ * lam * Sr) ^ 2 ≤
      2 * τ * lam ^ 2 * (l : ℝ) * macroBlockGradUSq Ω τ uSeq l n := by
    rw [macroBlockGradUSq_def, ← Finset.mul_sum,
      show 2 * (τ * lam * Sr) ^ 2 = (2 * τ ^ 2 * lam ^ 2) * Sr ^ 2 by ring,
      show 2 * τ * lam ^ 2 * (l : ℝ) *
          (τ * ∑ i ∈ Finset.range l, ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2) =
        (2 * τ ^ 2 * lam ^ 2) *
          ((l : ℝ) * ∑ i ∈ Finset.range l, ‖W1p.gradient (uSeq (n * l + i + 1))‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hcs_l (by positivity)
  linarith

/-- Conditional macro-step estimate bounding `‖∇m_{n l}‖_{L²(Ω)}²` in terms of `2^n ‖∇m₀‖_{L²(Ω)}²`
and the exponentially weighted macro-block cell-gradient energies `macroBlockGradUSq`. -/
theorem conditional_grad_m_sq_le {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 ≤ lam)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set E))} {m₀ : W1p volume Ω 2}
    {uSeq mSeq wSeq : ℕ → W1p volume Ω 2}
    (hSeq : IsImplicitEulerSeq Ω τ lam u₀ m₀ uSeq mSeq wSeq) (n l : ℕ) :
    ‖W1p.gradient (mSeq (n * l))‖ ^ 2 ≤
      (2 : ℝ) ^ n * ‖W1p.gradient m₀‖ ^ 2 +
        τ * lam ^ 2 * (l : ℝ) *
          ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * macroBlockGradUSq Ω τ uSeq l k := by
  induction n with
  | zero => simp [((isImplicitEulerSeq_iff Ω τ lam u₀ m₀ uSeq mSeq wSeq).mp hSeq).2.1]
  | succ n ih =>
    have hblock := norm_grad_m_block_sq_le hτ hlam hSeq n l le_rfl
    have hsum_succ :
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ (n + 1 - k) * macroBlockGradUSq Ω τ uSeq l k) =
          2 * (∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * macroBlockGradUSq Ω τ uSeq l k) +
            2 * macroBlockGradUSq Ω τ uSeq l n := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one, Finset.mul_sum]
      refine congrArg (· + 2 * macroBlockGradUSq Ω τ uSeq l n)
        (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hk_lt := Finset.mem_range.mp hk
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']; ring
    calc ‖W1p.gradient (mSeq ((n + 1) * l))‖ ^ 2
        = ‖W1p.gradient (mSeq (n * l + l))‖ ^ 2 := by rw [Nat.succ_mul]
      _ ≤ 2 * ‖W1p.gradient (mSeq (n * l))‖ ^ 2 +
            2 * τ * lam ^ 2 * (l : ℝ) * macroBlockGradUSq Ω τ uSeq l n := hblock
      _ ≤ 2 * ((2 : ℝ) ^ n * ‖W1p.gradient m₀‖ ^ 2 + τ * lam ^ 2 * (l : ℝ) *
            ∑ k ∈ Finset.range n, (2 : ℝ) ^ (n - k) * macroBlockGradUSq Ω τ uSeq l k) +
            2 * τ * lam ^ 2 * (l : ℝ) * macroBlockGradUSq Ω τ uSeq l n := by gcongr
      _ = (2 : ℝ) ^ (n + 1) * ‖W1p.gradient m₀‖ ^ 2 + τ * lam ^ 2 * (l : ℝ) *
            ∑ k ∈ Finset.range (n + 1),
              (2 : ℝ) ^ (n + 1 - k) * macroBlockGradUSq Ω τ uSeq l k := by
          rw [pow_succ' (2 : ℝ) n, hsum_succ]; ring

end FiniteMeasureDomain

end ConditionalGradM

end Papers.arxiv_2407_11228

end
