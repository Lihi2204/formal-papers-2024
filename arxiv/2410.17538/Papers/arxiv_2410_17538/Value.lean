module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17538.Occupancy

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discounted Value Functions, Occupancy Duality, and Simulation Lemma

This module formalizes occupancy expectation telescoping, infinite-horizon discounted action-value
and state-value functions $Q_P^\pi$ and $V_P^\pi$, normalized and unnormalized policy evaluation
functionals $\rho_P(\pi)$ and $\mathbb{E}_{\mu_0}[V_P^\pi]$, Bellman fixed-point equations,
occupancy-reward duality, and the MDP Simulation Lemma from `arXiv:2410.17538v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2410_17538.integral_saOccupancy_bellman_sub`: occupancy telescoping identity for
  bounded measurable test functions.
* `Papers.arxiv_2410_17538.qStepExpect`, `qValue`, `vValue`, `policyValue`,
  `unnormalizedPolicyValue`: discounted action-value $Q_P^\pi$, state-value $V_P^\pi$, normalized
  policy value $\rho_P(\pi) = (1 - \gamma)\mathbb{E}_{\mu_0}[V_P^\pi]$, and unnormalized value
  $\mathbb{E}_{\mu_0}[V_P^\pi]$.
* `Papers.arxiv_2410_17538.qValue_mem_Icc`, `vValue_mem_Icc`, `qValue_bellman`,
  `qValue_eq_add_vValue`, `policyValue_eq_occupancy_reward`: uniform $[0, (1 - \gamma)^{-1}]$
  bounds, Bellman equations, and occupancy-reward duality.
* `Papers.arxiv_2410_17538.simulation_lemma`, `simulation_lemma_unnormalized`: MDP Simulation
  Lemma for normalized and unnormalized policy values.

## Source correspondence

* `sections/02-settings.tex`:
  $V_P^\pi$, $Q_P^\pi$, $\rho_P(\pi)$, and
  $\rho_P(\pi) = \mathbb{E}_{(s, a) \sim d_P^\pi}[r(s, a)]$.
* `sections/A5-technical.tex`:
  MDP Simulation Lemma (`simulation_lemma`, `simulation_lemma_unnormalized`).

## Formalization Notes

* `sections/A5-technical.tex` (Lemma 20, lines 155 and 169): the proof writes
  $\rho_P(\pi) = (1 - \gamma)^{-1} \mathbb{E}_{d_P^\pi}[r]$ and $\rho_{\hat{P}}(\pi) =
  \mathbb{E}_{\mu_0, \pi}[Q_{\hat{P}}^\pi]$ (unnormalized policy value), whereas
  `sections/02-settings.tex` (Section 2, lines 19–21) defines $\rho_P(\pi) =
  (1 - \gamma)\mathbb{E}_{\mu_0}[V_P^\pi] = \mathbb{E}_{d_P^\pi}[r]$. Consequently, the prefactor
  is $\gamma$ for normalized `policyValue` (`simulation_lemma`) and $\gamma / (1 - \gamma)$ for
  `unnormalizedPolicyValue` (`simulation_lemma_unnormalized`). See
  `README.md#formalization-notes` and `Counterexamples.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_17538

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- **Occupancy telescoping identity**: for any bounded measurable function
$f : S \times A \to \mathbb{R}$,
$\int d_P^\pi(s, a) \bigl(f(s, a) - \gamma \int P^\pi(s', a' \mid s, a) f(s', a')\bigr) =
(1 - \gamma) \int \mu_0(s)\pi(a \mid s) f(s, a)$. -/
theorem integral_saOccupancy_bellman_sub {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    {f : S × A → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ sa, |f sa| ≤ B) :
    ∫ sa, saOccupancy νS νA P μ₀ γ π sa *
        (f sa - γ * ∫ sa', saTransitionDensity P π sa sa' * f sa' ∂(νS.prod νA))
        ∂(νS.prod νA) =
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * f sa ∂(νS.prod νA) := by
  have hsa_prob := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
  have hinit_prob := hμ₀.compPolicy hπ
  have ⟨sa₀⟩ := hsa_prob.nonempty
  have hB0 : 0 ≤ B := (abs_nonneg (f sa₀)).trans (hf_bdd sa₀)
  set Pf : S × A → ℝ := fun sa ↦ ∫ sa', saTransitionDensity P π sa sa' * f sa' ∂(νS.prod νA)
  have hPf_meas : Measurable Pf := by
    have hm : Measurable (fun p : (S × A) × (S × A) ↦
        saTransitionDensity P π p.1 p.2 * f p.2) :=
      (measurable_uncurry_saTransitionDensity hP.1 hπ.1).mul (hf_meas.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hPf_bdd : ∀ sa, |Pf sa| ≤ B := fun sa ↦ by
    have htr := saTransitionDensity_isProbDensity hP hπ sa
    calc |∫ sa', saTransitionDensity P π sa sa' * f sa' ∂(νS.prod νA)|
        ≤ ∫ sa', |saTransitionDensity P π sa sa' * f sa'| ∂(νS.prod νA) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ sa', saTransitionDensity P π sa sa' * B ∂(νS.prod νA) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (htr.integrable.mul_const B) (ae_of_all _ fun sa' ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (htr.nonneg sa')]
          exact mul_le_mul_of_nonneg_left (hf_bdd sa') (htr.nonneg sa')
      _ = B := by rw [integral_mul_const, htr.integral_eq_one, one_mul]
  have hint_df := hsa_prob.integrable_mul_of_bdd hf_meas hf_bdd
  have hint_dPf := hsa_prob.integrable_mul_of_bdd hPf_meas hPf_bdd
  have hjoint_meas : Measurable (fun p : (S × A) × (S × A) ↦
      saOccupancy νS νA P μ₀ γ π p.1 * saTransitionDensity P π p.1 p.2) :=
    (hsa_prob.measurable.comp measurable_fst).mul
      (measurable_uncurry_saTransitionDensity hP.1 hπ.1)
  have hjoint_nn : ∀ p : (S × A) × (S × A),
      0 ≤ saOccupancy νS νA P μ₀ γ π p.1 * saTransitionDensity P π p.1 p.2 :=
    fun p ↦ mul_nonneg (hsa_prob.nonneg p.1)
      ((saTransitionDensity_isProbDensity hP hπ p.1).nonneg p.2)
  have hjoint_lint : ∫⁻ p, ENNReal.ofReal
      (saOccupancy νS νA P μ₀ γ π p.1 * saTransitionDensity P π p.1 p.2)
      ∂((νS.prod νA).prod (νS.prod νA)) = 1 := by
    rw [lintegral_prod _ hjoint_meas.ennreal_ofReal.aemeasurable]
    dsimp only
    have hmul (sa sa' : S × A) :
        ENNReal.ofReal (saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa sa') =
          ENNReal.ofReal (saOccupancy νS νA P μ₀ γ π sa) *
            ENNReal.ofReal (saTransitionDensity P π sa sa') :=
      ENNReal.ofReal_mul (hsa_prob.nonneg sa)
    simp_rw [hmul]
    have hinner : ∀ sa, ∫⁻ sa', ENNReal.ofReal (saOccupancy νS νA P μ₀ γ π sa) *
        ENNReal.ofReal (saTransitionDensity P π sa sa') ∂(νS.prod νA) =
        ENNReal.ofReal (saOccupancy νS νA P μ₀ γ π sa) := fun sa ↦ by
      have htr := saTransitionDensity_isProbDensity hP hπ sa
      rw [lintegral_const_mul _ htr.measurable.ennreal_ofReal, htr.lintegral_ofReal_eq_one, mul_one]
    simp_rw [hinner]
    exact hsa_prob.lintegral_ofReal_eq_one
  have hjoint_prob : IsProbDensity ((νS.prod νA).prod (νS.prod νA))
      (fun p ↦ saOccupancy νS νA P μ₀ γ π p.1 * saTransitionDensity P π p.1 p.2) := by
    have hint : Integrable (fun p : (S × A) × (S × A) ↦
        saOccupancy νS νA P μ₀ γ π p.1 * saTransitionDensity P π p.1 p.2)
        ((νS.prod νA).prod (νS.prod νA)) :=
      ⟨hjoint_meas.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hjoint_nn), hjoint_lint]
        exact ENNReal.one_lt_top⟩
    have heq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hjoint_nn)
    rw [hjoint_lint] at heq
    exact ⟨hjoint_meas, hjoint_nn, ENNReal.ofReal_eq_one.mp heq⟩
  have hint_prod : Integrable (fun p : (S × A) × (S × A) ↦
      (saOccupancy νS νA P μ₀ γ π p.1 * saTransitionDensity P π p.1 p.2) * f p.2)
      ((νS.prod νA).prod (νS.prod νA)) :=
    hjoint_prob.integrable_mul_of_bdd (hf_meas.comp measurable_snd) (fun p ↦ hf_bdd p.2)
  have hfub : ∫ sa, saOccupancy νS νA P μ₀ γ π sa * Pf sa ∂(νS.prod νA) =
      ∫ sa', (∫ sa, saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa sa'
        ∂(νS.prod νA)) * f sa' ∂(νS.prod νA) := by
    have h1 := integral_prod _ hint_prod
    have h2 := integral_prod_symm _ hint_prod
    have hlhs : ∫ sa, (∫ sa', (saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa sa') *
        f sa' ∂(νS.prod νA)) ∂(νS.prod νA) =
        ∫ sa, saOccupancy νS νA P μ₀ γ π sa * Pf sa ∂(νS.prod νA) := by
      refine integral_congr_ae (ae_of_all _ fun sa ↦ ?_)
      dsimp only
      simp_rw [mul_assoc]
      rw [integral_const_mul]
    have hrhs : ∫ sa', (∫ sa, (saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa sa') *
        f sa' ∂(νS.prod νA)) ∂(νS.prod νA) =
        ∫ sa', (∫ sa, saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa sa'
          ∂(νS.prod νA)) * f sa' ∂(νS.prod νA) := by
      refine integral_congr_ae (ae_of_all _ fun sa' ↦ ?_)
      dsimp only
      rw [integral_mul_const]
    linarith
  have hfin_ae : ∀ᵐ sa' ∂(νS.prod νA), stateOccupancyENNReal νS νA P μ₀ γ π sa'.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_stateOccupancyENNReal_lt_top hP hμ₀ hγ₀ hγ₁ hπ)
  have hbell_f : ∫ sa', saOccupancy νS νA P μ₀ γ π sa' * f sa' ∂(νS.prod νA) =
      (1 - γ) * ∫ sa', (μ₀ sa'.1 * π sa'.1 sa'.2) * f sa' ∂(νS.prod νA) +
        γ * ∫ sa', (∫ sa, saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa sa'
          ∂(νS.prod νA)) * f sa' ∂(νS.prod νA) := by
    have hae : (fun sa' ↦ saOccupancy νS νA P μ₀ γ π sa' * f sa') =ᵐ[νS.prod νA]
        fun sa' ↦ (1 - γ) * ((μ₀ sa'.1 * π sa'.1 sa'.2) * f sa') +
          γ * ((∫ sa, saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa sa'
            ∂(νS.prod νA)) * f sa') := by
      filter_upwards [hfin_ae] with sa' hsa'
      have hb := saOccupancy_bellman_of_lt_top hP hμ₀ hγ₀ hγ₁ hπ hsa' sa'.2
      rw [Prod.mk.eta] at hb
      rw [hb]
      ring
    have hint_init := hinit_prob.integrable_mul_of_bdd hf_meas hf_bdd
    have hint_step : Integrable (fun sa' ↦
        (∫ sa, saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa sa'
          ∂(νS.prod νA)) * f sa') (νS.prod νA) := by
      have hi := hint_prod.swap.integral_prod_left
      dsimp only [Function.comp_def, Prod.swap] at hi
      simpa only [integral_mul_const] using hi
    rw [integral_congr_ae hae, integral_add (hint_init.const_mul _) (hint_step.const_mul _),
      integral_const_mul, integral_const_mul]
  have hsplit : ∫ sa, saOccupancy νS νA P μ₀ γ π sa * (f sa - γ * Pf sa) ∂(νS.prod νA) =
      ∫ sa, saOccupancy νS νA P μ₀ γ π sa * f sa ∂(νS.prod νA) -
        γ * ∫ sa, saOccupancy νS νA P μ₀ γ π sa * Pf sa ∂(νS.prod νA) := by
    have heq : (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa * (f sa - γ * Pf sa)) =
        fun sa ↦ saOccupancy νS νA P μ₀ γ π sa * f sa -
          γ * (saOccupancy νS νA P μ₀ γ π sa * Pf sa) := by ext sa; ring
    rw [heq, integral_sub hint_df (hint_dPf.const_mul γ), integral_const_mul]
  change ∫ sa, saOccupancy νS νA P μ₀ γ π sa * (f sa - γ * Pf sa) ∂(νS.prod νA) = _
  rw [hsplit, hfub, hbell_f]
  ring

/-- Step-`t` conditional expected value `(P^π)^t f (s, a)` starting from `(s, a)`. -/
@[nolint defsWithUnderscore]
noncomputable def qStepExpect (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (π : S → A → ℝ) (f : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => f
  | t + 1 => fun sa ↦
      ∫ sa', saTransitionDensity P π sa sa' * qStepExpect νS νA P π f t sa' ∂(νS.prod νA)

@[simp]
lemma qStepExpect_zero (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (π : S → A → ℝ) (f : S × A → ℝ) :
    qStepExpect νS νA P π f 0 = f := by rfl

@[simp]
lemma qStepExpect_succ (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (π : S → A → ℝ) (f : S × A → ℝ) (t : ℕ) (sa : S × A) :
    qStepExpect νS νA P π f (t + 1) sa =
      ∫ sa', saTransitionDensity P π sa sa' * qStepExpect νS νA P π f t sa' ∂(νS.prod νA) := by
  rfl

lemma measurable_and_bdd_qStepExpect {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π)
    {f : S × A → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ sa, |f sa| ≤ B) :
    ∀ t : ℕ, Measurable (qStepExpect νS νA P π f t) ∧
      (∀ sa, |qStepExpect νS νA P π f t sa| ≤ B)
  | 0 => ⟨hf_meas, hf_bdd⟩
  | t + 1 => by
      obtain ⟨hm_t, hbdd_t⟩ := measurable_and_bdd_qStepExpect hP hπ hf_meas hf_bdd t
      have hm_prod : Measurable (fun p : (S × A) × (S × A) ↦
          saTransitionDensity P π p.1 p.2 * qStepExpect νS νA P π f t p.2) :=
        (measurable_uncurry_saTransitionDensity hP.1 hπ.1).mul (hm_t.comp measurable_snd)
      refine ⟨hm_prod.stronglyMeasurable.integral_prod_right'.measurable, fun sa ↦ ?_⟩
      have htr := saTransitionDensity_isProbDensity hP hπ sa
      calc |∫ sa', saTransitionDensity P π sa sa' * qStepExpect νS νA P π f t sa' ∂(νS.prod νA)|
          ≤ ∫ sa', |saTransitionDensity P π sa sa' * qStepExpect νS νA P π f t sa'|
              ∂(νS.prod νA) := abs_integral_le_integral_abs
        _ ≤ ∫ sa', saTransitionDensity P π sa sa' * B ∂(νS.prod νA) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (htr.integrable.mul_const B) (ae_of_all _ fun sa' ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (htr.nonneg sa')]
            exact mul_le_mul_of_nonneg_left (hbdd_t sa') (htr.nonneg sa')
        _ = B := by rw [integral_mul_const, htr.integral_eq_one, one_mul]

lemma qStepExpect_nonneg {νS : Measure S} {νA : Measure A}
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π)
    {f : S × A → ℝ} (hf_nn : ∀ sa, 0 ≤ f sa) :
    ∀ (t : ℕ) (sa : S × A), 0 ≤ qStepExpect νS νA P π f t sa
  | 0, sa => hf_nn sa
  | t + 1, sa => integral_nonneg fun sa' ↦ by
      rw [saTransitionDensity_apply]
      exact mul_nonneg (mul_nonneg ((hP.2 sa).nonneg sa'.1) ((hπ.2 sa'.1).nonneg sa'.2))
        (qStepExpect_nonneg hP hπ hf_nn t sa')

/-- State-action value function $Q_P^\pi(s, a) = \sum_{t=0}^\infty \gamma^t (P^\pi)^t r (s, a)$. -/
@[nolint defsWithUnderscore]
noncomputable def qValue (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (γ : ℝ) (π : S → A → ℝ) (sa : S × A) : ℝ :=
  ∑' t : ℕ, γ ^ t * qStepExpect νS νA P π r t sa

lemma qValue_def (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    qValue νS νA P r γ π = fun sa ↦ ∑' t : ℕ, γ ^ t * qStepExpect νS νA P π r t sa := by rfl

@[simp]
lemma qValue_apply (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (γ : ℝ) (π : S → A → ℝ) (sa : S × A) :
    qValue νS νA P r γ π sa = ∑' t : ℕ, γ ^ t * qStepExpect νS νA P π r t sa := by rfl

/-- State value function $V_P^\pi(s) = \int_A \pi(a \mid s) Q_P^\pi(s, a)\, d\nu_A(a)$. -/
@[nolint defsWithUnderscore]
noncomputable def vValue (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (γ : ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  ∫ a, π s a * qValue νS νA P r γ π (s, a) ∂νA

lemma vValue_def (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    vValue νS νA P r γ π = fun s ↦ ∫ a, π s a * qValue νS νA P r γ π (s, a) ∂νA := by rfl

@[simp]
lemma vValue_apply (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (γ : ℝ) (π : S → A → ℝ) (s : S) :
    vValue νS νA P r γ π s = ∫ a, π s a * qValue νS νA P r γ π (s, a) ∂νA := by rfl

/-- Normalized policy value $\rho_P(\pi) = (1 - \gamma) \int_S \mu_0(s) V_P^\pi(s)\, d\nu_S(s)$. -/
@[nolint defsWithUnderscore]
noncomputable def policyValue (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  (1 - γ) * ∫ s, μ₀ s * vValue νS νA P r γ π s ∂νS

lemma policyValue_def (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    policyValue νS νA P r μ₀ γ π = (1 - γ) * ∫ s, μ₀ s * vValue νS νA P r γ π s ∂νS := by rfl

/-- Unnormalized policy value $\mathbb{E}_{s \sim \mu_0}[V_P^\pi(s)]$. -/
@[nolint defsWithUnderscore]
noncomputable def unnormalizedPolicyValue (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  ∫ s, μ₀ s * vValue νS νA P r γ π s ∂νS

lemma unnormalizedPolicyValue_def (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    unnormalizedPolicyValue νS νA P r μ₀ γ π = ∫ s, μ₀ s * vValue νS νA P r γ π s ∂νS := by rfl

lemma policyValue_eq_one_sub_mul_unnormalized (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    policyValue νS νA P r μ₀ γ π = (1 - γ) * unnormalizedPolicyValue νS νA P r μ₀ γ π := by rfl

lemma summable_qValue_term {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (sa : S × A) :
    Summable (fun t : ℕ ↦ γ ^ t * qStepExpect νS νA P π r t sa) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hγ₀ hγ₁) fun t ↦ ?_
  have hbdd := (measurable_and_bdd_qStepExpect hP hπ hr.1 hr.abs_le_one t).2 sa
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  simpa using mul_le_mul_of_nonneg_left hbdd (pow_nonneg hγ₀ t)

/-- Measurability of `qValue`. -/
theorem measurable_qValue {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hπ : IsPolicyDensity νA π) :
    Measurable (qValue νS νA P r γ π) := by
  rw [qValue_def]
  exact Measurable.tsum fun t ↦
    ((measurable_and_bdd_qStepExpect hP hπ hr.1 hr.abs_le_one t).1).const_mul _

/-- Pointwise bounds $0 \le Q_P^\pi(s, a) \le (1 - \gamma)^{-1}$ for bounded rewards in $[0, 1]$. -/
theorem qValue_mem_Icc {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (sa : S × A) :
    0 ≤ qValue νS νA P r γ π sa ∧ qValue νS νA P r γ π sa ≤ 1 / (1 - γ) := by
  refine ⟨tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ₀ t)
      (qStepExpect_nonneg hP hπ (fun x ↦ (hr.2 x).1) t sa), ?_⟩
  calc ∑' t : ℕ, γ ^ t * qStepExpect νS νA P π r t sa
      ≤ ∑' t : ℕ, γ ^ t := by
        refine (summable_qValue_term hP hr hγ₀ hγ₁ hπ sa).tsum_le_tsum (fun t ↦ ?_)
          (summable_geometric_of_lt_one hγ₀ hγ₁)
        have hbdd := (measurable_and_bdd_qStepExpect hP hπ hr.1 hr.abs_le_one t).2 sa
        have hle1 : qStepExpect νS νA P π r t sa ≤ 1 := (le_abs_self _).trans hbdd
        simpa using mul_le_mul_of_nonneg_left hle1 (pow_nonneg hγ₀ t)
    _ = 1 / (1 - γ) := by rw [tsum_geometric_of_lt_one hγ₀ hγ₁, one_div]

lemma abs_qValue_le {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (sa : S × A) :
    |qValue νS νA P r γ π sa| ≤ 1 / (1 - γ) := by
  obtain ⟨h0, h1⟩ := qValue_mem_Icc hP hr hγ₀ hγ₁ hπ sa
  exact (abs_of_nonneg h0).trans_le h1

/-- Measurability of `vValue`. -/
theorem measurable_vValue {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hπ : IsPolicyDensity νA π) :
    Measurable (vValue νS νA P r γ π) := by
  have hm : Measurable (fun sa : S × A ↦ π sa.1 sa.2 * qValue νS νA P r γ π sa) :=
    hπ.1.mul (measurable_qValue hP hr hπ)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Pointwise bounds $0 \le V_P^\pi(s) \le (1 - \gamma)^{-1}$. -/
theorem vValue_mem_Icc {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (s : S) :
    0 ≤ vValue νS νA P r γ π s ∧ vValue νS νA P r γ π s ≤ 1 / (1 - γ) := by
  refine ⟨integral_nonneg fun a ↦ mul_nonneg ((hπ.2 s).nonneg a)
      (qValue_mem_Icc hP hr hγ₀ hγ₁ hπ (s, a)).1, ?_⟩
  calc ∫ a, π s a * qValue νS νA P r γ π (s, a) ∂νA
      ≤ ∫ a, π s a * (1 / (1 - γ)) ∂νA := by
        refine integral_mono_of_nonneg (ae_of_all _ fun a ↦ mul_nonneg ((hπ.2 s).nonneg a)
            (qValue_mem_Icc hP hr hγ₀ hγ₁ hπ (s, a)).1)
          ((hπ.2 s).integrable.mul_const _) (ae_of_all _ fun a ↦ ?_)
        exact mul_le_mul_of_nonneg_left (qValue_mem_Icc hP hr hγ₀ hγ₁ hπ (s, a)).2
          ((hπ.2 s).nonneg a)
    _ = 1 / (1 - γ) := by rw [integral_mul_const, (hπ.2 s).integral_eq_one, one_mul]

/-- Coupled state-action representation of `unnormalizedPolicyValue` and `policyValue`. -/
theorem unnormalizedPolicyValue_eq_sa_integral {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    unnormalizedPolicyValue νS νA P r μ₀ γ π =
      ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * qValue νS νA P r γ π sa ∂(νS.prod νA) := by
  have hint := (hμ₀.compPolicy hπ).integrable_mul_of_bdd (measurable_qValue hP hr hπ)
    (abs_qValue_le hP hr hγ₀ hγ₁ hπ)
  rw [integral_prod _ hint, unnormalizedPolicyValue_def]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  simp_rw [mul_assoc]
  rw [integral_const_mul, vValue_apply]

theorem policyValue_eq_sa_integral {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    policyValue νS νA P r μ₀ γ π =
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * qValue νS νA P r γ π sa ∂(νS.prod νA) := by
  rw [policyValue_eq_one_sub_mul_unnormalized,
    unnormalizedPolicyValue_eq_sa_integral hP hr hμ₀ hγ₀ hγ₁ hπ]

/-- **Pointwise Bellman equation for `qValue`**:
$Q_P^\pi(s, a) = r(s, a) + \gamma \int P^\pi(s', a' \mid s, a) Q_P^\pi(s', a')$. -/
theorem qValue_bellman {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (sa : S × A) :
    qValue νS νA P r γ π sa =
      r sa + γ * ∫ sa', saTransitionDensity P π sa sa' * qValue νS νA P r γ π sa'
        ∂(νS.prod νA) := by
  have htr := saTransitionDensity_isProbDensity hP hπ sa
  rw [qValue_apply, (summable_qValue_term hP hr hγ₀ hγ₁ hπ sa).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, qStepExpect_zero]
  congr 1
  have hterm : ∀ t : ℕ, γ ^ (t + 1) * qStepExpect νS νA P π r (t + 1) sa =
      γ * ∫ sa', saTransitionDensity P π sa sa' *
        (γ ^ t * qStepExpect νS νA P π r t sa') ∂(νS.prod νA) := fun t ↦ by
    rw [pow_succ', mul_assoc, qStepExpect_succ]
    congr 1
    simp_rw [← mul_assoc (saTransitionDensity P π sa _),
      mul_comm (saTransitionDensity P π sa _) (γ ^ t), mul_assoc]
    rw [integral_const_mul]
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hint_t : ∀ t : ℕ, Integrable (fun sa' ↦
      saTransitionDensity P π sa sa' * (γ ^ t * qStepExpect νS νA P π r t sa'))
      (νS.prod νA) := fun t ↦ by
    have ⟨hm_t, hbdd_t⟩ := measurable_and_bdd_qStepExpect hP hπ hr.1 hr.abs_le_one t
    refine htr.integrable_mul_of_bdd (hm_t.const_mul _) (B := γ ^ t * 1) fun sa' ↦ ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    exact mul_le_mul_of_nonneg_left (hbdd_t sa') (pow_nonneg hγ₀ t)
  have hsum_norm : Summable (fun t : ℕ ↦ ∫ sa',
      ‖saTransitionDensity P π sa sa' * (γ ^ t * qStepExpect νS νA P π r t sa')‖
      ∂(νS.prod νA)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (summable_geometric_of_lt_one hγ₀ hγ₁)
    have hbdd_t := (measurable_and_bdd_qStepExpect hP hπ hr.1 hr.abs_le_one t).2
    calc ∫ sa', ‖saTransitionDensity P π sa sa' * (γ ^ t * qStepExpect νS νA P π r t sa')‖
          ∂(νS.prod νA)
        ≤ ∫ sa', saTransitionDensity P π sa sa' * γ ^ t ∂(νS.prod νA) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (htr.integrable.mul_const _) (ae_of_all _ fun sa' ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (htr.nonneg sa'),
            abs_of_nonneg (pow_nonneg hγ₀ t)]
          refine mul_le_mul_of_nonneg_left ?_ (htr.nonneg sa')
          simpa using mul_le_mul_of_nonneg_left (hbdd_t sa') (pow_nonneg hγ₀ t)
      _ = γ ^ t := by rw [integral_mul_const, htr.integral_eq_one, one_mul]
  rw [integral_tsum_of_summable_integral_norm hint_t hsum_norm]
  refine integral_congr_ae (ae_of_all _ fun sa' ↦ ?_)
  dsimp only
  rw [tsum_mul_left, qValue_apply]

/-- Relation between next-step expectations of `qValue` and `vValue`:
$\int_{S \times A} P^\pi(s', a' \mid s, a) Q_P^\pi(s', a') = \int_S P(s' \mid s, a) V_P^\pi(s')$. -/
theorem integral_saTransitionDensity_qValue_eq_vValue {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (sa : S × A) :
    ∫ sa', saTransitionDensity P π sa sa' * qValue νS νA P r γ π sa' ∂(νS.prod νA) =
      ∫ s', P sa s' * vValue νS νA P r γ π s' ∂νS := by
  have hint := (saTransitionDensity_isProbDensity hP hπ sa).integrable_mul_of_bdd
    (measurable_qValue hP hr hπ) (abs_qValue_le hP hr hγ₀ hγ₁ hπ)
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun s' ↦ ?_)
  dsimp only
  simp_rw [saTransitionDensity_apply, mul_assoc]
  rw [integral_const_mul, vValue_apply]

/-- Bellman equation for `qValue` in terms of `vValue`:
$Q_P^\pi(s, a) = r(s, a) + \gamma \int_S P(s' \mid s, a) V_P^\pi(s')\, d\nu_S(s')$. -/
theorem qValue_eq_add_vValue {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (sa : S × A) :
    qValue νS νA P r γ π sa = r sa + γ * ∫ s', P sa s' * vValue νS νA P r γ π s' ∂νS := by
  rw [qValue_bellman hP hr hγ₀ hγ₁ hπ sa,
    integral_saTransitionDensity_qValue_eq_vValue hP hr hγ₀ hγ₁ hπ sa]

/-- **Occupancy-reward duality**:
$\rho_P(\pi) = \int_{S \times A} d_P^\pi(s, a) r(s, a)\, d(\nu_S \otimes \nu_A)(s, a)$. -/
theorem policyValue_eq_occupancy_reward {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    policyValue νS νA P r μ₀ γ π =
      ∫ sa, saOccupancy νS νA P μ₀ γ π sa * r sa ∂(νS.prod νA) := by
  rw [policyValue_eq_sa_integral hP hr hμ₀ hγ₀ hγ₁ hπ,
    ← integral_saOccupancy_bellman_sub hP hμ₀ hγ₀ hγ₁ hπ (measurable_qValue hP hr hπ)
      (abs_qValue_le hP hr hγ₀ hγ₁ hπ)]
  refine integral_congr_ae (ae_of_all _ fun sa ↦ ?_)
  dsimp only
  congr 1
  linarith [qValue_bellman hP hr hγ₀ hγ₁ hπ sa]

/-- **Simulation Lemma (normalized `policyValue` form)**: for two transition densities `P` and
`hP` sharing `(r, μ₀, γ)` and any policy `π`,
$\rho_{\hat{P}}(\pi) - \rho_P(\pi) = \gamma \mathbb{E}_{(s, a) \sim d_P^\pi}
\bigl[\mathbb{E}_{s' \sim \hat{P}}[V_{\hat{P}}^\pi(s')] -
\mathbb{E}_{s' \sim P}[V_{\hat{P}}^\pi(s')]\bigr]$. -/
theorem simulation_lemma {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P hP : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ}
    (hP_tr : IsTransitionDensity νS P) (hhP_tr : IsTransitionDensity νS hP)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    policyValue νS νA hP r μ₀ γ π - policyValue νS νA P r μ₀ γ π =
      γ * ∫ sa, saOccupancy νS νA P μ₀ γ π sa *
        ((∫ s', hP sa s' * vValue νS νA hP r γ π s' ∂νS) -
          (∫ s', P sa s' * vValue νS νA hP r γ π s' ∂νS)) ∂(νS.prod νA) := by
  have hsa_prob := isProbDensity_saOccupancy hP_tr hμ₀ hγ₀ hγ₁ hπ
  have htele := integral_saOccupancy_bellman_sub hP_tr hμ₀ hγ₀ hγ₁ hπ
    (measurable_qValue hhP_tr hr hπ) (abs_qValue_le hhP_tr hr hγ₀ hγ₁ hπ)
  rw [policyValue_eq_sa_integral hhP_tr hr hμ₀ hγ₀ hγ₁ hπ, ← htele,
    policyValue_eq_occupancy_reward hP_tr hr hμ₀ hγ₀ hγ₁ hπ]
  have hint1 : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa *
      (qValue νS νA hP r γ π sa -
        γ * ∫ sa', saTransitionDensity P π sa sa' * qValue νS νA hP r γ π sa' ∂(νS.prod νA)))
      (νS.prod νA) := by
    have hm_Pf : Measurable (fun sa ↦
        ∫ sa', saTransitionDensity P π sa sa' * qValue νS νA hP r γ π sa' ∂(νS.prod νA)) :=
      ((measurable_uncurry_saTransitionDensity hP_tr.1 hπ.1).mul
        ((measurable_qValue hhP_tr hr hπ).comp measurable_snd)).stronglyMeasurable
        |>.integral_prod_right'.measurable
    refine hsa_prob.integrable_mul_of_bdd
      ((measurable_qValue hhP_tr hr hπ).sub (hm_Pf.const_mul γ))
      (B := (1 + γ) * (1 / (1 - γ))) fun sa ↦ ?_
    have htr := saTransitionDensity_isProbDensity hP_tr hπ sa
    have hPb : |∫ sa', saTransitionDensity P π sa sa' * qValue νS νA hP r γ π sa'
        ∂(νS.prod νA)| ≤ 1 / (1 - γ) := by
      calc |∫ sa', saTransitionDensity P π sa sa' * qValue νS νA hP r γ π sa' ∂(νS.prod νA)|
          ≤ ∫ sa', |saTransitionDensity P π sa sa' * qValue νS νA hP r γ π sa'| ∂(νS.prod νA) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ sa', saTransitionDensity P π sa sa' * (1 / (1 - γ)) ∂(νS.prod νA) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (htr.integrable.mul_const _) (ae_of_all _ fun sa' ↦ ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (htr.nonneg sa')]
            exact mul_le_mul_of_nonneg_left (abs_qValue_le hhP_tr hr hγ₀ hγ₁ hπ sa')
              (htr.nonneg sa')
        _ = 1 / (1 - γ) := by rw [integral_mul_const, htr.integral_eq_one, one_mul]
    calc |qValue νS νA hP r γ π sa -
            γ * ∫ sa', saTransitionDensity P π sa sa' * qValue νS νA hP r γ π sa' ∂(νS.prod νA)|
        ≤ |qValue νS νA hP r γ π sa| +
            |γ * ∫ sa', saTransitionDensity P π sa sa' * qValue νS νA hP r γ π sa'
              ∂(νS.prod νA)| := abs_sub _ _
      _ ≤ 1 / (1 - γ) + γ * (1 / (1 - γ)) := by
          rw [abs_mul, abs_of_nonneg hγ₀]
          exact add_le_add (abs_qValue_le hhP_tr hr hγ₀ hγ₁ hπ sa)
            (mul_le_mul_of_nonneg_left hPb hγ₀)
      _ = (1 + γ) * (1 / (1 - γ)) := by ring
  have hint2 := hsa_prob.integrable_mul_of_bdd hr.1 hr.abs_le_one
  rw [← integral_sub hint1 hint2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun sa ↦ ?_)
  dsimp only
  have hQ := qValue_eq_add_vValue hhP_tr hr hγ₀ hγ₁ hπ sa
  have hPV : ∫ sa', saTransitionDensity P π sa sa' * qValue νS νA hP r γ π sa' ∂(νS.prod νA) =
      ∫ s', P sa s' * vValue νS νA hP r γ π s' ∂νS := by
    have hi := (saTransitionDensity_isProbDensity hP_tr hπ sa).integrable_mul_of_bdd
      (measurable_qValue hhP_tr hr hπ) (abs_qValue_le hhP_tr hr hγ₀ hγ₁ hπ)
    rw [integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun s' ↦ ?_)
    dsimp only
    simp_rw [saTransitionDensity_apply, mul_assoc]
    rw [integral_const_mul, vValue_apply]
  rw [hQ, hPV]
  ring

/-- **Simulation Lemma (unnormalized policy-value form)**:
$\mathbb{E}_{\mu_0}[V_{\hat{P}}^\pi] - \mathbb{E}_{\mu_0}[V_P^\pi] =
\frac{\gamma}{1 - \gamma} \mathbb{E}_{(s, a) \sim d_P^\pi}
\bigl[\mathbb{E}_{s' \sim \hat{P}}[V_{\hat{P}}^\pi(s')] -
\mathbb{E}_{s' \sim P}[V_{\hat{P}}^\pi(s')]\bigr]$. -/
theorem simulation_lemma_unnormalized {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P hP : S × A → S → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ}
    (hP_tr : IsTransitionDensity νS P) (hhP_tr : IsTransitionDensity νS hP)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    unnormalizedPolicyValue νS νA hP r μ₀ γ π - unnormalizedPolicyValue νS νA P r μ₀ γ π =
      (γ / (1 - γ)) * ∫ sa, saOccupancy νS νA P μ₀ γ π sa *
        ((∫ s', hP sa s' * vValue νS νA hP r γ π s' ∂νS) -
          (∫ s', P sa s' * vValue νS νA hP r γ π s' ∂νS)) ∂(νS.prod νA) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hsim := simulation_lemma hP_tr hhP_tr hr hμ₀ hγ₀ hγ₁ hπ
  rw [policyValue_eq_one_sub_mul_unnormalized, policyValue_eq_one_sub_mul_unnormalized,
    ← mul_sub] at hsim
  calc unnormalizedPolicyValue νS νA hP r μ₀ γ π - unnormalizedPolicyValue νS νA P r μ₀ γ π
      = ((1 - γ) * (unnormalizedPolicyValue νS νA hP r μ₀ γ π -
          unnormalizedPolicyValue νS νA P r μ₀ γ π)) / (1 - γ) := by field_simp [h1γ]
    _ = _ := by rw [hsim]; ring

end Papers.arxiv_2410_17538
