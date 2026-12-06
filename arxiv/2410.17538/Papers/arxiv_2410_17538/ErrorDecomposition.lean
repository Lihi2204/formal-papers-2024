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


public import Papers.arxiv_2410_17538.Defs
public import Papers.arxiv_2410_17538.SpectralRepresentation

import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_17538.TechnicalLemmas

/-!
# SpectralDICE Error Decomposition: Representation and Dataset Error

Formalizes general coupled state-action kernel value functions (`saQStepExpect`, `saQValue`,
`saPolicyValue`), the state-action Simulation Lemma (`saSimulation_lemma`), Remark 1 primal-dual
bounded domains (`dicePrimalDomain`, `diceDualDomain`), candidate-kernel saddle realizability
(`IsCandidateSaddle`), and the representation and dataset error lemmas
(`thm:complexity_representation_error`, `thm:complexity_dataset_error`) from
`arXiv:2410.17538v1` under standard Lean axioms.

## Main declarations

* `saQStepExpect`, `saQValue`, `saPolicyValue`, `saSimulation_lemma`: discounted value functions
  and simulation lemma for general coupled state-action transition kernels.
* `repLearnL1Error`, `complexity_representation_error_sa`, `complexity_representation_error`,
  `complexity_representation_error_unnormalized`: representation error lemma
  (`thm:complexity_representation_error`).
* `dicePrimalDomain`, `diceDualDomain`, `diceValueOf`, `candidateSpectralDICELagrangian`,
  `IsCandidateSaddle`, `isCandidateSaddle_true_kernel`, `complexity_dataset_error_sa`,
  `complexity_dataset_error`: candidate-kernel saddle-point reparameterization and dataset error
  lemma (`thm:complexity_dataset_error`).

## Source correspondence & errata

* `sections/03-algorithm.tex`: Remark 2 (`remark:numerical`).
* `sections/A4-analysis.tex`: Lemma 9 (`thm:complexity_representation_error`) (unnormalized vs.
  normalized Simulation Lemma factor $(1 - \gamma)^{-1}$),
  Lemma 11 (`thm:complexity_dataset_error`) (Erratum 5: explicit nonnegativity
  $0 \le \langle \hat{\mu}^\pi, \omega_d \rangle$ in `diceDualDomain` and
  `IsCandidateSaddle` realizability).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2410_17538
/-! ### Private Measure, Integral, and Covering-Net Helpers -/

private lemma jointDensity_isProbDensity_sc {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {p : α → ℝ} {q : α → α → ℝ} (hp : IsProbDensity ν p)
    (hq_m : Measurable (Function.uncurry q)) (hq : ∀ x, IsProbDensity ν (q x)) :
    IsProbDensity (ν.prod ν) (fun xy ↦ p xy.1 * q xy.1 xy.2) := by
  have hm : Measurable (fun xy : α × α ↦ p xy.1 * q xy.1 xy.2) :=
    (hp.measurable.comp measurable_fst).mul hq_m
  have hnn : ∀ xy : α × α, 0 ≤ p xy.1 * q xy.1 xy.2 :=
    fun xy ↦ mul_nonneg (hp.nonneg _) ((hq _).nonneg _)
  have hlint : ∫⁻ xy, ENNReal.ofReal (p xy.1 * q xy.1 xy.2) ∂(ν.prod ν) = 1 := by
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    simp_rw [fun x ↦ show ∫⁻ y, ENNReal.ofReal (p x * q x y) ∂ν = ENNReal.ofReal (p x) from (by
      simp_rw [ENNReal.ofReal_mul (hp.nonneg x)]
      rw [lintegral_const_mul _ (hq x).measurable.ennreal_ofReal,
        (hq x).lintegral_ofReal_eq_one, mul_one])]
    exact hp.lintegral_ofReal_eq_one
  refine ⟨hm, hnn, ENNReal.ofReal_eq_one.mp <| (ofReal_integral_eq_lintegral_ofReal
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr
      (hlint ▸ ENNReal.one_lt_top)⟩ (ae_of_all _ hnn)).trans hlint⟩

private lemma bddAbove_image_of_bound {α β : Type*} (f : α → β → ℝ) (s : Set β) {x : α} {B : ℝ}
    (hb : ∀ y ∈ s, |f x y| ≤ B) : BddAbove (f x '' s) :=
  ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hb y hy)⟩

private lemma bddBelow_sSup_of_bound {α β : Type*} (f : α → β → ℝ) (Θ : Set α) (Ω : Set β)
    (hΩ : Ω.Nonempty) {B : ℝ} (hb : ∀ x ∈ Θ, ∀ y ∈ Ω, |f x y| ≤ B) :
    BddBelow ((fun x ↦ sSup (f x '' Ω)) '' Θ) := by
  refine ⟨-B, by
    rintro _ ⟨x, hx, rfl⟩; obtain ⟨y₀, hy₀⟩ := hΩ
    exact le_trans (neg_le_of_abs_le (hb x hx y₀ hy₀))
      (le_csSup (bddAbove_image_of_bound f Ω (hb x hx)) ⟨y₀, hy₀, rfl⟩)⟩

private lemma abs_sub_le_one_div_one_sub {r q q' γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hr : 0 ≤ r ∧ r ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1 / (1 - γ)) (hq' : 0 ≤ q' ∧ q' ≤ 1 / (1 - γ)) :
    |r + γ * q' - q| ≤ 1 / (1 - γ) := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have htop : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [h1.ne']; ring
  exact abs_le.mpr ⟨by linarith [hr.1, hq.2, mul_nonneg hγ₀ hq'.1],
    by linarith [hr.2, hq.1, mul_le_mul_of_nonneg_left hq'.2 hγ₀, htop]⟩

private lemma one_div_le_one_div_sq {Cpi γ eps : ℝ} (hCpi : 0 ≤ Cpi) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (heps : 0 ≤ eps) : (Cpi / (1 - γ)) * eps ≤ (Cpi / (1 - γ) ^ 2) * eps := by
  have h1 : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hstep : Cpi / (1 - γ) ≤ Cpi / (1 - γ) ^ 2 := by
    rw [show Cpi / (1 - γ) = (Cpi * (1 - γ)) / (1 - γ) ^ 2 by field_simp [h1.ne']]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [hCpi, hγ₀]
  exact mul_le_mul_of_nonneg_right hstep heps

/-! ### Coupled State-Action Kernel Value Functions and Simulation Lemma -/

section SAKernelValue

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Step-`t` conditional expected reward `(K^t r)(s, a)` for a coupled state-action transition
density `K : (S × A) → (S × A) → ℝ` with respect to reference measure `ν`. -/
@[nolint defsWithUnderscore]
noncomputable def saQStepExpect (ν : Measure (S × A)) (K : S × A → S × A → ℝ)
    (r : S × A → ℝ) : ℕ → S × A → ℝ
  | 0 => r
  | t + 1 => fun sa ↦ ∫ sa', K sa sa' * saQStepExpect ν K r t sa' ∂ν

@[simp]
lemma saQStepExpect_zero (ν : Measure (S × A)) (K : S × A → S × A → ℝ) (r : S × A → ℝ) :
    saQStepExpect ν K r 0 = r := by rfl

@[simp]
lemma saQStepExpect_succ (ν : Measure (S × A)) (K : S × A → S × A → ℝ) (r : S × A → ℝ)
    (t : ℕ) (sa : S × A) :
    saQStepExpect ν K r (t + 1) sa = ∫ sa', K sa sa' * saQStepExpect ν K r t sa' ∂ν := by rfl

lemma saQStepExpect_saTransitionDensity (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (π : S → A → ℝ) (r : S × A → ℝ) :
    ∀ t sa, saQStepExpect (νS.prod νA) (saTransitionDensity P π) r t sa =
      qStepExpect νS νA P π r t sa
  | 0, _ => by simp only [saQStepExpect_zero, qStepExpect_zero]
  | t + 1, sa => by
      simp only [saQStepExpect_succ, qStepExpect_succ]
      congr 1; ext sa'; rw [saQStepExpect_saTransitionDensity νS νA P π r t sa']

lemma measurable_and_bdd_saQStepExpect {ν : Measure (S × A)} [SigmaFinite ν]
    {K : S × A → S × A → ℝ} (hK_m : Measurable (Function.uncurry K))
    (hK : ∀ sa, IsProbDensity ν (K sa)) {r : S × A → ℝ} (hr_m : Measurable r) {B : ℝ}
    (hr_b : ∀ sa, |r sa| ≤ B) :
    ∀ t : ℕ, Measurable (saQStepExpect ν K r t) ∧ ∀ sa, |saQStepExpect ν K r t sa| ≤ B
  | 0 => ⟨hr_m, hr_b⟩
  | t + 1 => by
      obtain ⟨hm_t, hb_t⟩ := measurable_and_bdd_saQStepExpect hK_m hK hr_m hr_b t
      refine ⟨((hK_m.mul (hm_t.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
        (ν := ν)).measurable, fun sa ↦ ?_⟩
      have htr := hK sa
      calc |∫ sa', K sa sa' * saQStepExpect ν K r t sa' ∂ν|
          ≤ ∫ sa', |K sa sa' * saQStepExpect ν K r t sa'| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ sa', K sa sa' * B ∂ν := integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ abs_nonneg _) (htr.integrable.mul_const B)
            (ae_of_all _ fun sa' ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg (htr.nonneg sa')]
              exact mul_le_mul_of_nonneg_left (hb_t sa') (htr.nonneg sa'))
        _ = B := by rw [integral_mul_const, htr.integral_eq_one, one_mul]

lemma saQStepExpect_nonneg {ν : Measure (S × A)} {K : S × A → S × A → ℝ}
    (hK : ∀ sa, IsProbDensity ν (K sa)) {r : S × A → ℝ} (hr_nn : ∀ sa, 0 ≤ r sa) :
    ∀ t sa, 0 ≤ saQStepExpect ν K r t sa
  | 0, sa => hr_nn sa
  | t + 1, sa => integral_nonneg fun sa' ↦
      mul_nonneg ((hK sa).nonneg sa') (saQStepExpect_nonneg hK hr_nn t sa')

/-- Discounted state-action value function $Q_K(s, a) = \sum_{t=0}^\infty \gamma^t (K^t r)(s, a)$
for a general coupled state-action transition density `K`. -/
@[nolint defsWithUnderscore]
noncomputable def saQValue (ν : Measure (S × A)) (K : S × A → S × A → ℝ) (r : S × A → ℝ)
    (γ : ℝ) (sa : S × A) : ℝ :=
  ∑' t : ℕ, γ ^ t * saQStepExpect ν K r t sa

lemma saQValue_def (ν : Measure (S × A)) (K : S × A → S × A → ℝ) (r : S × A → ℝ) (γ : ℝ) :
    saQValue ν K r γ = fun sa ↦ ∑' t : ℕ, γ ^ t * saQStepExpect ν K r t sa := by rfl

@[simp]
lemma saQValue_apply (ν : Measure (S × A)) (K : S × A → S × A → ℝ) (r : S × A → ℝ)
    (γ : ℝ) (sa : S × A) :
    saQValue ν K r γ sa = ∑' t : ℕ, γ ^ t * saQStepExpect ν K r t sa := by rfl

lemma saQValue_saTransitionDensity (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (γ : ℝ) (π : S → A → ℝ) (sa : S × A) :
    saQValue (νS.prod νA) (saTransitionDensity P π) r γ sa = qValue νS νA P r γ π sa := by
  simp only [saQValue_apply, qValue_apply, saQStepExpect_saTransitionDensity]

lemma summable_saQValue_term {ν : Measure (S × A)} [SigmaFinite ν] {K : S × A → S × A → ℝ}
    (hK_m : Measurable (Function.uncurry K)) (hK : ∀ sa, IsProbDensity ν (K sa))
    {r : S × A → ℝ} (hr : IsBoundedReward r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : S × A) :
    Summable (fun t : ℕ ↦ γ ^ t * saQStepExpect ν K r t sa) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hγ₀ hγ₁) fun t ↦ ?_
  have hb := (measurable_and_bdd_saQStepExpect hK_m hK hr.1 hr.abs_le_one t).2 sa
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
  simpa using mul_le_mul_of_nonneg_left hb (pow_nonneg hγ₀ t)

/-- Measurability of `saQValue`. -/
theorem measurable_saQValue {ν : Measure (S × A)} [SigmaFinite ν] {K : S × A → S × A → ℝ}
    (hK_m : Measurable (Function.uncurry K)) (hK : ∀ sa, IsProbDensity ν (K sa))
    {r : S × A → ℝ} (hr : IsBoundedReward r) (γ : ℝ) :
    Measurable (saQValue ν K r γ) := by
  rw [saQValue_def]
  exact Measurable.tsum fun t ↦
    ((measurable_and_bdd_saQStepExpect hK_m hK hr.1 hr.abs_le_one t).1).const_mul _

/-- Uniform bounds $0 \le Q_K(s, a) \le (1 - \gamma)^{-1}$ for `saQValue`. -/
theorem saQValue_mem_Icc {ν : Measure (S × A)} [SigmaFinite ν] {K : S × A → S × A → ℝ}
    (hK_m : Measurable (Function.uncurry K)) (hK : ∀ sa, IsProbDensity ν (K sa))
    {r : S × A → ℝ} (hr : IsBoundedReward r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : S × A) :
    0 ≤ saQValue ν K r γ sa ∧ saQValue ν K r γ sa ≤ 1 / (1 - γ) := by
  refine ⟨tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ₀ t)
      (saQStepExpect_nonneg hK (fun x ↦ (hr.2 x).1) t sa), ?_⟩
  calc ∑' t : ℕ, γ ^ t * saQStepExpect ν K r t sa
      ≤ ∑' t : ℕ, γ ^ t := (summable_saQValue_term hK_m hK hr hγ₀ hγ₁ sa).tsum_le_tsum
          (fun t ↦ by
            have hb := (measurable_and_bdd_saQStepExpect hK_m hK hr.1 hr.abs_le_one t).2 sa
            simpa using mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) (pow_nonneg hγ₀ t))
          (summable_geometric_of_lt_one hγ₀ hγ₁)
    _ = 1 / (1 - γ) := by rw [tsum_geometric_of_lt_one hγ₀ hγ₁, one_div]

lemma abs_saQValue_le {ν : Measure (S × A)} [SigmaFinite ν] {K : S × A → S × A → ℝ}
    (hK_m : Measurable (Function.uncurry K)) (hK : ∀ sa, IsProbDensity ν (K sa))
    {r : S × A → ℝ} (hr : IsBoundedReward r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : S × A) :
    |saQValue ν K r γ sa| ≤ 1 / (1 - γ) :=
  (abs_of_nonneg (saQValue_mem_Icc hK_m hK hr hγ₀ hγ₁ sa).1).trans_le
    (saQValue_mem_Icc hK_m hK hr hγ₀ hγ₁ sa).2

/-- **Bellman fixed-point equation for `saQValue`**. -/
theorem saQValue_bellman {ν : Measure (S × A)} [SigmaFinite ν] {K : S × A → S × A → ℝ}
    (hK_m : Measurable (Function.uncurry K)) (hK : ∀ sa, IsProbDensity ν (K sa))
    {r : S × A → ℝ} (hr : IsBoundedReward r) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (sa : S × A) :
    saQValue ν K r γ sa = r sa + γ * ∫ sa', K sa sa' * saQValue ν K r γ sa' ∂ν := by
  have htr := hK sa
  rw [saQValue_apply, (summable_saQValue_term hK_m hK hr hγ₀ hγ₁ sa).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, saQStepExpect_zero]; congr 1
  have hterm (t : ℕ) : γ ^ (t + 1) * saQStepExpect ν K r (t + 1) sa =
      γ * ∫ sa', K sa sa' * (γ ^ t * saQStepExpect ν K r t sa') ∂ν := by
    rw [pow_succ', mul_assoc, saQStepExpect_succ]; congr 1
    simp_rw [← mul_assoc (K sa _), mul_comm (K sa _) (γ ^ t), mul_assoc]
    rw [integral_const_mul]
  simp_rw [hterm, tsum_mul_left]; congr 1
  have hint_t (t : ℕ) : Integrable (fun sa' ↦ K sa sa' * (γ ^ t * saQStepExpect ν K r t sa')) ν :=
    htr.integrable_mul_of_bdd
      ((measurable_and_bdd_saQStepExpect hK_m hK hr.1 hr.abs_le_one t).1.const_mul _)
      (B := γ ^ t * 1) fun sa' ↦ by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
        exact mul_le_mul_of_nonneg_left
          ((measurable_and_bdd_saQStepExpect hK_m hK hr.1 hr.abs_le_one t).2 sa')
          (pow_nonneg hγ₀ t)
  have hsum_norm : Summable (fun t : ℕ ↦
      ∫ sa', ‖K sa sa' * (γ ^ t * saQStepExpect ν K r t sa')‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun t ↦ ?_) (summable_geometric_of_lt_one hγ₀ hγ₁)
    have hbt := (measurable_and_bdd_saQStepExpect hK_m hK hr.1 hr.abs_le_one t).2
    calc ∫ sa', ‖K sa sa' * (γ ^ t * saQStepExpect ν K r t sa')‖ ∂ν
        ≤ ∫ sa', K sa sa' * γ ^ t ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (htr.integrable.mul_const _) (ae_of_all _ fun sa' ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (htr.nonneg sa'),
            abs_of_nonneg (pow_nonneg hγ₀ t)]
          refine mul_le_mul_of_nonneg_left ?_ (htr.nonneg sa')
          simpa using mul_le_mul_of_nonneg_left (hbt sa') (pow_nonneg hγ₀ t)
      _ = γ ^ t := by rw [integral_mul_const, htr.integral_eq_one, one_mul]
  rw [integral_tsum_of_summable_integral_norm hint_t hsum_norm]
  exact integral_congr_ae (ae_of_all _ fun sa' ↦ by dsimp only; rw [tsum_mul_left, saQValue_apply])

/-- Normalized policy value induced by a general state-action transition kernel `K`,
$\rho_K(\pi) = (1 - \gamma)\mathbb{E}_{s \sim \mu_0, a \sim \pi}[Q_K(s, a)]$. -/
@[nolint defsWithUnderscore]
noncomputable def saPolicyValue (νS : Measure S) (νA : Measure A) (K : S × A → S × A → ℝ)
    (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * saQValue (νS.prod νA) K r γ sa ∂(νS.prod νA)

lemma saPolicyValue_def (νS : Measure S) (νA : Measure A) (K : S × A → S × A → ℝ)
    (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    saPolicyValue νS νA K r μ₀ γ π =
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * saQValue (νS.prod νA) K r γ sa ∂(νS.prod νA) :=
  by rfl

lemma saPolicyValue_saTransitionDensity {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    saPolicyValue νS νA (saTransitionDensity P π) r μ₀ γ π = policyValue νS νA P r μ₀ γ π := by
  rw [saPolicyValue_def, policyValue_eq_sa_integral hP hr hμ₀ hγ₀ hγ₁ hπ]
  simp_rw [saQValue_saTransitionDensity]

/-- **Simulation Lemma for coupled state-action kernels**:
$\rho_K(\pi) - \rho_P(\pi) = \gamma \mathbb{E}_{(s, a) \sim d_P^\pi}
\bigl[\int (K(sa' \mid sa) - P^\pi(sa' \mid sa)) Q_K(sa')\, d\nu(sa')\bigr]$. -/
theorem saSimulation_lemma {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {K : S × A → S × A → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π : S → A → ℝ} (hP : IsTransitionDensity νS P) (hK_m : Measurable (Function.uncurry K))
    (hK : ∀ sa, IsProbDensity (νS.prod νA) (K sa)) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    saPolicyValue νS νA K r μ₀ γ π - policyValue νS νA P r μ₀ γ π =
      γ * ∫ sa, saOccupancy νS νA P μ₀ γ π sa * (∫ sa', (K sa sa' -
        saTransitionDensity P π sa sa') * saQValue (νS.prod νA) K r γ sa' ∂(νS.prod νA))
        ∂(νS.prod νA) := by
  let ν := νS.prod νA; let Q := saQValue ν K r γ
  have hQ_m := measurable_saQValue hK_m hK hr γ
  have hQ_b := abs_saQValue_le hK_m hK hr hγ₀ hγ₁
  have hsa := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
  have htele := integral_saOccupancy_bellman_sub hP hμ₀ hγ₀ hγ₁ hπ hQ_m hQ_b
  have hm_Pf : Measurable (fun sa ↦ ∫ sa', saTransitionDensity P π sa sa' * Q sa' ∂ν) :=
    ((measurable_uncurry_saTransitionDensity hP.1 hπ.1).mul
      (hQ_m.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hint1 : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa * (Q sa - γ * ∫ sa',
      saTransitionDensity P π sa sa' * Q sa' ∂ν)) ν :=
    hsa.integrable_mul_of_bdd (hQ_m.sub (hm_Pf.const_mul γ))
      (B := (1 + γ) * (1 / (1 - γ))) fun sa ↦ by
        have htr := saTransitionDensity_isProbDensity hP hπ sa
        have hPb : |∫ sa', saTransitionDensity P π sa sa' * Q sa' ∂ν| ≤ 1 / (1 - γ) :=
          (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦
            abs_nonneg _) (htr.integrable.mul_const _) (ae_of_all _ fun sa' ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg (htr.nonneg sa')]
              exact mul_le_mul_of_nonneg_left (hQ_b sa') (htr.nonneg sa'))).trans_eq
            (by rw [integral_mul_const, htr.integral_eq_one, one_mul]))
        calc |Q sa - γ * ∫ sa', saTransitionDensity P π sa sa' * Q sa' ∂ν|
            ≤ |Q sa| + |γ * ∫ sa', saTransitionDensity P π sa sa' * Q sa' ∂ν| := abs_sub _ _
          _ ≤ 1 / (1 - γ) + γ * (1 / (1 - γ)) := by
              rw [abs_mul, abs_of_nonneg hγ₀]
              exact add_le_add (hQ_b sa) (mul_le_mul_of_nonneg_left hPb hγ₀)
          _ = (1 + γ) * (1 / (1 - γ)) := by ring
  rw [saPolicyValue_def, ← htele, policyValue_eq_occupancy_reward hP hr hμ₀ hγ₀ hγ₁ hπ,
    ← integral_sub hint1 (hsa.integrable_mul_of_bdd hr.1 hr.abs_le_one), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun sa ↦ ?_); dsimp only
  have hbell := saQValue_bellman hK_m hK hr hγ₀ hγ₁ sa
  have hiK := (hK sa).integrable_mul_of_bdd hQ_m hQ_b
  have hiP := (saTransitionDensity_isProbDensity hP hπ sa).integrable_mul_of_bdd hQ_m hQ_b
  have hsub : ∫ sa', K sa sa' * Q sa' ∂ν - ∫ sa', saTransitionDensity P π sa sa' * Q sa' ∂ν =
      ∫ sa', (K sa sa' - saTransitionDensity P π sa sa') * Q sa' ∂ν := by
    rw [← integral_sub hiK hiP]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)
  dsimp only [Q] at hsub ⊢
  rw [← hsub]; rw [hbell]; ring

end SAKernelValue

/-! ### Representation Error Lemma (`thm:complexity_representation_error`) -/

section RepresentationError

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Expected $L^1$ transition representation error
$\mathbb{E}_{(s,a) \sim d_P^{\pi_b}}[\|\hat{P}^\pi(\cdot,\cdot \mid s,a) -
P^\pi(\cdot,\cdot \mid s,a)\|_1]$. -/
@[nolint defsWithUnderscore]
noncomputable def repLearnL1Error (νS : Measure S) (νA : Measure A)
    (dPib : S × A → ℝ) (Ppi PhatPi : S × A → S × A → ℝ) : ℝ :=
  ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' - PhatPi sa sa'| ∂(νS.prod νA)) ∂(νS.prod νA)

lemma repLearnL1Error_def (νS : Measure S) (νA : Measure A)
    (dPib : S × A → ℝ) (Ppi PhatPi : S × A → S × A → ℝ) :
    repLearnL1Error νS νA dPib Ppi PhatPi =
      ∫ sa, dPib sa * (∫ sa', |Ppi sa sa' - PhatPi sa sa'| ∂(νS.prod νA)) ∂(νS.prod νA) := by
  rfl

/-- **Representation error lemma (`thm:complexity_representation_error`, state-action kernel
form)**: if `repLearnL1Error ≤ eps`, then the evaluation gap between `K` and `P` is bounded by
`γ * Cpi / (1 - γ) * eps` (and hence also by `γ * Cpi / (1 - γ)^2 * eps`). -/
theorem complexity_representation_error_sa {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {P : S × A → S → ℝ} {K : S × A → S × A → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π πb : S → A → ℝ} {Cpi eps : ℝ} (hP : IsTransitionDensity νS P)
    (hK_m : Measurable (Function.uncurry K)) (hK : ∀ sa, IsProbDensity (νS.prod νA) (K sa))
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π) (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hL1 : repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb) (saTransitionDensity P π) K ≤ eps) :
    |saPolicyValue νS νA K r μ₀ γ π - policyValue νS νA P r μ₀ γ π| ≤
      (γ * Cpi / (1 - γ)) * eps ∧
    |saPolicyValue νS νA K r μ₀ γ π - policyValue νS νA P r μ₀ γ π| ≤
      (γ * Cpi / (1 - γ) ^ 2) * eps := by
  let ν := νS.prod νA; let dPi := saOccupancy νS νA P μ₀ γ π
  let dPib := saOccupancy νS νA P μ₀ γ πb; let Ppi := saTransitionDensity P π
  have hdPi := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hQ_b := abs_saQValue_le hK_m hK hr hγ₀ hγ₁
  let l1 : S × A → ℝ := fun sa ↦ ∫ sa', |Ppi sa sa' - K sa sa'| ∂ν
  have hl1_m : Measurable l1 := ((continuous_abs.measurable.comp
    ((measurable_uncurry_saTransitionDensity hP.1 hπ.1).sub hK_m)).stronglyMeasurable
    |>.integral_prod_right' (ν := ν)).measurable
  have hl1_b : ∀ sa, |l1 sa| ≤ 2 := fun sa ↦ by
    have p1 := saTransitionDensity_isProbDensity hP hπ sa; have p2 := hK sa
    rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact (integral_mono (p1.integrable.sub p2.integrable).abs (p1.integrable.add p2.integrable)
      fun sa' ↦ (abs_sub _ _).trans (by
        simp only [Pi.add_apply, abs_of_nonneg (p1.nonneg sa'), abs_of_nonneg (p2.nonneg sa')]
        exact le_rfl)).trans_eq
      (by
        change ∫ sa', (saTransitionDensity P π sa sa' + K sa sa') ∂ν = 2
        rw [integral_add p1.integrable p2.integrable, p1.integral_eq_one, p2.integral_eq_one]
        norm_num)
  have hint_Pib : Integrable (fun sa ↦ dPib sa * l1 sa) ν :=
    hdPib.integrable_mul_of_bdd hl1_m hl1_b
  have hint_Pi : Integrable (fun sa ↦ dPi sa * ((1 / (1 - γ)) * l1 sa)) ν :=
    hdPi.integrable_mul_of_bdd (hl1_m.const_mul _) (B := (1 / (1 - γ)) * 2) fun sa ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity [sub_pos.mpr hγ₁])]
      exact mul_le_mul_of_nonneg_left (hl1_b sa) (by positivity [sub_pos.mpr hγ₁])
  have hinner_b (sa : S × A) : |∫ sa', (K sa sa' - Ppi sa sa') * saQValue ν K r γ sa' ∂ν| ≤
      (1 / (1 - γ)) * l1 sa := by
    have p1 := saTransitionDensity_isProbDensity hP hπ sa; have p2 := hK sa
    have hi1 : Integrable (fun sa' ↦ (K sa sa' - Ppi sa sa') * saQValue ν K r γ sa') ν :=
      ((p2.integrable_mul_of_bdd (measurable_saQValue hK_m hK hr γ) hQ_b).sub
        (p1.integrable_mul_of_bdd (measurable_saQValue hK_m hK hr γ) hQ_b)).congr
        (Eventually.of_forall fun _ ↦ by dsimp [Pi.sub_apply, Ppi, ν]; ring)
    have hi2 : Integrable (fun sa' ↦ |Ppi sa sa' - K sa sa'| * (1 / (1 - γ))) ν :=
      (p1.integrable.sub p2.integrable).abs.mul_const _
    refine (abs_integral_le_integral_abs).trans ((integral_mono hi1.abs hi2 fun sa' ↦ ?_).trans_eq
      (by rw [integral_mul_const, mul_comm]))
    dsimp only; rw [abs_mul, abs_sub_comm (K sa sa') (Ppi sa sa')]
    exact mul_le_mul_of_nonneg_left (hQ_b sa') (abs_nonneg _)
  have h_eq := saSimulation_lemma hP hK_m hK hr hμ₀ hγ₀ hγ₁ hπ
  have h_le : |saPolicyValue νS νA K r μ₀ γ π - policyValue νS νA P r μ₀ γ π| ≤
      (γ * Cpi / (1 - γ)) * eps := by
    rw [h_eq, abs_mul, abs_of_nonneg hγ₀]
    calc γ * |∫ sa, dPi sa * ∫ sa', (K sa sa' - Ppi sa sa') * saQValue ν K r γ sa' ∂ν ∂ν|
        ≤ γ * ∫ sa, dPi sa * ((1 / (1 - γ)) * l1 sa) ∂ν := mul_le_mul_of_nonneg_left
            ((abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ abs_nonneg _) hint_Pi (ae_of_all _ fun sa ↦ by
                dsimp only; rw [abs_mul, abs_of_nonneg (hdPi.nonneg sa)]
                exact mul_le_mul_of_nonneg_left (hinner_b sa) (hdPi.nonneg sa)))) hγ₀
      _ ≤ γ * ∫ sa, (Cpi * dPib sa) * ((1 / (1 - γ)) * l1 sa) ∂ν := mul_le_mul_of_nonneg_left
            (integral_mono hint_Pi ((hint_Pib.const_mul (Cpi * (1 / (1 - γ)))).congr
              (Eventually.of_forall fun _ ↦ by ring)) fun sa ↦ mul_le_mul_of_nonneg_right
                (hconc.2 sa) (mul_nonneg (by positivity [sub_pos.mpr hγ₁])
                  (integral_nonneg fun _ ↦ abs_nonneg _))) hγ₀
      _ = (γ * Cpi / (1 - γ)) * repLearnL1Error νS νA dPib Ppi K := by
            rw [repLearnL1Error_def, show (fun sa ↦ (Cpi * dPib sa) * ((1 / (1 - γ)) * l1 sa)) =
              fun sa ↦ (Cpi / (1 - γ)) * (dPib sa * l1 sa) from funext fun _ ↦ by ring,
              integral_const_mul]; ring
      _ ≤ (γ * Cpi / (1 - γ)) * eps := mul_le_mul_of_nonneg_left hL1
            (div_nonneg (mul_nonneg hγ₀ hconc.1) (sub_pos.mpr hγ₁).le)
  have heps : 0 ≤ eps :=
    (integral_nonneg fun sa ↦ mul_nonneg (hdPib.nonneg sa) (integral_nonneg fun _ ↦ abs_nonneg _))
      |>.trans hL1
  exact ⟨h_le, h_le.trans (one_div_le_one_div_sq (mul_nonneg hγ₀ hconc.1) hγ₀ hγ₁ heps)⟩

/-- **Representation error lemma (`thm:complexity_representation_error`, state-transition
form)**. -/
theorem complexity_representation_error {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {P Phat : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π πb : S → A → ℝ} {Cpi eps : ℝ} (hP : IsTransitionDensity νS P)
    (hPhat : IsTransitionDensity νS Phat) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π) (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hL1 : repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb) (saTransitionDensity P π)
      (saTransitionDensity Phat π) ≤ eps) :
    |policyValue νS νA Phat r μ₀ γ π - policyValue νS νA P r μ₀ γ π| ≤
      (γ * Cpi / (1 - γ)) * eps ∧
    |policyValue νS νA Phat r μ₀ γ π - policyValue νS νA P r μ₀ γ π| ≤
      (γ * Cpi / (1 - γ) ^ 2) * eps := by
  simpa only [saPolicyValue_saTransitionDensity hPhat hr hμ₀ hγ₀ hγ₁ hπ] using
    complexity_representation_error_sa hP (measurable_uncurry_saTransitionDensity hPhat.1 hπ.1)
      (saTransitionDensity_isProbDensity hPhat hπ) hr hμ₀ hγ₀ hγ₁ hπ hπb hconc hL1

/-- **Representation error lemma (`unnormalizedPolicyValue` form)**. -/
theorem complexity_representation_error_unnormalized {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P Phat : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π πb : S → A → ℝ} {Cpi eps : ℝ} (hP : IsTransitionDensity νS P)
    (hPhat : IsTransitionDensity νS Phat) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hconc : HasConcentratability (saOccupancy νS νA P μ₀ γ π) (saOccupancy νS νA P μ₀ γ πb) Cpi)
    (hL1 : repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb) (saTransitionDensity P π)
      (saTransitionDensity Phat π) ≤ eps) :
    |unnormalizedPolicyValue νS νA Phat r μ₀ γ π - unnormalizedPolicyValue νS νA P r μ₀ γ π| ≤
      (γ * Cpi / (1 - γ) ^ 2) * eps := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hrep := (complexity_representation_error hP hPhat hr hμ₀ hγ₀ hγ₁ hπ hπb hconc hL1).1
  rw [policyValue_eq_one_sub_mul_unnormalized, policyValue_eq_one_sub_mul_unnormalized, ← mul_sub,
    abs_mul, abs_of_pos h1γ] at hrep
  have hdiv := div_le_div_of_nonneg_right hrep h1γ.le
  rw [mul_div_cancel_left₀ _ h1γ.ne'] at hdiv
  exact hdiv.trans_eq (by field_simp [h1γ.ne'])

end RepresentationError

/-! ### Remark 1 Domains, DICE Estimators, and Dataset Error (`thm:complexity_dataset_error`) -/

section DatasetError

variable {S A : Type*} {d : ℕ}

/-- Primal bounded domain $\Theta(\phi) = \{ \theta_Q \mid 0 \le \langle \phi(s, a), \theta_Q
\rangle \le (1 - \gamma)^{-1} \}$. -/
@[nolint defsWithUnderscore]
def dicePrimalDomain (φ : S × A → FeatureVec d) (γ : ℝ) : Set (FeatureVec d) :=
  {θQ | ∀ sa, 0 ≤ ⟪φ sa, θQ⟫_ℝ ∧ ⟪φ sa, θQ⟫_ℝ ≤ 1 / (1 - γ)}

lemma dicePrimalDomain_def (φ : S × A → FeatureVec d) (γ : ℝ) :
    dicePrimalDomain φ γ = {θQ | ∀ sa, 0 ≤ ⟪φ sa, θQ⟫_ℝ ∧ ⟪φ sa, θQ⟫_ℝ ≤ 1 / (1 - γ)} := by rfl

@[simp]
lemma mem_dicePrimalDomain_iff {φ : S × A → FeatureVec d} {γ : ℝ} {θQ : FeatureVec d} :
    θQ ∈ dicePrimalDomain φ γ ↔ ∀ sa, 0 ≤ ⟪φ sa, θQ⟫_ℝ ∧ ⟪φ sa, θQ⟫_ℝ ≤ 1 / (1 - γ) := by rfl

lemma zero_mem_dicePrimalDomain {φ : S × A → FeatureVec d} {γ : ℝ} (hγ₁ : γ < 1) :
    (0 : FeatureVec d) ∈ dicePrimalDomain φ γ := fun _ ↦ by
  simp only [inner_zero_right, le_refl, true_and]
  exact div_nonneg zero_le_one (sub_pos.mpr hγ₁).le

/-- Repaired dual bounded domain $\Omega(\mu^\pi) = \{ \omega_d \mid 0 \le \langle \mu^\pi(s, a),
\omega_d \rangle \le C_\infty^\pi \}$ (Remark 2, `sections/03-algorithm.tex:139`, with lower
bound `0 ≤`). -/
@[nolint defsWithUnderscore]
def diceDualDomain (μPi : S × A → FeatureVec d) (Cpi : ℝ) : Set (FeatureVec d) :=
  {ωd | ∀ sa, 0 ≤ ⟪μPi sa, ωd⟫_ℝ ∧ ⟪μPi sa, ωd⟫_ℝ ≤ Cpi}

lemma diceDualDomain_def (μPi : S × A → FeatureVec d) (Cpi : ℝ) :
    diceDualDomain μPi Cpi = {ωd | ∀ sa, 0 ≤ ⟪μPi sa, ωd⟫_ℝ ∧ ⟪μPi sa, ωd⟫_ℝ ≤ Cpi} := by rfl

@[simp]
lemma mem_diceDualDomain_iff {μPi : S × A → FeatureVec d} {Cpi : ℝ} {ωd : FeatureVec d} :
    ωd ∈ diceDualDomain μPi Cpi ↔ ∀ sa, 0 ≤ ⟪μPi sa, ωd⟫_ℝ ∧ ⟪μPi sa, ωd⟫_ℝ ≤ Cpi := by rfl

lemma zero_mem_diceDualDomain {μPi : S × A → FeatureVec d} {Cpi : ℝ} (hCpi : 0 ≤ Cpi) :
    (0 : FeatureVec d) ∈ diceDualDomain μPi Cpi := fun _ ↦ by simp [inner_zero_right, hCpi]

variable [MeasurableSpace S] [MeasurableSpace A]

/-- Minimax objective value $\inf_{\theta_Q \in \Theta} \sup_{\omega_d \in \Omega}
L(\theta_Q, \omega_d)$ for a Lagrangian `L`. -/
@[nolint defsWithUnderscore]
noncomputable def diceValueOf (L : FeatureVec d → FeatureVec d → ℝ)
    (Θ Ω : Set (FeatureVec d)) : ℝ :=
  sInf ((fun θQ ↦ sSup (L θQ '' Ω)) '' Θ)

lemma diceValueOf_def (L : FeatureVec d → FeatureVec d → ℝ) (Θ Ω : Set (FeatureVec d)) :
    diceValueOf L Θ Ω = sInf ((fun θQ ↦ sSup (L θQ '' Ω)) '' Θ) := by rfl

lemma diceValueOf_coe_eq_finset (L : FeatureVec d → FeatureVec d → ℝ)
    {Θ₀ Ω₀ : Finset (FeatureVec d)} (hΘ : Θ₀.Nonempty) (hΩ : Ω₀.Nonempty) :
    diceValueOf L (Θ₀ : Set (FeatureVec d)) (Ω₀ : Set (FeatureVec d)) =
      Θ₀.inf' hΘ (fun θQ ↦ Ω₀.sup' hΩ fun ωd ↦ L θQ ωd) := by
  have hsup (θQ : FeatureVec d) : sSup (L θQ '' (Ω₀ : Set (FeatureVec d))) =
      Ω₀.sup' hΩ fun ωd ↦ L θQ ωd := by
    obtain ⟨ω₀, hω₀, hmax⟩ := Finset.exists_mem_eq_sup' hΩ (L θQ)
    exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨ω₀, hω₀, rfl⟩⟩
      (by rintro _ ⟨ω, hω, rfl⟩; exact Finset.le_sup' (L θQ) hω)
      fun _ hw ↦ ⟨_, ⟨ω₀, hω₀, rfl⟩, hmax ▸ hw⟩
  obtain ⟨θ₀, hθ₀, hmin⟩ := Finset.exists_mem_eq_inf' hΘ (fun θQ ↦ Ω₀.sup' hΩ fun ωd ↦ L θQ ωd)
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, ⟨θ₀, hθ₀, rfl⟩⟩
    (by rintro _ ⟨θ, hθ, rfl⟩; dsimp only; rw [hsup]; exact Finset.inf'_le _ hθ)
    fun _ hw ↦ ⟨_, ⟨θ₀, hθ₀, rfl⟩, by dsimp only; rwa [hsup, ← hmin]⟩

/-- Population DICE Lagrangian $\hat{F}(\theta_Q, \omega_d)$ evaluated against an arbitrary
candidate state-action transition kernel `PhatPi`. -/
@[nolint defsWithUnderscore]
noncomputable def candidateSpectralDICELagrangian (νS : Measure S) (νA : Measure A)
    (PhatPi : S × A → S × A → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (dPib : S × A → ℝ) (φ μPi : S × A → FeatureVec d) (θQ ωd : FeatureVec d) : ℝ :=
  (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) +
    ∫ p, (dPib p.1 * PhatPi p.1 p.2) * (⟪μPi p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ -
      ⟪φ p.1, θQ⟫_ℝ)) ∂((νS.prod νA).prod (νS.prod νA))

lemma candidateSpectralDICELagrangian_def (νS : Measure S) (νA : Measure A)
    (PhatPi : S × A → S × A → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (dPib : S × A → ℝ) (φ μPi : S × A → FeatureVec d) (θQ ωd : FeatureVec d) :
    candidateSpectralDICELagrangian νS νA PhatPi r μ₀ γ π dPib φ μPi θQ ωd =
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) +
        ∫ p, (dPib p.1 * PhatPi p.1 p.2) * (⟪μPi p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ -
          ⟪φ p.1, θQ⟫_ℝ)) ∂((νS.prod νA).prod (νS.prod νA)) := by rfl

/-- When `PhatPi = saTransitionDensity P π` and `dPib = saOccupancy νS νA P μ₀ γ πb`,
`candidateSpectralDICELagrangian` agrees identically with `spectralDICELagrangian`. -/
lemma candidateSpectralDICELagrangian_eq_spectralDICELagrangian (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π πb : S → A → ℝ)
    (φ μPi : S × A → FeatureVec d) (θQ ωd : FeatureVec d) :
    candidateSpectralDICELagrangian νS νA (saTransitionDensity P π) r μ₀ γ π
      (saOccupancy νS νA P μ₀ γ πb) φ μPi θQ ωd =
      spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ ωd := by
  rw [candidateSpectralDICELagrangian_def, spectralDICELagrangian_def]

/-- Uniform bound on `|candidateSpectralDICELagrangian ... θQ ωd|` over `dicePrimalDomain` and
`diceDualDomain`. -/
lemma abs_candidateSpectralDICELagrangian_le {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {PhatPi : S × A → S × A → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π : S → A → ℝ} {dPib : S × A → ℝ} {φ μPi : S × A → FeatureVec d} {Cpi : ℝ}
    (hPhatPi_m : Measurable (Function.uncurry PhatPi))
    (hPhatPi : ∀ sa, IsProbDensity (νS.prod νA) (PhatPi sa)) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hdPib : IsProbDensity (νS.prod νA) dPib) (hφ_m : Measurable φ) (hμPi_m : Measurable μPi)
    (hCpi : 0 ≤ Cpi) {θQ ωd : FeatureVec d} (hθ : θQ ∈ dicePrimalDomain φ γ)
    (hω : ωd ∈ diceDualDomain μPi Cpi) :
    |candidateSpectralDICELagrangian νS νA PhatPi r μ₀ γ π dPib φ μPi θQ ωd| ≤
      1 + Cpi / (1 - γ) := by
  let ν := νS.prod νA; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hj := jointDensity_isProbDensity_sc hdPib hPhatPi_m hPhatPi
  have hi0 := hμ₀.compPolicy hπ
  have hm_φ : Measurable (fun sa ↦ ⟪φ sa, θQ⟫_ℝ) :=
    continuous_inner.measurable.comp (hφ_m.prodMk measurable_const)
  have hb_φ (sa : S × A) : |⟪φ sa, θQ⟫_ℝ| ≤ 1 / (1 - γ) :=
    (abs_of_nonneg (hθ sa).1).trans_le (hθ sa).2
  have hm_H : Measurable (fun p : (S × A) × (S × A) ↦
      ⟪μPi p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ - ⟪φ p.1, θQ⟫_ℝ)) :=
    ((continuous_inner.measurable.comp (hμPi_m.prodMk measurable_const)).comp measurable_fst).mul
      (((hr.1.comp measurable_fst).add ((hm_φ.comp measurable_snd).const_mul γ)).sub
        (hm_φ.comp measurable_fst))
  have hb_H (p : (S × A) × (S × A)) :
      |⟪μPi p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ - ⟪φ p.1, θQ⟫_ℝ)| ≤ Cpi / (1 - γ) := by
    rw [abs_mul, abs_of_nonneg (hω p.1).1]
    exact (mul_le_mul (hω p.1).2 (abs_sub_le_one_div_one_sub hγ₀ hγ₁ (hr.2 p.1) (hθ p.1)
      (hθ p.2)) (abs_nonneg _) hCpi).trans_eq (by ring)
  have ht1 : |(1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂ν| ≤ 1 := by
    rw [abs_mul, abs_of_pos h1γ]
    calc (1 - γ) * |∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂ν|
        ≤ (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * (1 / (1 - γ)) ∂ν := mul_le_mul_of_nonneg_left
            ((abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
              (ae_of_all _ fun _ ↦ abs_nonneg _) (hi0.integrable.mul_const _)
              (ae_of_all _ fun sa ↦ by
                dsimp only; rw [abs_mul, abs_of_nonneg (hi0.nonneg sa)]
                exact mul_le_mul_of_nonneg_left (hb_φ sa) (hi0.nonneg sa)))) h1γ.le
      _ = 1 := by rw [integral_mul_const, hi0.integral_eq_one, one_mul]; field_simp [h1γ.ne']
  have ht2 : |∫ p, (dPib p.1 * PhatPi p.1 p.2) * (⟪μPi p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ -
      ⟪φ p.1, θQ⟫_ℝ)) ∂(ν.prod ν)| ≤ Cpi / (1 - γ) :=
    (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ abs_nonneg _) (hj.integrable.mul_const _) (ae_of_all _ fun p ↦ by
        dsimp only; rw [abs_mul, abs_of_nonneg (hj.nonneg p)]
        exact mul_le_mul_of_nonneg_left (hb_H p) (hj.nonneg p))).trans_eq
      (by rw [integral_mul_const, hj.integral_eq_one, one_mul]))
  rw [candidateSpectralDICELagrangian_def]
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

/-- Pointwise Lagrangian difference bound on `dicePrimalDomain × diceDualDomain`:
$|\bar{F}(\theta_Q, \omega_d) - \hat{F}(\theta_Q, \omega_d)| \le
\frac{C_\infty^\pi}{1 - \gamma} \mathbb{E}_{d_P^{\pi_b}}[\|P^\pi - \hat{P}^\pi\|_1]$. -/
theorem abs_spectralDICELagrangian_sub_candidate {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {PhatPi : S × A → S × A → ℝ}
    {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φHat μPiHat : S × A → FeatureVec d}
    {Cpi : ℝ} (hP : IsTransitionDensity νS P) (hPhatPi_m : Measurable (Function.uncurry PhatPi))
    (hPhatPi : ∀ sa, IsProbDensity (νS.prod νA) (PhatPi sa)) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb) (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat)
    (hCpi : 0 ≤ Cpi) {θQ ωd : FeatureVec d} (hθ : θQ ∈ dicePrimalDomain φHat γ)
    (hω : ωd ∈ diceDualDomain μPiHat Cpi) :
    |spectralDICELagrangian νS νA P r μ₀ γ π πb φHat μPiHat θQ ωd -
        candidateSpectralDICELagrangian νS νA PhatPi r μ₀ γ π
          (saOccupancy νS νA P μ₀ γ πb) φHat μPiHat θQ ωd| ≤
      (Cpi / (1 - γ)) * repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb)
        (saTransitionDensity P π) PhatPi := by
  let ν := νS.prod νA; let dPib := saOccupancy νS νA P μ₀ γ πb
  let Ppi := saTransitionDensity P π
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hj1 := jointDensity_isProbDensity_sc hdPib (measurable_uncurry_saTransitionDensity hP.1 hπ.1)
    (saTransitionDensity_isProbDensity hP hπ)
  have hj2 := jointDensity_isProbDensity_sc hdPib hPhatPi_m hPhatPi
  let H : (S × A) × (S × A) → ℝ := fun p ↦
    ⟪μPiHat p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φHat p.2, θQ⟫_ℝ - ⟪φHat p.1, θQ⟫_ℝ)
  have hm_φ : Measurable (fun sa ↦ ⟪φHat sa, θQ⟫_ℝ) :=
    continuous_inner.measurable.comp (hφ_m.prodMk measurable_const)
  have hm_H : Measurable H :=
    ((continuous_inner.measurable.comp (hμPi_m.prodMk measurable_const)).comp measurable_fst).mul
      (((hr.1.comp measurable_fst).add ((hm_φ.comp measurable_snd).const_mul γ)).sub
        (hm_φ.comp measurable_fst))
  have hb_H (p : (S × A) × (S × A)) : |H p| ≤ Cpi / (1 - γ) := by
    dsimp [H]; rw [abs_mul, abs_of_nonneg (hω p.1).1]
    exact (mul_le_mul (hω p.1).2 (abs_sub_le_one_div_one_sub hγ₀ hγ₁ (hr.2 p.1) (hθ p.1)
      (hθ p.2)) (abs_nonneg _) hCpi).trans_eq (by ring)
  have hi1 := hj1.integrable_mul_of_bdd hm_H hb_H
  have hi2 := hj2.integrable_mul_of_bdd hm_H hb_H
  have hi_diff : Integrable (fun p : (S × A) × (S × A) ↦ dPib p.1 * |Ppi p.1 p.2 - PhatPi p.1 p.2|)
      (ν.prod ν) := ((hj1.integrable.sub hj2.integrable).abs).congr (ae_of_all _ fun p ↦ by
    dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul, abs_of_nonneg (hdPib.nonneg p.1)])
  rw [spectralDICELagrangian_def, candidateSpectralDICELagrangian_def, add_sub_add_left_eq_sub,
    ← integral_sub hi1 hi2]
  calc |∫ p, ((dPib p.1 * Ppi p.1 p.2) * H p - (dPib p.1 * PhatPi p.1 p.2) * H p) ∂(ν.prod ν)|
      ≤ ∫ p, |(dPib p.1 * Ppi p.1 p.2) * H p - (dPib p.1 * PhatPi p.1 p.2) * H p| ∂(ν.prod ν) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p, (Cpi / (1 - γ)) * (dPib p.1 * |Ppi p.1 p.2 - PhatPi p.1 p.2|) ∂(ν.prod ν) := by
        refine integral_mono (hi1.sub hi2).abs (hi_diff.const_mul _) fun p ↦ ?_
        rw [show (dPib p.1 * Ppi p.1 p.2) * H p - (dPib p.1 * PhatPi p.1 p.2) * H p =
          (dPib p.1 * (Ppi p.1 p.2 - PhatPi p.1 p.2)) * H p by ring, abs_mul, abs_mul,
          abs_of_nonneg (hdPib.nonneg p.1)]
        calc dPib p.1 * |Ppi p.1 p.2 - PhatPi p.1 p.2| * |H p|
            ≤ (dPib p.1 * |Ppi p.1 p.2 - PhatPi p.1 p.2|) * (Cpi / (1 - γ)) :=
              mul_le_mul_of_nonneg_left (hb_H p) (mul_nonneg (hdPib.nonneg p.1) (abs_nonneg _))
          _ = (Cpi / (1 - γ)) * (dPib p.1 * |Ppi p.1 p.2 - PhatPi p.1 p.2|) := by ring
    _ = (Cpi / (1 - γ)) * repLearnL1Error νS νA dPib Ppi PhatPi := by
        rw [integral_const_mul, integral_prod _ hi_diff, repLearnL1Error_def]
        congr 1; exact integral_congr_ae (ae_of_all _ fun sa ↦ by
          dsimp only; rw [← integral_const_mul])

/-- **Candidate-kernel saddle realizability condition** repairing `thm:complexity_dataset_error`:
`Θ` contains a primal parameter realizing `saQValue PhatPi` and `Ω` contains a dual parameter
whose `dPib`-weighted inner product satisfies occupancy telescoping and reward duality for
`PhatPi`. -/
@[expose, nolint defsWithUnderscore]
def IsCandidateSaddle (νS : Measure S) (νA : Measure A)
    (PhatPi : S × A → S × A → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (dPib : S × A → ℝ) (φHat μPiHat : S × A → FeatureVec d)
    (Θ Ω : Set (FeatureVec d)) : Prop :=
  (∃ θHat ∈ Θ, ∀ sa, ⟪φHat sa, θHat⟫_ℝ = saQValue (νS.prod νA) PhatPi r γ sa) ∧
  (∃ ωHat ∈ Ω,
    (∀ g : S × A → ℝ, Measurable g → (∃ B, ∀ sa, |g sa| ≤ B) →
      ∫ sa, (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) *
        (g sa - γ * ∫ sa', PhatPi sa sa' * g sa' ∂(νS.prod νA)) ∂(νS.prod νA) =
        (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * g sa ∂(νS.prod νA)) ∧
    ∫ sa, (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) * r sa ∂(νS.prod νA) =
      saPolicyValue νS νA PhatPi r μ₀ γ π)

lemma isCandidateSaddle_def (νS : Measure S) (νA : Measure A)
    (PhatPi : S × A → S × A → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ)
    (dPib : S × A → ℝ) (φHat μPiHat : S × A → FeatureVec d)
    (Θ Ω : Set (FeatureVec d)) :
    IsCandidateSaddle νS νA PhatPi r μ₀ γ π dPib φHat μPiHat Θ Ω =
      ((∃ θHat ∈ Θ, ∀ sa, ⟪φHat sa, θHat⟫_ℝ = saQValue (νS.prod νA) PhatPi r γ sa) ∧
      (∃ ωHat ∈ Ω,
        (∀ g : S × A → ℝ, Measurable g → (∃ B, ∀ sa, |g sa| ≤ B) →
          ∫ sa, (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) *
            (g sa - γ * ∫ sa', PhatPi sa sa' * g sa' ∂(νS.prod νA)) ∂(νS.prod νA) =
            (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * g sa ∂(νS.prod νA)) ∧
        ∫ sa, (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) * r sa ∂(νS.prod νA) =
          saPolicyValue νS νA PhatPi r μ₀ γ π)) := by rfl

/-- The true primal-dual spectral representation satisfies `IsCandidateSaddle` whenever
`(thetaQStar, omegaDStar) ∈ Θ × Ω`. -/
theorem isCandidateSaddle_true_kernel {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π πb : S → A → ℝ} {φ μPi : S × A → FeatureVec d} {μ : S → FeatureVec d}
    {θr ω₀ : FeatureVec d} {Θ Ω : Set (FeatureVec d)} {Bφ : ℝ}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hrep : IsPrimalDualSpectralRep P π πb (stateOccupancy νS νA P μ₀ γ πb) φ μPi)
    (hr_rep : HasLowRankReward r φ θr)
    (hinit : ∀ s, μ₀ s = stateOccupancy νS νA P μ₀ γ πb s * ⟪μ s, ω₀⟫_ℝ)
    (hcompat : ∀ s a, π s a • μ s = πb s a • μPi (s, a)) (hφ_bdd : ∀ sa, ‖φ sa‖ ≤ Bφ)
    (hμPi_int : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ πb sa • μPi sa) (νS.prod νA))
    (hθ : thetaQStar νS νA P r γ π πb (stateOccupancy νS νA P μ₀ γ πb) μPi θr ∈ Θ)
    (hω : omegaDStar νS νA P μ₀ γ π φ ω₀ ∈ Ω) :
    IsCandidateSaddle νS νA (saTransitionDensity P π) r μ₀ γ π (saOccupancy νS νA P μ₀ γ πb)
      φ μPi Θ Ω := by
  have hsa_int : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa • φ sa) (νS.prod νA) := by
    have hsa := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
    exact (hsa.integrable.mul_const (max Bφ 0)).mono'
      (hsa.measurable.aestronglyMeasurable.smul hrep.1.aestronglyMeasurable) (ae_of_all _ fun x ↦
        (norm_smul _ _).trans_le (by
          rw [Real.norm_eq_abs, abs_of_nonneg (hsa.nonneg x)]
          exact mul_le_mul_of_nonneg_left ((hφ_bdd x).trans (le_max_left Bφ 0)) (hsa.nonneg x)))
  have hω_eq (sa : S × A) : saOccupancy νS νA P μ₀ γ πb sa *
      ⟪μPi sa, omegaDStar νS νA P μ₀ γ π φ ω₀⟫_ℝ = saOccupancy νS νA P μ₀ γ π sa := by
    rw [saOccupancy_apply, ← saOccupancy_eq_inner_omegaDStar hP hμ₀ hγ₀ hγ₁ hπ hrep hinit
      hcompat hsa_int sa]
  refine ⟨⟨_, hθ, fun sa ↦ ?_⟩, ⟨_, hω, ?_, ?_⟩⟩
  · rw [saQValue_saTransitionDensity,
      ← qValue_eq_inner_thetaQStar hP hr hγ₀ hγ₁ hπ hrep hr_rep
        (by simpa only [saOccupancy_apply] using hμPi_int) sa]
  · intro g hg ⟨B, hgb⟩
    simp_rw [hω_eq]; exact integral_saOccupancy_bellman_sub hP hμ₀ hγ₀ hγ₁ hπ hg hgb
  · simp_rw [hω_eq]; rw [saPolicyValue_saTransitionDensity hP hr hμ₀ hγ₀ hγ₁ hπ,
      policyValue_eq_occupancy_reward hP hr hμ₀ hγ₀ hγ₁ hπ]

/-- **Candidate-kernel minimax identity**: under `IsCandidateSaddle`, `diceValueOf` of
`candidateSpectralDICELagrangian` over `Θ × Ω ⊆ dicePrimalDomain × diceDualDomain` equals
`saPolicyValue νS νA PhatPi r μ₀ γ π`. -/
theorem candidateSpectralDICELagrangian_minimax_eq_saPolicyValue {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {PhatPi : S × A → S × A → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ} {dPib : S × A → ℝ} {φHat μPiHat : S × A → FeatureVec d}
    {Θ Ω : Set (FeatureVec d)} {Cpi : ℝ} (hPhatPi_m : Measurable (Function.uncurry PhatPi))
    (hPhatPi : ∀ sa, IsProbDensity (νS.prod νA) (PhatPi sa)) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hdPib : IsProbDensity (νS.prod νA) dPib) (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat)
    (hCpi : 0 ≤ Cpi) (hΘ_sub : Θ ⊆ dicePrimalDomain φHat γ)
    (hΩ_sub : Ω ⊆ diceDualDomain μPiHat Cpi)
    (hsaddle : IsCandidateSaddle νS νA PhatPi r μ₀ γ π dPib φHat μPiHat Θ Ω) :
    diceValueOf (candidateSpectralDICELagrangian νS νA PhatPi r μ₀ γ π dPib φHat μPiHat) Θ Ω =
      saPolicyValue νS νA PhatPi r μ₀ γ π := by
  let ν := νS.prod νA
  let Lhat := candidateSpectralDICELagrangian νS νA PhatPi r μ₀ γ π dPib φHat μPiHat
  let rhoHat := saPolicyValue νS νA PhatPi r μ₀ γ π
  obtain ⟨⟨θHat, hθHat, hθ_eq⟩, ⟨ωHat, hωHat, hω_tele, hω_rew⟩⟩ := hsaddle
  have hj := jointDensity_isProbDensity_sc hdPib hPhatPi_m hPhatPi
  have hbdd (θQ : FeatureVec d) (hθQ : θQ ∈ Θ) (ωd : FeatureVec d) (hωd : ωd ∈ Ω) :
      |Lhat θQ ωd| ≤ 1 + Cpi / (1 - γ) :=
    abs_candidateSpectralDICELagrangian_le hPhatPi_m hPhatPi hr hμ₀ hγ₀ hγ₁ hπ hdPib hφ_m hμPi_m
      hCpi (hΘ_sub hθQ) (hΩ_sub hωd)
  have hfub (θQ : FeatureVec d) (hθQ : θQ ∈ Θ) (ωd : FeatureVec d) (hωd : ωd ∈ Ω) :
      Lhat θQ ωd = (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φHat sa, θQ⟫_ℝ ∂ν +
        ∫ sa, (dPib sa * ⟪μPiHat sa, ωd⟫_ℝ) * (r sa + γ * (∫ sa', PhatPi sa sa' *
          ⟪φHat sa', θQ⟫_ℝ ∂ν) - ⟪φHat sa, θQ⟫_ℝ) ∂ν := by
    have hθd := hΘ_sub hθQ; have hωd' := hΩ_sub hωd
    have hm_φ : Measurable (fun sa ↦ ⟪φHat sa, θQ⟫_ℝ) :=
      continuous_inner.measurable.comp (hφ_m.prodMk measurable_const)
    have hb_φ (sa : S × A) : |⟪φHat sa, θQ⟫_ℝ| ≤ 1 / (1 - γ) :=
      (abs_of_nonneg (hθd sa).1).trans_le (hθd sa).2
    have hm_H : Measurable (fun p : (S × A) × (S × A) ↦
        ⟪μPiHat p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φHat p.2, θQ⟫_ℝ - ⟪φHat p.1, θQ⟫_ℝ)) :=
      ((continuous_inner.measurable.comp (hμPi_m.prodMk measurable_const)).comp
        measurable_fst).mul (((hr.1.comp measurable_fst).add
          ((hm_φ.comp measurable_snd).const_mul γ)).sub (hm_φ.comp measurable_fst))
    have hb_H (p : (S × A) × (S × A)) :
        |⟪μPiHat p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φHat p.2, θQ⟫_ℝ - ⟪φHat p.1, θQ⟫_ℝ)| ≤
          Cpi / (1 - γ) := by
      rw [abs_mul, abs_of_nonneg (hωd' p.1).1]
      exact (mul_le_mul (hωd' p.1).2 (abs_sub_le_one_div_one_sub hγ₀ hγ₁ (hr.2 p.1) (hθd p.1)
        (hθd p.2)) (abs_nonneg _) hCpi).trans_eq (by ring)
    dsimp only [Lhat]
    rw [candidateSpectralDICELagrangian_def, integral_prod _ (hj.integrable_mul_of_bdd hm_H hb_H)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun sa ↦ ?_); dsimp only
    have htr := hPhatPi sa
    rw [show (fun sa' ↦ (dPib sa * PhatPi sa sa') * (⟪μPiHat sa, ωd⟫_ℝ * (r sa + γ *
        ⟪φHat sa', θQ⟫_ℝ - ⟪φHat sa, θQ⟫_ℝ))) = fun sa' ↦ (dPib sa * ⟪μPiHat sa, ωd⟫_ℝ) *
        (PhatPi sa sa' * (r sa - ⟪φHat sa, θQ⟫_ℝ) + γ * (PhatPi sa sa' * ⟪φHat sa', θQ⟫_ℝ)) from
      funext fun _ ↦ by ring, integral_const_mul, integral_add (htr.integrable.mul_const _)
      ((htr.integrable_mul_of_bdd hm_φ hb_φ).const_mul γ), integral_mul_const,
      htr.integral_eq_one, one_mul, integral_const_mul]; ring
  have hθ_val (ωd : FeatureVec d) (hωd : ωd ∈ Ω) : Lhat θHat ωd = rhoHat := by
    rw [hfub θHat hθHat ωd hωd]
    have hz : ∀ sa, r sa + γ * ∫ sa', PhatPi sa sa' * ⟪φHat sa', θHat⟫_ℝ ∂ν - ⟪φHat sa, θHat⟫_ℝ =
        0 := fun sa ↦ by
      simp_rw [hθ_eq]
      exact sub_eq_zero.mpr (saQValue_bellman hPhatPi_m hPhatPi hr hγ₀ hγ₁ sa).symm
    simp_rw [hz, mul_zero, integral_zero, add_zero]; dsimp only [rhoHat, saPolicyValue_def]
    exact congrArg ((1 - γ) * ·)
      (integral_congr_ae (ae_of_all _ fun sa ↦ by dsimp only; rw [hθ_eq]))
  have hω_val (θQ : FeatureVec d) (hθQ : θQ ∈ Θ) : Lhat θQ ωHat = rhoHat := by
    rw [hfub θQ hθQ ωHat hωHat]
    have hθd := hΘ_sub hθQ
    have hm_φ : Measurable (fun sa ↦ ⟪φHat sa, θQ⟫_ℝ) :=
      continuous_inner.measurable.comp (hφ_m.prodMk measurable_const)
    have hb_φ (sa : S × A) : |⟪φHat sa, θQ⟫_ℝ| ≤ 1 / (1 - γ) :=
      (abs_of_nonneg (hθd sa).1).trans_le (hθd sa).2
    have hm_Pφ : Measurable (fun sa ↦ ∫ sa', PhatPi sa sa' * ⟪φHat sa', θQ⟫_ℝ ∂ν) :=
      ((hPhatPi_m.mul (hm_φ.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
        (ν := ν)).measurable
    have hb_Pφ (sa : S × A) : |∫ sa', PhatPi sa sa' * ⟪φHat sa', θQ⟫_ℝ ∂ν| ≤ 1 / (1 - γ) :=
      (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) ((hPhatPi sa).integrable.mul_const _)
        (ae_of_all _ fun sa' ↦ by
          dsimp only; rw [abs_mul, abs_of_nonneg ((hPhatPi sa).nonneg sa')]
          exact mul_le_mul_of_nonneg_left (hb_φ sa') ((hPhatPi sa).nonneg sa'))).trans_eq
        (by rw [integral_mul_const, (hPhatPi sa).integral_eq_one, one_mul]))
    have hm_r : Measurable (fun sa ↦ ⟪μPiHat sa, ωHat⟫_ℝ * r sa) :=
      (continuous_inner.measurable.comp (hμPi_m.prodMk measurable_const)).mul hr.1
    have hi_r : Integrable (fun sa ↦ (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) * r sa) ν :=
      (hdPib.integrable_mul_of_bdd hm_r (B := Cpi * 1) fun sa ↦ by
        rw [abs_mul, abs_of_nonneg (hΩ_sub hωHat sa).1]
        exact mul_le_mul (hΩ_sub hωHat sa).2 (hr.abs_le_one sa) (abs_nonneg _) hCpi).congr
        (Eventually.of_forall fun _ ↦ by ring)
    have hm_sub : Measurable (fun sa ↦ ⟪μPiHat sa, ωHat⟫_ℝ *
        (⟪φHat sa, θQ⟫_ℝ - γ * ∫ sa', PhatPi sa sa' * ⟪φHat sa', θQ⟫_ℝ ∂ν)) :=
      (continuous_inner.measurable.comp (hμPi_m.prodMk measurable_const)).mul
        (hm_φ.sub (hm_Pφ.const_mul γ))
    have hi_sub : Integrable (fun sa ↦ (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) *
        (⟪φHat sa, θQ⟫_ℝ - γ * ∫ sa', PhatPi sa sa' * ⟪φHat sa', θQ⟫_ℝ ∂ν)) ν :=
      (hdPib.integrable_mul_of_bdd hm_sub (B := Cpi * ((1 + γ) * (1 / (1 - γ)))) fun sa ↦ by
        rw [abs_mul, abs_of_nonneg (hΩ_sub hωHat sa).1]
        refine mul_le_mul (hΩ_sub hωHat sa).2 ((abs_sub _ _).trans ?_) (abs_nonneg _) hCpi
        rw [abs_mul, abs_of_nonneg hγ₀]
        linarith [hb_φ sa, mul_le_mul_of_nonneg_left (hb_Pφ sa) hγ₀]).congr
        (Eventually.of_forall fun _ ↦ by ring)
    rw [show (fun sa ↦ (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) * (r sa + γ * (∫ sa', PhatPi sa sa' *
        ⟪φHat sa', θQ⟫_ℝ ∂ν) - ⟪φHat sa, θQ⟫_ℝ)) = fun sa ↦ (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) *
        r sa - (dPib sa * ⟪μPiHat sa, ωHat⟫_ℝ) * (⟪φHat sa, θQ⟫_ℝ - γ * ∫ sa', PhatPi sa sa' *
        ⟪φHat sa', θQ⟫_ℝ ∂ν) from funext fun _ ↦ by ring, integral_sub hi_r hi_sub,
      hω_rew, hω_tele _ hm_φ ⟨1 / (1 - γ), hb_φ⟩]; ring
  have hsup_ge (θQ : FeatureVec d) (hθQ : θQ ∈ Θ) : rhoHat ≤ sSup (Lhat θQ '' Ω) :=
    (hω_val θQ hθQ).symm.le.trans (le_csSup (bddAbove_image_of_bound Lhat Ω (hbdd θQ hθQ))
      ⟨ωHat, hωHat, rfl⟩)
  have hsup_eq_θHat : sSup (Lhat θHat '' Ω) = rhoHat :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨ωHat, hωHat, rfl⟩⟩
      (by rintro _ ⟨ωd, hωd, rfl⟩; exact (hθ_val ωd hωd).le)
      fun _ hw ↦ ⟨_, ⟨ωHat, hωHat, rfl⟩, (hθ_val ωHat hωHat).symm ▸ hw⟩
  exact IsLeast.csInf_eq ⟨⟨_, hθHat, hsup_eq_θHat⟩,
    by rintro _ ⟨θQ, hθQ, rfl⟩; exact hsup_ge θQ hθQ⟩

/-- **Dataset error lemma (`thm:complexity_dataset_error`, state-action kernel form)**:
on `Θ ⊆ dicePrimalDomain φHat γ` and `Ω ⊆ diceDualDomain μPiHat Cpi` satisfying candidate-kernel
saddle realizability, `|barRho - saPolicyValue PhatPi| ≤ (Cpi / (1 - γ)) * eps`. -/
theorem complexity_dataset_error_sa {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {P : S × A → S → ℝ} {PhatPi : S × A → S × A → ℝ} {r : S × A → ℝ}
    {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φHat μPiHat : S × A → FeatureVec d}
    {Θ Ω : Set (FeatureVec d)} {Cpi eps : ℝ} (hP : IsTransitionDensity νS P)
    (hPhatPi_m : Measurable (Function.uncurry PhatPi))
    (hPhatPi : ∀ sa, IsProbDensity (νS.prod νA) (PhatPi sa)) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb) (hφ_m : Measurable φHat) (hμPi_m : Measurable μPiHat)
    (hCpi : 0 ≤ Cpi) (hΘ : Θ.Nonempty) (hΩ : Ω.Nonempty)
    (hΘ_sub : Θ ⊆ dicePrimalDomain φHat γ) (hΩ_sub : Ω ⊆ diceDualDomain μPiHat Cpi)
    (hsaddle : IsCandidateSaddle νS νA PhatPi r μ₀ γ π (saOccupancy νS νA P μ₀ γ πb)
      φHat μPiHat Θ Ω)
    (hL1 : repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb) (saTransitionDensity P π)
      PhatPi ≤ eps) :
    |diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π πb φHat μPiHat) Θ Ω -
        saPolicyValue νS νA PhatPi r μ₀ γ π| ≤ (Cpi / (1 - γ)) * eps := by
  let Lbar := spectralDICELagrangian νS νA P r μ₀ γ π πb φHat μPiHat
  let Lhat := candidateSpectralDICELagrangian νS νA PhatPi r μ₀ γ π
    (saOccupancy νS νA P μ₀ γ πb) φHat μPiHat
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hPpi := saTransitionDensity_isProbDensity hP hπ
  have hLbar_b : ∀ θQ ∈ Θ, ∀ ωd ∈ Ω, |Lbar θQ ωd| ≤ 1 + Cpi / (1 - γ) :=
    fun θQ hθQ ωd hωd ↦ by
      dsimp only [Lbar]
      rw [← candidateSpectralDICELagrangian_eq_spectralDICELagrangian]
      exact abs_candidateSpectralDICELagrangian_le
        (measurable_uncurry_saTransitionDensity hP.1 hπ.1) hPpi hr hμ₀ hγ₀ hγ₁ hπ hdPib hφ_m
        hμPi_m hCpi (hΘ_sub hθQ) (hΩ_sub hωd)
  have hB1 (θQ : FeatureVec d) (hθQ : θQ ∈ Θ) : BddAbove (Lbar θQ '' Ω) :=
    bddAbove_image_of_bound Lbar Ω (hLbar_b θQ hθQ)
  have hB2 (θQ : FeatureVec d) (hθQ : θQ ∈ Θ) : BddAbove (Lhat θQ '' Ω) :=
    bddAbove_image_of_bound Lhat Ω fun ωd hωd ↦ abs_candidateSpectralDICELagrangian_le
      hPhatPi_m hPhatPi hr hμ₀ hγ₀ hγ₁ hπ hdPib hφ_m hμPi_m hCpi (hΘ_sub hθQ) (hΩ_sub hωd)
  have hL1_b : BddBelow ((fun θQ ↦ sSup (Lbar θQ '' Ω)) '' Θ) :=
    bddBelow_sSup_of_bound Lbar Θ Ω hΩ hLbar_b
  have hL2_b : BddBelow ((fun θQ ↦ sSup (Lhat θQ '' Ω)) '' Θ) :=
    bddBelow_sSup_of_bound Lhat Θ Ω hΩ fun θQ hθQ ωd hωd ↦ abs_candidateSpectralDICELagrangian_le
      hPhatPi_m hPhatPi hr hμ₀ hγ₀ hγ₁ hπ hdPib hφ_m hμPi_m hCpi (hΘ_sub hθQ) (hΩ_sub hωd)
  rw [← candidateSpectralDICELagrangian_minimax_eq_saPolicyValue hPhatPi_m hPhatPi hr hμ₀ hγ₀ hγ₁
    hπ hdPib hφ_m hμPi_m hCpi hΘ_sub hΩ_sub hsaddle]
  exact min_max_diff_le_set hΘ hΩ Lbar Lhat hB1 hB2 hL1_b hL2_b fun θQ hθQ ωd hωd ↦
    (abs_spectralDICELagrangian_sub_candidate hP hPhatPi_m hPhatPi hr hμ₀ hγ₀ hγ₁ hπ hπb hφ_m
      hμPi_m hCpi (hΘ_sub hθQ) (hΩ_sub hωd)).trans
      (mul_le_mul_of_nonneg_left hL1 (div_nonneg hCpi (sub_pos.mpr hγ₁).le))

/-- **Dataset error lemma (`thm:complexity_dataset_error`, state-transition kernel form)**. -/
theorem complexity_dataset_error {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {P Phat : S × A → S → ℝ} {r : S × A → ℝ} {μ₀ : S → ℝ} {γ : ℝ}
    {π πb : S → A → ℝ} {φHat μPiHat : S × A → FeatureVec d} {Θ Ω : Set (FeatureVec d)}
    {Cpi eps : ℝ} (hP : IsTransitionDensity νS P) (hPhat : IsTransitionDensity νS Phat)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb) (hφ_m : Measurable φHat)
    (hμPi_m : Measurable μPiHat) (hCpi : 0 ≤ Cpi) (hΘ : Θ.Nonempty) (hΩ : Ω.Nonempty)
    (hΘ_sub : Θ ⊆ dicePrimalDomain φHat γ) (hΩ_sub : Ω ⊆ diceDualDomain μPiHat Cpi)
    (hsaddle : IsCandidateSaddle νS νA (saTransitionDensity Phat π) r μ₀ γ π
      (saOccupancy νS νA P μ₀ γ πb) φHat μPiHat Θ Ω)
    (hL1 : repLearnL1Error νS νA (saOccupancy νS νA P μ₀ γ πb) (saTransitionDensity P π)
      (saTransitionDensity Phat π) ≤ eps) :
    |diceValueOf (spectralDICELagrangian νS νA P r μ₀ γ π πb φHat μPiHat) Θ Ω -
        policyValue νS νA Phat r μ₀ γ π| ≤ (Cpi / (1 - γ)) * eps := by
  simpa only [saPolicyValue_saTransitionDensity hPhat hr hμ₀ hγ₀ hγ₁ hπ] using
    complexity_dataset_error_sa hP (measurable_uncurry_saTransitionDensity hPhat.1 hπ.1)
      (saTransitionDensity_isProbDensity hPhat hπ) hr hμ₀ hγ₀ hγ₁ hπ hπb hφ_m hμPi_m hCpi hΘ
      hΩ hΘ_sub hΩ_sub hsaddle hL1

end DatasetError

end Papers.arxiv_2410_17538
