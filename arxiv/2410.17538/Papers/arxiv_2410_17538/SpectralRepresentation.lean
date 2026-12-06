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

public import PaperLib.InformationTheory.FDivergence.VariationalDuality
public import Papers.arxiv_2410_17538.Defs

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Primal-Dual Spectral Representations, DICE Saddle Points, and Regularized Minimax Duality

Formalizes linear spectral representations of $Q_P^\pi$, $d_P^\pi$, and
$\zeta = d_P^\pi / d_P^{\pi_b}$, the primal-dual spectral DICE saddle-point theorem, behavior-policy
ratio obstruction under naive decompositions, $f$-divergence duality, and $f$-regularized minimax
DICE from `arXiv:2410.17538v1` under standard Lean axioms.

## Source correspondence
* `sections/03-algorithm.tex`: `eq:spectral_representation_P_pi`, `thm:linear_representation_Q_d`,
  `eq:linear_q`, `eq:linear_zeta`, `thm:LP_formulation-representation`.
* `sections/A2-representation.tex`: `sec:apdx-representation-proofs`,
  `sec:apdx-representation-naive_failure`, `sec:apdx-1_regularization`,
  `eq:LP_formulation-regularized`.
* `sections/A5-technical.tex`: `thm:f_divergence_duality`.

## Formalization Notes
* `sections/A2-representation.tex` (Lemma 5, line 76, following Eq. (18)): omits $\gamma$ in
  $(\mathcal{I} - \gamma \mathcal{P}^\pi)^{-1}(f' \circ \zeta)$ and span realizability
  $\in \mathrm{span}(\phi)$; both
  are included in `regularized_spectralDICE_saddle` (see `README.md#formalization-notes` and
  `Counterexamples.lean`).
-/

public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology
namespace Papers.arxiv_2410_17538

private lemma inner_integral_eq {α : Type*} [MeasurableSpace α] {ν : Measure α} {d : ℕ}
    (v : FeatureVec d) {f : α → FeatureVec d} (hf : Integrable f ν) :
    ⟪v, ∫ x, f x ∂ν⟫_ℝ = ∫ x, ⟪v, f x⟫_ℝ ∂ν := ((innerSL ℝ v).integral_comp_comm hf).symm

private lemma integrable_smul_of_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α} {d : ℕ}
    {c : α → ℝ} {v : α → FeatureVec d} (hc_m : Measurable c) {B : ℝ} (hc_b : ∀ x, |c x| ≤ B)
    (hv : Integrable v ν) : Integrable (fun x ↦ c x • v x) ν :=
  (hv.norm.const_mul (max B 0)).mono' (hc_m.aestronglyMeasurable.smul hv.1) (ae_of_all _ fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hc_b x).trans (le_max_left B 0)) (norm_nonneg _))

private lemma integrable_saOccupancy_bellman_sub {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ} (hP : IsTransitionDensity νS P)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    {g : S × A → ℝ} (hg_m : Measurable g) {Bg : ℝ} (hg_b : ∀ sa, |g sa| ≤ Bg) :
    Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa * (g sa - γ * ∫ sa',
      saTransitionDensity P π sa sa' * g sa' ∂(νS.prod νA))) (νS.prod νA) := by
  obtain ⟨hPg_m, hPg_b⟩ := measurable_and_bdd_qStepExpect hP hπ hg_m hg_b 1
  have h1 : qStepExpect νS νA P π g 1 = fun sa ↦ ∫ sa', saTransitionDensity P π sa sa' * g sa'
      ∂(νS.prod νA) := funext fun _ ↦ by simp only [qStepExpect_succ, qStepExpect_zero]
  rw [h1] at hPg_m hPg_b
  refine (isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ).integrable_mul_of_bdd
    (hg_m.sub (hPg_m.const_mul γ)) (B := (1 + γ) * max Bg 0) fun sa ↦ (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_nonneg hγ₀]; linarith [(hg_b sa).trans (le_max_left Bg 0),
        mul_le_mul_of_nonneg_left ((hPg_b sa).trans (le_max_left Bg 0)) hγ₀])

/-! ### Section 3.1: Linear Spectral Representations & DICE Lagrangian Definitions -/
section Defs

/-- Feature compatibility $\pi(a \mid s) \mu(s) = \pi_b(a \mid s) \mu^\pi(s, a)$ holds for
`primalDualDualFeature π πb μ` whenever $\pi_b(a \mid s) = 0 \implies \pi(a \mid s) = 0$. -/
theorem primalDualDualFeature_compat {S A : Type*} {d : ℕ} {π πb : S → A → ℝ}
    (μ : S → FeatureVec d) (hsupp : ∀ s a, πb s a = 0 → π s a = 0) (s : S) (a : A) :
    π s a • μ s = πb s a • primalDualDualFeature π πb μ (s, a) := by
  rw [primalDualDualFeature_apply, smul_smul]
  by_cases h0 : πb s a = 0 <;> simp [h0, hsupp s a, mul_div_cancel₀]

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ} (νS : Measure S)
  (νA : Measure A) (P : S × A → S → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π πb : S → A → ℝ)
  (q : S → ℝ) (φ μPi : S × A → FeatureVec d) (μ : S → FeatureVec d) (θr ω₀ : FeatureVec d)

/-- Primal linear representation parameter $\theta_Q^\pi$ for $Q_P^\pi$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaQStar : FeatureVec d :=
  θr + γ • ∫ sa', (q sa'.1 * πb sa'.1 sa'.2 * qValue νS νA P r γ π sa') • μPi sa' ∂(νS.prod νA)
lemma thetaQStar_def : thetaQStar νS νA P r γ π πb q μPi θr = θr + γ • ∫ sa',
    (q sa'.1 * πb sa'.1 sa'.2 * qValue νS νA P r γ π sa') • μPi sa' ∂(νS.prod νA) := by rfl

/-- Primal linear parameter $\theta_{Q,\mathrm{naive}}^\pi$ under naive decomposition. -/
@[nolint defsWithUnderscore]
noncomputable def thetaQNaive : FeatureVec d :=
  θr + γ • ∫ s', (q s' * vValue νS νA P r γ π s') • μ s' ∂νS
lemma thetaQNaive_def : thetaQNaive νS νA P r γ π q μ θr =
    θr + γ • ∫ s', (q s' * vValue νS νA P r γ π s') • μ s' ∂νS := by rfl

/-- Dual linear parameter $\omega_d^\pi = (1-\gamma)\omega_0 + \gamma \int d_P^\pi \phi$. -/
@[nolint defsWithUnderscore]
noncomputable def omegaDStar : FeatureVec d :=
  (1 - γ) • ω₀ + γ • ∫ sa, saOccupancy νS νA P μ₀ γ π sa • φ sa ∂(νS.prod νA)
lemma omegaDStar_def : omegaDStar νS νA P μ₀ γ π φ ω₀ =
    (1 - γ) • ω₀ + γ • ∫ sa, saOccupancy νS νA P μ₀ γ π sa • φ sa ∂(νS.prod νA) := by rfl

/-- Population primal-dual spectral DICE Lagrangian $\mathcal{L}(\theta_Q, \omega_d)$. -/
@[nolint defsWithUnderscore]
noncomputable def spectralDICELagrangian (θQ ωd : FeatureVec d) : ℝ := (1 - γ) * ∫ sa, (μ₀ sa.1 *
  π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) + ∫ p, (saOccupancy νS νA P μ₀ γ πb p.1 *
    saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ -
    ⟪φ p.1, θQ⟫_ℝ)) ∂((νS.prod νA).prod (νS.prod νA))
lemma spectralDICELagrangian_def (θQ ωd : FeatureVec d) : spectralDICELagrangian νS νA P r μ₀ γ
    π πb φ μPi θQ ωd = (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) +
    ∫ p, (saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ωd⟫_ℝ *
      (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ - ⟪φ p.1, θQ⟫_ℝ)) ∂((νS.prod νA).prod (νS.prod νA)) := by rfl

/-- Population $f$-regularized primal-dual spectral DICE Lagrangian. -/
@[nolint defsWithUnderscore]
noncomputable def regularizedSpectralDICELagrangian (regLam : ℝ) (f : ℝ → ℝ)
    (θQ ωd : FeatureVec d) : ℝ := spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ ωd -
  regLam * ∫ sa, saOccupancy νS νA P μ₀ γ πb sa * f ⟪μPi sa, ωd⟫_ℝ ∂(νS.prod νA)
lemma regularizedSpectralDICELagrangian_def (regLam : ℝ) (f : ℝ → ℝ) (θQ ωd : FeatureVec d) :
    regularizedSpectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi regLam f θQ ωd =
      spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ ωd -
        regLam * ∫ sa, saOccupancy νS νA P μ₀ γ πb sa * f ⟪μPi sa, ωd⟫_ℝ ∂(νS.prod νA) := by rfl

/-- Regularized primal saddle-point parameter $\theta_Q^{\mathrm{reg}, \star} =
\theta_Q^\star - \lambda \theta_f$. -/
@[nolint defsWithUnderscore]
noncomputable def thetaQReg (regLam : ℝ) (θf : FeatureVec d) : FeatureVec d :=
  thetaQStar νS νA P r γ π πb q μPi θr - regLam • θf
lemma thetaQReg_def (regLam : ℝ) (θf : FeatureVec d) : thetaQReg νS νA P r γ π πb q μPi θr regLam
    θf = thetaQStar νS νA P r γ π πb q μPi θr - regLam • θf := by rfl
end Defs

section LinearRepresentation
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ} {νS : Measure S}
  [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
  {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {q : S → ℝ} {φ μPi : S × A → FeatureVec d}
  {μ : S → FeatureVec d} {θr ω₀ : FeatureVec d}

/-- **Linear primal spectral representation of $Q_P^\pi$**. -/
theorem qValue_eq_inner_thetaQStar (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hrep : IsPrimalDualSpectralRep P π
    πb q φ μPi) (hr_rep : HasLowRankReward r φ θr) (hint : Integrable (fun sa' ↦ (q sa'.1 *
    πb sa'.1 sa'.2) • μPi sa') (νS.prod νA)) (sa : S × A) :
    qValue νS νA P r γ π sa = ⟪φ sa, thetaQStar νS νA P r γ π πb q μPi θr⟫_ℝ := by
  have hQ : Integrable (fun sa' ↦ (q sa'.1 * πb sa'.1 sa'.2 * qValue νS νA P r γ π sa') •
      μPi sa') (νS.prod νA) := (integrable_smul_of_bdd (measurable_qValue hP hr hπ)
    (abs_qValue_le hP hr hγ₀ hγ₁ hπ) hint).congr (ae_of_all _ fun _ ↦ by
      dsimp only; rw [smul_smul, mul_comm])
  rw [qValue_bellman hP hr hγ₀ hγ₁ hπ sa, hr_rep sa, thetaQStar_def, inner_add_right,
    inner_smul_right, inner_integral_eq (φ sa) hQ]; congr 2; exact integral_congr_ae (ae_of_all _
      fun sa' ↦ by dsimp only; rw [hrep.2.2 sa sa', inner_smul_right, inner_smul_right]; ring)

/-- **Linear primal spectral representation of $Q_P^\pi$ under naive state decomposition**. -/
theorem qValue_eq_inner_thetaQNaive (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hrep : IsNaiveSpectralRep P q φ μ)
    (hr_rep : HasLowRankReward r φ θr) (hint : Integrable (fun s' ↦ q s' • μ s') νS)
    (sa : S × A) : qValue νS νA P r γ π sa = ⟪φ sa, thetaQNaive νS νA P r γ π q μ θr⟫_ℝ := by
  have hV : Integrable (fun s' ↦ (q s' * vValue νS νA P r γ π s') • μ s') νS :=
    (integrable_smul_of_bdd (measurable_vValue hP hr hπ) (fun s' ↦ (abs_of_nonneg
      (vValue_mem_Icc hP hr hγ₀ hγ₁ hπ s').1).trans_le (vValue_mem_Icc hP hr hγ₀ hγ₁ hπ s').2)
      hint).congr (ae_of_all _ fun _ ↦ by dsimp only; rw [smul_smul, mul_comm])
  rw [qValue_eq_add_vValue hP hr hγ₀ hγ₁ hπ sa, hr_rep sa, thetaQNaive_def, inner_add_right,
    inner_smul_right, inner_integral_eq (φ sa) hV]; congr 2; exact integral_congr_ae (ae_of_all _
      fun s' ↦ by dsimp only; rw [hrep.2.2 sa s', inner_smul_right, inner_smul_right]; ring)

/-- **Linear dual spectral representation of $d_P^\pi$**. -/
theorem saOccupancy_eq_inner_omegaDStar (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hrep : IsPrimalDualSpectralRep P π πb
    q φ μPi) (hinit : ∀ s, μ₀ s = q s * ⟪μ s, ω₀⟫_ℝ) (hcompat : ∀ s a, π s a • μ s = πb s a •
    μPi (s, a)) (hint : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa • φ sa) (νS.prod νA))
    (sa' : S × A) : saOccupancy νS νA P μ₀ γ π sa' =
      q sa'.1 * πb sa'.1 sa'.2 * ⟪μPi sa', omegaDStar νS νA P μ₀ γ π φ ω₀⟫_ℝ := by
  obtain ⟨s', a'⟩ := sa'
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, π s' a₀ ≠ 0 := by_contra fun h ↦ by
    push Not at h; linarith [(hπ.2 s').integral_eq_one, show ∫ a, π s' a ∂νA = 0 by simp [h]]
  have hint_P : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa * P sa s') (νS.prod νA) :=
    (((innerSLFlip ℝ ((q s' * πb s' a₀) • μPi (s', a₀))).integrable_comp hint).div_const
      (π s' a₀)).congr (ae_of_all _ fun sa ↦ by
        change ⟪saOccupancy νS νA P μ₀ γ π sa • φ sa, _⟫_ℝ / π s' a₀ = _
        rw [inner_smul_left, RCLike.conj_to_real, ← hrep.2.2 sa (s', a₀),
          saTransitionDensity_apply, ← mul_assoc, mul_div_cancel_right₀ _ ha₀])
  have hc := congrArg (fun v ↦ ⟪v, ω₀⟫_ℝ) (hcompat s' a')
  simp only [inner_smul_left, RCLike.conj_to_real] at hc
  rw [saOccupancy_bellman_of_integrable hP hμ₀ hγ₀ hγ₁ hπ hint_P a', show ∫ sa, saOccupancy νS νA
      P μ₀ γ π sa * saTransitionDensity P π sa (s', a') ∂(νS.prod νA) = q s' * πb s' a' * ⟪μPi
      (s', a'), ∫ sa, saOccupancy νS νA P μ₀ γ π sa • φ sa ∂(νS.prod νA)⟫_ℝ from by
      rw [inner_integral_eq (μPi (s', a')) hint, ← integral_const_mul]; exact integral_congr_ae
        (ae_of_all _ fun sa ↦ by dsimp only; rw [inner_smul_right, real_inner_comm, hrep.2.2 sa
          (s', a'), inner_smul_right]; ring), omegaDStar_def, inner_add_right, inner_smul_right,
    inner_smul_right, hinit s']; linear_combination (1 - γ) * q s' * hc

/-- **Linear dual spectral representation of $\zeta$**. -/
theorem stationaryCorrectionRatio_eq_inner_omegaDStar (hP : IsTransitionDensity νS P)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hrep : IsPrimalDualSpectralRep P π πb (stateOccupancy νS νA P μ₀ γ πb) φ μPi)
    (hinit : ∀ s, μ₀ s = stateOccupancy νS νA P μ₀ γ πb s * ⟪μ s, ω₀⟫_ℝ) (hcompat : ∀ s a,
    π s a • μ s = πb s a • μPi (s, a)) (hint : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa
    • φ sa) (νS.prod νA)) {sa : S × A} (hsa : saOccupancy νS νA P μ₀ γ πb sa ≠ 0) :
    stationaryCorrectionRatio (saOccupancy νS νA P μ₀ γ π) (saOccupancy νS νA P μ₀ γ πb) sa =
      ⟪μPi sa, omegaDStar νS νA P μ₀ γ π φ ω₀⟫_ℝ := by
  rw [stationaryCorrectionRatio_apply, saOccupancy_eq_inner_omegaDStar hP hμ₀ hγ₀ hγ₁ hπ hrep hinit
    hcompat hint sa, ← saOccupancy_apply, mul_div_cancel_left₀ _ hsa]

/-- **Combined linear spectral representation of $Q_P^\pi$, $d_P^\pi$, and $\zeta$**. -/
theorem linear_representation_Q_d (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hrep : IsPrimalDualSpectralRep P π πb q φ μPi) (hr_rep : HasLowRankReward r φ θr)
    (hinit : ∀ s, μ₀ s = q s * ⟪μ s, ω₀⟫_ℝ) (hcompat : ∀ s a, π s a • μ s = πb s a • μPi (s, a))
    (hint_μPi : Integrable (fun sa' ↦ (q sa'.1 * πb sa'.1 sa'.2) • μPi sa') (νS.prod νA))
    (hint_φ : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa • φ sa) (νS.prod νA)) :
    (∀ sa, qValue νS νA P r γ π sa = ⟪φ sa, thetaQStar νS νA P r γ π πb q μPi θr⟫_ℝ) ∧
      (∀ sa, saOccupancy νS νA P μ₀ γ π sa = q sa.1 * πb sa.1 sa.2 * ⟪μPi sa, omegaDStar νS νA P
        μ₀ γ π φ ω₀⟫_ℝ) ∧ (q = stateOccupancy νS νA P μ₀ γ πb → ∀ sa, saOccupancy νS νA P μ₀ γ πb
        sa ≠ 0 → stationaryCorrectionRatio (saOccupancy νS νA P μ₀ γ π) (saOccupancy νS νA P μ₀ γ
        πb) sa = ⟪μPi sa, omegaDStar νS νA P μ₀ γ π φ ω₀⟫_ℝ) :=
  ⟨qValue_eq_inner_thetaQStar hP hr hγ₀ hγ₁ hπ hrep hr_rep hint_μPi,
    saOccupancy_eq_inner_omegaDStar hP hμ₀ hγ₀ hγ₁ hπ hrep hinit hcompat hint_φ,
    fun hq _ hsa ↦ by
      subst hq; exact stationaryCorrectionRatio_eq_inner_omegaDStar hP hμ₀ hγ₀ hγ₁ hπ hrep hinit
        hcompat hint_φ hsa⟩
end LinearRepresentation

/-! ### Section 3.1 & Appendix A2.1: Primal-Dual Spectral DICE Saddle-Point Formulation -/
section SpectralDICE
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ} {νS : Measure S}
  [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
  {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φ μPi : S × A → FeatureVec d}

private lemma spectralDICELagrangian_eq_bellman_residual_of_bdd_inner
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hφ_m : Measurable φ) (hμPi_m : Measurable μPi) (hμPi_int : Integrable (fun sa ↦
    saOccupancy νS νA P μ₀ γ πb sa • μPi sa) (νS.prod νA)) {θQ : FeatureVec d} {Bq : ℝ}
    (hBq : ∀ sa, |⟪φ sa, θQ⟫_ℝ| ≤ Bq) (ωd : FeatureVec d) :
    spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ ωd =
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) +
        ∫ sa, saOccupancy νS νA P μ₀ γ πb sa * (⟪μPi sa, ωd⟫_ℝ * (r sa + γ * (∫ sa',
          saTransitionDensity P π sa sa' * ⟪φ sa', θQ⟫_ℝ ∂(νS.prod νA)) - ⟪φ sa, θQ⟫_ℝ))
          ∂(νS.prod νA) := by
  have hq_m : Measurable (fun sa ↦ ⟪φ sa, θQ⟫_ℝ) := continuous_inner.measurable.comp
    (hφ_m.prodMk measurable_const)
  set M := 1 + (1 + γ) * max Bq 0; set htr_fn := saTransitionDensity_isProbDensity hP hπ
  set w : S × A → ℝ := fun sa ↦ |saOccupancy νS νA P μ₀ γ πb sa * ⟪μPi sa, ωd⟫_ℝ| * M
  set F : (S × A) × (S × A) → ℝ := fun p ↦ (saOccupancy νS νA P μ₀ γ πb p.1 *
    saTransitionDensity P π p.1 p.2) * (⟪μPi p.1, ωd⟫_ℝ * (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ -
    ⟪φ p.1, θQ⟫_ℝ))
  have hF_m : Measurable F := (((isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb).measurable.comp
    measurable_fst).mul (measurable_uncurry_saTransitionDensity hP.1 hπ.1)).mul
    (((continuous_inner.measurable.comp (hμPi_m.prodMk measurable_const)).comp measurable_fst).mul
      (((hr.1.comp measurable_fst).add ((hq_m.comp measurable_snd).const_mul γ)).sub
        (hq_m.comp measurable_fst)))
  have hF_bd (sa sa' : S × A) : ‖F (sa, sa')‖ ≤ saTransitionDensity P π sa sa' * w sa := by
    have hnn := (htr_fn sa).nonneg sa'
    have h1 := (abs_sub (r sa + γ * ⟪φ sa', θQ⟫_ℝ) ⟪φ sa, θQ⟫_ℝ).trans
      (add_le_add (abs_add_le _ _) le_rfl); rw [abs_mul, abs_of_nonneg hγ₀] at h1
    have hres : |r sa + γ * ⟪φ sa', θQ⟫_ℝ - ⟪φ sa, θQ⟫_ℝ| ≤ M := by
      linarith [h1, hr.abs_le_one sa, (hBq sa).trans (le_max_left Bq 0),
        mul_le_mul_of_nonneg_left ((hBq sa').trans (le_max_left Bq 0)) hγ₀]
    rw [Real.norm_eq_abs, show F (sa, sa') = saTransitionDensity P π sa sa' *
      ((saOccupancy νS νA P μ₀ γ πb sa * ⟪μPi sa, ωd⟫_ℝ) * (r sa + γ * ⟪φ sa', θQ⟫_ℝ -
        ⟪φ sa, θQ⟫_ℝ)) from (by dsimp only [F]; ring), abs_mul, abs_of_nonneg hnn, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres (abs_nonneg _)) hnn
  have hF_slice (sa : S × A) : Integrable (fun sa' ↦ F (sa, sa')) (νS.prod νA) := ((htr_fn
    sa).integrable.mul_const (w sa)).mono' (hF_m.comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable (ae_of_all _ (hF_bd sa))
  have hF_int : Integrable F ((νS.prod νA).prod (νS.prod νA)) :=
    (integrable_prod_iff hF_m.aestronglyMeasurable).mpr ⟨ae_of_all _ hF_slice,
      ((((innerSLFlip ℝ ωd).integrable_comp hμPi_int).norm.mul_const M).congr (ae_of_all _ fun _ ↦
        (by change ‖⟪_ • _, ωd⟫_ℝ‖ * M = _; rw [inner_smul_left, RCLike.conj_to_real,
          Real.norm_eq_abs]))).mono'
        hF_m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        (ae_of_all _ fun sa ↦ (Real.norm_of_nonneg (by positivity)).trans_le ((integral_mono
          (hF_slice sa).norm ((htr_fn sa).integrable.mul_const (w sa)) (hF_bd sa)).trans_eq
          (by rw [integral_mul_const, (htr_fn sa).integral_eq_one, one_mul])))⟩
  rw [spectralDICELagrangian_def]; change _ + ∫ p, F p ∂_ = _; rw [integral_prod _ hF_int]; congr 1
  refine integral_congr_ae (ae_of_all _ fun sa ↦ ?_); change ∫ sa', F (sa, sa') ∂(νS.prod νA) = _
  rw [show (fun sa' ↦ F (sa, sa')) = fun sa' ↦ (saOccupancy νS νA P μ₀ γ πb sa * ⟪μPi sa, ωd⟫_ℝ) *
      (saTransitionDensity P π sa sa' * (r sa - ⟪φ sa, θQ⟫_ℝ) + γ * (saTransitionDensity P π sa sa'
        * ⟪φ sa', θQ⟫_ℝ)) from funext fun _ ↦ by dsimp only [F]; ring, integral_const_mul,
    integral_add ((htr_fn sa).integrable.mul_const _) (((htr_fn sa).integrable_mul_of_bdd hq_m
      hBq).const_mul γ), integral_mul_const, (htr_fn sa).integral_eq_one, one_mul,
    integral_const_mul]; ring

/-- **Fubini Bellman-residual representation of `spectralDICELagrangian`**
(`A2-representation.tex:25-27`). -/
theorem spectralDICELagrangian_eq_bellman_residual (hP : IsTransitionDensity νS P)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb) (hφ_meas : Measurable φ) {Bφ : ℝ}
    (hφ_bdd : ∀ sa, ‖φ sa‖ ≤ Bφ) (hμPi_meas : Measurable μPi) (hμPi_int : Integrable (fun sa ↦
    saOccupancy νS νA P μ₀ γ πb sa • μPi sa) (νS.prod νA)) (θQ ωd : FeatureVec d) :
    spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ ωd =
      (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) +
        ∫ sa, saOccupancy νS νA P μ₀ γ πb sa * (⟪μPi sa, ωd⟫_ℝ * (r sa + γ * (∫ sa',
          saTransitionDensity P π sa sa' * ⟪φ sa', θQ⟫_ℝ ∂(νS.prod νA)) - ⟪φ sa, θQ⟫_ℝ))
          ∂(νS.prod νA) :=
  spectralDICELagrangian_eq_bellman_residual_of_bdd_inner hP hr hμ₀ hγ₀ hγ₁ hπ hπb hφ_meas
    hμPi_meas hμPi_int (fun sa ↦ (abs_real_inner_le_norm (φ sa) θQ).trans
      (mul_le_mul_of_nonneg_right ((hφ_bdd sa).trans (le_max_left Bφ 0)) (norm_nonneg θQ))) ωd

/-- **Primal evaluation at $\theta_Q^\star$**: equals `policyValue` for every $\omega_d$. -/
theorem spectralDICELagrangian_thetaQStar {θr : FeatureVec d} (hP : IsTransitionDensity νS P)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb) (hrep : IsPrimalDualSpectralRep P π
    πb (stateOccupancy νS νA P μ₀ γ πb) φ μPi) (hr_rep : HasLowRankReward r φ θr)
    (hμPi_int : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ πb sa • μPi sa) (νS.prod νA))
    (ωd : FeatureVec d) : spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi
      (thetaQStar νS νA P r γ π πb (stateOccupancy νS νA P μ₀ γ πb) μPi θr) ωd =
      policyValue νS νA P r μ₀ γ π := by
  have hQ : ∀ sa, ⟪φ sa, thetaQStar νS νA P r γ π πb (stateOccupancy νS νA P μ₀ γ πb) μPi θr⟫_ℝ =
      qValue νS νA P r γ π sa := fun sa ↦ (qValue_eq_inner_thetaQStar hP hr hγ₀ hγ₁ hπ hrep hr_rep
    (by simpa only [saOccupancy_apply] using hμPi_int) sa).symm
  rw [spectralDICELagrangian_eq_bellman_residual_of_bdd_inner hP hr hμ₀ hγ₀ hγ₁ hπ hπb hrep.1
    hrep.2.1 hμPi_int (fun sa ↦ hQ sa ▸ abs_qValue_le hP hr hγ₀ hγ₁ hπ sa) ωd]
  simp_rw [hQ, fun sa ↦ sub_eq_zero.mpr (qValue_bellman hP hr hγ₀ hγ₁ hπ sa).symm, mul_zero,
    integral_zero, add_zero]
  exact (policyValue_eq_sa_integral hP hr hμ₀ hγ₀ hγ₁ hπ).symm

private lemma saOccupancy_mul_inner_omegaDStar {μ : S → FeatureVec d} {ω₀ : FeatureVec d}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hrep : IsPrimalDualSpectralRep P π πb (stateOccupancy νS νA P μ₀
    γ πb) φ μPi) (hinit : ∀ s, μ₀ s = stateOccupancy νS νA P μ₀ γ πb s * ⟪μ s, ω₀⟫_ℝ)
    (hcompat : ∀ s a, π s a • μ s = πb s a • μPi (s, a)) {Bφ : ℝ} (hφ_bdd : ∀ sa, ‖φ sa‖ ≤ Bφ)
    (sa : S × A) : saOccupancy νS νA P μ₀ γ πb sa * ⟪μPi sa, omegaDStar νS νA P μ₀ γ π φ ω₀⟫_ℝ =
      saOccupancy νS νA P μ₀ γ π sa := by
  have hsa := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
  rw [saOccupancy_apply, ← saOccupancy_eq_inner_omegaDStar hP hμ₀ hγ₀ hγ₁ hπ hrep hinit hcompat
    ((hsa.integrable.mul_const (max Bφ 0)).mono' (hsa.measurable.aestronglyMeasurable.smul
      hrep.1.aestronglyMeasurable) (ae_of_all _ fun s ↦ (norm_smul _ _).trans_le <| by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsa.nonneg s)]
        exact mul_le_mul_of_nonneg_left ((hφ_bdd s).trans (le_max_left Bφ 0)) (hsa.nonneg s))) sa]

/-- **Dual evaluation at $\omega_d^\star$**: equals `policyValue` for every $\theta_Q$. -/
theorem spectralDICELagrangian_omegaDStar {μ : S → FeatureVec d} {ω₀ : FeatureVec d}
    (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb)
    (hrep : IsPrimalDualSpectralRep P π πb (stateOccupancy νS νA P μ₀ γ πb) φ μPi)
    (hinit : ∀ s, μ₀ s = stateOccupancy νS νA P μ₀ γ πb s * ⟪μ s, ω₀⟫_ℝ) (hcompat : ∀ s a,
    π s a • μ s = πb s a • μPi (s, a)) {Bφ : ℝ} (hφ_bdd : ∀ sa, ‖φ sa‖ ≤ Bφ) (hμPi_int :
    Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ πb sa • μPi sa) (νS.prod νA))
    (θQ : FeatureVec d) : spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ
      (omegaDStar νS νA P μ₀ γ π φ ω₀) = policyValue νS νA P r μ₀ γ π := by
  set ωStar := omegaDStar νS νA P μ₀ γ π φ ω₀; set g : S × A → ℝ := fun sa ↦ ⟪φ sa, θQ⟫_ℝ
  have hsa := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
  have hd_eq := saOccupancy_mul_inner_omegaDStar hP hμ₀ hγ₀ hγ₁ hπ hrep hinit hcompat hφ_bdd
  have hg_m : Measurable g := continuous_inner.measurable.comp (hrep.1.prodMk measurable_const)
  have hg_b (sa : S × A) : |g sa| ≤ max Bφ 0 * ‖θQ‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hφ_bdd sa).trans (le_max_left Bφ 0)) (norm_nonneg θQ))
  rw [spectralDICELagrangian_eq_bellman_residual hP hr hμ₀ hγ₀ hγ₁ hπ hπb hrep.1 hφ_bdd hrep.2.1
    hμPi_int θQ ωStar]
  change (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * g sa ∂(νS.prod νA) + _ = _
  rw [show (fun sa ↦ saOccupancy νS νA P μ₀ γ πb sa * (⟪μPi sa, ωStar⟫_ℝ * (r sa + γ * (∫ sa',
      saTransitionDensity P π sa sa' * g sa' ∂(νS.prod νA)) - g sa))) = fun sa ↦ saOccupancy νS
      νA P μ₀ γ π sa * r sa - saOccupancy νS νA P μ₀ γ π sa * (g sa - γ * ∫ sa',
      saTransitionDensity P π sa sa' * g sa' ∂(νS.prod νA)) from funext fun sa ↦
        (by rw [← mul_assoc, hd_eq sa]; ring), integral_sub (hsa.integrable_mul_of_bdd hr.1
      hr.abs_le_one) (integrable_saOccupancy_bellman_sub hP hμ₀ hγ₀ hγ₁ hπ hg_m hg_b),
    ← policyValue_eq_occupancy_reward hP hr hμ₀ hγ₀ hγ₁ hπ, integral_saOccupancy_bellman_sub hP hμ₀
      hγ₀ hγ₁ hπ hg_m hg_b]; ring

/-- **Primal-dual spectral DICE saddle-point and minimax characterization**. -/
theorem lp_formulation_representation {μ : S → FeatureVec d} {θr ω₀ : FeatureVec d}
    {Θ Ω : Set (FeatureVec d)} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb) (hrep : IsPrimalDualSpectralRep P π πb (stateOccupancy νS νA P
    μ₀ γ πb) φ μPi) (hr_rep : HasLowRankReward r φ θr) (hinit : ∀ s, μ₀ s = stateOccupancy νS νA P
    μ₀ γ πb s * ⟪μ s, ω₀⟫_ℝ) (hcompat : ∀ s a, π s a • μ s = πb s a • μPi (s, a)) {Bφ : ℝ}
    (hφ_bdd : ∀ sa, ‖φ sa‖ ≤ Bφ) (hμPi_int : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ πb sa
    • μPi sa) (νS.prod νA)) (hθ : thetaQStar νS νA P r γ π πb (stateOccupancy νS νA P μ₀ γ πb)
    μPi θr ∈ Θ) (hω : omegaDStar νS νA P μ₀ γ π φ ω₀ ∈ Ω) :
    (∀ θQ ωd, spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi (thetaQStar νS νA P r γ π πb
        (stateOccupancy νS νA P μ₀ γ πb) μPi θr) ωd ≤ policyValue νS νA P r μ₀ γ π ∧ policyValue νS
        νA P r μ₀ γ π ≤ spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ (omegaDStar νS νA P μ₀
        γ π φ ω₀)) ∧ (⨅ θQ ∈ Θ, ⨆ ωd ∈ Ω, (spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ ωd
      : EReal)) = (policyValue νS νA P r μ₀ γ π : EReal) ∧ (⨆ ωd ∈ Ω, ⨅ θQ ∈ Θ,
      (spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ ωd : EReal)) = (policyValue νS νA P r μ₀
      γ π : EReal) := by
  have hθ_eq := spectralDICELagrangian_thetaQStar hP hr hμ₀ hγ₀ hγ₁ hπ hπb hrep hr_rep hμPi_int
  have hω_eq := spectralDICELagrangian_omegaDStar hP hr hμ₀ hγ₀ hγ₁ hπ hπb hrep hinit hcompat
    hφ_bdd hμPi_int
  refine ⟨fun θQ ωd ↦ ⟨(hθ_eq ωd).le, (hω_eq θQ).symm.le⟩, le_antisymm (iInf₂_le_of_le _ hθ
    (iSup₂_le fun ωd _ ↦ by rw [hθ_eq ωd])) (le_iInf₂ fun θQ _ ↦ le_iSup₂_of_le _ hω (by
      rw [hω_eq θQ])), le_antisymm (iSup₂_le fun ωd _ ↦ iInf₂_le_of_le _ hθ (by rw [hθ_eq ωd]))
    (le_iSup₂_of_le _ hω (le_iInf₂ fun θQ _ ↦ by rw [hω_eq θQ]))⟩

/-- **Real-valued minimax `sInf`/`sSup` corollary of `lp_formulation_representation`**. -/
theorem lp_formulation_representation_real {μ : S → FeatureVec d} {θr ω₀ : FeatureVec d}
    {Θ Ω : Set (FeatureVec d)} (hP : IsTransitionDensity νS P) (hr : IsBoundedReward r)
    (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    (hπb : IsPolicyDensity νA πb) (hrep : IsPrimalDualSpectralRep P π πb (stateOccupancy νS νA P
    μ₀ γ πb) φ μPi) (hr_rep : HasLowRankReward r φ θr) (hinit : ∀ s, μ₀ s = stateOccupancy νS νA P
    μ₀ γ πb s * ⟪μ s, ω₀⟫_ℝ) (hcompat : ∀ s a, π s a • μ s = πb s a • μPi (s, a)) {Bφ : ℝ}
    (hφ_bdd : ∀ sa, ‖φ sa‖ ≤ Bφ) (hμPi_int : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ πb sa
    • μPi sa) (νS.prod νA)) (hθ : thetaQStar νS νA P r γ π πb (stateOccupancy νS νA P μ₀ γ πb)
    μPi θr ∈ Θ) (hω : omegaDStar νS νA P μ₀ γ π φ ω₀ ∈ Ω)
    (hbdd : ∀ θQ ∈ Θ, BddAbove (spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ '' Ω)) :
    sInf ((fun θQ ↦ sSup (spectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi θQ '' Ω)) '' Θ) =
      policyValue νS νA P r μ₀ γ π := by
  have ⟨hsaddle, _⟩ := lp_formulation_representation hP hr hμ₀ hγ₀ hγ₁ hπ hπb hrep hr_rep hinit
    hcompat hφ_bdd hμPi_int hθ hω
  exact IsLeast.csInf_eq ⟨⟨_, hθ, le_antisymm (csSup_le ⟨_, ⟨_, hω, rfl⟩⟩ fun _ ⟨ωd, _, hw⟩ ↦
    hw ▸ (hsaddle 0 ωd).1) (le_trans (hsaddle _ 0).2 (le_csSup (hbdd _ hθ) ⟨_, hω, rfl⟩))⟩,
    fun _ ⟨θQ, hθQ, h⟩ ↦ h ▸ le_trans (hsaddle θQ 0).2 (le_csSup (hbdd θQ hθQ) ⟨_, hω, rfl⟩)⟩
end SpectralDICE

/-! ### Appendix A2.2: Naive Spectral Representation and Behavior-Policy Ratio Obstruction -/
section NaiveFailure
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}

/-- **Naive spectral representation of $d_P^\pi$** (`A2-representation.tex:43-46`). -/
theorem saOccupancy_eq_inner_naive {νS : Measure S} [SigmaFinite νS] {νA : Measure A}
    [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ} {γ : ℝ} {π : S → A → ℝ} {q : S → ℝ}
    {φ : S × A → FeatureVec d} {μ : S → FeatureVec d} {ω₀ : FeatureVec d} (hP :
    IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hrep : IsNaiveSpectralRep P q φ μ) (hinit : ∀ s, μ₀ s = q s *
    ⟪μ s, ω₀⟫_ℝ) (hint : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa • φ sa)
    (νS.prod νA)) (sa : S × A) : saOccupancy νS νA P μ₀ γ π sa =
      ⟪(q sa.1 * π sa.1 sa.2) • μ sa.1, omegaDStar νS νA P μ₀ γ π φ ω₀⟫_ℝ := by
  have hpd : IsPrimalDualSpectralRep P π π q φ (fun sa' ↦ μ sa'.1) := ⟨hrep.1, hrep.2.1.comp
    measurable_fst, fun x sa' ↦ by rw [saTransitionDensity_apply, hrep.2.2 x sa'.1,
      inner_smul_right, inner_smul_right]; ring⟩
  rw [saOccupancy_eq_inner_omegaDStar hP hμ₀ hγ₀ hγ₁ hπ hpd hinit (fun _ _ ↦ rfl) hint sa,
    inner_smul_left, RCLike.conj_to_real]

/-- **Explicit policy-ratio appearance under `primalDualDualFeature`**
(`A2-representation.tex:55-56`). -/
theorem spectralDICELagrangian_primalDualDualFeature (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (r : S × A → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π πb : S → A → ℝ)
    (φ : S × A → FeatureVec d) (μ : S → FeatureVec d) (θQ ωd : FeatureVec d) :
    (∀ sa, ⟪primalDualDualFeature π πb μ sa, ωd⟫_ℝ = (π sa.1 sa.2 / πb sa.1 sa.2) *
      ⟪μ sa.1, ωd⟫_ℝ) ∧ spectralDICELagrangian νS νA P r μ₀ γ π πb φ (primalDualDualFeature π πb
      μ) θQ ωd = (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * ⟪φ sa, θQ⟫_ℝ ∂(νS.prod νA) +
        ∫ p, (saOccupancy νS νA P μ₀ γ πb p.1 * saTransitionDensity P π p.1 p.2) *
          (((π p.1.1 p.1.2 / πb p.1.1 p.1.2) * ⟪μ p.1.1, ωd⟫_ℝ) *
            (r p.1 + γ * ⟪φ p.2, θQ⟫_ℝ - ⟪φ p.1, θQ⟫_ℝ)) ∂((νS.prod νA).prod (νS.prod νA)) := by
  have hpt : ∀ sa, ⟪primalDualDualFeature π πb μ sa, ωd⟫_ℝ = (π sa.1 sa.2 / πb sa.1 sa.2) *
    ⟪μ sa.1, ωd⟫_ℝ := fun sa ↦ by rw [primalDualDualFeature_apply, inner_smul_left,
      RCLike.conj_to_real]
  refine ⟨hpt, ?_⟩; rw [spectralDICELagrangian_def]; simp_rw [hpt]
end NaiveFailure

/-! ### Appendix A5.1: Variational Representation of $f$-Divergences -/
section FDivergenceDuality

/-- **Variational representation of $f$-divergences via half-line Fenchel conjugation**
(`thm:f_divergence_duality`). -/
theorem f_divergence_duality {X : Type*} [MeasurableSpace X] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hdiff : ∀ t ≥ 0, DifferentiableAt ℝ f t)
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hg_P : Integrable (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) P)
    (hg_Q : Integrable (fun x ↦ InformationTheory.nonnegFenchelConjugateReal f
      (deriv f ((P.rnDeriv Q x).toReal))) Q) :
    (InformationTheory.fDiv f P Q).toReal = sSup ((fun g : X → ℝ ↦ ∫ x, g x ∂P - ∫ x,
        InformationTheory.nonnegFenchelConjugateReal f (g x) ∂Q) ''
        InformationTheory.fDivDualDomain f P Q) ∧ (fun x ↦ deriv f ((P.rnDeriv Q x).toReal)) ∈
      InformationTheory.fDivDualDomain f P Q ∧ (InformationTheory.fDiv f P Q).toReal = ∫ x, deriv f
      ((P.rnDeriv Q x).toReal) ∂P - ∫ x, InformationTheory.nonnegFenchelConjugateReal f (deriv f
      ((P.rnDeriv Q x).toReal)) ∂Q := by
  have hd : ∀ᵐ x ∂Q, HasDerivWithinAt f (deriv f ((P.rnDeriv Q x).toReal)) (Set.Ici 0) _ :=
    Eventually.of_forall fun _ ↦ (hdiff _ ENNReal.toReal_nonneg).hasDerivAt.hasDerivWithinAt
  exact ⟨(InformationTheory.sSup_fDivDualDomain_eq_toReal_fDiv_of_differentiable hf hf1 hdiff hPQ
      hg_P hg_Q).symm, InformationTheory.deriv_rnDeriv_mem_fDivDualDomain hf hd hg_P hg_Q,
    (InformationTheory.integral_deriv_rnDeriv_sub_nonnegFenchelConjugateReal_eq_toReal_fDiv hf hf1
      ((hdiff 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hPQ hd hg_P hg_Q).2.symm⟩
end FDivergenceDuality

/-! ### Appendix A2.3: Solving the Minimax Problem via $f$-Divergence Regularization -/
section RegularizedSpectralDICE
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ} {νS : Measure S}
  [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {r : S × A → ℝ}
  {μ₀ : S → ℝ} {γ : ℝ} {π πb : S → A → ℝ} {φ μPi : S × A → FeatureVec d}

private lemma qStepExpect_tsum_bellman (hP : IsTransitionDensity νS P) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) {g : S × A → ℝ} (hg_m : Measurable g) {Bg : ℝ}
    (hg_b : ∀ sa, |g sa| ≤ Bg) : let u := fun sa ↦ ∑' t : ℕ, γ ^ t * qStepExpect νS νA P π g t sa
    Measurable u ∧ (∀ sa, |u sa| ≤ max Bg 0 / (1 - γ)) ∧ ∀ sa, u sa = g sa + γ * ∫ sa',
      saTransitionDensity P π sa sa' * u sa' ∂(νS.prod νA) := by
  intro u; set C := max Bg 0; set htr_fn := saTransitionDensity_isProbDensity hP hπ
  have hstep := measurable_and_bdd_qStepExpect hP hπ hg_m fun s ↦ (hg_b s).trans (le_max_left Bg 0)
  have hgeom := (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right C
  have hle (t : ℕ) (sa : S × A) : ‖γ ^ t * qStepExpect νS νA P π g t sa‖ ≤ γ ^ t * C := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    exact mul_le_mul_of_nonneg_left ((hstep t).2 sa) (pow_nonneg hγ₀ t)
  have hsum (sa : S × A) : Summable (fun t : ℕ ↦ γ ^ t * qStepExpect νS νA P π g t sa) :=
    Summable.of_norm_bounded hgeom fun t ↦ hle t sa
  have hint_t (sa : S × A) (t : ℕ) : Integrable (fun sa' ↦ saTransitionDensity P π sa sa' *
      (γ ^ t * qStepExpect νS νA P π g t sa')) (νS.prod νA) := (htr_fn sa).integrable_mul_of_bdd
    ((hstep t).1.const_mul _) fun sa' ↦ by simpa [Real.norm_eq_abs] using hle t sa'
  refine ⟨Measurable.tsum fun t ↦ (hstep t).1.const_mul _, fun sa ↦ ((Real.norm_eq_abs
    _).symm.trans_le (norm_tsum_le_tsum_norm (hsum sa).norm)).trans (((hsum sa).norm.tsum_le_tsum
      (fun t ↦ hle t sa) hgeom).trans_eq (by rw [tsum_mul_right,
        tsum_geometric_of_lt_one hγ₀ hγ₁, div_eq_inv_mul, mul_comm])), fun sa ↦ ?_⟩
  have hsum_norm : Summable (fun t : ℕ ↦ ∫ sa', ‖saTransitionDensity P π sa sa' *
      (γ ^ t * qStepExpect νS νA P π g t sa')‖ ∂(νS.prod νA)) := .of_nonneg_of_le (fun _ ↦
    integral_nonneg fun _ ↦ norm_nonneg _) (fun t ↦ (integral_mono (hint_t sa t).norm ((htr_fn
      sa).integrable.mul_const _) fun sa' ↦ (norm_mul _ _).trans_le (mul_le_mul
        (Real.norm_of_nonneg ((htr_fn sa).nonneg sa')).le (hle t sa') (norm_nonneg _)
        ((htr_fn sa).nonneg sa'))).trans_eq
      (by rw [integral_mul_const, (htr_fn sa).integral_eq_one, one_mul])) hgeom
  dsimp only [u]; rw [(hsum sa).tsum_eq_zero_add]; simp only [pow_zero, one_mul, qStepExpect_zero]
  simp_rw [fun t : ℕ ↦ show γ ^ (t + 1) * qStepExpect νS νA P π g (t + 1) sa = γ * ∫ sa',
      saTransitionDensity P π sa sa' * (γ ^ t * qStepExpect νS νA P π g t sa') ∂(νS.prod νA) by
      rw [pow_succ', mul_assoc, qStepExpect_succ, ← integral_const_mul]; congr 2; ext _; ring,
    tsum_mul_left, integral_tsum_of_summable_integral_norm (hint_t sa) hsum_norm, tsum_mul_left]

/-- **Saddle-point characterization of $f$-regularized primal-dual spectral DICE**
(`A2-representation.tex:73-81`). -/
theorem regularized_spectralDICE_saddle {μ : S → FeatureVec d} {θr ω₀ θf : FeatureVec d}
    {regLam : ℝ} {f : ℝ → ℝ} {Ω : Set (FeatureVec d)} (hP : IsTransitionDensity νS P)
    (hr : IsBoundedReward r) (hμ₀ : IsProbDensity νS μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hπ : IsPolicyDensity νA π) (hπb : IsPolicyDensity νA πb) (hrep : IsPrimalDualSpectralRep P π
    πb (stateOccupancy νS νA P μ₀ γ πb) φ μPi) (hr_rep : HasLowRankReward r φ θr)
    (hinit : ∀ s, μ₀ s = stateOccupancy νS νA P μ₀ γ πb s * ⟪μ s, ω₀⟫_ℝ) (hcompat : ∀ s a,
    π s a • μ s = πb s a • μPi (s, a)) {Bφ : ℝ} (hφ_bdd : ∀ sa, ‖φ sa‖ ≤ Bφ) (hμPi_int :
    Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ πb sa • μPi sa) (νS.prod νA))
    (hreg : 0 ≤ regLam) (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf_diff : ∀ t ≥ 0, DifferentiableAt ℝ f t) {Bf' : ℝ} (hderiv_bdd : ∀ sa, |deriv f
    (stationaryCorrectionRatio (saOccupancy νS νA P μ₀ γ π) (saOccupancy νS νA P μ₀ γ πb) sa)| ≤
    Bf') (hθf : ∀ sa, ⟪φ sa, θf⟫_ℝ = ∑' t : ℕ, γ ^ t * qStepExpect νS νA P π (fun x ↦ deriv f
    (stationaryCorrectionRatio (saOccupancy νS νA P μ₀ γ π) (saOccupancy νS νA P μ₀ γ πb) x)) t
    sa) (hω_mem : omegaDStar νS νA P μ₀ γ π φ ω₀ ∈ Ω) (hΩ_nn : ∀ ωd ∈ Ω, ∀ sa, 0 ≤
    ⟪μPi sa, ωd⟫_ℝ) (hΩ_int : ∀ ωd ∈ Ω, Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ πb sa *
    f ⟪μPi sa, ωd⟫_ℝ) (νS.prod νA)) :
    let dPi := saOccupancy νS νA P μ₀ γ π; let dPib := saOccupancy νS νA P μ₀ γ πb
    let qPib := stateOccupancy νS νA P μ₀ γ πb; let θStar := thetaQStar νS νA P r γ π πb qPib μPi θr
    let θReg := thetaQReg νS νA P r γ π πb qPib μPi θr regLam θf
    let ωStar := omegaDStar νS νA P μ₀ γ π φ ω₀
    (∀ sa, ⟪φ sa, θReg⟫_ℝ = ⟪φ sa, θStar⟫_ℝ - regLam * ∑' t : ℕ, γ ^ t * qStepExpect νS νA P π
      (fun x ↦ deriv f (stationaryCorrectionRatio dPi dPib x)) t sa) ∧ (∀ θQ : FeatureVec d,
      regularizedSpectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi regLam f θQ ωStar = policyValue
        νS νA P r μ₀ γ π - regLam * ∫ sa, dPib sa * f (stationaryCorrectionRatio dPi dPib sa)
        ∂(νS.prod νA)) ∧ (∀ ωd ∈ Ω, regularizedSpectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi
      regLam f θReg ωd ≤ regularizedSpectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi regLam f θReg
      ωStar) ∧ regularizedSpectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi regLam f θReg ωStar =
        policyValue νS νA P r μ₀ γ π - regLam * (InformationTheory.fDiv f
          (densityMeasure (νS.prod νA) dPi) (densityMeasure (νS.prod νA) dPib)).toReal := by
  intro dPi dPib qPib θStar θReg ωStar
  have hdPi := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
  have hdPib := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπb
  have hd_eq (sa : S × A) : dPi sa = dPib sa * ⟪μPi sa, ωStar⟫_ℝ :=
    (saOccupancy_mul_inner_omegaDStar hP hμ₀ hγ₀ hγ₁ hπ hrep hinit hcompat hφ_bdd sa).symm
  have hsupp (sa : S × A) (h0 : dPib sa = 0) : dPi sa = 0 := by rw [hd_eq sa, h0, zero_mul]
  have hf_ωStar_eq (sa : S × A) : dPib sa * f ⟪μPi sa, ωStar⟫_ℝ =
      dPib sa * f (stationaryCorrectionRatio dPi dPib sa) := by
    by_cases h0 : dPib sa = 0 <;>
      [simp [h0]; simp [stationaryCorrectionRatio_apply, hd_eq sa, mul_div_cancel_left₀ _ h0]]
  have hpart2 (θQ : FeatureVec d) : regularizedSpectralDICELagrangian νS νA P r μ₀ γ π πb φ μPi
      regLam f θQ ωStar = policyValue νS νA P r μ₀ γ π - regLam * ∫ sa, dPib sa * f
        (stationaryCorrectionRatio dPi dPib sa) ∂(νS.prod νA) := by
    rw [regularizedSpectralDICELagrangian_def, spectralDICELagrangian_omegaDStar hP hr hμ₀ hγ₀ hγ₁
      hπ hπb hrep hinit hcompat hφ_bdd hμPi_int θQ, integral_congr_ae (ae_of_all _ hf_ωStar_eq)]
  have hint_ζ := (hΩ_int ωStar hω_mem).congr (ae_of_all _ hf_ωStar_eq)
  refine ⟨fun sa ↦ by dsimp only [θReg, θStar]; rw [thetaQReg_def, inner_sub_right,
      inner_smul_right, hθf], hpart2, fun ωd hωd ↦ ?_, ?_⟩
  · set g := fun sa ↦ deriv f (stationaryCorrectionRatio dPi dPib sa)
    have hg_m : Measurable g := (measurable_deriv f).comp
      (stationaryCorrectionRatio_def dPi dPib ▸ hdPi.measurable.div hdPib.measurable)
    obtain ⟨hu_m, hu_b, hu_bell⟩ := qStepExpect_tsum_bellman hP hγ₀ hγ₁ hπ hg_m hderiv_bdd
    set u : S × A → ℝ := fun sa ↦ ∑' t : ℕ, γ ^ t * qStepExpect νS νA P π g t sa
    have hqm := measurable_qValue (γ := γ) hP hr hπ; have hqb := abs_qValue_le hP hr hγ₀ hγ₁ hπ
    have hθ_val (sa : S × A) : ⟪φ sa, θReg⟫_ℝ = qValue νS νA P r γ π sa - regLam * u sa := by
      dsimp only [θReg]; rw [thetaQReg_def, inner_sub_right, inner_smul_right, hθf,
        ← qValue_eq_inner_thetaQStar hP hr hγ₀ hγ₁ hπ hrep hr_rep
          (by simpa only [saOccupancy_apply] using hμPi_int) sa]
    have hθ_bd (sa : S × A) : |⟪φ sa, θReg⟫_ℝ| ≤ 1 / (1 - γ) + |regLam| * (max Bf' 0 / (1 - γ)) :=
      hθ_val sa ▸ (abs_sub _ _).trans (add_le_add (hqb sa) ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hu_b sa) (abs_nonneg _))))
    have hint_ωg : Integrable (fun sa ↦ dPib sa * (⟪μPi sa, ωd⟫_ℝ * g sa)) (νS.prod νA) :=
      ((innerSLFlip ℝ ωd).integrable_comp (integrable_smul_of_bdd hg_m hderiv_bdd
        hμPi_int)).congr (ae_of_all _ fun sa ↦ by
          change ⟪g sa • (dPib sa • μPi sa), ωd⟫_ℝ = _
          rw [smul_comm]; simp only [inner_smul_left, RCLike.conj_to_real]; ring)
    have hint_ζg : Integrable (fun sa ↦ dPib sa * (stationaryCorrectionRatio dPi dPib sa * g sa))
        (νS.prod νA) := (hdPi.integrable_mul_of_bdd hg_m hderiv_bdd).congr (ae_of_all _ fun sa ↦
      by change dPi sa * g sa = dPib sa * (stationaryCorrectionRatio dPi dPib sa * g sa)
         rw [stationaryCorrectionRatio_apply]; by_cases h0 : dPib sa = 0
         · simp [h0, show dPi sa = 0 from hsupp sa h0]
         · rw [← mul_assoc, mul_div_cancel₀ _ h0])
    have ht1 : (1 - γ) * ∫ sa, (μ₀ sa.1 * π sa.1 sa.2) * (qValue νS νA P r γ π sa - regLam *
        u sa) ∂(νS.prod νA) = policyValue νS νA P r μ₀ γ π - regLam *
          ∫ sa, dPib sa * (stationaryCorrectionRatio dPi dPib sa * g sa) ∂(νS.prod νA) := by
      have htele := integral_saOccupancy_bellman_sub hP hμ₀ hγ₀ hγ₁ hπ hu_m hu_b
      simp_rw [fun sa ↦ sub_eq_of_eq_add (hu_bell sa)] at htele
      simp_rw [mul_sub, mul_left_comm (μ₀ _ * π _ _)]
      rw [integral_sub ((hμ₀.compPolicy hπ).integrable_mul_of_bdd hqm hqb)
          (((hμ₀.compPolicy hπ).integrable_mul_of_bdd hu_m hu_b).const_mul _),
        integral_const_mul, mul_sub, ← policyValue_eq_sa_integral hP hr hμ₀ hγ₀ hγ₁ hπ]
      linear_combination regLam * htele - regLam * is_change_of_variable (ae_of_all _ hsupp)
    have ht2 (sa : S × A) : r sa + γ * (∫ sa', saTransitionDensity P π sa sa' *
        (qValue νS νA P r γ π sa' - regLam * u sa') ∂(νS.prod νA)) -
        (qValue νS νA P r γ π sa - regLam * u sa) = regLam * g sa := by
      have htr := saTransitionDensity_isProbDensity hP hπ sa
      simp_rw [mul_sub, mul_left_comm (saTransitionDensity P π sa _) regLam]
      rw [integral_sub (htr.integrable_mul_of_bdd hqm hqb)
          ((htr.integrable_mul_of_bdd hu_m hu_b).const_mul _), integral_const_mul]
      linear_combination -(qValue_bellman hP hr hγ₀ hγ₁ hπ sa) + regLam * hu_bell sa
    rw [hpart2 θReg, regularizedSpectralDICELagrangian_def,
      spectralDICELagrangian_eq_bellman_residual_of_bdd_inner hP hr hμ₀ hγ₀ hγ₁ hπ hπb hrep.1
        hrep.2.1 hμPi_int hθ_bd ωd]; simp_rw [hθ_val, ht2]
    rw [ht1, show (fun sa ↦ dPib sa * (⟪μPi sa, ωd⟫_ℝ * (regLam * g sa))) = fun sa ↦
        regLam * (dPib sa * (⟪μPi sa, ωd⟫_ℝ * g sa)) from funext fun _ ↦ (by ring),
      integral_const_mul]
    have hle_int : ∫ sa, (dPib sa * (⟪μPi sa, ωd⟫_ℝ * g sa) - dPib sa * f ⟪μPi sa, ωd⟫_ℝ)
        ∂(νS.prod νA) ≤ ∫ sa, (dPib sa * (stationaryCorrectionRatio dPi dPib sa * g sa) -
          dPib sa * f (stationaryCorrectionRatio dPi dPib sa)) ∂(νS.prod νA) :=
      integral_mono (hint_ωg.sub (hΩ_int ωd hωd)) (hint_ζg.sub hint_ζ) fun sa ↦ by
        have hζ_nn : 0 ≤ stationaryCorrectionRatio dPi dPib sa := by
          rw [stationaryCorrectionRatio_apply]; exact div_nonneg (hdPi.nonneg sa) (hdPib.nonneg sa)
        simpa only [mul_sub] using mul_le_mul_of_nonneg_left
          (InformationTheory.convexOn_mul_sub_le_of_hasDerivWithinAt hf_cvx hζ_nn
            (hf_diff _ hζ_nn).hasDerivAt.hasDerivWithinAt (hΩ_nn ωd hωd sa)) (hdPib.nonneg sa)
    rw [integral_sub hint_ωg (hΩ_int ωd hωd), integral_sub hint_ζg hint_ζ] at hle_int
    linarith [mul_le_mul_of_nonneg_left hle_int hreg]
  · rw [hpart2 θReg]; congr 2
    set μP := densityMeasure (νS.prod νA) dPi; set μQ := densityMeasure (νS.prod νA) dPib
    let _ := hdPi.isProbabilityMeasure; let _ := hdPib.isProbabilityMeasure
    have hr_m : Measurable (fun x ↦ ENNReal.ofReal (dPi x / dPib x)) :=
      (hdPi.measurable.div hdPib.measurable).ennreal_ofReal
    have hwd : μP = μQ.withDensity (fun x ↦ ENNReal.ofReal (dPi x / dPib x)) := by
      dsimp only [μP, μQ]; rw [densityMeasure_def, densityMeasure_def, ← withDensity_mul _
        hdPib.measurable.ennreal_ofReal hr_m]; congr 1; ext x; by_cases h0 : dPib x = 0
      · simp [h0, hsupp x h0]
      · dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (hdPib.nonneg x), mul_div_cancel₀ _ h0]
    have hrn : (fun x ↦ (μP.rnDeriv μQ x).toReal) =ᵐ[μQ] fun x ↦ dPi x / dPib x := by
      filter_upwards [hwd ▸ μQ.rnDeriv_withDensity hr_m] with x hx
      rw [hx, ENNReal.toReal_ofReal (div_nonneg (hdPi.nonneg x) (hdPib.nonneg x))]
    have hf_Q : Integrable (fun x ↦ f (dPi x / dPib x)) μQ := by
      dsimp only [μQ]; rw [densityMeasure_def, integrable_withDensity_iff_integrable_smul'
        hdPib.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hint_ζ.congr (ae_of_all _ fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal
        (hdPib.nonneg x), smul_eq_mul, stationaryCorrectionRatio_apply])
    rw [InformationTheory.toReal_fDiv_eq_integral_rnDeriv (hf_cvx.subset Set.Ioi_subset_Ici_self
        (convex_Ioi 0)) hf1 ((hf_diff 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hwd ▸ withDensity_absolutelyContinuous _ _) (hf_Q.congr (hrn.symm.mono fun _ hx ↦
          congrArg f hx)), integral_congr_ae (hrn.mono fun _ hx ↦ congrArg f hx),
      integral_densityMeasure hdPib.measurable hdPib.nonneg]
    simp only [stationaryCorrectionRatio_apply]; rfl
end RegularizedSpectralDICE
end Papers.arxiv_2410_17538
