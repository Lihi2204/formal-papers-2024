module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier and Nicolas Gast,
"Accuracy of the Graphon Mean Field Approximation for Interacting Particle Systems",
arXiv:2405.08623 (v1), https://arxiv.org/abs/2405.08623v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_08623/README.md.
-/

public import Papers.arxiv_2405_08623.DriftDifference
public import Papers.arxiv_2405_08623.GraphonSampling
public import Papers.arxiv_2405_08623.MeanFieldFlow
public import Papers.arxiv_2405_08623.SpikeSmoothRemainder

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Interpolation Derivative, Approximation Accuracy, and Sampling Corollaries

Fundamental theorem of calculus along the interpolation curve
`nuCurve τ := E[Φ(t - τ, X^{G^N}(τ))]`, Lemma 5, the main
`L²((0, 1])^S` approximation accuracy theorem,
deterministic and stochastic graphon sampling corollaries, and cell-averaged marginal
probability projections for
Allmeier and Gast (`arXiv:2405.08623v1`), proved under standard Lean axioms.

## Main declarations

- **Interpolation curve and Lemma 5**: `nuCurve`, `nuDeriv`, `nuCurve_zero`, `nuCurve_self`,
  `hasDerivWithinAt_nuCurve`, `continuous_nuDeriv`,
  `expectedParticleStateL2_sub_graphonODE_eq_integral`,
  `norm_expectedParticleStateL2_sub_graphonODE_le_integral_norm`.
- **Closed-form accuracy constants**: `remainderBoundConst_mono`, `approxLipConst`,
  `approxJumpConst`, `approxGraphonConst`.
- **Theorem 1**: `approximation_accuracy_general`,
  `approximation_accuracy_of_gridAligned`, `approximation_accuracy`.
- **Corollaries 1 and 2**: `corollary_het_approx_results_general`,
  `corollary_het_approx_results_of_two_mul_le`, `corollary_het_approx_results_of_gridAligned`,
  `corollary_het_approx_results`, `corollary_graphon_results_general`,
  `corollary_graphon_results_of_gridAligned`, `corollary_graphon_results`.
- **Marginal probability projections**: `abs_particleProb_sub_cellAvg_le`,
  `sqrt_mean_sq_particleProb_sub_cellAvg_le`.

## Source correspondence

- `arXiv:2405.08623v1`, Appendix A.1 and Section 6.2: `nuCurve`, `nuDeriv`,
  `hasDerivWithinAt_nuCurve`,
  `expectedParticleStateL2_sub_graphonODE_eq_integral`.
- `arXiv:2405.08623v1`, Section 4.3:
  `approximation_accuracy_general`, `approximation_accuracy_of_gridAligned`,
  `approximation_accuracy`.
- `arXiv:2405.08623v1`, Section 4.4 and Section 6.3: `corollary_het_approx_results*`,
  `corollary_graphon_results*`.

## Formalization Notes

- In `arXiv:2405.08623v1`, Theorem 1 (`\label{thrm:approximation_accuracy}`, L593–599),
  Corollary 1 (`\label{corollary:het_approx_results}`, L617–623), and Corollary 2
  (`\label{corollary:graphon_results}`, L635–643) inherit the missing Cauchy–Schwarz square root
  from Appendix A.3–A.4 (`\label{lemma:drift_difference_bound}`, L1273–1279, and
  `\label{lemma:lipschtiz_discretization_error}`, L1329–1336): when `P_R` or `P_G` has `K ≥ 1`
  interior breakpoints not aligned with the `1 / N` grid, the sharp error rate carries an
  `O(√(K / N))` term (`approximation_accuracy_general`, `corollary_het_approx_results_general`,
  `corollary_graphon_results_general`), while globally Lipschitz (`K = 0`) or grid-aligned
  partitions recover exact `O(1 / N + ‖|G - G^N‖|)`, `O(1 / N)`, and `O(1 / N + ψ_G(N))` rates
  (`approximation_accuracy`, `corollary_het_approx_results`, `corollary_graphon_results`, and their
  `_of_gridAligned` versions).
- In `\label{lemma:nu_derivative}` (L1082–1154), the displayed integrand at L1089 writes a scalar
  expression `∑_{s'} ∫_0^1 [D_x Φ(t - τ, X^N(τ))(F^G - F^{G^N})]_{v,s} du` with mismatched dummy
  variables instead of the `GraphonStateL2 S` vector-valued expectation, and L1114 drops the minus
  sign arising from differentiating `t - τ` in `graphonODE (t - τ, ·)`. Both
  `hasDerivWithinAt_nuCurve` and `expectedParticleStateL2_sub_graphonODE_eq_integral` formalize the
  exact `GraphonStateL2 S` identity.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08623

open Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Interpolation Curve `nuCurve`, Derivative `nuDeriv`, and Lemma 5 -/

/-- Interpolation curve `τ ↦ E[Φ(t - τ, X^{G^N}(τ)) | X(0) = σ₀]` in `GraphonStateL2 S`
connecting `Φ(t, X(0))` at `τ = 0` to `E[X^{G^N}(t) | X(0) = σ₀]` at `τ = t`. -/
@[expose] def nuCurve {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t τ : ℝ) (σ₀ : Fin N → S) : GraphonStateL2 S :=
  particleExpectation rUniN rPairN GN τ σ₀
    (fun σ ↦ graphonODE rUni rPair G (t - τ) (configStepL2 σ))

/-- Definitional unfolding of `nuCurve`. -/
theorem nuCurve_def {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t τ : ℝ) (σ₀ : Fin N → S) :
    nuCurve rUni rPair G rUniN rPairN GN t τ σ₀ =
      particleExpectation rUniN rPairN GN τ σ₀
        (fun σ ↦ graphonODE rUni rPair G (t - τ) (configStepL2 σ)) := rfl

/-- At `τ = 0`, `nuCurve` evaluates to `graphonODE rUni rPair G t (configStepL2 σ₀)`. -/
@[simp, grind =]
theorem nuCurve_zero {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (σ₀ : Fin N → S) :
    nuCurve rUni rPair G rUniN rPairN GN t 0 σ₀ =
      graphonODE rUni rPair G t (configStepL2 σ₀) := by
  rw [nuCurve_def, particleExpectation_zero, sub_zero]

/-- At `τ = t`, `nuCurve` evaluates to `expectedParticleStateL2 rUniN rPairN GN t σ₀`. -/
@[simp, grind =]
theorem nuCurve_self {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (σ₀ : Fin N → S) :
    nuCurve rUni rPair G rUniN rPairN GN t t σ₀ =
      expectedParticleStateL2 rUniN rPairN GN t σ₀ := by
  rw [nuCurve_def, expectedParticleStateL2_def]
  simp_rw [sub_self, graphonODE_zero]

/-- Exact time derivative `d/dτ nuCurve` in `GraphonStateL2 S`: expectation of
`-D_x Φ(t - τ, X)(F^G(X) - F^{G^N}(X)) + R̃₁(Φ(t - τ, ·))(X)`. -/
@[expose] def nuDeriv {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t τ : ℝ) (σ₀ : Fin N → S) : GraphonStateL2 S :=
  particleExpectation rUniN rPairN GN τ σ₀ (fun σ ↦
    -(fderiv ℝ (graphonODE rUni rPair G (t - τ)) (configStepL2 σ)
      (graphonDrift rUni rPair G (configStepL2 σ) -
        discreteDriftL2 rUniN rPairN GN (configIndicator σ))) +
      summedTaylorRemainder rUniN rPairN GN (graphonODE rUni rPair G (t - τ))
        (configIndicator σ))

/-- Definitional unfolding of `nuDeriv`. -/
theorem nuDeriv_def {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t τ : ℝ) (σ₀ : Fin N → S) :
    nuDeriv rUni rPair G rUniN rPairN GN t τ σ₀ =
      particleExpectation rUniN rPairN GN τ σ₀ (fun σ ↦
        -(fderiv ℝ (graphonODE rUni rPair G (t - τ)) (configStepL2 σ)
          (graphonDrift rUni rPair G (configStepL2 σ) -
            discreteDriftL2 rUniN rPairN GN (configIndicator σ))) +
          summedTaylorRemainder rUniN rPairN GN (graphonODE rUni rPair G (t - τ))
            (configIndicator σ)) := rfl

/-- Exact within-interval derivative along `[0, t]`: for `0 < N`, `0 ≤ t`, and `τ₀ ∈ [0, t]`,
`τ ↦ nuCurve ... t τ σ₀` has derivative `nuDeriv ... t τ₀ σ₀` within `[0, t]`. -/
theorem hasDerivWithinAt_nuCurve {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (hN : 0 < N) (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) {t τ₀ : ℝ} (ht : 0 ≤ t) (hτ₀ : τ₀ ∈ Set.Icc 0 t)
    (σ₀ : Fin N → S) :
    HasDerivWithinAt (fun τ ↦ nuCurve rUni rPair G rUniN rPairN GN t τ σ₀)
      (nuDeriv rUni rPair G rUniN rPairN GN t τ₀ σ₀) (Set.Icc 0 t) τ₀ := by
  let Φ : ℝ → (Fin N → S) → GraphonStateL2 S :=
    fun τ σ ↦ graphonODE rUni rPair G (t - τ) (configStepL2 σ)
  let Φ' : (Fin N → S) → GraphonStateL2 S := fun σ ↦
    -(fderiv ℝ (graphonODE rUni rPair G (t - τ₀)) (configStepL2 σ)
      (graphonDrift rUni rPair G (configStepL2 σ)))
  have hΦ : ∀ σ : Fin N → S, HasDerivWithinAt (fun τ ↦ Φ τ σ) (Φ' σ) (Set.Icc 0 t) τ₀ :=
    fun σ ↦ hasDerivWithinAt_graphonODE_sub rUni rPair G ht hτ₀
      ((norm_configStepL2 hN σ).le.trans one_le_two)
  have hd := hasDerivWithinAt_particleExpectation_timeDep rUniN rPairN GN σ₀ hΦ
  have hgen : (fun σ : Fin N → S ↦ ∑ k : Fin N, ∑ s : S, ∑ s' : S,
        discreteTransitionRate rUniN rPairN GN (configIndicator σ) k s s' •
          (Φ τ₀ (Function.update σ k s') - Φ τ₀ σ)) =
      fun σ ↦ fderiv ℝ (graphonODE rUni rPair G (t - τ₀)) (configStepL2 σ)
          (discreteDriftL2 rUniN rPairN GN (configIndicator σ)) +
        summedTaylorRemainder rUniN rPairN GN (graphonODE rUni rPair G (t - τ₀))
          (configIndicator σ) := by
    funext σ
    exact generator_taylor_expansion_configStepL2 rUniN rPairN GN
      (graphonODE rUni rPair G (t - τ₀)) σ
      (fun _ _ _ _ ↦ ((contDiff_graphonODE rUni rPair G (t - τ₀)).of_le (by simp)).contDiffAt)
  rw [hgen, ← particleExpectation_add] at hd
  have hrew : (fun σ : Fin N → S ↦
        Φ' σ + (fderiv ℝ (graphonODE rUni rPair G (t - τ₀)) (configStepL2 σ)
            (discreteDriftL2 rUniN rPairN GN (configIndicator σ)) +
          summedTaylorRemainder rUniN rPairN GN (graphonODE rUni rPair G (t - τ₀))
            (configIndicator σ))) =
      fun σ ↦ -(fderiv ℝ (graphonODE rUni rPair G (t - τ₀)) (configStepL2 σ)
          (graphonDrift rUni rPair G (configStepL2 σ) -
            discreteDriftL2 rUniN rPairN GN (configIndicator σ))) +
        summedTaylorRemainder rUniN rPairN GN (graphonODE rUni rPair G (t - τ₀))
          (configIndicator σ) := by
    funext σ; dsimp only [Φ']; rw [map_sub, neg_sub, sub_eq_add_neg]; abel
  rw [hrew] at hd
  exact hd

private lemma continuous_fderiv_graphonODE_apply {S : Type*} [Fintype S] [DecidableEq S]
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (y h : GraphonStateL2 S) :
    Continuous (fun s ↦ fderiv ℝ (graphonODE rUni rPair G s) y h) := by
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ ?_
  let a : ℝ := min 0 (s₀ - 1)
  let b : ℝ := max 0 (s₀ + 1)
  have h0 : (0 : ℝ) ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have hab : a ≤ b := h0.1.trans h0.2
  obtain ⟨K, _, hK⟩ := exists_lipschitz_smoothCutoffDrift rUni rPair G
  have hsmooth := contDiff_smoothCutoffDrift rUni rPair G
  have hF_cont : ContinuousOn (Function.uncurry fun _ : ℝ ↦ smoothCutoffDrift rUni rPair G)
      (Set.Icc a b ×ˢ Set.univ) := ((hsmooth.continuous).comp continuous_snd).continuousOn
  let Φ : GraphonStateL2 S → C(Set.Icc a b, GraphonStateL2 S) := fun z ↦
    ⟨fun s : Set.Icc a b ↦ ODE.nonautFlow (fun _ ↦ smoothCutoffDrift rUni rPair G) a b 0 z s,
      (ODE.continuousOn_nonautFlow h0 hF_cont (fun _ _ ↦ hK) z).comp_continuous
        continuous_subtype_val fun s ↦ s.2⟩
  have hΦ_smooth : ContDiff ℝ 1 Φ := by
    exact ODE.contDiff_nonautFlow_path (n := (0 : ℕ∞)) (a := a) (b := b) (t₀ := 0)
      h0 hF_cont (fun _ _ ↦ hsmooth.of_le (by simp))
      (fun k hk ↦ ((hsmooth.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn)
      (fun _ _ ↦ hK)
  have hΦ_eval (z : GraphonStateL2 S) (s : Set.Icc a b) :
      Φ z s = graphonODE rUni rPair G s z := by
    rw [graphonODE_def]
    exact (ODE.nonautFlowGlobal_eq_nonautFlow h0 s.2 hF_cont (fun _ _ ↦ hK) z).symm
  have h1_eval (s : Set.Icc a b) :
      (fderiv ℝ Φ y h) s = fderiv ℝ (graphonODE rUni rPair G s) y h := by
    have hev : (ContinuousMap.evalCLM (R := ℝ) s :
          C(Set.Icc a b, GraphonStateL2 S) →L[ℝ] GraphonStateL2 S) ∘ Φ =
        graphonODE rUni rPair G s := funext fun z ↦ hΦ_eval z s
    rw [← hev, fderiv_comp y (ContinuousMap.evalCLM (R := ℝ) s).differentiableAt
      (hΦ_smooth.differentiable one_ne_zero y), ContinuousLinearMap.fderiv]; rfl
  have hcont_on :
      ContinuousOn (fun s ↦ fderiv ℝ (graphonODE rUni rPair G s) y h) (Set.Icc a b) :=
    ((fderiv ℝ Φ y h).continuous.comp (continuous_projIcc (h := hab))).continuousOn.congr
      fun s hs ↦ by simp only [Function.comp_apply, Set.projIcc_of_mem hab hs, h1_eval ⟨s, hs⟩]
  have hmem_nhds : Set.Icc a b ∈ 𝓝 s₀ :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith : s₀ - 1 < s₀) (by linarith : s₀ < s₀ + 1))
      fun x hx ↦ ⟨(min_le_right _ _).trans hx.1.le, hx.2.le.trans (le_max_right _ _)⟩
  exact hcont_on.continuousAt hmem_nhds

private lemma continuous_sum_local {ι X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (I : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ I, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Global continuity of `τ ↦ nuDeriv rUni rPair G rUniN rPairN GN t τ σ₀` on `ℝ`. -/
theorem continuous_nuDeriv {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ)
    (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (σ₀ : Fin N → S) :
    Continuous (fun τ ↦ nuDeriv rUni rPair G rUniN rPairN GN t τ σ₀) := by
  have hflow_cont (z : GraphonStateL2 S) : Continuous (fun s ↦ graphonODE rUni rPair G s z) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_graphonODE_cutoff rUni rPair G z s).continuousAt
  have hsub : Continuous (fun τ : ℝ ↦ t - τ) := continuous_const.sub continuous_id
  have hrem_cont (x₀ l : GraphonStateL2 S) :
      Continuous (fun τ ↦ taylorFirstOrderRemainder (graphonODE rUni rPair G (t - τ)) x₀ l) := by
    have heq : (fun τ ↦ taylorFirstOrderRemainder (graphonODE rUni rPair G (t - τ)) x₀ l) =
        fun τ ↦ graphonODE rUni rPair G (t - τ) (x₀ + l) - graphonODE rUni rPair G (t - τ) x₀ -
          fderiv ℝ (graphonODE rUni rPair G (t - τ)) x₀ l := by
      funext τ
      have htay := taylor_first_order_of_contDiffAt_segment
        (f := graphonODE rUni rPair G (t - τ)) (x₀ := x₀) (l := l)
        fun _ _ ↦ ((contDiff_graphonODE rUni rPair G (t - τ)).of_le (by simp)).contDiffAt
      rw [htay]; abel
    rw [heq]
    exact (((hflow_cont (x₀ + l)).comp hsub).sub ((hflow_cont x₀).comp hsub)).sub
      ((continuous_fderiv_graphonODE_apply rUni rPair G x₀ l).comp hsub)
  have hsum_rem_cont (σ : Fin N → S) : Continuous (fun τ ↦
      summedTaylorRemainder rUniN rPairN GN (graphonODE rUni rPair G (t - τ))
        (configIndicator σ)) := by
    simp_rw [summedTaylorRemainder_def]
    exact continuous_sum_local Finset.univ fun k _ ↦
      continuous_sum_local Finset.univ fun s _ ↦
        continuous_sum_local Finset.univ fun s' _ ↦
          ((hrem_cont (stateStepL2 (configIndicator σ))
              (stateStepL2 (basisStepState k s' - basisStepState k s))).const_smul
            (discreteTransitionRate rUniN rPairN GN (configIndicator σ) k s s'))
  simp_rw [nuDeriv_def, particleExpectation_def]
  refine continuous_sum_local Finset.univ fun σ _ ↦ ?_
  have hp : Continuous (fun τ ↦ particleTransitionProb rUniN rPairN GN τ σ₀ σ) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_particleTransitionProb rUniN rPairN GN σ₀ σ τ).continuousAt
  have hvec : Continuous (fun τ ↦
      -(fderiv ℝ (graphonODE rUni rPair G (t - τ)) (configStepL2 σ)
        (graphonDrift rUni rPair G (configStepL2 σ) -
          discreteDriftL2 rUniN rPairN GN (configIndicator σ))) +
        summedTaylorRemainder rUniN rPairN GN (graphonODE rUni rPair G (t - τ))
          (configIndicator σ)) :=
    (((continuous_fderiv_graphonODE_apply rUni rPair G (configStepL2 σ) _).comp hsub).neg).add
      (hsum_rem_cont σ)
  exact hp.smul hvec

/-- Fundamental theorem of calculus representation:
`E[X^{G^N}(t) | X(0) = σ₀] - Φ(t, X(0)) = ∫ τ in 0..t, nuDeriv ... t τ σ₀`. -/
theorem expectedParticleStateL2_sub_graphonODE_eq_integral {S : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (hN : 0 < N) (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ)
    (G : ℝ → ℝ → ℝ) (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    expectedParticleStateL2 rUniN rPairN GN t σ₀ - graphonODE rUni rPair G t (configStepL2 σ₀) =
      ∫ τ in (0 : ℝ)..t, nuDeriv rUni rPair G rUniN rPairN GN t τ σ₀ := by
  have hcont : ContinuousOn (fun τ ↦ nuCurve rUni rPair G rUniN rPairN GN t τ σ₀)
      (Set.Icc 0 t) := fun τ hτ ↦
    (hasDerivWithinAt_nuCurve hN rUni rPair G rUniN rPairN GN ht hτ σ₀).continuousWithinAt
  have hderiv : ∀ τ ∈ Set.Ioo 0 t,
      HasDerivAt (fun τ' ↦ nuCurve rUni rPair G rUniN rPairN GN t τ' σ₀)
        (nuDeriv rUni rPair G rUniN rPairN GN t τ σ₀) τ := fun τ hτ ↦
    (hasDerivWithinAt_nuCurve hN rUni rPair G rUniN rPairN GN ht
      (Set.Ioo_subset_Icc_self hτ) σ₀).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
  have hint : IntervalIntegrable (fun τ ↦ nuDeriv rUni rPair G rUniN rPairN GN t τ σ₀)
      MeasureTheory.volume 0 t :=
    (continuous_nuDeriv rUni rPair G rUniN rPairN GN t σ₀).intervalIntegrable 0 t
  rw [← nuCurve_self rUni rPair G rUniN rPairN GN t σ₀,
    ← nuCurve_zero rUni rPair G rUniN rPairN GN t σ₀]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint).symm

/-- `L²((0, 1])^S` norm bound by integrating `‖nuDeriv ... t τ σ₀‖` over `[0, t]`. -/
theorem norm_expectedParticleStateL2_sub_graphonODE_le_integral_norm {S : Type*} [Fintype S]
    [DecidableEq S] {N : ℕ} (hN : 0 < N) (rUni : ℝ → S → S → ℝ)
    (rPair : ℝ → ℝ → S → S → S → ℝ) (G : ℝ → ℝ → ℝ) (rUniN : Fin N → S → S → ℝ)
    (rPairN : Fin N → Fin N → S → S → S → ℝ) (GN : Matrix (Fin N) (Fin N) ℝ)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    ‖expectedParticleStateL2 rUniN rPairN GN t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      ∫ τ in (0 : ℝ)..t, ‖nuDeriv rUni rPair G rUniN rPairN GN t τ σ₀‖ := by
  rw [expectedParticleStateL2_sub_graphonODE_eq_integral hN rUni rPair G rUniN rPairN GN ht σ₀]
  exact intervalIntegral.norm_integral_le_integral_norm ht

/-! ### 2. Monotonicity of Remainder Constants and Explicit Accuracy Constants -/

private lemma firstVarComplConst_mono (S : Type*) [Fintype S] {C_R s t : ℝ} (hC : 0 ≤ C_R)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    firstVarComplConst S C_R s ≤ firstVarComplConst S C_R t := by
  have ht : 0 ≤ t := hs.trans hst
  rw [firstVarComplConst_def, firstVarComplConst_def]
  gcongr

private lemma secondVarNormConst_mono (S : Type*) [Fintype S] {C_R s t : ℝ} (hC : 0 ≤ C_R)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    secondVarNormConst S C_R s ≤ secondVarNormConst S C_R t := by
  have ht : 0 ≤ t := hs.trans hst
  have h1s := firstVarComplConst_nonneg S hC hs
  have h1t := firstVarComplConst_nonneg S hC ht
  have h1m := firstVarComplConst_mono S hC hs hst
  rw [secondVarNormConst_def, secondVarNormConst_def]
  gcongr

private lemma secondVarComplConst_mono (S : Type*) [Fintype S] {C_R s t : ℝ} (hC : 0 ≤ C_R)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    secondVarComplConst S C_R s ≤ secondVarComplConst S C_R t := by
  have ht : 0 ≤ t := hs.trans hst
  have h1s := firstVarComplConst_nonneg S hC hs
  have h1t := firstVarComplConst_nonneg S hC ht
  have h1m := firstVarComplConst_mono S hC hs hst
  have h2s := secondVarNormConst_nonneg S hC hs
  have h2t := secondVarNormConst_nonneg S hC ht
  have h2m := secondVarNormConst_mono S hC hs hst
  rw [secondVarComplConst_def, secondVarComplConst_def]
  gcongr

/-- Monotonicity of `remainderBoundConst S C_R τ` in `τ ≥ 0` when `0 ≤ C_R`. -/
theorem remainderBoundConst_mono (S : Type*) [Fintype S] {C_R s t : ℝ} (hC : 0 ≤ C_R)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    remainderBoundConst S C_R s ≤ remainderBoundConst S C_R t := by
  have h2m := secondVarNormConst_mono S hC hs hst
  have hcm := secondVarComplConst_mono S hC hs hst
  rw [remainderBoundConst_def, remainderBoundConst_def]
  gcongr

/-- Closed-form coefficient `C_A` of `1 / N` in the mean-field accuracy bound, depending only on
`|S|`, `C_R`, `L_R`, and `t`. -/
@[expose] def approxLipConst (S : Type*) [Fintype S] (C_R L_R t : ℝ) : ℝ :=
  t * (Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * driftDiffLipConst S L_R +
    remainderBoundConst S C_R t)

/-- Definitional unfolding of `approxLipConst`. -/
theorem approxLipConst_def (S : Type*) [Fintype S] (C_R L_R t : ℝ) :
    approxLipConst S C_R L_R t =
      t * (Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * driftDiffLipConst S L_R +
        remainderBoundConst S C_R t) := rfl

/-- Nonnegativity of `approxLipConst` when `0 ≤ C_R`, `0 ≤ L_R`, and `0 ≤ t`. -/
theorem approxLipConst_nonneg (S : Type*) [Fintype S] {C_R L_R t : ℝ}
    (hC : 0 ≤ C_R) (hL : 0 ≤ L_R) (ht : 0 ≤ t) :
    0 ≤ approxLipConst S C_R L_R t := by
  have hd := driftDiffLipConst_nonneg S hL
  have hr := remainderBoundConst_nonneg S hC ht
  rw [approxLipConst_def]; positivity

/-- Closed-form coefficient of `√(K_R / N)` in `approximation_accuracy_general` when `P_R` has
interior breakpoints not aligned with the uniform `1 / N` grid. -/
@[expose] def approxJumpConst (S : Type*) [Fintype S] (C_R t : ℝ) : ℝ :=
  t * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * driftDiffJumpConst S C_R

/-- Definitional unfolding of `approxJumpConst`. -/
theorem approxJumpConst_def (S : Type*) [Fintype S] (C_R t : ℝ) :
    approxJumpConst S C_R t =
      t * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * driftDiffJumpConst S C_R := rfl

/-- Nonnegativity of `approxJumpConst` when `0 ≤ C_R` and `0 ≤ t`. -/
theorem approxJumpConst_nonneg (S : Type*) [Fintype S] {C_R t : ℝ}
    (hC : 0 ≤ C_R) (ht : 0 ≤ t) :
    0 ≤ approxJumpConst S C_R t := by
  have hd := driftDiffJumpConst_nonneg S hC
  rw [approxJumpConst_def]; positivity

/-- Closed-form coefficient `C_B` of `‖|G - G^N‖|` in the mean-field accuracy bound. -/
@[expose] def approxGraphonConst (S : Type*) [Fintype S] (K_R : ℕ) (C_R L_R t : ℝ) : ℝ :=
  t * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * driftDiffGraphonConst S K_R C_R L_R

/-- Definitional unfolding of `approxGraphonConst`. -/
theorem approxGraphonConst_def (S : Type*) [Fintype S] (K_R : ℕ) (C_R L_R t : ℝ) :
    approxGraphonConst S K_R C_R L_R t =
      t * Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) *
        driftDiffGraphonConst S K_R C_R L_R := rfl

/-- Nonnegativity of `approxGraphonConst` when `0 ≤ C_R`, `0 ≤ L_R`, and `0 ≤ t`. -/
theorem approxGraphonConst_nonneg (S : Type*) [Fintype S] (K_R : ℕ) {C_R L_R t : ℝ}
    (hC : 0 ≤ C_R) (hL : 0 ≤ L_R) (ht : 0 ≤ t) :
    0 ≤ approxGraphonConst S K_R C_R L_R t := by
  have hd := driftDiffGraphonConst_nonneg S K_R hC hL
  rw [approxGraphonConst_def]; positivity

private lemma approxGraphonConst_nonneg_of_rates {S : Type*} [Fintype S] {K_R : ℕ}
    {P_R : IocPartition K_R} {C_R L_R : ℝ} {rUni : ℝ → S → S → ℝ}
    {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ approxGraphonConst S K_R C_R L_R t := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · have hc : (Fintype.card S : ℝ) = 0 := by simp [Fintype.card_eq_zero]
    rw [approxGraphonConst_def, driftDiffGraphonConst_def, hc]; simp
  · rw [isPiecewiseLipschitzRates_iff] at hR
    have hL : 0 ≤ L_R := ((isPiecewiseLipschitz1D_def _ _ _).mp (hR.2.2.2.2.1 s₀ s₀)).1
    exact approxGraphonConst_nonneg S K_R hR.1 hL ht

/-! ### 3. Main Accuracy Theorem -/

private lemma hasNonnegOffDiag_sampleJumpRate {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ} (hNN : IsNonnegRates rUni rPair)
    {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, 0 ≤ GN k l) :
    ProbabilityTheory.HasNonnegOffDiag
      (particleJumpRate (sampleUniRates rUni N) (samplePairRates rPair N) GN) := by
  rw [isNonnegRates_iff] at hNN
  exact hasNonnegOffDiag_particleJumpRate
    (fun k s s' hne ↦ by rw [sampleUniRates_apply]; exact hNN.1 s s' hne _ (gridPoint_mem_Ioc k))
    (fun k l s s' sl hne ↦ by
      rw [samplePairRates_apply]
      exact hNN.2 s s' sl hne _ (gridPoint_mem_Ioc k) _ (gridPoint_mem_Ioc l))
    hGN

private lemma norm_expectedParticleStateL2_sub_graphonODE_le_of_drift_bound {S : Type*} [Fintype S]
    [DecidableEq S] {N : ℕ} (hN : 0 < N) {C_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsBoundedRates C_R rUni rPair) (hNN : IsNonnegRates rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, 0 ≤ GN k l ∧ GN k l ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) {D : ℝ}
    (hD : ∀ σ : Fin N → S,
      ‖graphonDrift rUni rPair G (configStepL2 σ) -
          discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN
            (configIndicator σ)‖ ≤ D) :
    ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      t * (Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * D +
        remainderBoundConst S C_R t / (N : ℝ)) := by
  have hC : 0 ≤ C_R := ((isBoundedRates_iff C_R rUni rPair).mp hR).1
  have hGN_abs : ∀ k l, |GN k l| ≤ 1 := fun k l ↦
    abs_le.mpr ⟨by linarith [(hGN k l).1], (hGN k l).2⟩
  have hq := hasNonnegOffDiag_sampleJumpRate hNN fun k l ↦ (hGN k l).1
  let M : ℝ := Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * D +
    remainderBoundConst S C_R t / (N : ℝ)
  have hnu_bound : ∀ τ ∈ Set.Ioc 0 t,
      ‖nuDeriv rUni rPair G (sampleUniRates rUni N) (samplePairRates rPair N) GN t τ σ₀‖ ≤ M := by
    intro τ hτ
    rw [nuDeriv_def]
    refine norm_particleExpectation_le hq hτ.1.le σ₀ _ fun σ ↦ ?_
    have htτ : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
    have h1 : ‖-(fderiv ℝ (graphonODE rUni rPair G (t - τ)) (configStepL2 σ)
        (graphonDrift rUni rPair G (configStepL2 σ) -
          discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN
            (configIndicator σ)))‖ ≤
        Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * D := by
      rw [norm_neg]
      have hfd := norm_fderiv_graphonODE_le_of_isStateDensityProfile hR hNN hG
        (isStateDensityProfile_configStepL2 hN σ) htτ
      have hexp : Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * (t - τ)) ≤
          Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hτ.1]) (by positivity))
      calc ‖fderiv ℝ (graphonODE rUni rPair G (t - τ)) (configStepL2 σ) _‖
          ≤ ‖fderiv ℝ (graphonODE rUni rPair G (t - τ)) (configStepL2 σ)‖ *
              ‖graphonDrift rUni rPair G (configStepL2 σ) -
                discreteDriftL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN
                  (configIndicator σ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.exp (3 * C_R * (Fintype.card S : ℝ) ^ 2 * t) * D :=
            mul_le_mul (hfd.trans hexp) (hD σ) (norm_nonneg _) (Real.exp_pos _).le
    have h2 : ‖summedTaylorRemainder (sampleUniRates rUni N) (samplePairRates rPair N) GN
        (graphonODE rUni rPair G (t - τ)) (configIndicator σ)‖ ≤
        remainderBoundConst S C_R t / (N : ℝ) :=
      (norm_summedTaylorRemainder_graphonODE_le hR hNN hG hN hGN_abs σ htτ).trans
        (div_le_div_of_nonneg_right
          (remainderBoundConst_mono S hC htτ (by linarith [hτ.1])) (Nat.cast_nonneg N))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [expectedParticleStateL2_sub_graphonODE_eq_integral hN rUni rPair G
    (sampleUniRates rUni N) (samplePairRates rPair N) GN ht σ₀]
  have hint := intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall hnu_bound) (intervalIntegrable_const (μ := MeasureTheory.volume))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hint

/-- **General mean-field accuracy bound**: for arbitrary `K_R`-breakpoint piecewise Lipschitz
continuum rates, any weight graphon `G`, any `[0, 1]`-valued interaction matrix `GN`, `0 < N`, and
`t ≥ 0`, `‖E[X^{G^N}(t) | X(0) = σ₀] - Φ(t, X(0))‖ ≤ C_A / N + C_J √(K_R / N) + C_B ‖|G - G^N‖|`. -/
theorem approximation_accuracy_general {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {N : ℕ} (hN : 0 < N) {GN : Matrix (Fin N) (Fin N) ℝ}
    (hGN : ∀ k l, 0 ≤ GN k l ∧ GN k l ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      approxLipConst S C_R L_R t / (N : ℝ) +
        approxJumpConst S C_R t * Real.sqrt ((K_R : ℝ) / (N : ℝ)) +
        approxGraphonConst S K_R C_R L_R t *
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) := by
  rcases isEmpty_or_nonempty S with hS | ⟨_⟩
  · have hc : (Fintype.card S : ℝ) = 0 := by simp [Fintype.card_eq_zero]
    have h0 : expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀) = 0 := by
      ext s : 1; exact (hS.false s).elim
    rw [h0, norm_zero, approxLipConst_def, approxJumpConst_def, approxGraphonConst_def,
      driftDiffLipConst_def, driftDiffJumpConst_def, driftDiffGraphonConst_def,
      remainderBoundConst_def, hc]; simp
  · have hRb := hR.isBoundedRates
    have hR' := (isPiecewiseLipschitzRates_iff P_R C_R L_R rUni rPair).mp hR
    have hNN : IsNonnegRates rUni rPair := hR'.2.1
    have hGN_abs : ∀ k l, |GN k l| ≤ 1 := fun k l ↦
      abs_le.mpr ⟨by linarith [(hGN k l).1], (hGN k l).2⟩
    refine (norm_expectedParticleStateL2_sub_graphonODE_le_of_drift_bound hN hRb hNN hG hGN ht σ₀
      (fun σ ↦ norm_graphonDrift_sub_discreteDriftL2_config_le hR hG.isBoundedKernelOnIoc hN
        hGN_abs σ)).trans_eq ?_
    rw [approxLipConst_def, approxJumpConst_def, approxGraphonConst_def]; ring

/-- **Grid-aligned mean-field accuracy bound**: when `IsGridAlignedPartition P_R N` holds, the
`√(K_R / N)` jump term vanishes and the error is at most
`approxLipConst S C_R L_R t / N + approxGraphonConst S K_R C_R L_R t * ‖|G - G^N‖|`. -/
theorem approximation_accuracy_of_gridAligned {S : Type*} [Fintype S] [DecidableEq S]
    {K_R : ℕ} {P_R : IocPartition K_R} {C_R L_R : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {N : ℕ} (hN : 0 < N) (halign : IsGridAlignedPartition P_R N)
    {GN : Matrix (Fin N) (Fin N) ℝ} (hGN : ∀ k l, 0 ≤ GN k l ∧ GN k l ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      approxLipConst S C_R L_R t / (N : ℝ) +
        approxGraphonConst S K_R C_R L_R t *
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) := by
  rcases isEmpty_or_nonempty S with hS | ⟨_⟩
  · have hc : (Fintype.card S : ℝ) = 0 := by simp [Fintype.card_eq_zero]
    have h0 : expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀) = 0 := by
      ext s : 1; exact (hS.false s).elim
    rw [h0, norm_zero, approxLipConst_def, approxGraphonConst_def, driftDiffLipConst_def,
      driftDiffGraphonConst_def, remainderBoundConst_def, hc]; simp
  · have hRb := hR.isBoundedRates
    have hR' := (isPiecewiseLipschitzRates_iff P_R C_R L_R rUni rPair).mp hR
    have hNN : IsNonnegRates rUni rPair := hR'.2.1
    have hGN_abs : ∀ k l, |GN k l| ≤ 1 := fun k l ↦
      abs_le.mpr ⟨by linarith [(hGN k l).1], (hGN k l).2⟩
    refine (norm_expectedParticleStateL2_sub_graphonODE_le_of_drift_bound hN hRb hNN hG hGN ht σ₀
      (fun σ ↦ norm_graphonDrift_sub_discreteDriftL2_config_le_of_gridAligned hR
        hG.isBoundedKernelOnIoc hN halign hGN_abs σ)).trans_eq ?_
    rw [approxLipConst_def, approxGraphonConst_def]; ring

/-- **Mean-field accuracy bound for globally Lipschitz rates**: on `trivialIocPartition`
(`K_R = 0`), for any weight graphon `G`, any `[0, 1]`-valued matrix `GN`, `0 < N`, and `t ≥ 0`,
`‖E[X^{G^N}(t) | X(0) = σ₀] - Φ(t, X(0))‖ ≤ C_A / N + C_B ‖|G - G^N‖|`. -/
theorem approximation_accuracy {S : Type*} [Fintype S] [DecidableEq S]
    {C_R L_R : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates trivialIocPartition C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    {N : ℕ} (hN : 0 < N) {GN : Matrix (Fin N) (Fin N) ℝ}
    (hGN : ∀ k l, 0 ≤ GN k l ∧ GN k l ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) GN t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      approxLipConst S C_R L_R t / (N : ℝ) +
        approxGraphonConst S 0 C_R L_R t *
          kernelL2OpNorm (fun u v ↦ G u v - matrixStepKernel GN u v) :=
  approximation_accuracy_of_gridAligned hR hG hN
    (isGridAlignedPartition_trivialIocPartition N) hGN ht σ₀

/-! ### 4. Corollaries 1 and 2 (`\label{corollary:het_approx_results}`, `graphon_results`) -/

private lemma detSampleMatrix_mem_Icc {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (N : ℕ)
    (k l : Fin N) : 0 ≤ detSampleMatrix G N k l ∧ detSampleMatrix G N k l ≤ 1 := by
  rw [detSampleMatrix_apply]
  exact ((isWeightGraphon_def G).mp hG).2 _ (gridPoint_mem_Ioc k) _ (gridPoint_mem_Ioc l)

/-- **General deterministic discretization accuracy bound**: deterministic graphon discretization
`GN = detSampleMatrix G N` on arbitrary piecewise Lipschitz partitions `P_R` and `P_G`, valid for
every `0 < N`. -/
theorem corollary_het_approx_results_general {S : Type*} [Fintype S] [DecidableEq S]
    {K_R K_G : ℕ} {P_R : IocPartition K_R} {P_G : IocPartition K_G} {C_R L_R L_G : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (hLip : IsPiecewiseLipschitzOn P_G L_G G)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
          (detSampleMatrix G N) t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      approxLipConst S C_R L_R t / (N : ℝ) +
        approxJumpConst S C_R t * Real.sqrt ((K_R : ℝ) / (N : ℝ)) +
        approxGraphonConst S K_R C_R L_R t *
          (2 * L_G / (N : ℝ) + 2 * Real.sqrt 2 * Real.sqrt ((K_G : ℝ) / (N : ℝ))) := by
  have h1 := approximation_accuracy_general hR hG hN (detSampleMatrix_mem_Icc hG N) ht σ₀
  have hIcc := ((isWeightGraphon_def G).mp hG).2
  have h2 := kernelL2OpNorm_sub_detSampleKernel_le hLip zero_le_one
    (fun u hu v hv ↦ abs_le.mpr ⟨by linarith [(hIcc u hu v hv).1], (hIcc u hu v hv).2⟩) hN
  rw [detSampleKernel_def] at h2
  have hB : 0 ≤ approxGraphonConst S K_R C_R L_R t := approxGraphonConst_nonneg_of_rates hR ht
  have h2' := mul_le_mul_of_nonneg_left h2 hB
  linarith [mul_one (2 * Real.sqrt 2)]

/-- **Sharp `2 * K_G ≤ N` deterministic discretization accuracy bound**: deterministic
discretization combining `approximation_accuracy_general` with the sharp `O(1/N + √(K_G/N))`
graphon discretization bound `kernelL2OpNorm_sub_detSampleKernel_le_of_isWeightGraphon`. -/
theorem corollary_het_approx_results_of_two_mul_le {S : Type*} [Fintype S] [DecidableEq S]
    {K_R K_G : ℕ} {P_R : IocPartition K_R} {P_G : IocPartition K_G} {C_R L_R L_G : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (hLip : IsPiecewiseLipschitzOn P_G L_G G)
    {N : ℕ} (hN : 0 < N) (hKN : 2 * K_G ≤ N) {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
          (detSampleMatrix G N) t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      approxLipConst S C_R L_R t / (N : ℝ) +
        approxJumpConst S C_R t * Real.sqrt ((K_R : ℝ) / (N : ℝ)) +
        approxGraphonConst S K_R C_R L_R t *
          (2 * Real.sqrt ((L_G ^ 2 - (K_G : ℝ) ^ 2) / (N : ℝ) ^ 2 + (K_G : ℝ) / (N : ℝ))) := by
  have h1 := approximation_accuracy_general hR hG hN (detSampleMatrix_mem_Icc hG N) ht σ₀
  have h2 := kernelL2OpNorm_sub_detSampleKernel_le_of_isWeightGraphon hG hLip hN hKN
  rw [detSampleKernel_def] at h2
  have hB : 0 ≤ approxGraphonConst S K_R C_R L_R t := approxGraphonConst_nonneg_of_rates hR ht
  have h2' := mul_le_mul_of_nonneg_left h2 hB
  linarith

/-- **Grid-aligned deterministic discretization accuracy bound**: when both `P_R` and `P_G` are
aligned with the `1 / N` grid, deterministic graphon sampling achieves exact `O(1 / N)` accuracy
`(approxLipConst S C_R L_R t + 2 * approxGraphonConst S K_R C_R L_R t * L_G) / N`. -/
theorem corollary_het_approx_results_of_gridAligned {S : Type*} [Fintype S] [DecidableEq S]
    {K_R K_G : ℕ} {P_R : IocPartition K_R} {P_G : IocPartition K_G} {C_R L_R L_G : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (hLip : IsPiecewiseLipschitzOn P_G L_G G)
    {N : ℕ} (hN : 0 < N) (halignR : IsGridAlignedPartition P_R N)
    (halignG : IsGridAlignedPartition P_G N) {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
          (detSampleMatrix G N) t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      (approxLipConst S C_R L_R t + 2 * approxGraphonConst S K_R C_R L_R t * L_G) / (N : ℝ) := by
  have h1 := approximation_accuracy_of_gridAligned hR hG hN halignR
    (detSampleMatrix_mem_Icc hG N) ht σ₀
  have h2 := kernelL2OpNorm_sub_detSampleKernel_le_of_gridAligned hLip hN halignG
  rw [detSampleKernel_def] at h2
  have hB : 0 ≤ approxGraphonConst S K_R C_R L_R t := approxGraphonConst_nonneg_of_rates hR ht
  have h2' := mul_le_mul_of_nonneg_left h2 hB
  calc ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
            (detSampleMatrix G N) t σ₀ -
          graphonODE rUni rPair G t (configStepL2 σ₀)‖
      ≤ approxLipConst S C_R L_R t / (N : ℝ) +
          approxGraphonConst S K_R C_R L_R t * (2 * L_G / (N : ℝ)) := by linarith
    _ = (approxLipConst S C_R L_R t + 2 * approxGraphonConst S K_R C_R L_R t * L_G) / (N : ℝ) := by
        ring

/-- **Deterministic discretization accuracy bound for globally Lipschitz data**: for globally
Lipschitz rates and weight graphon on `trivialIocPartition`, deterministic graphon discretization
achieves exact `O(1 / N)` accuracy `(C_A + 2 * C_B * L_G) / N` for every `0 < N`. -/
theorem corollary_het_approx_results {S : Type*} [Fintype S] [DecidableEq S]
    {C_R L_R L_G : ℝ} {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates trivialIocPartition C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G)
    (hLip : IsPiecewiseLipschitzOn trivialIocPartition L_G G)
    {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N)
          (detSampleMatrix G N) t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
      (approxLipConst S C_R L_R t + 2 * approxGraphonConst S 0 C_R L_R t * L_G) / (N : ℝ) :=
  corollary_het_approx_results_of_gridAligned hR hG hLip hN
    (isGridAlignedPartition_trivialIocPartition N)
    (isGridAlignedPartition_trivialIocPartition N) ht σ₀

private lemma stochasticGraphSample_mem_Icc {G : ℝ → ℝ → ℝ} {N : ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {A : Ω₀ → Matrix (Fin N) (Fin N) ℝ} {P : Measure Ω₀}
    (hSample : IsStochasticGraphSample G N A P) (ω : Ω₀) (k l : Fin N) :
    0 ≤ A ω k l ∧ A ω k l ≤ 1 := by
  rcases (isStochasticGraphSample_iff G N A P).mp hSample with ⟨hsym, _, hdiag, hbin, _, _⟩
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · rcases hbin ω ⟨(k, l), hkl⟩ with h | h <;> simp [h]
  · exact hdiag ω k
  · have hkl' : A ω k l = A ω l k := (hsym ω k l).symm
    rcases hbin ω ⟨(l, k), hlk⟩ with h | h <;> simp [hkl', h]

/-- **General stochastic graph-sampling accuracy bound**: for a stochastic graph sample `A` of a
symmetric piecewise Lipschitz `[0, 1]`-valued graphon `G` with `IsLargeEnoughN`, with probability
at least `1 - 2 / N` the mean-field error is bounded by
`C_A / N + C_J √(K_R / N) + C_B ψ_G(N)`. -/
theorem corollary_graphon_results_general {S : Type*} [Fintype S] [DecidableEq S]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P_prob : Measure Ω₀} [IsProbabilityMeasure P_prob]
    {K_R K_G : ℕ} {P_R : IocPartition K_R} {P_G : IocPartition K_G} {C_R L_R L_G : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P_G L_G G)
    {N : ℕ} (hLarge : IsLargeEnoughN P_G L_G G (2 / (N : ℝ)) N)
    {A : Ω₀ → Matrix (Fin N) (Fin N) ℝ} (hSample : IsStochasticGraphSample G N A P_prob)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    1 - 2 / (N : ℝ) ≤
      P_prob.real {ω |
        ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) (A ω) t σ₀ -
            graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
          approxLipConst S C_R L_R t / (N : ℝ) +
            approxJumpConst S C_R t * Real.sqrt ((K_R : ℝ) / (N : ℝ)) +
            approxGraphonConst S K_R C_R L_R t * graphonPsiHighProb K_G L_G N} := by
  have hN : 0 < N := ((isLargeEnoughN_def P_G L_G G (2 / (N : ℝ)) N).mp hLarge).1
  have hprob := one_sub_two_div_le_measureReal_kernelL2OpNorm_le_graphonPsiHighProb
    hG hSymm hLip hLarge hSample
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hacc :=
    approximation_accuracy_general hR hG hN (stochasticGraphSample_mem_Icc hSample ω) ht σ₀
  have hB : 0 ≤ approxGraphonConst S K_R C_R L_R t := approxGraphonConst_nonneg_of_rates hR ht
  have hmul := mul_le_mul_of_nonneg_left hω hB
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- **Grid-aligned stochastic graph-sampling accuracy bound**: when `P_R` is aligned with the
`1 / N` grid, with probability at least `1 - 2 / N` the mean-field error satisfies
`‖E[X^{A(ω)}(t)] - Φ(t, X(0))‖ ≤ C_A / N + C_B ψ_G(N)`. -/
theorem corollary_graphon_results_of_gridAligned {S : Type*} [Fintype S] [DecidableEq S]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P_prob : Measure Ω₀} [IsProbabilityMeasure P_prob]
    {K_R K_G : ℕ} {P_R : IocPartition K_R} {P_G : IocPartition K_G} {C_R L_R L_G : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates P_R C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P_G L_G G)
    {N : ℕ} (hLarge : IsLargeEnoughN P_G L_G G (2 / (N : ℝ)) N)
    (halignR : IsGridAlignedPartition P_R N)
    {A : Ω₀ → Matrix (Fin N) (Fin N) ℝ} (hSample : IsStochasticGraphSample G N A P_prob)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    1 - 2 / (N : ℝ) ≤
      P_prob.real {ω |
        ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) (A ω) t σ₀ -
            graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
          approxLipConst S C_R L_R t / (N : ℝ) +
            approxGraphonConst S K_R C_R L_R t * graphonPsiHighProb K_G L_G N} := by
  have hN : 0 < N := ((isLargeEnoughN_def P_G L_G G (2 / (N : ℝ)) N).mp hLarge).1
  have hprob := one_sub_two_div_le_measureReal_kernelL2OpNorm_le_graphonPsiHighProb
    hG hSymm hLip hLarge hSample
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hacc := approximation_accuracy_of_gridAligned hR hG hN halignR
    (stochasticGraphSample_mem_Icc hSample ω) ht σ₀
  have hB : 0 ≤ approxGraphonConst S K_R C_R L_R t := approxGraphonConst_nonneg_of_rates hR ht
  have hmul := mul_le_mul_of_nonneg_left hω hB
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- **Stochastic graph-sampling accuracy bound for globally Lipschitz rates**: on
`trivialIocPartition` (`K_R = 0`), for a stochastic graph sample `A` of a symmetric piecewise
Lipschitz graphon `G` under `IsLargeEnoughN`, with probability at least `1 - 2 / N`,
`‖E[X^{A(ω)}(t)] - Φ(t, X(0))‖ ≤ C_A / N + C_B ψ_G(N)`. -/
theorem corollary_graphon_results {S : Type*} [Fintype S] [DecidableEq S]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P_prob : Measure Ω₀} [IsProbabilityMeasure P_prob]
    {K_G : ℕ} {P_G : IocPartition K_G} {C_R L_R L_G : ℝ}
    {rUni : ℝ → S → S → ℝ} {rPair : ℝ → ℝ → S → S → S → ℝ}
    (hR : IsPiecewiseLipschitzRates trivialIocPartition C_R L_R rUni rPair)
    {G : ℝ → ℝ → ℝ} (hG : IsWeightGraphon G) (hSymm : IsSymmKernelOnIoc G)
    (hLip : IsPiecewiseLipschitzOn P_G L_G G)
    {N : ℕ} (hLarge : IsLargeEnoughN P_G L_G G (2 / (N : ℝ)) N)
    {A : Ω₀ → Matrix (Fin N) (Fin N) ℝ} (hSample : IsStochasticGraphSample G N A P_prob)
    {t : ℝ} (ht : 0 ≤ t) (σ₀ : Fin N → S) :
    1 - 2 / (N : ℝ) ≤
      P_prob.real {ω |
        ‖expectedParticleStateL2 (sampleUniRates rUni N) (samplePairRates rPair N) (A ω) t σ₀ -
            graphonODE rUni rPair G t (configStepL2 σ₀)‖ ≤
          approxLipConst S C_R L_R t / (N : ℝ) +
            approxGraphonConst S 0 C_R L_R t * graphonPsiHighProb K_G L_G N} :=
  corollary_graphon_results_of_gridAligned hR hG hSymm hLip hLarge
    (isGridAlignedPartition_trivialIocPartition N) hSample ht σ₀

/-! ### 5. Marginal Particle-Probability Cell Projection Bounds -/

private lemma cell_integral_sq_sub_le {N : ℕ} (hN : 0 < N) (v : Fin N → ℝ) (f : UnitIocL2) :
    (N : ℝ)⁻¹ * ∑ k : Fin N,
        (v k - (N : ℝ) * ∫ u in iocCell N k, f u ∂unitIocMeasure) ^ 2 ≤
      ‖vecStepL2 v - f‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let g : UnitIocL2 := vecStepL2 v - f
  have hcell (k : Fin N) :
      (N : ℝ)⁻¹ * (v k - (N : ℝ) * ∫ u in iocCell N k, f u ∂unitIocMeasure) ^ 2 ≤
        ∫ u in iocCell N k, (g u) ^ 2 ∂unitIocMeasure := by
    have hv_int : (N : ℝ) * ∫ u in iocCell N k, vecStepL2 v u ∂unitIocMeasure = v k := by
      have hae : (fun u ↦ (vecStepL2 v : ℝ → ℝ) u) =ᵐ[unitIocMeasure.restrict (iocCell N k)]
          fun _ ↦ v k := by
        filter_upwards [ae_restrict_of_ae (coeFn_vecStepL2 v),
          ae_restrict_mem (measurableSet_iocCell N k)] with u h1 h2
        rw [h1, vecStepFun_apply_of_mem v h2]
      rw [integral_congr_ae hae, setIntegral_const, measureReal_iocCell, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    have hdiff : v k - (N : ℝ) * ∫ u in iocCell N k, f u ∂unitIocMeasure =
        (N : ℝ) * ∫ u in iocCell N k, g u ∂unitIocMeasure := by
      have hg_ae : (fun u ↦ (g : ℝ → ℝ) u) =ᵐ[unitIocMeasure] fun u ↦ vecStepL2 v u - f u :=
        (Lp.coeFn_sub (vecStepL2 v) f).mono fun u hu ↦ by simp only [g, hu, Pi.sub_apply]
      rw [← hv_int, ← mul_sub, ← integral_sub (integrable_unitIocL2 _).integrableOn
        (integrable_unitIocL2 _).integrableOn, integral_congr_ae (ae_restrict_of_ae hg_ae)]
    let indFun : ℝ → ℝ := (iocCell N k).indicator (fun _ ↦ (1 : ℝ))
    have hind_meas : AEStronglyMeasurable indFun unitIocMeasure :=
      (measurable_const.indicator (measurableSet_iocCell N k)).aestronglyMeasurable
    have hind_bdd : ∀ᵐ u ∂unitIocMeasure, ‖indFun u‖ ≤ (1 : ℝ) :=
      Filter.Eventually.of_forall fun u ↦ by
        dsimp [indFun]; by_cases hu : u ∈ iocCell N k <;> simp [hu]
    let indL2 : UnitIocL2 := toUnitIocL2 indFun hind_meas 1 hind_bdd
    have hind_sq : ‖indL2‖ ^ 2 = (N : ℝ)⁻¹ := by
      rw [norm_sq_unitIocL2]
      have hae : (fun u ↦ (indL2 u) ^ 2) =ᵐ[unitIocMeasure] indFun := by
        filter_upwards [coeFn_toUnitIocL2 indFun hind_meas 1 hind_bdd] with u hu
        dsimp [indFun] at hu ⊢; rw [hu]
        by_cases hu' : u ∈ iocCell N k <;> simp [hu']
      rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) (measurableSet_iocCell N k),
        measureReal_iocCell, smul_eq_mul, mul_one]
    let gk : UnitIocL2 := cellProjUnitCLM N k g
    have hgk_sq : ‖gk‖ ^ 2 = ∫ u in iocCell N k, (g u) ^ 2 ∂unitIocMeasure := by
      rw [norm_sq_unitIocL2, ← integral_indicator (measurableSet_iocCell N k)]
      refine integral_congr_ae ((coeFn_cellProjUnitCLM N k g).mono fun u hu ↦ ?_)
      change (gk u) ^ 2 = _; rw [hu]
      by_cases hu' : u ∈ iocCell N k <;> simp [hu']
    have hint_eq : ∫ u in iocCell N k, g u ∂unitIocMeasure = inner ℝ indL2 gk := by
      rw [inner_unitIocL2, ← integral_indicator (measurableSet_iocCell N k)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_toUnitIocL2 indFun hind_meas 1 hind_bdd,
        coeFn_cellProjUnitCLM N k g] with u hind hgk
      change (iocCell N k).indicator g u = indL2 u * gk u
      rw [hind, hgk]; dsimp [indFun]
      by_cases hu' : u ∈ iocCell N k <;> simp [hu']
    have hcs : (∫ u in iocCell N k, g u ∂unitIocMeasure) ^ 2 ≤
        (N : ℝ)⁻¹ * ∫ u in iocCell N k, (g u) ^ 2 ∂unitIocMeasure := by
      rw [hint_eq, ← hind_sq, ← hgk_sq, ← mul_pow, ← sq_abs (inner ℝ indL2 gk)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm indL2 gk) 2
    rw [hdiff, mul_pow, show (N : ℝ)⁻¹ * ((N : ℝ) ^ 2 *
        (∫ u in iocCell N k, g u ∂unitIocMeasure) ^ 2) =
        (N : ℝ) * (∫ u in iocCell N k, g u ∂unitIocMeasure) ^ 2 by field_simp [hNpos.ne']]
    exact (mul_le_mul_of_nonneg_left hcs hNpos.le).trans_eq (by field_simp [hNpos.ne'])
  calc (N : ℝ)⁻¹ * ∑ k : Fin N, (v k - (N : ℝ) * ∫ u in iocCell N k, f u ∂unitIocMeasure) ^ 2
      = ∑ k : Fin N, (N : ℝ)⁻¹ *
          (v k - (N : ℝ) * ∫ u in iocCell N k, f u ∂unitIocMeasure) ^ 2 := Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin N, ∫ u in iocCell N k, (g u) ^ 2 ∂unitIocMeasure :=
        Finset.sum_le_sum fun k _ ↦ hcell k
    _ = ∫ u in ⋃ k : Fin N, iocCell N k, (g u) ^ 2 ∂unitIocMeasure := by
        rw [integral_iUnion_fintype (fun k ↦ measurableSet_iocCell N k)
          (fun _ _ h ↦ disjoint_iocCell h) (fun _ ↦ ((Lp.memLp g).integrable_sq).integrableOn)]
    _ = ‖g‖ ^ 2 := by
        rw [iUnion_iocCell hN, Measure.restrict_eq_self_of_ae_mem ae_mem_Ioc_unitIocMeasure,
          norm_sq_unitIocL2]

/-- Pointwise marginal particle-probability projection bound: for `0 < N`, `k : Fin N`, and
`s : S`, the difference between `P(S_k(t) = s)` and the `k`-th cell average of `graphonODE` is at
most `√N * ‖E[X^{G^N}(t) | X(0) = σ₀] - Φ(t, X(0))‖`. -/
theorem abs_particleProb_sub_cellAvg_le {S : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (hN : 0 < N) (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ)
    (G : ℝ → ℝ → ℝ) (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (σ₀ : Fin N → S) (k : Fin N) (s : S) :
    |ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) t
          (fun σ ↦ configIndicator σ k s) σ₀ -
        (N : ℝ) * ∫ u in iocCell N k,
          graphonODE rUni rPair G t (configStepL2 σ₀) s u ∂unitIocMeasure| ≤
      Real.sqrt (N : ℝ) *
        ‖expectedParticleStateL2 rUniN rPairN GN t σ₀ -
          graphonODE rUni rPair G t (configStepL2 σ₀)‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p : Fin N → ℝ := fun k' ↦
    ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) t
      (fun σ ↦ configIndicator σ k' s) σ₀
  let φ := graphonODE rUni rPair G t (configStepL2 σ₀)
  have hcell := cell_integral_sq_sub_le hN p (φ s)
  have hsingle : (N : ℝ)⁻¹ * (p k - (N : ℝ) * ∫ u in iocCell N k, φ s u ∂unitIocMeasure) ^ 2 ≤
      ‖vecStepL2 p - φ s‖ ^ 2 := by
    refine le_trans ?_ hcell
    rw [Finset.mul_sum]
    exact Finset.single_le_sum (f := fun k' ↦
        (N : ℝ)⁻¹ * (p k' - (N : ℝ) * ∫ u in iocCell N k', φ s u ∂unitIocMeasure) ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ k)
  have hcoord : ‖vecStepL2 p - φ s‖ ≤
      ‖expectedParticleStateL2 rUniN rPairN GN t σ₀ - φ‖ := by
    have heq : vecStepL2 p = expectedParticleStateL2 rUniN rPairN GN t σ₀ s := by
      rw [expectedParticleStateL2_eq_stateStepL2, stateStepL2_apply]
    rw [heq]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum
      (f := fun s' ↦ ‖(expectedParticleStateL2 rUniN rPairN GN t σ₀ - φ) s'‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ s)
  have hsq : (p k - (N : ℝ) * ∫ u in iocCell N k, φ s u ∂unitIocMeasure) ^ 2 ≤
      (Real.sqrt (N : ℝ) * ‖expectedParticleStateL2 rUniN rPairN GN t σ₀ - φ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hNpos.le]
    have h1 := mul_le_mul_of_nonneg_left hsingle hNpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hcoord 2) hNpos.le)
  exact le_of_sq_le_sq (by simpa only [sq_abs] using hsq)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Mean-square particle-probability cell-average bound:
`√((1 / N) ∑_{s, k} (P(S_k(t) = s) - N ∫_{I_k} φ_{u,s}(t) du)²) ≤ ‖E[X^{G^N}(t)] - Φ(t, X(0))‖`. -/
theorem sqrt_mean_sq_particleProb_sub_cellAvg_le {S : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (hN : 0 < N) (rUni : ℝ → S → S → ℝ) (rPair : ℝ → ℝ → S → S → S → ℝ)
    (G : ℝ → ℝ → ℝ) (rUniN : Fin N → S → S → ℝ) (rPairN : Fin N → Fin N → S → S → S → ℝ)
    (GN : Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (σ₀ : Fin N → S) :
    Real.sqrt ((N : ℝ)⁻¹ * ∑ s : S, ∑ k : Fin N,
        (ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) t
            (fun σ ↦ configIndicator σ k s) σ₀ -
          (N : ℝ) * ∫ u in iocCell N k,
            graphonODE rUni rPair G t (configStepL2 σ₀) s u ∂unitIocMeasure) ^ 2) ≤
      ‖expectedParticleStateL2 rUniN rPairN GN t σ₀ -
        graphonODE rUni rPair G t (configStepL2 σ₀)‖ := by
  let φ := graphonODE rUni rPair G t (configStepL2 σ₀)
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (norm_nonneg _))
  rw [Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have heq : expectedParticleStateL2 rUniN rPairN GN t σ₀ s =
      vecStepL2 (fun k ↦ ProbabilityTheory.jumpSemigroup (particleJumpRate rUniN rPairN GN) t
        (fun σ ↦ configIndicator σ k s) σ₀) := by
    rw [expectedParticleStateL2_eq_stateStepL2, stateStepL2_apply]
  rw [PiLp.sub_apply, heq]
  exact cell_integral_sq_sub_le hN _ (φ s)

end Papers.arxiv_2405_08623
