/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24154.AlgorithmSetup
public import Papers.arxiv_2410_24154.MoreauEnvelope

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Moreau-Envelope Convergence Analysis of `iZoSGA`

Formalizes the main nonconvex nonsmooth Moreau-envelope convergence theorem
(`\label{thm: convergence analysis}`, `\eqref{eqn: returning point Moreau gradient}`,
`\eqref{eqn: bound on Moreau envelope}`) of Pougkakiotis, Hashmi, and Kalogerias
(`arXiv:2410.24154v1`) under standard Lean axioms (the inexact oracle and `iZoSGA` trajectory
setup live in `AlgorithmSetup.lean`, and the complexity remark `\label{remark: complexity}` and
Section IV Łojasiewicz error propagation live in `ErrorPropagation.lean`):

1. **Convergence-rate constants and regularity**: `izosgaC2`, `avgExpectedOracleErr`,
   `izosgaC1BarSharp`, `izosgaC1Bar`, `izosgaTunedStepsize`, Lipschitz continuity of
   `constrainedProx` and `∇ (constrainedMoreauEnv Θ f ρbar)`, attainment of `twoStageOptVal`,
   global Moreau-envelope lower bound `neg_twoStageOptVal_le_constrainedMoreauEnv`, and existence
   of positive regularity constants `exists_convergence_constants`.
2. **Coordinate-splitting one-step descent and telescoping**: one-step expected Moreau-envelope
   descent combining Lemma 2 (`FirstStageRegularity`), Lemma 3 (`ZerothOrderEstimator`), Theorem 1
   (`FirstStageDifferentiability`), and `MoreauEnvelope`, lifted along the product trajectory
   measure via `TauCeti.measurePreserving_piSplitAt`.
3. **Convergence theorems**: general stepsize bounds `thm_convergence_izosga_general_sharp` and
   `thm_convergence_izosga_general`, tuned stepsize bounds `thm_convergence_izosga_tuned_sharp`
   and `thm_convergence_izosga_tuned` for `ρbar = 2 ρ` and `η = √(Δ_f / (C_2 ρ (T + 1)))`, and
   the self-contained theorem `thm_convergence_izosga`.

## Main declarations

- `izosgaC2`, `avgExpectedOracleErr`, `izosgaC1BarSharp`, `izosgaC1Bar`, `izosgaTunedStepsize`
- `neg_twoStageOptVal_le_constrainedMoreauEnv`, `exists_convergence_constants`
- `thm_convergence_izosga_general_sharp`, `thm_convergence_izosga_general`,
  `thm_convergence_izosga_tuned_sharp`, `thm_convergence_izosga_tuned`,
  `thm_convergence_izosga`

## Source correspondence

- `iZoSGA_TWC.tex:353-448` (`\label{thm: convergence analysis}`,
  `\eqref{eqn: returning point Moreau gradient}`, `\eqref{eqn: bound on Moreau envelope}`,
  Theorem 2): `izosgaC2`, `avgExpectedOracleErr`, `izosgaC1Bar`, `izosgaC1BarSharp`,
  `izosgaTunedStepsize`, `thm_convergence_izosga`, `thm_convergence_izosga_general`,
  `thm_convergence_izosga_tuned`, `thm_convergence_izosga_general_sharp`,
  `thm_convergence_izosga_tuned_sharp`.

## Formalization Notes

Theorem 2 assumes `TwoStageAssumptions` (extending conditions (A3)–(A4) per
`README.md#formalization-notes` §§1–3)
and trajectory integrability of `err(θ_t, ω_t)` so `avgExpectedOracleErr` represents genuine
finite Bochner expectations. Note that the proof body (`iZoSGA_TWC.tex:435`) writes `min_{θ ∈ Θ} f`
as a typographical slip where the statement (`L358, 366`) rightly uses
`min_{θ ∈ Θ} φ(θ) = -max_{θ ∈ Θ} f(θ) = -twoStageOptVal`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal Gradient

namespace Papers.arxiv_2410_24154

/-! ### 1. Convergence Constants, Continuity, and Measure Splitting -/

section ConvergenceConstants

/-- Second-moment upper bound constant `C_2 = 4 B_F^2 L_{H,0}^2 (S^2 + 2 S)` for the two-point
Gaussian zeroth-order compositional gradient estimator. -/
def izosgaC2 (B_F L_H0 : ℝ) (S : ℕ) : ℝ := 4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ))

/-- Unapplied unfolding identity for `izosgaC2`. -/
theorem izosgaC2_def (B_F L_H0 : ℝ) :
    izosgaC2 B_F L_H0 = fun S : ℕ ↦ 4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by
  ext S; rw [izosgaC2]

@[simp, grind =]
theorem izosgaC2_apply (B_F L_H0 : ℝ) (S : ℕ) :
    izosgaC2 B_F L_H0 S = 4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by rw [izosgaC2]

theorem izosgaC2_nonneg (B_F L_H0 : ℝ) (S : ℕ) : 0 ≤ izosgaC2 B_F L_H0 S := by
  rw [izosgaC2_apply]; positivity

/-- Averaged-over-the-iterates expected oracle error
`(1 / (T + 1)) * ∑_{t = 0}^T 𝔼[err(θ_t, ω_t)]` along the `iZoSGA` trajectory. -/
noncomputable def avgExpectedOracleErr {S M_U : ℕ} (T : ℕ) {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (μ η : ℝ) (Θ : Set (ParamSpace S)) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (P : Measure Ξ) (ω : Ξ → Ω)
    (oracle : ParamSpace S → Ω → SignalSpace M_U) (err : ParamSpace S → Ω → ℝ)
    (θ₀ : ParamSpace S) : ℝ :=
  (1 / ((T : ℝ) + 1)) * ∑ t : Fin (T + 1),
    ∫ path, err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1) ∂(pathMeasure P T S)

@[simp, grind =]
theorem avgExpectedOracleErr_apply {S M_U : ℕ} (T : ℕ) {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (μ η : ℝ) (Θ : Set (ParamSpace S)) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (P : Measure Ξ) (ω : Ξ → Ω)
    (oracle : ParamSpace S → Ω → SignalSpace M_U) (err : ParamSpace S → Ω → ℝ)
    (θ₀ : ParamSpace S) :
    avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀ =
      (1 / ((T : ℝ) + 1)) * ∑ t : Fin (T + 1),
        ∫ path, err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)
          ∂(pathMeasure P T S) := by rw [avgExpectedOracleErr]

/-- Cumulative bias-and-inexactness constant `2 diam(Θ) (L_{f,1} εbar + 2 μ B_F L_{H,1} √S)`
with sharp `√S` dimension scaling. -/
noncomputable def izosgaC1BarSharp {S : ℕ} (Θ : Set (ParamSpace S))
    (L_f1 εbar μ B_F L_H1 : ℝ) : ℝ :=
  2 * Metric.diam Θ * (L_f1 * εbar + 2 * μ * B_F * L_H1 * √(S : ℝ))

@[simp, grind =]
theorem izosgaC1BarSharp_apply {S : ℕ} (Θ : Set (ParamSpace S)) (L_f1 εbar μ B_F L_H1 : ℝ) :
    izosgaC1BarSharp Θ L_f1 εbar μ B_F L_H1 =
      2 * Metric.diam Θ * (L_f1 * εbar + 2 * μ * B_F * L_H1 * √(S : ℝ)) := by rw [izosgaC1BarSharp]

/-- Cumulative bias-and-inexactness constant `2 diam(Θ) (L_{f,1} εbar + 2 μ B_F L_{H,1} √(M S))`
including positive integer factor `M`. -/
noncomputable def izosgaC1Bar {S : ℕ} (Θ : Set (ParamSpace S))
    (L_f1 εbar μ B_F L_H1 : ℝ) (M : ℕ) : ℝ :=
  2 * Metric.diam Θ * (L_f1 * εbar + 2 * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ)))

@[simp, grind =]
theorem izosgaC1Bar_apply {S : ℕ} (Θ : Set (ParamSpace S)) (L_f1 εbar μ B_F L_H1 : ℝ) (M : ℕ) :
    izosgaC1Bar Θ L_f1 εbar μ B_F L_H1 M =
      2 * Metric.diam Θ * (L_f1 * εbar + 2 * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ))) := by
  rw [izosgaC1Bar]

/-- Tuned constant stepsize `η = √(Δ_f / (C_2 ρ (T + 1)))` for `ρbar = 2 ρ`. -/
noncomputable def izosgaTunedStepsize (Δ_f B_F L_H0 ρ : ℝ) (T S : ℕ) : ℝ :=
  √(Δ_f / (izosgaC2 B_F L_H0 S * ρ * ((T : ℝ) + 1)))

@[simp, grind =]
theorem izosgaTunedStepsize_apply (Δ_f B_F L_H0 ρ : ℝ) (T S : ℕ) :
    izosgaTunedStepsize Δ_f B_F L_H0 ρ T S =
      √(Δ_f / (izosgaC2 B_F L_H0 S * ρ * ((T : ℝ) + 1))) := by rw [izosgaTunedStepsize]

/-- Global continuity (in fact `ρbar / (ρbar - ρ)`-Lipschitz continuity) of `constrainedProx`. -/
theorem continuous_constrainedProx {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} {f : E → ℝ} {ρ ρbar : ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ) (hfc : ContinuousOn f Θ)
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) : Continuous (constrainedProx Θ f ρbar) := by
  have hdiff_pos : 0 < ρbar - ρ := sub_pos.2 hρ_lt
  refine (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal (ρbar / (ρbar - ρ))) fun u v ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (div_pos hρbar_pos hdiff_pos).le, dist_eq_norm, dist_eq_norm]
  set p_u := constrainedProx Θ f ρbar u; set p_v := constrainedProx Θ f ρbar v
  by_cases hp_eq : ‖p_u - p_v‖ = 0
  · rw [hp_eq]; positivity
  have hp_pos : 0 < ‖p_u - p_v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp_eq)
  have h1 := constrainedMoreauEnv_add_sq_le hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u
    (constrainedProx_mem hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt v)
  have h2 := constrainedMoreauEnv_add_sq_le hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt v
    (constrainedProx_mem hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u)
  rw [constrainedMoreauEnv_eq hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt u,
    norm_sub_rev p_v p_u] at h1
  rw [constrainedMoreauEnv_eq hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt v] at h2
  have hsum : (ρbar - ρ) * ‖p_u - p_v‖ ^ 2 ≤
      (ρbar / 2) * (‖u - p_v‖ ^ 2 - ‖u - p_u‖ ^ 2 + ‖v - p_u‖ ^ 2 - ‖v - p_v‖ ^ 2) := by
    change -f p_u + (ρbar / 2) * ‖u - p_u‖ ^ 2 + ((ρbar - ρ) / 2) * ‖p_u - p_v‖ ^ 2 ≤
      -f p_v + (ρbar / 2) * ‖u - p_v‖ ^ 2 at h1
    change -f p_v + (ρbar / 2) * ‖v - p_v‖ ^ 2 + ((ρbar - ρ) / 2) * ‖p_u - p_v‖ ^ 2 ≤
      -f p_u + (ρbar / 2) * ‖v - p_u‖ ^ 2 at h2; linarith
  have hquad : ‖u - p_v‖ ^ 2 - ‖u - p_u‖ ^ 2 + ‖v - p_u‖ ^ 2 - ‖v - p_v‖ ^ 2 =
      2 * ⟪u - v, p_u - p_v⟫ := by
    simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right]; ring
  have hcs : (ρbar - ρ) * ‖p_u - p_v‖ ^ 2 ≤ ρbar * (‖u - v‖ * ‖p_u - p_v‖) := by
    rw [hquad] at hsum; nlinarith [real_inner_le_norm (u - v) (p_u - p_v), hρbar_pos]
  rw [div_mul_eq_mul_div, le_div_iff₀ hdiff_pos]; nlinarith [hp_pos]

/-- Global continuity of the gradient `∇ (constrainedMoreauEnv Θ f ρbar)`. -/
theorem continuous_gradient_constrainedMoreauEnv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Θ : Set E} {f : E → ℝ} {ρ ρbar : ℝ}
    (hΘ_ne : Θ.Nonempty) (hΘ_closed : IsClosed Θ) (hfc : ContinuousOn f Θ)
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ f)
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) :
    Continuous (∇ (constrainedMoreauEnv Θ f ρbar)) := by
  rw [funext (gradient_constrainedMoreauEnv hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt)]
  exact continuous_const.smul
    (continuous_id.sub (continuous_constrainedProx hΘ_ne hΘ_closed hfc hfwc hρbar_pos hρ_lt))

private lemma measurable_pi_fst_local {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (i : ι) : Measurable (fun f : ι → α × β ↦ (f i).1) :=
  measurable_fst.comp (measurable_pi_apply i)

private lemma ae_pi_eval_local {ι β : Type*} [Fintype ι] [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {Q : β → Prop} (hQ : ∀ᵐ b ∂ν, Q b) (i : ι) :
    ∀ᵐ path ∂(Measure.pi fun _ : ι ↦ ν), Q (path i) :=
  (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving.ae hQ

private noncomputable def piSplitMeasurableEquiv (ι β : Type*) [DecidableEq ι]
    [MeasurableSpace β] (i₀ : ι) : (ι → β) ≃ᵐ β × ({i : ι // i ≠ i₀} → β) where
  toEquiv := Equiv.piSplitAt i₀ (fun _ : ι ↦ β)
  measurable_toFun :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := by
    rw [measurable_pi_iff]; intro i; by_cases hi : i = i₀
    · subst hi; simpa [Equiv.piSplitAt] using measurable_fst
    · rw [show (fun x : β × ({k : ι // k ≠ i₀} → β) ↦
          (Equiv.piSplitAt i₀ (fun _ : ι ↦ β)).symm x i) = fun x ↦ x.2 ⟨i, hi⟩
        from funext fun x ↦ by simp [Equiv.piSplitAt, hi]]
      exact (measurable_pi_apply (⟨i, hi⟩ : {k : ι // k ≠ i₀})).comp measurable_snd

private lemma measurePreserving_piSplitAt_symm {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] (i₀ : ι) :
    MeasurePreserving (piSplitMeasurableEquiv ι β i₀).symm
      (ν.prod (Measure.pi fun _ : {i : ι // i ≠ i₀} ↦ ν)) (Measure.pi fun _ : ι ↦ ν) :=
  (TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ ν) i₀).symm (piSplitMeasurableEquiv ι β i₀)

private lemma integral_pi_splitAt {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] (i₀ : ι)
    {Φ : (ι → β) → ℝ} (hΦ : Integrable Φ (Measure.pi fun _ : ι ↦ ν)) :
    ∫ path, Φ path ∂(Measure.pi fun _ : ι ↦ ν) = ∫ rest : ({i : ι // i ≠ i₀} → β),
      (∫ p : β, Φ ((Equiv.piSplitAt i₀ (fun _ : ι ↦ β)).symm (p, rest)) ∂ν)
      ∂(Measure.pi fun _ : {i : ι // i ≠ i₀} ↦ ν) := by
  let me := piSplitMeasurableEquiv ι β i₀; have hmp := measurePreserving_piSplitAt_symm ν i₀
  rw [← hmp.integral_comp me.symm.measurableEmbedding Φ]
  exact integral_prod_symm (Φ ∘ me.symm) (hmp.integrable_comp_of_integrable hΦ)

private lemma integrable_continuous_of_mem_compact {S : ℕ} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {Θ : Set (ParamSpace S)} (hΘ_cpct : IsCompact Θ)
    {g : ParamSpace S → ℝ} (hg : Continuous g) {X : α → ParamSpace S}
    (hX_meas : AEStronglyMeasurable X ν) (hX_mem : ∀ a, X a ∈ Θ) :
    Integrable (fun a ↦ g (X a)) ν := by
  obtain ⟨C, hC⟩ := hΘ_cpct.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound (hg.comp_aestronglyMeasurable hX_meas) C
    (Filter.Eventually.of_forall fun a ↦ hC (X a) (hX_mem a))

private lemma integral_affine_three {α : Type*} [MeasurableSpace α] {μ_m : Measure α}
    [IsProbabilityMeasure μ_m] {u v w : α → ℝ} (hu : Integrable u μ_m)
    (hv : Integrable v μ_m) (hw : Integrable w μ_m) (a b c d e : ℝ) :
    ∫ x, (u x - a * v x) + (b * (c * w x + d) + e) ∂μ_m =
      ∫ x, u x ∂μ_m - a * ∫ x, v x ∂μ_m + b * (c * ∫ x, w x ∂μ_m + d) + e := by
  have h1 : Integrable (fun x ↦ u x - a * v x) μ_m := hu.sub (hv.const_mul a)
  have h2 : Integrable (fun x ↦ c * w x + d) μ_m := (hw.const_mul c).add (integrable_const d)
  have h3 : Integrable (fun x ↦ b * (c * w x + d) + e) μ_m :=
    (h2.const_mul b).add (integrable_const e)
  rw [integral_add h1 h3, integral_sub hu (hv.const_mul a), integral_const_mul,
    integral_add (h2.const_mul b) (integrable_const e), integral_const_mul,
    integral_add (hw.const_mul c) (integrable_const d), integral_const_mul]; simp; ring

private lemma sum_fin_succ_sub {N : ℕ} (a : ℕ → ℝ) :
    ∑ t : Fin N, (a ((t : ℕ) + 1) - a t) = a N - a 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]; ring

end ConvergenceConstants

/-! ### 2. Main Moreau-Envelope Convergence Theorems -/

section ConvergenceTheorems

variable {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
  {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
  {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}

/-- Continuity of `firstStageObj F W_set H P ω` on `Θ` under `TwoStageAssumptions`. -/
theorem continuousOn_firstStageObj
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ContinuousOn (firstStageObj F W_set H P ω) Θ := by
  obtain ⟨W₀, _⟩ := hA.hW_nonempty; intro θ hθ
  exact (hasGradientAt_firstStageObj hA (hA.hΘ_subset hθ) (arbitraryArgMaxSelector F W_set H W₀)
    (Filter.Eventually.of_forall fun ξ ↦
      arbitraryArgMaxSelector_mem hA.hF_contDiff hA.hW_nonempty hA.hW_compact W₀ θ
        (ω ξ))).differentiableAt.continuousAt.continuousWithinAt

/-- Existence of a global maximizer `θ_star ∈ Θ` attaining `twoStageOptVal F W_set Θ H P ω`. -/
theorem exists_isMaxOn_firstStageObj
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ θ_star ∈ Θ, IsMaxOn (firstStageObj F W_set H P ω) Θ θ_star ∧
      firstStageObj F W_set H P ω θ_star = twoStageOptVal F W_set Θ H P ω := by
  obtain ⟨θ_star, hθ_mem, hmax⟩ :=
    hA.hΘ_compact.exists_isMaxOn hA.hΘ_nonempty (continuousOn_firstStageObj hA)
  refine ⟨θ_star, hθ_mem, hmax, ?_⟩; rw [twoStageOptVal_def]
  exact le_antisymm (le_csSup hmax.bddAbove (mem_image_of_mem _ hθ_mem))
    (csSup_le ⟨firstStageObj F W_set H P ω θ_star, mem_image_of_mem _ hθ_mem⟩
      (forall_mem_image.2 fun θ' hθ' ↦ hmax hθ'))

/-- Global lower bound `-twoStageOptVal ≤ constrainedMoreauEnv Θ (firstStageObj ...) ρbar u`. -/
theorem neg_twoStageOptVal_le_constrainedMoreauEnv
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {ρ ρbar : ℝ} (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω))
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (u : ParamSpace S) :
    -twoStageOptVal F W_set Θ H P ω ≤
      constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar u := by
  obtain ⟨θ_star, -, hmax, hval⟩ := exists_isMaxOn_firstStageObj hA; rw [← hval]
  exact le_constrainedMoreauEnv_of_isMaxOn hA.hΘ_nonempty hA.hΘ_compact.isClosed
    (continuousOn_firstStageObj hA) hfwc hρbar_pos hρ_lt hmax u

/-- Existence of positive regularity constants `(B_F, L_{f,1}, ρ)` under `TwoStageAssumptions`. -/
theorem exists_convergence_constants
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ B_F L_f1 ρ : ℝ, 0 < B_F ∧ 0 < L_f1 ∧ 0 < ρ ∧
      (∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F) ∧
      (∀ (W₁ W₂ : Ξ → SignalSpace M_U), AEStronglyMeasurable W₁ P → AEStronglyMeasurable W₂ P →
        (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) → ∀ θ ∈ Θ,
          ‖gradient (auxStageObjXi F H P ω W₁) θ - gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
            L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω) := by
  obtain ⟨B_F, hBF_pos, hBF⟩ := exists_bound_wirtingerCograd hA
  obtain ⟨L_f1, hLf1_pos, hLf1⟩ := lemma_auxStageObjXi_crossLipschitz hA
  obtain ⟨-, -, ⟨ρhat, -, hwcx⟩, hρ_gen⟩ := thm_gradient_firstStageObj hA
  obtain ⟨hρ_pos, hfwc⟩ := hρ_gen (fun _ ↦ ρhat) (integrable_const ρhat) hwcx
  exact ⟨B_F, L_f1, max (∫ ξ, ρtilde (ω ξ) ∂P) (∫ ξ, (fun _ : Ω ↦ ρhat) (ω ξ) ∂P),
    hBF_pos, hLf1_pos, hρ_pos, hBF,
    fun W₁ W₂ hm1 hm2 hw1 hw2 θ hθ ↦ hLf1 W₁ W₂ hm1 hm2 hw1 hw2 θ (hA.hΘ_subset hθ), hfwc⟩

/-- Integrability of any continuous scalar function of `izosgaIterate` under `jointMeasure`. -/
theorem integrable_jointMeasure_continuous_izosgaIterate {T : ℕ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) (μ η : ℝ) {θ₀ : ParamSpace S}
    (hθ₀ : θ₀ ∈ Θ) {g : ParamSpace S → ℝ} (hg : Continuous g) :
    Integrable (fun q : SamplePath T Ξ S × Fin (T + 1) ↦
      g (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)) (jointMeasure P T S) :=
  integrable_jointMeasure_of_forall fun t ↦
    integrable_continuous_of_mem_compact hA.hΘ_compact hg
      (aestronglyMeasurable_izosgaIterate hA horacle μ η θ₀ t)
      (fun path ↦ izosgaIterate_mem μ η hA.hΘ_nonempty hA.hΘ_compact.isClosed
        hA.hΘ_convex F H ω oracle hθ₀ path t)

/-- Sufficient condition for trajectory integrability of `err(θ_t, ω_t)`: domination on `Θ` by a
`P`-integrable random envelope `E_env`. -/
theorem integrable_oracleErr_of_le_integrable {T : ℕ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) {E_env : Ξ → ℝ}
    (hE_int : Integrable E_env P) (hE_dom : ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, err θ (ω ξ) ≤ E_env ξ)
    (μ η : ℝ) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ) (t : Fin (T + 1)) :
    Integrable (fun path : SamplePath T Ξ S ↦
      err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)) (pathMeasure P T S) := by
  have herr_meas : AEStronglyMeasurable (fun path : SamplePath T Ξ S ↦
      err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)) (pathMeasure P T S) :=
    (horacle.herr_meas.comp_aemeasurable
      ((aemeasurable_izosgaIterate hA horacle μ η θ₀ t).prodMk
        (hA.hω_meas.comp (measurable_pi_fst_local t)).aemeasurable)).aestronglyMeasurable
  have hdom_path : Integrable (fun path : SamplePath T Ξ S ↦ E_env (path t).1)
      (pathMeasure P T S) := by
    rw [pathMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin (T + 1) ↦ P.prod (stdGaussian (ParamSpace S)))
      t).integrable_comp_of_integrable ((measurePreserving_fst (μ := P)
        (ν := stdGaussian (ParamSpace S))).integrable_comp_of_integrable hE_int)
  refine hdom_path.mono' herr_meas ?_
  have hae_ξ : ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, ‖err θ (ω ξ)‖ ≤ E_env ξ := by
    filter_upwards [horacle.err_nonneg, hE_dom] with ξ hnn hdom θ hθ
    rw [Real.norm_of_nonneg (hnn θ hθ)]; exact hdom θ hθ
  have hae_path : ∀ᵐ path ∂(pathMeasure P T S),
      ∀ θ ∈ Θ, ‖err θ (ω (path t).1)‖ ≤ E_env (path t).1 := by
    rw [pathMeasure_def]; exact ae_pi_eval_local (P.prod (stdGaussian (ParamSpace S)))
      ((Measure.quasiMeasurePreserving_fst (μ := P) (ν := stdGaussian (ParamSpace S))).ae hae_ξ) t
  filter_upwards [hae_path] with path hpath
  exact hpath _ (izosgaIterate_mem μ η hA.hΘ_nonempty hA.hΘ_compact.isClosed
    hA.hΘ_convex F H ω oracle hθ₀ path t)

private lemma oneStep_constrainedMoreauEnv_descent
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle Wstar : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err)
    (hWstar_meas : Measurable (Function.uncurry Wstar))
    (hWstar_mem : ∀ᵐ ξ ∂P, ∀ θ' : ParamSpace S,
      Wstar θ' (ω ξ) ∈ secondStageArgMax F W_set H θ' (ω ξ))
    (hWstar_dist : ∀ᵐ ξ ∂P, ∀ θ' ∈ Θ, ‖oracle θ' (ω ξ) - Wstar θ' (ω ξ)‖ ≤ err θ' (ω ξ))
    {B_F L_f1 ρ μ η ρbar : ℝ}
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    (hL_f1_nonneg : 0 ≤ L_f1)
    (hL_f1 : ∀ (W₁ W₂ : Ξ → SignalSpace M_U), AEStronglyMeasurable W₁ P →
      AEStronglyMeasurable W₂ P → (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) → ∀ θ' ∈ Θ,
        ‖gradient (auxStageObjXi F H P ω W₁) θ' - gradient (auxStageObjXi F H P ω W₂) θ'‖ ≤
          L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P)
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω))
    (hμ : 0 < μ) (hη : 0 < η) (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar)
    {θ : ParamSpace S} (hθ : θ ∈ Θ) (herr_θ : Integrable (fun ξ ↦ err θ (ω ξ)) P) :
    ∫ p : Ξ × ParamSpace S, constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar
        (izosgaStep μ η Θ F H ω oracle θ p.1 p.2) ∂(P.prod (stdGaussian (ParamSpace S))) ≤
      constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar θ -
        (η * (ρbar - ρ) / ρbar) *
          ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar) θ‖ ^ 2 +
        ρbar * Metric.diam Θ * η *
          (L_f1 * (∫ ξ, err θ (ω ξ) ∂P) + 2 * μ * B_F * L_H1 * √(S : ℝ)) +
        (ρbar / 2) * izosgaC2 B_F L_H0 S * η ^ 2 := by
  let f := firstStageObj F W_set H P ω; let φ_env := constrainedMoreauEnv Θ f ρbar
  let θ_hat := constrainedProx Θ f ρbar θ; let ν := P.prod (stdGaussian (ParamSpace S))
  let D : Ξ × ParamSpace S → ParamSpace S := fun p ↦
    sampleCompGrad μ F H (oracle θ (ω p.1)) θ (ω p.1) p.2
  have hfc := continuousOn_firstStageObj hA; have hΘ_cl := hA.hΘ_compact.isClosed
  have hθ_hat_mem : θ_hat ∈ Θ :=
    constrainedProx_mem hA.hΘ_nonempty hΘ_cl hfc hfwc hρbar_pos hρ_lt θ
  obtain ⟨hD_int, hD_sq_int⟩ := integrable_sampleCompGrad_prod hA horacle hθ μ
  have hD_int' : Integrable D ν := hD_int
  have hD_sq_int' : Integrable (fun p ↦ ‖D p‖ ^ 2) ν := hD_sq_int
  have hφ_next_int : Integrable
      (fun p : Ξ × ParamSpace S ↦ φ_env (izosgaStep μ η Θ F H ω oracle θ p.1 p.2)) ν := by
    simp_rw [izosgaStep_apply]
    exact integrable_continuous_of_mem_compact hA.hΘ_compact
      (differentiable_constrainedMoreauEnv hA.hΘ_nonempty hΘ_cl hfc hfwc hρbar_pos hρ_lt).continuous
      ((Optimization.continuous_metricProj Θ).comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add (hD_int'.aestronglyMeasurable.const_smul η)))
      fun _ ↦ Optimization.metricProj_mem hA.hΘ_nonempty hΘ_cl hA.hΘ_convex _
  have hinner_int : Integrable (fun p : Ξ × ParamSpace S ↦ ⟪θ_hat - θ, D p⟫) ν :=
    (innerSL ℝ (θ_hat - θ)).integrable_comp hD_int'
  let c0 : ℝ := -f θ_hat + (ρbar / 2) * ‖θ_hat - θ‖ ^ 2
  have hpt_le : ∀ p : Ξ × ParamSpace S, φ_env (izosgaStep μ η Θ F H ω oracle θ p.1 p.2) ≤
      c0 - ρbar * η * ⟪θ_hat - θ, D p⟫ + (ρbar / 2) * η ^ 2 * ‖D p‖ ^ 2 := fun p ↦ by
    have h1 := constrainedMoreauEnv_le hA.hΘ_nonempty hΘ_cl hfc hfwc hρbar_pos hρ_lt
      (izosgaStep μ η Θ F H ω oracle θ p.1 p.2) hθ_hat_mem
    rw [norm_sub_rev] at h1
    have h2 : ‖θ_hat - izosgaStep μ η Θ F H ω oracle θ p.1 p.2‖ ^ 2 ≤
        ‖(θ_hat - θ) - η • D p‖ ^ 2 := by
      rw [izosgaStep_apply]
      simpa only [θ_hat, sub_add_eq_sub_sub] using norm_constrainedProx_sub_metricProj_sq_le
        hA.hΘ_nonempty hΘ_cl hfc hfwc hρbar_pos hρ_lt θ (θ + η • D p)
    have h3 : ‖(θ_hat - θ) - η • D p‖ ^ 2 =
        ‖θ_hat - θ‖ ^ 2 - 2 * η * ⟪θ_hat - θ, D p⟫ + η ^ 2 * ‖D p‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le]; ring
    dsimp only [c0]; nlinarith [hρbar_pos]
  have hint_step1 : ∫ p, φ_env (izosgaStep μ η Θ F H ω oracle θ p.1 p.2) ∂ν ≤
      c0 - ρbar * η * ⟪θ_hat - θ, ∫ p, D p ∂ν⟫ + (ρbar / 2) * η ^ 2 * ∫ p, ‖D p‖ ^ 2 ∂ν := by
    have hrhs_int : Integrable (fun p : Ξ × ParamSpace S ↦
        (c0 - (ρbar * η) * ⟪θ_hat - θ, D p⟫) +
          (1 * (((ρbar / 2) * η ^ 2) * ‖D p‖ ^ 2 + 0) + 0)) ν :=
      ((integrable_const c0).sub (hinner_int.const_mul _)).add
        ((((hD_sq_int'.const_mul _).add (integrable_const 0)).const_mul 1).add
          (integrable_const 0))
    refine (integral_mono hφ_next_int hrhs_int fun p ↦ (hpt_le p).trans_eq (by ring)).trans_eq ?_
    rw [integral_affine_three (integrable_const c0) hinner_int hD_sq_int']
    have hclm : ∫ p, ⟪θ_hat - θ, D p⟫ ∂ν = ⟪θ_hat - θ, ∫ p, D p ∂ν⟫ :=
      ContinuousLinearMap.integral_comp_comm (innerSL ℝ (θ_hat - θ)) hD_int'
    rw [hclm, integral_const]; simp [ν]
  let W_sel : Ξ → SignalSpace M_U := fun ξ ↦ oracle θ (ω ξ)
  let W_opt : Ξ → SignalSpace M_U := fun ξ ↦ Wstar θ (ω ξ)
  have hW_sel_meas : AEStronglyMeasurable W_sel P :=
    (horacle.horacle_meas.comp (measurable_const.prodMk hA.hω_meas)).aestronglyMeasurable
  have hW_opt_meas : AEStronglyMeasurable W_opt P :=
    (hWstar_meas.comp (measurable_const.prodMk hA.hω_meas)).aestronglyMeasurable
  have hW_sel_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set := horacle.horacle_mem.mono fun ξ hξ ↦ hξ θ hθ
  have hW_opt_arg : ∀ᵐ ξ ∂P, W_opt ξ ∈ secondStageArgMax F W_set H θ (ω ξ) :=
    hWstar_mem.mono fun ξ hξ ↦ hξ θ
  have hW_opt_mem : ∀ᵐ ξ ∂P, W_opt ξ ∈ W_set :=
    hW_opt_arg.mono fun ξ hξ ↦ (mem_secondStageArgMax_iff.1 hξ).1
  have hD_sq_bd : ∫ p, ‖D p‖ ^ 2 ∂ν ≤ izosgaC2 B_F L_H0 S := by
    rw [izosgaC2_apply]; exact lemma_bound_sampleGrad_sq hA hθ hW_sel_meas hW_sel_mem hB_F μ
  have hD_exp := lemma_sampleGrad_expectation_eq hA hθ hW_sel_meas hW_sel_mem μ
  have hbias_zo := lemma_bound_sampleGrad_bias hA hθ hW_sel_meas hW_sel_mem hB_F hμ
  have hg_sel := gradient_auxStageObjXi hA hW_sel_meas hW_sel_mem (hA.hΘ_subset hθ)
  have hg_opt := gradient_auxStageObjXi hA hW_opt_meas hW_opt_mem (hA.hΘ_subset hθ)
  have hg_f := gradient_firstStageObj hA (hA.hΘ_subset hθ) Wstar hW_opt_arg
  have hdiff_int : Integrable (fun ξ ↦ ‖W_sel ξ - W_opt ξ‖) P :=
    herr_θ.mono' (hW_sel_meas.sub hW_opt_meas).norm (hWstar_dist.mono fun ξ hξ ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hξ θ hθ)
  have hbias_or : ‖(∫ ξ, compGrad F H (W_sel ξ) θ (ω ξ) ∂P) - gradient f θ‖ ≤
      L_f1 * ∫ ξ, err θ (ω ξ) ∂P := by
    rw [← hg_sel, show gradient f θ = _ from hg_f, ← hg_opt]
    exact (hL_f1 W_sel W_opt hW_sel_meas hW_opt_meas hW_sel_mem hW_opt_mem θ hθ).trans
      (mul_le_mul_of_nonneg_left
        (integral_mono_ae hdiff_int herr_θ (hWstar_dist.mono fun ξ hξ ↦ hξ θ hθ)) hL_f1_nonneg)
  have hdiam : ‖θ_hat - θ‖ ≤ Metric.diam Θ := by
    rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hA.hΘ_compact.isBounded hθ_hat_mem hθ
  have hinner_split : -⟪θ_hat - θ, ∫ p, D p ∂ν⟫ ≤ -⟪θ_hat - θ, gradient f θ⟫ +
      Metric.diam Θ * (L_f1 * (∫ ξ, err θ (ω ξ) ∂P) + 2 * μ * B_F * L_H1 * √(S : ℝ)) := by
    rw [hD_exp]; set g_zo := ∫ ξ, zoCompGrad μ F H (W_sel ξ) θ (ω ξ) ∂P
    set g_sel := ∫ ξ, compGrad F H (W_sel ξ) θ (ω ξ) ∂P
    rw [show g_zo = gradient f θ + (g_zo - g_sel) + (g_sel - gradient f θ) by abel,
      inner_add_right, inner_add_right]
    have hb1 : -⟪θ_hat - θ, g_zo - g_sel⟫ ≤ Metric.diam Θ * (2 * μ * B_F * L_H1 * √(S : ℝ)) := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans
        (by rw [norm_neg]; exact mul_le_mul hdiam hbias_zo (norm_nonneg _) Metric.diam_nonneg)
    have hb2 : -⟪θ_hat - θ, g_sel - gradient f θ⟫ ≤
        Metric.diam Θ * (L_f1 * ∫ ξ, err θ (ω ξ) ∂P) := by
      rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans
        (by rw [norm_neg]; exact mul_le_mul hdiam hbias_or (norm_nonneg _) Metric.diam_nonneg)
    linarith
  have hφ_eq : c0 = φ_env θ := by
    change -firstStageObj F W_set H P ω θ_hat + (ρbar / 2) * ‖θ_hat - θ‖ ^ 2 =
      constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar θ
    rw [constrainedMoreauEnv_eq hA.hΘ_nonempty hΘ_cl hfc hfwc hρbar_pos hρ_lt θ, norm_sub_rev]
  have hf_grad : HasGradientAt f (gradient f θ) θ :=
    hg_f ▸ hasGradientAt_firstStageObj hA (hA.hΘ_subset hθ) Wstar hW_opt_arg
  have hwc_step : -⟪θ_hat - θ, gradient f θ⟫ ≤ -(((ρbar - ρ) / ρbar ^ 2) * ‖∇ φ_env θ‖ ^ 2) := by
    have hwc := weaklyConcaveOn_sub_le hfwc hθ hθ_hat_mem hf_grad; rw [real_inner_comm] at hwc
    linarith [constrainedMoreauEnv_descent_gap_grad_ge hA.hΘ_nonempty hΘ_cl hfc hfwc
      hρbar_pos hρ_lt hθ]
  have hgrad_term : ρbar * η * (-⟪θ_hat - θ, gradient f θ⟫) ≤
      -(η * (ρbar - ρ) / ρbar) * ‖∇ φ_env θ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hwc_step (mul_nonneg hρbar_pos.le hη.le)).trans_eq
      (by field_simp [hρbar_pos.ne'])
  have hinner_mul := mul_le_mul_of_nonneg_left hinner_split (mul_nonneg hρbar_pos.le hη.le)
  have hsq_mul := mul_le_mul_of_nonneg_left hD_sq_bd (show 0 ≤ (ρbar / 2) * η ^ 2 by positivity)
  linarith [hint_step1, hφ_eq]

/-- **Moreau-envelope convergence theorem (general stepsize, sharp `√S` scaling)**:
for any `ρbar > ρ`, stepsize `η > 0`, and smoothing parameter `μ > 0`, the uniform-iterate
output `θ_{t*}` of `iZoSGA` satisfies the expected squared Moreau-gradient bound with `√S`. -/
theorem thm_convergence_izosga_general_sharp
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err)
    {B_F : ℝ} (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    {L_f1 : ℝ} (hL_f1_nonneg : 0 ≤ L_f1)
    (hL_f1 : ∀ (W₁ W₂ : Ξ → SignalSpace M_U), AEStronglyMeasurable W₁ P →
      AEStronglyMeasurable W₂ P → (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) → ∀ θ ∈ Θ,
        ‖gradient (auxStageObjXi F H P ω W₁) θ - gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
          L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω))
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ) {μ η ρbar : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hρbar : ρ < ρbar) (T : ℕ)
    (herr_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)) (pathMeasure P T S)) :
    ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar)
          (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ^ 2 ∂(jointMeasure P T S) ≤
      (ρbar / (ρbar - ρ)) *
        ((constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar θ₀ -
            (-twoStageOptVal F W_set Θ H P ω) +
            (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * ρbar * ((T : ℝ) + 1) * η ^ 2) /
          (((T : ℝ) + 1) * η) + (ρbar / 2) * izosgaC1BarSharp Θ L_f1
            (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1) := by
  have hρbar_pos : 0 < ρbar := hρ_pos.trans hρbar
  have hfc := continuousOn_firstStageObj hA; have hΘ_cl := hA.hΘ_compact.isClosed
  obtain ⟨Wstar, hWstar_meas, hWstar_mem, hWstar_dist⟩ :=
    exists_measurable_oracle_selector hA horacle
  obtain ⟨ξ₀⟩ : Nonempty Ξ := by
    by_contra h_empty; have : IsEmpty Ξ := not_nonempty_iff.1 h_empty
    exact one_ne_zero ((IsProbabilityMeasure.measure_univ (μ := P)).symm.trans
      (by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ξ)]))
  let f := firstStageObj F W_set H P ω; let φ_env := constrainedMoreauEnv Θ f ρbar
  let ν := P.prod (stdGaussian (ParamSpace S))
  have hφ_cont :=
    (differentiable_constrainedMoreauEnv hA.hΘ_nonempty hΘ_cl hfc hfwc hρbar_pos hρbar).continuous
  have hg_cont : Continuous (fun u : ParamSpace S ↦ ‖∇ φ_env u‖ ^ 2) :=
    ((continuous_gradient_constrainedMoreauEnv hA.hΘ_nonempty hΘ_cl hfc hfwc
      hρbar_pos hρbar).norm).pow 2
  have hpath_int : ∀ {g : ParamSpace S → ℝ}, Continuous g → ∀ k : ℕ, Integrable
      (fun path : SamplePath T Ξ S ↦ g (izosgaIterate μ η Θ F H ω oracle θ₀ path k))
      (pathMeasure P T S) := fun hg k ↦
    integrable_continuous_of_mem_compact hA.hΘ_compact hg
      (aestronglyMeasurable_izosgaIterate hA horacle μ η θ₀ k)
      (fun path ↦ izosgaIterate_mem μ η hA.hΘ_nonempty hΘ_cl hA.hΘ_convex F H ω oracle hθ₀ path k)
  have hstep_exp : ∀ t : Fin (T + 1),
      ∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path ((t : ℕ) + 1))
          ∂(pathMeasure P T S) ≤
        ∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path t) ∂(pathMeasure P T S) -
          (η * (ρbar - ρ) / ρbar) *
            ∫ path, ‖∇ φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path t)‖ ^ 2
              ∂(pathMeasure P T S) + ρbar * Metric.diam Θ * η *
            (L_f1 * (∫ path, err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)
              ∂(pathMeasure P T S)) + 2 * μ * B_F * L_H1 * √(S : ℝ)) +
          (ρbar / 2) * izosgaC2 B_F L_H0 S * η ^ 2 := fun t ↦ by
    let e := Equiv.piSplitAt t (fun _ : Fin (T + 1) ↦ Ξ × ParamSpace S)
    let θ_rest : ({i : Fin (T + 1) // i ≠ t} → Ξ × ParamSpace S) → ParamSpace S :=
      fun rest ↦ izosgaIterate μ η Θ F H ω oracle θ₀ (e.symm ((ξ₀, 0), rest)) t
    have hθ_rest_eq : ∀ p rest,
        izosgaIterate μ η Θ F H ω oracle θ₀ (e.symm (p, rest)) t = θ_rest rest := fun p rest ↦
      izosgaIterate_congr_lt μ η Θ F H ω oracle θ₀ fun j hj ↦ by
        have hne : j ≠ t := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
        simp [e, Equiv.piSplitAt, hne]
    have hθ_next_eq : ∀ p rest,
        izosgaIterate μ η Θ F H ω oracle θ₀ (e.symm (p, rest)) ((t : ℕ) + 1) =
          izosgaStep μ η Θ F H ω oracle (θ_rest rest) p.1 p.2 := fun p rest ↦ by
      rw [izosgaIterate_fin_succ, hθ_rest_eq p rest,
        show e.symm (p, rest) t = p by simp [e, Equiv.piSplitAt]]
    let c_g : ℝ := η * (ρbar - ρ) / ρbar; let c_1 : ℝ := ρbar * Metric.diam Θ * η
    let c_b : ℝ := 2 * μ * B_F * L_H1 * √(S : ℝ)
    let c_2 : ℝ := (ρbar / 2) * izosgaC2 B_F L_H0 S * η ^ 2
    let LHS_fn : SamplePath T Ξ S → ℝ := fun path ↦
      φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path ((t : ℕ) + 1))
    let RHS_fn : SamplePath T Ξ S → ℝ := fun path ↦
      (φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path t) -
        c_g * ‖∇ φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path t)‖ ^ 2) +
      (c_1 * (L_f1 * err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1) + c_b) + c_2)
    have hLHS_int := hpath_int hφ_cont ((t : ℕ) + 1)
    have hφt_int := hpath_int hφ_cont t; have hgt_int := hpath_int hg_cont t
    have herrt_int := herr_int t
    have hRHS_int : Integrable RHS_fn (pathMeasure P T S) :=
      (hφt_int.sub (hgt_int.const_mul c_g)).add
        ((((herrt_int.const_mul L_f1).add (integrable_const c_b)).const_mul c_1).add
          (integrable_const c_2))
    rw [← integral_affine_three hφt_int hgt_int herrt_int c_g c_1 L_f1 c_b c_2]
    have hmp_symm := measurePreserving_piSplitAt_symm ν t
    rw [pathMeasure_def] at hLHS_int hRHS_int herrt_int ⊢
    rw [integral_pi_splitAt ν t hLHS_int, integral_pi_splitAt ν t hRHS_int]
    refine integral_mono_ae (hmp_symm.integrable_comp_of_integrable hLHS_int).integral_prod_right
      (hmp_symm.integrable_comp_of_integrable hRHS_int).integral_prod_right ?_
    filter_upwards [(hmp_symm.integrable_comp_of_integrable herrt_int).prod_left_ae] with rest hrest
    have hrest_ν : Integrable (fun p : Ξ × ParamSpace S ↦ err (θ_rest rest) (ω p.1)) ν :=
      hrest.congr (Filter.Eventually.of_forall fun p ↦ by
        change err (izosgaIterate μ η Θ F H ω oracle θ₀ (e.symm (p, rest)) t)
          (ω (e.symm (p, rest) t).1) = _
        rw [hθ_rest_eq p rest, show e.symm (p, rest) t = p by simp [e, Equiv.piSplitAt]])
    have hrest_P : Integrable (fun ξ ↦ err (θ_rest rest) (ω ξ)) P :=
      hrest_ν.prod_left_ae.exists.choose_spec
    have hlhs_p : ∫ p, LHS_fn (e.symm (p, rest)) ∂ν =
        ∫ p, φ_env (izosgaStep μ η Θ F H ω oracle (θ_rest rest) p.1 p.2) ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ congrArg φ_env (hθ_next_eq p rest))
    have hrhs_p : ∫ p, RHS_fn (e.symm (p, rest)) ∂ν =
        φ_env (θ_rest rest) - c_g * ‖∇ φ_env (θ_rest rest)‖ ^ 2 +
          c_1 * (L_f1 * (∫ ξ, err (θ_rest rest) (ω ξ) ∂P) + c_b) + c_2 := by
      rw [show (fun p : Ξ × ParamSpace S ↦ RHS_fn (e.symm (p, rest))) = fun p ↦
          (φ_env (θ_rest rest) - c_g * ‖∇ φ_env (θ_rest rest)‖ ^ 2) +
            (c_1 * (L_f1 * err (θ_rest rest) (ω p.1) + c_b) + c_2) from funext fun p ↦ by
        dsimp only [RHS_fn]
        rw [hθ_rest_eq p rest, show e.symm (p, rest) t = p by simp [e, Equiv.piSplitAt]],
        integral_affine_three (integrable_const _) (integrable_const _) hrest_ν,
        show ∫ p, err (θ_rest rest) (ω p.1) ∂ν = ∫ ξ, err (θ_rest rest) (ω ξ) ∂P by
          dsimp only [ν]; rw [integral_prod (fun p : Ξ × ParamSpace S ↦ err (θ_rest rest) (ω p.1))
            hrest_ν]; simp]; simp [ν]
    rw [hlhs_p, hrhs_p]
    exact oneStep_constrainedMoreauEnv_descent hA horacle hWstar_meas hWstar_mem hWstar_dist
      hB_F hL_f1_nonneg hL_f1 hfwc hμ hη hρbar_pos hρbar
      (izosgaIterate_mem μ η hA.hΘ_nonempty hΘ_cl hA.hΘ_convex F H ω oracle hθ₀
        (e.symm ((ξ₀, 0), rest)) t) hrest_P
  have hsum_step : ∑ t : Fin (T + 1), ((η * (ρbar - ρ) / ρbar) *
        ∫ path, ‖∇ φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path t)‖ ^ 2 ∂(pathMeasure P T S)) ≤
      ∑ t : Fin (T + 1),
        ((∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path t) ∂(pathMeasure P T S) -
          ∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path ((t : ℕ) + 1))
            ∂(pathMeasure P T S)) + ρbar * Metric.diam Θ * η *
            (L_f1 * (∫ path, err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)
              ∂(pathMeasure P T S)) + 2 * μ * B_F * L_H1 * √(S : ℝ)) +
          (ρbar / 2) * izosgaC2 B_F L_H0 S * η ^ 2) :=
    Finset.sum_le_sum fun t _ ↦ by linarith [hstep_exp t]
  have htele : ∑ t : Fin (T + 1),
      (∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path t) ∂(pathMeasure P T S) -
        ∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path ((t : ℕ) + 1))
          ∂(pathMeasure P T S)) =
      φ_env θ₀ -
        ∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path (T + 1)) ∂(pathMeasure P T S) := by
    let a : ℕ → ℝ := fun k ↦
      ∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path k) ∂(pathMeasure P T S)
    rw [show ∑ t : Fin (T + 1), (a t - a ((t : ℕ) + 1)) =
        -(∑ t : Fin (T + 1), (a ((t : ℕ) + 1) - a t)) by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring,
      sum_fin_succ_sub a, show a 0 = φ_env θ₀ by simp [a]]; ring
  have hlow_T1 : -twoStageOptVal F W_set Θ H P ω ≤
      ∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path (T + 1)) ∂(pathMeasure P T S) := by
    calc -twoStageOptVal F W_set Θ H P ω
        = ∫ _ : SamplePath T Ξ S, (-twoStageOptVal F W_set Θ H P ω) ∂(pathMeasure P T S) := by simp
      _ ≤ ∫ path, φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path (T + 1)) ∂(pathMeasure P T S) :=
          integral_mono (integrable_const _) (hpath_int hφ_cont (T + 1)) fun _ ↦
            neg_twoStageOptVal_le_constrainedMoreauEnv hA hfwc hρbar_pos hρbar _
  rw [integral_jointMeasure_izosgaIterate μ η Θ F H ω oracle θ₀ (fun u ↦ ‖∇ φ_env u‖ ^ 2)
    fun t ↦ hpath_int hg_cont t]
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hdiff_pos : 0 < ρbar - ρ := sub_pos.2 hρbar
  rw [← Finset.mul_sum] at hsum_step
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, htele] at hsum_step
  set S_g := ∑ t : Fin (T + 1),
    ∫ path, ‖∇ φ_env (izosgaIterate μ η Θ F H ω oracle θ₀ path t)‖ ^ 2 ∂(pathMeasure P T S)
  set S_err := ∑ t : Fin (T + 1),
    ∫ path, err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1) ∂(pathMeasure P T S)
  have hsum_le : (η * (ρbar - ρ) / ρbar) * S_g ≤ (φ_env θ₀ - (-twoStageOptVal F W_set Θ H P ω)) +
      (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * ρbar * ((T : ℝ) + 1) * η ^ 2 +
      (((T : ℝ) + 1) * η) * (ρbar / 2) * izosgaC1BarSharp Θ L_f1
        (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1 := by
    have hrhs_eq : (((T : ℝ) + 1) * η) * (ρbar / 2) *
        izosgaC1BarSharp Θ L_f1 (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1 =
        ρbar * Metric.diam Θ * η *
          (L_f1 * S_err + ((T : ℝ) + 1) * (2 * μ * B_F * L_H1 * √(S : ℝ))) := by
      rw [izosgaC1BarSharp_apply, avgExpectedOracleErr_apply]
      change (((T : ℝ) + 1) * η) * (ρbar / 2) * (2 * Metric.diam Θ *
        (L_f1 * ((1 / ((T : ℝ) + 1)) * S_err) + 2 * μ * B_F * L_H1 * √(S : ℝ))) = _
      field_simp [hT_pos.ne']
    linarith [hsum_step, hlow_T1, hrhs_eq]
  have hmul_pos : 0 < ((T : ℝ) + 1) * η * ((ρbar - ρ) / ρbar) := by positivity
  have h1 : (((T : ℝ) + 1) * η * ((ρbar - ρ) / ρbar)) * ((1 / ((T : ℝ) + 1)) * S_g) =
      (η * (ρbar - ρ) / ρbar) * S_g := by field_simp [hT_pos.ne', hρbar_pos.ne']
  have h2 : (((T : ℝ) + 1) * η * ((ρbar - ρ) / ρbar)) *
      ((ρbar / (ρbar - ρ)) * ((φ_env θ₀ - (-twoStageOptVal F W_set Θ H P ω) +
          (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * ρbar * ((T : ℝ) + 1) * η ^ 2) / (((T : ℝ) + 1) * η) +
        (ρbar / 2) * izosgaC1BarSharp Θ L_f1
          (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1)) =
      (φ_env θ₀ - (-twoStageOptVal F W_set Θ H P ω)) +
        (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * ρbar * ((T : ℝ) + 1) * η ^ 2 +
        (((T : ℝ) + 1) * η) * (ρbar / 2) * izosgaC1BarSharp Θ L_f1
          (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1 := by
    field_simp [hT_pos.ne', hη.ne', hdiff_pos.ne', hρbar_pos.ne']
  exact le_of_mul_le_mul_left (by linarith [hsum_le, h1, h2]) hmul_pos

private lemma izosgaC1BarSharp_le_izosgaC1Bar (Θ : Set (ParamSpace S))
    (L_f1 εbar : ℝ) {μ B_F : ℝ} (hμ : 0 ≤ μ) (hBF : 0 ≤ B_F) (hLH1 : 0 ≤ L_H1)
    (M : ℕ) [NeZero M] :
    izosgaC1BarSharp Θ L_f1 εbar μ B_F L_H1 ≤ izosgaC1Bar Θ L_f1 εbar μ B_F L_H1 M := by
  rw [izosgaC1BarSharp_apply, izosgaC1Bar_apply]
  have hM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hle : √(S : ℝ) ≤ √((M : ℝ) * (S : ℝ)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg S) hM)
  have hdiam : 0 ≤ Metric.diam Θ := Metric.diam_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hle
    (show 0 ≤ 2 * Metric.diam Θ * (2 * μ * B_F * L_H1) by positivity)]

/-- **Moreau-envelope convergence theorem (general stepsize, positive integer factor `M`)**:
for any `[NeZero M]`, `ρbar > ρ`, `η > 0`, and `μ > 0`, the uniform-iterate output `θ_{t*}` of
`iZoSGA` satisfies the expected squared Moreau-gradient bound with `√(M S)`. -/
theorem thm_convergence_izosga_general {M : ℕ} [NeZero M]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err)
    {B_F : ℝ} (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    {L_f1 : ℝ} (hL_f1_nonneg : 0 ≤ L_f1)
    (hL_f1 : ∀ (W₁ W₂ : Ξ → SignalSpace M_U), AEStronglyMeasurable W₁ P →
      AEStronglyMeasurable W₂ P → (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) → ∀ θ ∈ Θ,
        ‖gradient (auxStageObjXi F H P ω W₁) θ - gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
          L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω))
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ) {μ η ρbar : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hρbar : ρ < ρbar) (T : ℕ)
    (herr_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)) (pathMeasure P T S)) :
    ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar)
          (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ^ 2 ∂(jointMeasure P T S) ≤
      (ρbar / (ρbar - ρ)) *
        ((constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar θ₀ -
            (-twoStageOptVal F W_set Θ H P ω) +
            (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * ρbar * ((T : ℝ) + 1) * η ^ 2) /
          (((T : ℝ) + 1) * η) + (ρbar / 2) * izosgaC1Bar Θ L_f1
            (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1 M) := by
  obtain ⟨W₀, hW₀⟩ := hA.hW_nonempty; obtain ⟨ξ_b, hξ_b⟩ := hB_F.exists
  have hBF_nn : 0 ≤ B_F := (norm_nonneg _).trans (hξ_b θ₀ (hA.hΘ_subset hθ₀) W₀ hW₀)
  have hρbar_pos : 0 < ρbar := hρ_pos.trans hρbar
  refine (thm_convergence_izosga_general_sharp hA horacle hB_F hL_f1_nonneg hL_f1 hρ_pos hfwc
    hθ₀ hμ hη hρbar T herr_int).trans ?_
  have hle := izosgaC1BarSharp_le_izosgaC1Bar Θ L_f1
    (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) hμ.le hBF_nn hA.hL_H1_nonneg M
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hle (div_nonneg hρbar_pos.le zero_le_two)) _)
    (div_nonneg hρbar_pos.le (sub_pos.2 hρbar).le)

/-- Nonnegativity of `avgExpectedOracleErr` under `TwoStageAssumptions` and `InexactOracle`. -/
theorem avgExpectedOracleErr_nonneg (T : ℕ)
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) (μ η : ℝ) {θ₀ : ParamSpace S}
    (hθ₀ : θ₀ ∈ Θ) : 0 ≤ avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀ := by
  rw [avgExpectedOracleErr_apply]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ integral_nonneg_of_ae ?_)
  have hae_path : ∀ᵐ path ∂(pathMeasure P T S), ∀ θ ∈ Θ, 0 ≤ err θ (ω (path t).1) := by
    rw [pathMeasure_def]; exact ae_pi_eval_local (P.prod (stdGaussian (ParamSpace S)))
      ((Measure.quasiMeasurePreserving_fst (μ := P)
        (ν := stdGaussian (ParamSpace S))).ae horacle.err_nonneg) t
  filter_upwards [hae_path] with path hpath
  exact hpath _ (izosgaIterate_mem μ η hA.hΘ_nonempty hA.hΘ_compact.isClosed
    hA.hΘ_convex F H ω oracle hθ₀ path t)

/-- **Moreau-envelope convergence theorem (tuned stepsize `ρbar = 2 ρ`, sharp `√S` scaling)**:
for `ρbar = 2 ρ` and `η = √(Δ_f / (C_2 ρ (T + 1)))` with
`Δ_f ≥ φ^{1/(2ρ)}(θ₀) - (-twoStageOptVal)`, the uniform-iterate output `θ_{t*}` satisfies the
`O(1 / √(T + 1)) + O(Cbar_1 ρ)` squared Moreau-gradient bound. -/
theorem thm_convergence_izosga_tuned_sharp
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) {B_F : ℝ} (hB_F_pos : 0 < B_F)
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    {L_f1 : ℝ} (hL_f1_nonneg : 0 ≤ L_f1)
    (hL_f1 : ∀ (W₁ W₂ : Ξ → SignalSpace M_U), AEStronglyMeasurable W₁ P →
      AEStronglyMeasurable W₂ P → (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) → ∀ θ ∈ Θ,
        ‖gradient (auxStageObjXi F H P ω W₁) θ - gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
          L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω))
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ) {μ : ℝ} (hμ : 0 < μ) (T : ℕ) {Δ_f : ℝ}
    (hΔ_f : constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ) θ₀ -
        (-twoStageOptVal F W_set Θ H P ω) ≤ Δ_f)
    (herr_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      err (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ path t)
        (ω (path t).1)) (pathMeasure P T S)) :
    ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ))
          (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ q.1 q.2)‖ ^ 2
        ∂(jointMeasure P T S) ≤
      8 * (√(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1))) + (1 / 2 : ℝ) *
        izosgaC1BarSharp Θ L_f1 (avgExpectedOracleErr T μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S)
          Θ F H P ω oracle err θ₀) μ B_F L_H1 * ρ) := by
  let f := firstStageObj F W_set H P ω; let η := izosgaTunedStepsize Δ_f B_F L_H0 ρ T S
  have h2ρ_pos : 0 < 2 * ρ := by linarith
  have hρ_lt : ρ < 2 * ρ := by linarith
  have hfc := continuousOn_firstStageObj hA; have hΘ_cl := hA.hΘ_compact.isClosed
  have hΔ_nn : 0 ≤ Δ_f :=
    (sub_nonneg.2 (neg_twoStageOptVal_le_constrainedMoreauEnv hA hfwc h2ρ_pos hρ_lt θ₀)).trans hΔ_f
  have hC1 : 0 ≤ izosgaC1BarSharp Θ L_f1
      (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1 := by
    rw [izosgaC1BarSharp_apply]; have hεbar := avgExpectedOracleErr_nonneg T hA horacle μ η hθ₀
    have hd := Metric.diam_nonneg (s := Θ); have hL1 := hA.hL_H1_nonneg; positivity
  have hrhs_nn : 0 ≤ 8 * (√(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1))) +
      (1 / 2 : ℝ) * izosgaC1BarSharp Θ L_f1
        (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1 * ρ) := by positivity
  have hzero_case : η = 0 → ‖θ₀ - constrainedProx Θ f (2 * ρ) θ₀‖ ^ 2 = 0 →
      ∫ q, ‖∇ (constrainedMoreauEnv Θ f (2 * ρ))
        (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ^ 2 ∂(jointMeasure P T S) = 0 :=
    fun hη0 hsq0 ↦ by
      have hg0 : ‖∇ (constrainedMoreauEnv Θ f (2 * ρ)) θ₀‖ ^ 2 = 0 := by
        rw [norm_gradient_constrainedMoreauEnv_sq_eq hA.hΘ_nonempty hΘ_cl hfc hfwc h2ρ_pos hρ_lt θ₀,
          hsq0, mul_zero]
      rw [show (fun q : SamplePath T Ξ S × Fin (T + 1) ↦ ‖∇ (constrainedMoreauEnv Θ f (2 * ρ))
          (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ^ 2) = fun _ ↦ 0 from
        funext fun q ↦ by rw [hη0, izosgaIterate_eta_zero μ F H ω oracle hθ₀ q.1 q.2, hg0],
        integral_zero]
  by_cases hC2_pos : 0 < izosgaC2 B_F L_H0 S
  · by_cases hΔ_pos : 0 < Δ_f
    · have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
      have hη_pos : 0 < η := by
        rw [show η = _ from izosgaTunedStepsize_apply _ _ _ _ _ _]
        exact Real.sqrt_pos.2 (by positivity)
      refine (thm_convergence_izosga_general_sharp hA horacle hB_F hL_f1_nonneg hL_f1
        hρ_pos hfwc hθ₀ hμ hη_pos hρ_lt T herr_int).trans ?_
      have hη_sq : η ^ 2 = Δ_f / (izosgaC2 B_F L_H0 S * ρ * ((T : ℝ) + 1)) := by
        rw [show η = _ from izosgaTunedStepsize_apply _ _ _ _ _ _]
        exact Real.sq_sqrt (by positivity)
      have hnum : (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * (2 * ρ) * ((T : ℝ) + 1) * η ^ 2 = Δ_f := by
        rw [hη_sq]; field_simp [hC2_pos.ne', hρ_pos.ne', hT_pos.ne']
      have hfrac_le : (constrainedMoreauEnv Θ f (2 * ρ) θ₀ - (-twoStageOptVal F W_set Θ H P ω) +
            (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * (2 * ρ) * ((T : ℝ) + 1) * η ^ 2) /
          (((T : ℝ) + 1) * η) ≤ (2 * Δ_f) / (((T : ℝ) + 1) * η) := by
        rw [hnum]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      set sq_term := √(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1)))
      have hsqrt_eq : (2 * Δ_f) / (((T : ℝ) + 1) * η) = 4 * sq_term := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * Δ_f) / (((T : ℝ) + 1) * η)),
          ← Real.sqrt_sq (by positivity : 0 ≤ 4 * sq_term)]; congr 1
        rw [div_pow, mul_pow, mul_pow, hη_sq, mul_pow,
          Real.sq_sqrt (by positivity : 0 ≤ Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1)))]
        field_simp [hC2_pos.ne', hρ_pos.ne', hT_pos.ne', hΔ_pos.ne']; ring
      have hratio : (2 * ρ) / (2 * ρ - ρ) = 2 := by
        rw [show 2 * ρ - ρ = ρ by ring, mul_div_cancel_right₀ 2 hρ_pos.ne']
      calc ((2 * ρ) / (2 * ρ - ρ)) *
            ((constrainedMoreauEnv Θ f (2 * ρ) θ₀ - (-twoStageOptVal F W_set Θ H P ω) +
                (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * (2 * ρ) * ((T : ℝ) + 1) * η ^ 2) /
              (((T : ℝ) + 1) * η) + (2 * ρ / 2) * izosgaC1BarSharp Θ L_f1
                (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1)
          ≤ 2 * (4 * sq_term + (2 * ρ / 2) * izosgaC1BarSharp Θ L_f1
              (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1) := by
            rw [hratio, ← hsqrt_eq]; gcongr
        _ ≤ 8 * (sq_term + (1 / 2 : ℝ) * izosgaC1BarSharp Θ L_f1
              (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1 * ρ) := by
            nlinarith [hC1, hρ_pos]
    · have hΔ0 : Δ_f = 0 := le_antisymm (not_lt.1 hΔ_pos) hΔ_nn
      obtain ⟨θ_star, -, hmax, hval⟩ := exists_isMaxOn_firstStageObj hA
      have heq_env := constrainedMoreauEnv_eq hA.hΘ_nonempty hΘ_cl hfc hfwc h2ρ_pos hρ_lt θ₀
      have hfp_le : f (constrainedProx Θ f (2 * ρ) θ₀) ≤ twoStageOptVal F W_set Θ H P ω :=
        hval ▸ hmax (constrainedProx_mem hA.hΘ_nonempty hΘ_cl hfc hfwc h2ρ_pos hρ_lt θ₀)
      rw [hzero_case (by rw [show η = _ from izosgaTunedStepsize_apply _ _ _ _ _ _, hΔ0]; simp)
        (by nlinarith [sq_nonneg ‖θ₀ - constrainedProx Θ f (2 * ρ) θ₀‖, hΔ_f, hΔ0, heq_env,
          hfp_le, hρ_pos])]; exact hrhs_nn
  · have hC2_0 : izosgaC2 B_F L_H0 S = 0 :=
      le_antisymm (not_lt.1 hC2_pos) (izosgaC2_nonneg B_F L_H0 S)
    have hη0 : η = 0 := by rw [show η = _ from izosgaTunedStepsize_apply _ _ _ _ _ _, hC2_0]; simp
    by_cases hS0 : S = 0
    · subst hS0; rw [hzero_case hη0 (by
        have hv0 : θ₀ - constrainedProx Θ f (2 * ρ) θ₀ = 0 := by ext i; exact Fin.elim0 i
        rw [hv0, norm_zero, zero_pow two_ne_zero])]; exact hrhs_nn
    · have hS_pos : (0 : ℝ) < (S : ℝ) ^ 2 + 2 * (S : ℝ) := by
        have : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hS0); positivity
      have hLH0_0 : L_H0 = 0 := by
        rw [izosgaC2_apply] at hC2_0
        rcases mul_eq_zero.1 hC2_0 with h1 | h2
        · rcases mul_eq_zero.1 h1 with h3 | hLH0_sq
          · exact absurd h3 (by positivity : (0 : ℝ) < 4 * B_F ^ 2).ne'
          · exact sq_eq_zero_iff.1 hLH0_sq
        · exact absurd h2 hS_pos.ne'
      have hf_const : ∀ θ : ParamSpace S,
          firstStageObj F W_set H P ω θ = firstStageObj F W_set H P ω θ₀ := fun θ ↦ by
        simp only [firstStageObj_def]; refine integral_congr_ae (hA.hH_lip0.mono fun ξ hlip ↦ ?_)
        have hHeq : H θ (ω ξ) = H θ₀ (ω ξ) :=
          dist_le_zero.1 (by simpa [hLH0_0] using hlip.dist_le_mul θ θ₀)
        simp [secondStageVal_def, hHeq]
      have heq_env := constrainedMoreauEnv_eq hA.hΘ_nonempty hΘ_cl hfc hfwc h2ρ_pos hρ_lt θ₀
      have hle_env := constrainedMoreauEnv_le hA.hΘ_nonempty hΘ_cl hfc hfwc h2ρ_pos hρ_lt θ₀ hθ₀
      rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle_env
      rw [hf_const (constrainedProx Θ f (2 * ρ) θ₀)] at heq_env
      rw [hzero_case hη0 (by nlinarith [sq_nonneg ‖θ₀ - constrainedProx Θ f (2 * ρ) θ₀‖,
        heq_env, hle_env, hρ_pos])]; exact hrhs_nn

/-- **Moreau-envelope convergence theorem (tuned stepsize `ρbar = 2 ρ`, positive integer `M`)**:
for any `[NeZero M]`, `ρbar = 2 ρ`, and `η = √(Δ_f / (C_2 ρ (T + 1)))` with
`Δ_f ≥ φ^{1/(2ρ)}(θ₀) - (-twoStageOptVal)`, the uniform-iterate output `θ_{t*}` satisfies the
`8 (√(Δ_f ρ C_2 / (4 (T + 1))) + (1 / 2) Cbar_1 ρ)` squared Moreau-gradient bound. -/
theorem thm_convergence_izosga_tuned {M : ℕ} [NeZero M]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) {B_F : ℝ} (hB_F_pos : 0 < B_F)
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    {L_f1 : ℝ} (hL_f1_nonneg : 0 ≤ L_f1)
    (hL_f1 : ∀ (W₁ W₂ : Ξ → SignalSpace M_U), AEStronglyMeasurable W₁ P →
      AEStronglyMeasurable W₂ P → (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) → ∀ θ ∈ Θ,
        ‖gradient (auxStageObjXi F H P ω W₁) θ - gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
          L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω))
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ) {μ : ℝ} (hμ : 0 < μ) (T : ℕ) {Δ_f : ℝ}
    (hΔ_f : constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ) θ₀ -
        (-twoStageOptVal F W_set Θ H P ω) ≤ Δ_f)
    (herr_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      err (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ path t)
        (ω (path t).1)) (pathMeasure P T S)) :
    ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ))
          (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ q.1 q.2)‖ ^ 2
        ∂(jointMeasure P T S) ≤
      8 * (√(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1))) + (1 / 2 : ℝ) *
        izosgaC1Bar Θ L_f1 (avgExpectedOracleErr T μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S)
          Θ F H P ω oracle err θ₀) μ B_F L_H1 M * ρ) := by
  refine (thm_convergence_izosga_tuned_sharp hA horacle hB_F_pos hB_F hL_f1_nonneg hL_f1
    hρ_pos hfwc hθ₀ hμ T hΔ_f herr_int).trans ?_
  have hle := izosgaC1BarSharp_le_izosgaC1Bar Θ L_f1
    (avgExpectedOracleErr T μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H P ω oracle err θ₀)
    hμ.le hB_F_pos.le hA.hL_H1_nonneg M
  nlinarith [hρ_pos, hle]

/-- **Moreau-envelope convergence theorem under `TwoStageAssumptions` and `InexactOracle` alone**:
there exist problem regularity constants `B_F > 0`, `L_{f,1} > 0`, and `ρ > 0` (with `firstStageObj`
`ρ`-weakly concave on `Θ`) such that both the general-stepsize bound (`ρbar > ρ`, `η > 0`) and the
tuned-stepsize bound (`ρbar = 2 ρ`, `η = izosgaTunedStepsize`) hold for every horizon `T`, initial
point `θ₀ ∈ Θ`, and smoothing parameter `μ > 0`. -/
theorem thm_convergence_izosga {M : ℕ} [NeZero M]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) :
    ∃ B_F L_f1 ρ : ℝ, 0 < B_F ∧ 0 < L_f1 ∧ 0 < ρ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω) ∧
      (∀ {θ₀ : ParamSpace S}, θ₀ ∈ Θ → ∀ {μ η ρbar : ℝ}, 0 < μ → 0 < η → ρ < ρbar →
        ∀ (T : ℕ), (∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
          err (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1))
          (pathMeasure P T S)) →
        ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar)
              (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ^ 2 ∂(jointMeasure P T S) ≤
          (ρbar / (ρbar - ρ)) *
            ((constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar θ₀ -
                (-twoStageOptVal F W_set Θ H P ω) +
                (1 / 2 : ℝ) * izosgaC2 B_F L_H0 S * ρbar * ((T : ℝ) + 1) * η ^ 2) /
              (((T : ℝ) + 1) * η) + (ρbar / 2) * izosgaC1Bar Θ L_f1
                (avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) μ B_F L_H1 M)) ∧
      (∀ {θ₀ : ParamSpace S}, θ₀ ∈ Θ → ∀ {μ : ℝ}, 0 < μ → ∀ (T : ℕ) {Δ_f : ℝ},
        constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ) θ₀ -
            (-twoStageOptVal F W_set Θ H P ω) ≤ Δ_f →
        (∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
          err (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ path t)
            (ω (path t).1)) (pathMeasure P T S)) →
        ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ))
              (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ q.1 q.2)‖
              ^ 2 ∂(jointMeasure P T S) ≤
          8 * (√(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1))) + (1 / 2 : ℝ) *
            izosgaC1Bar Θ L_f1 (avgExpectedOracleErr T μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S)
              Θ F H P ω oracle err θ₀) μ B_F L_H1 M * ρ)) := by
  obtain ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hBF, hLf1, hfwc⟩ :=
    exists_convergence_constants hA
  refine ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hfwc, ?_, ?_⟩
  · intro θ₀ hθ₀ μ η ρbar hμ hη hρbar T herr_int
    exact thm_convergence_izosga_general hA horacle hBF hLf1_pos.le hLf1 hρ_pos hfwc
      hθ₀ hμ hη hρbar T herr_int
  · intro θ₀ hθ₀ μ hμ T Δ_f hΔ_f herr_int
    exact thm_convergence_izosga_tuned hA horacle hBF_pos hBF hLf1_pos.le hLf1 hρ_pos hfwc
      hθ₀ hμ T hΔ_f herr_int

end ConvergenceTheorems
end Papers.arxiv_2410_24154
