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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_24154.BeamformingWitness
public import Papers.arxiv_2410_24154.ConvergenceAnalysis

/-!
# Iteration Complexity and Łojasiewicz Inexact-Oracle Error Propagation

Formalizes the iteration-complexity remark (`\label{remark: complexity}`, `iZoSGA_TWC.tex:450-458`),
Section IV (`\label{sec: compatibility of assumptions}`, `\eqref{eqn: Lojasiewicz}`,
`\eqref{eqn: natural error criterion}`, `iZoSGA_TWC.tex:463-496`), and end-to-end joint
instantiations on both single-antenna (`S = 1, M = 1, K = 1`) and multi-antenna, multi-element
(`S = 2, M = 2, K = 1`) passive IRS weighted-sumrate models of Pougkakiotis, Hashmi, and
Kalogerias (`arXiv:2410.24154v1`) under standard Lean axioms:

1. **Expected Moreau-gradient `L¹` bounds and `Θ(S^2 ε^{-4})` iteration complexity**:
   probability-space `𝔼[g] ≤ √(𝔼[g²])` bound (`remark_moreauGrad_l1_le_sqrt_l2`), subadditive
   square-root decompositions `remark_convergence_l1_bound_sharp` and `remark_convergence_l1_bound`,
   explicit complexity threshold `izosgaComplexityThreshold` scaling as `Θ(S^2 ε^{-4})`, and
   `ε + √(8 diam(Θ) ρ L_{f,1}) √εbar` stationarity guarantees `remark_complexity_eps_bound` and
   `remark_complexity_eps_bound_exists` for smoothing `μ = c_μ / √(M (T + 1))`.
2. **Łojasiewicz error bound and natural suboptimality oracles**:
   `SatisfiesLojasiewicz`, `NaturalSuboptimalityOracle`, nonnegativity
   `NaturalSuboptimalityOracle.err_nat_nonneg`, reduction
   `NaturalSuboptimalityOracle.toInexactOracle` with `err(θ, ω') = C_H · err_nat(θ, ω')^{η_L}`,
   and convergence and complexity corollaries `thm_convergence_izosga_lojasiewicz`,
   `cor_complexity_izosga_lojasiewicz`, and `cor_complexity_izosga_lojasiewicz_exists`.
3. **Intended-domain passive IRS witnesses (`S = 1, M = 1` and `S = 2, M = 2`)**:
   `irsWitness_satisfiesLojasiewicz` (`η_L = 1`), `irsWitness_inexactSuboptimalityOracle`,
   `irsWitness_izosga_convergence`, and multi-antenna `irsMultiWitness_satisfiesLojasiewicz`
   (`η_L = 1 / 2`), `irsMultiWitness_inexactSuboptimalityOracle`, and
   `irsMultiWitness_izosga_convergence`.

## Main declarations

- `remark_moreauGrad_l1_le_sqrt_l2`, `remark_convergence_l1_bound_sharp`,
  `remark_convergence_l1_bound`, `izosgaComplexityThreshold`, `remark_complexity_eps_bound`,
  `remark_complexity_eps_bound_exists`
- `SatisfiesLojasiewicz`, `NaturalSuboptimalityOracle`, `avgExpectedPoweredSubopt`,
  `NaturalSuboptimalityOracle.err_nat_nonneg`, `NaturalSuboptimalityOracle.toInexactOracle`,
  `thm_convergence_izosga_lojasiewicz`, `cor_complexity_izosga_lojasiewicz`,
  `cor_complexity_izosga_lojasiewicz_exists`
- `irsWitness_inexactOracle`, `irsWitness_satisfiesLojasiewicz`,
  `irsWitness_inexactSuboptimalityOracle`, `irsWitness_izosga_convergence`
- `irsMultiWitness_inexactOracle`, `irsMultiWitness_satisfiesLojasiewicz`,
  `irsMultiWitness_inexactSuboptimalityOracle`, `irsMultiWitness_izosga_convergence`

## Source correspondence

- `iZoSGA_TWC.tex:450-458` (`\label{remark: complexity}`, Remark 2):
  `remark_moreauGrad_l1_le_sqrt_l2`, `remark_convergence_l1_bound_sharp`,
  `remark_convergence_l1_bound`, `izosgaComplexityThreshold`, `remark_complexity_eps_bound`,
  `remark_complexity_eps_bound_exists`.
- `iZoSGA_TWC.tex:463-496` (`\label{sec: compatibility of assumptions}`,
  `\eqref{eqn: Lojasiewicz}`, `\eqref{eqn: natural error criterion}`):
  `SatisfiesLojasiewicz`, `NaturalSuboptimalityOracle`,
  `NaturalSuboptimalityOracle.toInexactOracle`, `thm_convergence_izosga_lojasiewicz`,
  `cor_complexity_izosga_lojasiewicz`, `cor_complexity_izosga_lojasiewicz_exists`.
- `iZoSGA_TWC.tex:512-536` (Section V passive IRS weighted-sumrate model):
  `irsWitness_satisfiesLojasiewicz`, `irsWitness_izosga_convergence`,
  `irsMultiWitness_satisfiesLojasiewicz`, `irsMultiWitness_izosga_convergence`.

## Formalization Notes

Because `izosgaC2 B_F L_H0 S = 4 B_F^2 L_{H,0}^2 (S^2 + 2 S)` grows quadratically in `S` and enters
under two nested square roots in `remark_convergence_l1_bound`, driving the optimization term below
`ε / 2` requires `T + 1 ≥ Θ(S^2 ε^{-4})` iterations (`izosgaComplexityThreshold`) rather than the
`O(√S ε^{-4})` rate written in `iZoSGA_TWC.tex:458, 491` (refuted by `erratum4_counterexample` in
`DomainCounterexamples.lean`; see `README.md#formalization-notes` §4).
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal Gradient

namespace Papers.arxiv_2410_24154

/-! ### 1. Expected `L¹` Moreau-Gradient Bound and `Θ(S^2 ε^{-4})` Complexity -/

section ComplexityRemark

private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √a + √b)]
  refine Real.sqrt_le_sqrt ?_
  calc a + b = (√a) ^ 2 + (√b) ^ 2 := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (√a) ^ 2 + 2 * √a * √b + (√b) ^ 2 := by nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    _ = (√a + √b) ^ 2 := by ring

private lemma sqrt_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    √(a + b + c) ≤ √a + √b + √c := by
  have h1 := sqrt_add_le_add_sqrt (add_nonneg ha hb) hc
  have h2 := sqrt_add_le_add_sqrt ha hb
  linarith

private lemma integral_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ}
    (hg_int : Integrable g ν) (hg_sq_int : Integrable (fun a ↦ g a ^ 2) ν) :
    ∫ a, g a ∂ν ≤ √(∫ a, g a ^ 2 ∂ν) := by
  have hstep : ∀ s : ℝ, 0 < s → ∫ a, g a ∂ν ≤ ((∫ a, g a ^ 2 ∂ν) / s + s) / 2 := fun s hs ↦ by
    have hpt : ∀ a, g a ≤ (1 / (2 * s)) * g a ^ 2 + s / 2 := fun a ↦ by
      have hsq : 0 ≤ (g a - s) ^ 2 := sq_nonneg (g a - s)
      have hmul : 2 * s * g a ≤ g a ^ 2 + s ^ 2 := by nlinarith
      calc g a = (2 * s * g a) / (2 * s) := by field_simp [hs.ne']
        _ ≤ (g a ^ 2 + s ^ 2) / (2 * s) := div_le_div_of_nonneg_right hmul (by positivity)
        _ = (1 / (2 * s)) * g a ^ 2 + s / 2 := by field_simp [hs.ne']
    have hrhs_int : Integrable (fun a ↦ (1 / (2 * s)) * g a ^ 2 + s / 2) ν :=
      (hg_sq_int.const_mul (1 / (2 * s))).add (integrable_const (s / 2))
    refine (integral_mono hg_int hrhs_int hpt).trans_eq ?_
    rw [integral_add (hg_sq_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const]; simp; field_simp [hs.ne']
  set E2 := ∫ a, g a ^ 2 ∂ν
  have hE2_nn : 0 ≤ E2 := integral_nonneg fun a ↦ sq_nonneg (g a)
  by_cases hE2_pos : 0 < E2
  · have hs_pos : 0 < √E2 := Real.sqrt_pos.2 hE2_pos
    refine (hstep √E2 hs_pos).trans_eq ?_
    have hdiv : E2 / √E2 = √E2 := by
      rw [div_eq_iff hs_pos.ne']; exact (Real.mul_self_sqrt hE2_nn).symm
    rw [hdiv]; ring
  · have hE2_0 : E2 = 0 := le_antisymm (not_lt.1 hE2_pos) hE2_nn
    rw [hE2_0, Real.sqrt_zero]
    by_contra hlt; push Not at hlt
    have hle := hstep (∫ a, g a ∂ν) hlt
    rw [hE2_0, zero_div, zero_add] at hle; linarith

variable {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
  {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
  {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}

/-- Expected Moreau-gradient norm `𝔼[‖∇ φ^{1/ρbar}(θ_{t*})‖]` is bounded above by the
root-mean-square `√(𝔼[‖∇ φ^{1/ρbar}(θ_{t*})‖²])`. -/
theorem remark_moreauGrad_l1_le_sqrt_l2 {T : ℕ}
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err)
    {ρ ρbar : ℝ} (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω))
    (hρbar_pos : 0 < ρbar) (hρ_lt : ρ < ρbar) (μ η : ℝ) {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ) :
    ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar)
          (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ∂(jointMeasure P T S) ≤
      √(∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar)
            (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ^ 2 ∂(jointMeasure P T S)) := by
  have hg_cont : Continuous (fun u : ParamSpace S ↦
      ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) ρbar) u‖) :=
    (continuous_gradient_constrainedMoreauEnv hA.hΘ_nonempty hA.hΘ_compact.isClosed
      (continuousOn_firstStageObj hA) hfwc hρbar_pos hρ_lt).norm
  exact integral_le_sqrt_integral_sq
    (integrable_jointMeasure_continuous_izosgaIterate hA horacle μ η hθ₀ hg_cont)
    (integrable_jointMeasure_continuous_izosgaIterate hA horacle μ η hθ₀ (hg_cont.pow 2))

/-- Expected `L¹` Moreau-gradient bound for `iZoSGA` with tuned stepsize and sharp `√S` scaling,
separating the `O((T + 1)^{-1/4})` optimization term, the `O(√μ S^{1/4})` smoothing bias term, and
the `O(√εbar)` inexact-oracle propagation term. -/
theorem remark_convergence_l1_bound_sharp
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
          (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ q.1 q.2)‖
        ∂(jointMeasure P T S) ≤
      √(8 * √(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1)))) +
        √(16 * Metric.diam Θ * ρ * μ * B_F * L_H1 * √(S : ℝ)) +
        √(8 * Metric.diam Θ * ρ * L_f1) *
          √(avgExpectedOracleErr T μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S)
            Θ F H P ω oracle err θ₀) := by
  let η := izosgaTunedStepsize Δ_f B_F L_H0 ρ T S
  let εbar := avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀
  have h2ρ_pos : 0 < 2 * ρ := by linarith
  have hρ_lt : ρ < 2 * ρ := by linarith
  have hεbar_nn : 0 ≤ εbar := avgExpectedOracleErr_nonneg T hA horacle μ η hθ₀
  have hd_nn : 0 ≤ Metric.diam Θ := Metric.diam_nonneg
  have hLH1_nn := hA.hL_H1_nonneg
  refine (remark_moreauGrad_l1_le_sqrt_l2 hA horacle hfwc h2ρ_pos hρ_lt μ η hθ₀).trans ?_
  refine (Real.sqrt_le_sqrt (thm_convergence_izosga_tuned_sharp hA horacle hB_F_pos hB_F
    hL_f1_nonneg hL_f1 hρ_pos hfwc hθ₀ hμ T hΔ_f herr_int)).trans ?_
  have hrw : 8 * (√(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1))) +
        (1 / 2 : ℝ) * izosgaC1BarSharp Θ L_f1 εbar μ B_F L_H1 * ρ) =
      8 * √(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1))) +
        16 * Metric.diam Θ * ρ * μ * B_F * L_H1 * √(S : ℝ) +
        (8 * Metric.diam Θ * ρ * L_f1) * εbar := by
    rw [izosgaC1BarSharp_apply]; ring
  rw [hrw, ← Real.sqrt_mul (by positivity : 0 ≤ 8 * Metric.diam Θ * ρ * L_f1)]
  exact sqrt_add_three_le (by positivity) (by positivity) (by positivity)

/-- Expected `L¹` Moreau-gradient bound for `iZoSGA` with tuned stepsize and positive integer
factor `[NeZero M]`. -/
theorem remark_convergence_l1_bound {M : ℕ} [NeZero M]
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
          (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ q.1 q.2)‖
        ∂(jointMeasure P T S) ≤
      √(8 * √(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1)))) +
        √(16 * Metric.diam Θ * ρ * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ))) +
        √(8 * Metric.diam Θ * ρ * L_f1) *
          √(avgExpectedOracleErr T μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S)
            Θ F H P ω oracle err θ₀) := by
  refine (remark_convergence_l1_bound_sharp hA horacle hB_F_pos hB_F hL_f1_nonneg hL_f1
    hρ_pos hfwc hθ₀ hμ T hΔ_f herr_int).trans ?_
  have hM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hle_sqrt : √(S : ℝ) ≤ √((M : ℝ) * (S : ℝ)) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left (Nat.cast_nonneg S) hM)
  have hd_nn : 0 ≤ Metric.diam Θ := Metric.diam_nonneg
  have hLH1_nn := hA.hL_H1_nonneg
  gcongr

/-- Explicit iteration-complexity threshold guaranteeing that the optimization and zeroth-order
smoothing terms in `remark_convergence_l1_bound` are each at most `ε / 2` when the smoothing
radius is chosen as `μ = c_μ / √(M (T + 1))`. -/
noncomputable def izosgaComplexityThreshold {S : ℕ} (Θ : Set (ParamSpace S))
    (Δ_f ρ B_F L_H0 L_H1 c_μ ε : ℝ) : ℝ :=
  max (256 * Δ_f * ρ * izosgaC2 B_F L_H0 S / ε ^ 4)
    ((64 * Metric.diam Θ * ρ * B_F * L_H1 * c_μ) ^ 2 * (S : ℝ) / ε ^ 4)

@[simp, grind =]
theorem izosgaComplexityThreshold_apply {S : ℕ} (Θ : Set (ParamSpace S))
    (Δ_f ρ B_F L_H0 L_H1 c_μ ε : ℝ) :
    izosgaComplexityThreshold Θ Δ_f ρ B_F L_H0 L_H1 c_μ ε =
      max (256 * Δ_f * ρ * izosgaC2 B_F L_H0 S / ε ^ 4)
        ((64 * Metric.diam Θ * ρ * B_F * L_H1 * c_μ) ^ 2 * (S : ℝ) / ε ^ 4) := by
  rw [izosgaComplexityThreshold]

/-- Explicit `ε + √(8 diam(Θ) ρ L_{f,1}) √εbar` stationarity guarantee for `iZoSGA` when the
smoothing parameter is chosen as `μ = c_μ / √(M (T + 1))` (`c_μ > 0`) and `T + 1` meets
`izosgaComplexityThreshold`. -/
theorem remark_complexity_eps_bound {M : ℕ} [NeZero M]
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
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ) {c_μ ε : ℝ} (hc_μ : 0 < c_μ) (hε : 0 < ε)
    (T : ℕ) {Δ_f : ℝ}
    (hΔ_f : constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ) θ₀ -
        (-twoStageOptVal F W_set Θ H P ω) ≤ Δ_f)
    (hT : izosgaComplexityThreshold Θ Δ_f ρ B_F L_H0 L_H1 c_μ ε ≤ (T : ℝ) + 1)
    (herr_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      err (izosgaIterate (c_μ / √((M : ℝ) * ((T : ℝ) + 1)))
        (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ path t)
        (ω (path t).1)) (pathMeasure P T S)) :
    let μ := c_μ / √((M : ℝ) * ((T : ℝ) + 1))
    let η := izosgaTunedStepsize Δ_f B_F L_H0 ρ T S
    ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ))
          (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ∂(jointMeasure P T S) ≤
      ε + √(8 * Metric.diam Θ * ρ * L_f1) *
        √(avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) := by
  intro μ η
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hμ_pos : 0 < μ := div_pos hc_μ (Real.sqrt_pos.2 (mul_pos hM_pos hT_pos))
  have h2ρ_pos : 0 < 2 * ρ := by linarith
  have hρ_lt : ρ < 2 * ρ := by linarith
  have hΔ_nn : 0 ≤ Δ_f :=
    (sub_nonneg.2 (neg_twoStageOptVal_le_constrainedMoreauEnv hA hfwc h2ρ_pos hρ_lt θ₀)).trans hΔ_f
  have hC2_nn : 0 ≤ izosgaC2 B_F L_H0 S := izosgaC2_nonneg B_F L_H0 S
  have hd_nn : 0 ≤ Metric.diam Θ := Metric.diam_nonneg
  have hLH1_nn := hA.hL_H1_nonneg
  rw [izosgaComplexityThreshold_apply, max_le_iff] at hT
  obtain ⟨hT1, hT2⟩ := hT
  refine (remark_convergence_l1_bound (M := M) hA horacle hB_F_pos hB_F hL_f1_nonneg hL_f1
    hρ_pos hfwc hθ₀ hμ_pos T hΔ_f herr_int).trans ?_
  have hterm1 : √(8 * √(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1)))) ≤ ε / 2 := by
    have h1 : Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1)) ≤ (ε ^ 2 / 32) ^ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((T : ℝ) + 1))]
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).1 hT1
      nlinarith
    have h2 : 8 * √(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1))) ≤ (ε / 2) ^ 2 := by
      have hsq := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity : 0 ≤ ε ^ 2 / 32)] at hsq; linarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by positivity : 0 ≤ ε / 2))
  have hterm2 : √(16 * Metric.diam Θ * ρ * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ))) ≤ ε / 2 := by
    have hμ_prod : μ * √((M : ℝ) * (S : ℝ)) = c_μ * √((S : ℝ) / ((T : ℝ) + 1)) := by
      dsimp only [μ]
      have hM_sq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 hM_pos
      have hT_sq : (0 : ℝ) < √((T : ℝ) + 1) := Real.sqrt_pos.2 hT_pos
      rw [Real.sqrt_mul hM_pos.le, Real.sqrt_mul hM_pos.le,
        Real.sqrt_div (Nat.cast_nonneg S)]
      field_simp [hM_sq.ne', hT_sq.ne']
    have h3 : √((S : ℝ) / ((T : ℝ) + 1)) * (64 * Metric.diam Θ * ρ * B_F * L_H1 * c_μ) ≤
        ε ^ 2 := by
      have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 4)).1 hT2
      have hdiv : ((64 * Metric.diam Θ * ρ * B_F * L_H1 * c_μ) ^ 2) *
          ((S : ℝ) / ((T : ℝ) + 1)) ≤ (ε ^ 2) ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hT_pos]; nlinarith
      have hsq := Real.sqrt_le_sqrt hdiv
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_sq (by positivity : 0 ≤ ε ^ 2), mul_comm] at hsq
    have h4 : 16 * Metric.diam Θ * ρ * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ)) ≤ (ε / 2) ^ 2 := by
      have hrw : 16 * Metric.diam Θ * ρ * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ)) =
          (1 / 4 : ℝ) * (√((S : ℝ) / ((T : ℝ) + 1)) *
            (64 * Metric.diam Θ * ρ * B_F * L_H1 * c_μ)) := by
        calc 16 * Metric.diam Θ * ρ * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ))
            = (16 * Metric.diam Θ * ρ * B_F * L_H1) * (μ * √((M : ℝ) * (S : ℝ))) := by ring
          _ = (16 * Metric.diam Θ * ρ * B_F * L_H1) * (c_μ * √((S : ℝ) / ((T : ℝ) + 1))) := by
              rw [hμ_prod]
          _ = (1 / 4 : ℝ) * (√((S : ℝ) / ((T : ℝ) + 1)) *
                (64 * Metric.diam Θ * ρ * B_F * L_H1 * c_μ)) := by ring
      linarith
    exact (Real.sqrt_le_sqrt h4).trans_eq (Real.sqrt_sq (by positivity : 0 ≤ ε / 2))
  linarith

/-- Self-contained iteration-complexity bound under `TwoStageAssumptions` and `InexactOracle`
alone, deriving `(B_F, L_{f,1}, ρ)` directly without auxiliary regularity binders. -/
theorem remark_complexity_eps_bound_exists {M : ℕ} [NeZero M]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err : ParamSpace S → Ω → ℝ}
    (horacle : InexactOracle F W_set Θ H P ω oracle err) :
    ∃ B_F L_f1 ρ : ℝ, 0 < B_F ∧ 0 < L_f1 ∧ 0 < ρ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω) ∧
      ∀ {θ₀ : ParamSpace S}, θ₀ ∈ Θ → ∀ {c_μ ε : ℝ}, 0 < c_μ → 0 < ε →
        ∀ (T : ℕ) {Δ_f : ℝ},
          constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ) θ₀ -
              (-twoStageOptVal F W_set Θ H P ω) ≤ Δ_f →
          izosgaComplexityThreshold Θ Δ_f ρ B_F L_H0 L_H1 c_μ ε ≤ (T : ℝ) + 1 →
          (∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
            err (izosgaIterate (c_μ / √((M : ℝ) * ((T : ℝ) + 1)))
              (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ path t)
              (ω (path t).1)) (pathMeasure P T S)) →
          let μ := c_μ / √((M : ℝ) * ((T : ℝ) + 1))
          let η := izosgaTunedStepsize Δ_f B_F L_H0 ρ T S
          ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ))
                (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ∂(jointMeasure P T S) ≤
            ε + √(8 * Metric.diam Θ * ρ * L_f1) *
              √(avgExpectedOracleErr T μ η Θ F H P ω oracle err θ₀) := by
  obtain ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hBF, hLf1, hfwc⟩ :=
    exists_convergence_constants hA
  refine ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hfwc, ?_⟩
  intro θ₀ hθ₀ c_μ ε hc_μ hε T Δ_f hΔ_f hT herr_int
  exact remark_complexity_eps_bound (M := M) hA horacle hBF_pos hBF hLf1_pos.le hLf1
    hρ_pos hfwc hθ₀ hc_μ hε T hΔ_f hT herr_int

end ComplexityRemark

/-! ### 2. Łojasiewicz Error Bound and Natural Suboptimality Oracles -/

section LojasiewiczErrorControl

/-- Uniform Łojasiewicz error bound for the second-stage problem on `W_set`: for `P`-almost every
`ξ`, every `θ ∈ Θ`, and every `W ∈ W_set`, the distance from `W` to `secondStageArgMax` is bounded
by `C_H` times the `η_L`-th power of the second-stage objective suboptimality gap. -/
structure SatisfiesLojasiewicz {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (W_set : Set (SignalSpace M_U))
    (Θ : Set (ParamSpace S)) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (C_H η_L : ℝ) : Prop where
  /-- Positivity of the uniform Łojasiewicz constant `C_H`. -/
  hC_H_pos : 0 < C_H
  /-- Positivity of the uniform Łojasiewicz exponent `η_L`. -/
  hη_L_pos : 0 < η_L
  /-- Almost-sure Łojasiewicz distance-to-suboptimality inequality uniformly on `Θ × W_set`. -/
  h_loj : ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, ∀ W ∈ W_set,
    Metric.infDist W (secondStageArgMax F W_set H θ (ω ξ)) ≤
      C_H * (secondStageVal F W_set H θ (ω ξ) - F W (H θ (ω ξ))) ^ η_L

/-- Inexact second-stage oracle satisfying the natural objective-gap suboptimality criterion
`max_{W ∈ W_set} F(W, H(θ, ω)) - F(oracle(θ, ω), H(θ, ω)) ≤ err_nat(θ, ω)`. -/
structure NaturalSuboptimalityOracle {S M_U : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (W_set : Set (SignalSpace M_U))
    (Θ : Set (ParamSpace S)) (H : ParamSpace S → Ω → SignalSpace M_U)
    (P : Measure Ξ) (ω : Ξ → Ω) (oracle : ParamSpace S → Ω → SignalSpace M_U)
    (err_nat : ParamSpace S → Ω → ℝ) : Prop where
  /-- Joint Borel measurability of `(θ, ω') ↦ oracle θ ω'`. -/
  horacle_meas : Measurable (Function.uncurry oracle)
  /-- Joint Borel measurability of `(θ, ω') ↦ err_nat θ ω'`. -/
  herr_nat_meas : Measurable (Function.uncurry err_nat)
  /-- Almost-sure feasibility `oracle θ (ω ξ) ∈ W_set` uniformly on `Θ`. -/
  horacle_mem : ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, oracle θ (ω ξ) ∈ W_set
  /-- Almost-sure second-stage objective suboptimality bound uniformly on `Θ`. -/
  h_subopt : ∀ᵐ ξ ∂P, ∀ θ ∈ Θ,
    secondStageVal F W_set H θ (ω ξ) - F (oracle θ (ω ξ)) (H θ (ω ξ)) ≤ err_nat θ (ω ξ)

/-- Trajectory-averaged expected `η_L`-powered suboptimality error
`(1 / (T + 1)) * ∑_{t = 0}^T 𝔼[err_nat(θ_t, ω_t)^{η_L}]`. -/
noncomputable def avgExpectedPoweredSubopt {S M_U : ℕ} (T : ℕ) {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (μ η η_L : ℝ) (Θ : Set (ParamSpace S)) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (P : Measure Ξ) (ω : Ξ → Ω)
    (oracle : ParamSpace S → Ω → SignalSpace M_U) (err_nat : ParamSpace S → Ω → ℝ)
    (θ₀ : ParamSpace S) : ℝ :=
  (1 / ((T : ℝ) + 1)) * ∑ t : Fin (T + 1),
    ∫ path, (err_nat (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)) ^ η_L
      ∂(pathMeasure P T S)

@[simp, grind =]
theorem avgExpectedPoweredSubopt_apply {S M_U : ℕ} (T : ℕ) {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (μ η η_L : ℝ) (Θ : Set (ParamSpace S)) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (P : Measure Ξ) (ω : Ξ → Ω)
    (oracle : ParamSpace S → Ω → SignalSpace M_U) (err_nat : ParamSpace S → Ω → ℝ)
    (θ₀ : ParamSpace S) :
    avgExpectedPoweredSubopt T μ η η_L Θ F H P ω oracle err_nat θ₀ =
      (1 / ((T : ℝ) + 1)) * ∑ t : Fin (T + 1),
        ∫ path, (err_nat (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)) ^ η_L
          ∂(pathMeasure P T S) := by rw [avgExpectedPoweredSubopt]

/-- Non-vacuity witness for `SatisfiesLojasiewicz`: the quadratic second-stage objective
`F(W, z) = -‖W‖²` on `Metric.closedBall 0 R` (`0 ≤ R`) satisfies `SatisfiesLojasiewicz` with
`C_H = 1` and Łojasiewicz exponent `η_L = 1 / 2`. -/
theorem satisfiesLojasiewicz_neg_norm_sq {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ξ]
    {Θ : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
    {P : Measure Ξ} {ω : Ξ → Ω} {R : ℝ} (hR : 0 ≤ R) :
    SatisfiesLojasiewicz (fun (W _ : SignalSpace M_U) ↦ -‖W‖ ^ 2)
      (Metric.closedBall (0 : SignalSpace M_U) R) Θ H P ω 1 (1 / 2 : ℝ) where
  hC_H_pos := zero_lt_one
  hη_L_pos := by positivity
  h_loj := Filter.Eventually.of_forall fun ξ θ _ W _ ↦ by
    have h0_mem : (0 : SignalSpace M_U) ∈ Metric.closedBall (0 : SignalSpace M_U) R := by simp [hR]
    have h0_arg : (0 : SignalSpace M_U) ∈
        secondStageArgMax (fun (W' _ : SignalSpace M_U) ↦ -‖W'‖ ^ 2)
          (Metric.closedBall (0 : SignalSpace M_U) R) H θ (ω ξ) := by
      rw [mem_secondStageArgMax_iff]
      exact ⟨h0_mem, isMaxOn_iff.2 fun W' _ ↦ by simp⟩
    have hval0 : secondStageVal (fun (W' _ : SignalSpace M_U) ↦ -‖W'‖ ^ 2)
        (Metric.closedBall (0 : SignalSpace M_U) R) H θ (ω ξ) = 0 := by
      have heq := secondStageObj_eq_secondStageVal_of_mem h0_arg
      simpa using heq.symm
    calc Metric.infDist W (secondStageArgMax (fun (W' _ : SignalSpace M_U) ↦ -‖W'‖ ^ 2)
            (Metric.closedBall (0 : SignalSpace M_U) R) H θ (ω ξ))
        ≤ dist W 0 := Metric.infDist_le_dist_of_mem h0_arg
      _ = ‖W‖ := by simp
      _ = 1 * (0 - (-‖W‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [one_mul, sub_neg_eq_add, zero_add, ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (norm_nonneg W)]
      _ = 1 * (secondStageVal (fun (W' _ : SignalSpace M_U) ↦ -‖W'‖ ^ 2)
            (Metric.closedBall (0 : SignalSpace M_U) R) H θ (ω ξ) - (-‖W‖ ^ 2)) ^ (1 / 2 : ℝ) := by
          rw [hval0]

section LojasiewiczOracleReduction

variable {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
  {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
  {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}

/-- Nonnegativity of the natural suboptimality error `err_nat` almost surely on `Θ`. -/
theorem NaturalSuboptimalityOracle.err_nat_nonneg
    (hF_cont : Continuous (Function.uncurry F)) (hW_cpct : IsCompact W_set)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err_nat : ParamSpace S → Ω → ℝ}
    (hnat : NaturalSuboptimalityOracle F W_set Θ H P ω oracle err_nat) :
    ∀ᵐ ξ ∂P, ∀ θ ∈ Θ, 0 ≤ err_nat θ (ω ξ) := by
  filter_upwards [hnat.horacle_mem, hnat.h_subopt] with ξ hmem hsub θ hθ
  have hFc : Continuous (fun W ↦ F W (H θ (ω ξ))) :=
    hF_cont.comp (continuous_id.prodMk continuous_const)
  have hle : F (oracle θ (ω ξ)) (H θ (ω ξ)) ≤ secondStageVal F W_set H θ (ω ξ) :=
    le_secondStageVal_of_mem
      (secondStageArgMax_nonempty ⟨oracle θ (ω ξ), hmem θ hθ⟩ hW_cpct hFc) (hmem θ hθ)
  linarith [hsub θ hθ]

/-- Any `NaturalSuboptimalityOracle` combined with `SatisfiesLojasiewicz` induces a valid
`InexactOracle` with distance error `err(θ, ω') = C_H · err_nat(θ, ω')^{η_L}`. -/
theorem NaturalSuboptimalityOracle.toInexactOracle
    (hF_cont : Continuous (Function.uncurry F)) (hW_cpct : IsCompact W_set)
    {C_H η_L : ℝ} (hLoj : SatisfiesLojasiewicz F W_set Θ H P ω C_H η_L)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err_nat : ParamSpace S → Ω → ℝ}
    (hnat : NaturalSuboptimalityOracle F W_set Θ H P ω oracle err_nat) :
    InexactOracle F W_set Θ H P ω oracle (fun θ ω' ↦ C_H * (err_nat θ ω') ^ η_L) where
  horacle_meas := hnat.horacle_meas
  herr_meas := measurable_const.mul (hnat.herr_nat_meas.pow_const η_L)
  horacle_mem := hnat.horacle_mem
  h_dist := by
    filter_upwards [hLoj.h_loj, hnat.horacle_mem, hnat.h_subopt] with ξ hloj hmem hsub θ hθ
    have hFc : Continuous (fun W ↦ F W (H θ (ω ξ))) :=
      hF_cont.comp (continuous_id.prodMk continuous_const)
    have hgap_nn : 0 ≤ secondStageVal F W_set H θ (ω ξ) - F (oracle θ (ω ξ)) (H θ (ω ξ)) :=
      sub_nonneg.2 (le_secondStageVal_of_mem
        (secondStageArgMax_nonempty ⟨oracle θ (ω ξ), hmem θ hθ⟩ hW_cpct hFc) (hmem θ hθ))
    exact (hloj θ hθ (oracle θ (ω ξ)) (hmem θ hθ)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hgap_nn (hsub θ hθ) hLoj.hη_L_pos.le) hLoj.hC_H_pos.le)

/-- Non-vacuity of `NaturalSuboptimalityOracle`: under `TwoStageAssumptions`, an exact
jointly measurable oracle with `err_nat = 0` always exists. -/
theorem exists_exactNaturalSuboptimalityOracle
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ oracle : ParamSpace S → Ω → SignalSpace M_U,
      NaturalSuboptimalityOracle F W_set Θ H P ω oracle (fun _ _ ↦ 0) := by
  obtain ⟨oracle, horacle, hmem_arg⟩ := exists_exactOracle hA
  refine ⟨oracle, horacle.horacle_meas, measurable_const, horacle.horacle_mem, ?_⟩
  filter_upwards [hmem_arg] with ξ hξ θ _
  rw [secondStageObj_eq_secondStageVal_of_mem (hξ θ), sub_self]

end LojasiewiczOracleReduction

section LojasiewiczTheorems

variable {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
  {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
  {P : Measure Ξ} [IsProbabilityMeasure P] {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}

/-- **Moreau-envelope convergence under Łojasiewicz error control**: combining
`SatisfiesLojasiewicz` and `NaturalSuboptimalityOracle` bounds the expected Moreau-gradient norm
in terms of `avgExpectedPoweredSubopt`. -/
theorem thm_convergence_izosga_lojasiewicz {M : ℕ} [NeZero M]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {C_H η_L : ℝ} (hLoj : SatisfiesLojasiewicz F W_set Θ H P ω C_H η_L)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err_nat : ParamSpace S → Ω → ℝ}
    (hnat : NaturalSuboptimalityOracle F W_set Θ H P ω oracle err_nat)
    {B_F : ℝ} (hB_F_pos : 0 < B_F)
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
    (herr_pow_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      (err_nat (izosgaIterate μ (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ path t)
        (ω (path t).1)) ^ η_L) (pathMeasure P T S)) :
    let η := izosgaTunedStepsize Δ_f B_F L_H0 ρ T S
    ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ))
          (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ∂(jointMeasure P T S) ≤
      √(8 * √(Δ_f * ρ * izosgaC2 B_F L_H0 S / (4 * ((T : ℝ) + 1)))) +
        √(16 * Metric.diam Θ * ρ * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ))) +
        √(8 * Metric.diam Θ * ρ * L_f1 * C_H) *
          √(avgExpectedPoweredSubopt T μ η η_L Θ F H P ω oracle err_nat θ₀) := by
  intro η
  have horacle := hnat.toInexactOracle hA.hF_contDiff.continuous hA.hW_compact hLoj
  have herr_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      C_H * (err_nat (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)) ^ η_L)
      (pathMeasure P T S) := fun t ↦ (herr_pow_int t).const_mul C_H
  refine (remark_convergence_l1_bound (M := M) hA horacle hB_F_pos hB_F hL_f1_nonneg hL_f1
    hρ_pos hfwc hθ₀ hμ T hΔ_f herr_int).trans_eq ?_
  have havg_eq : avgExpectedOracleErr T μ η Θ F H P ω oracle
      (fun θ ω' ↦ C_H * (err_nat θ ω') ^ η_L) θ₀ =
      C_H * avgExpectedPoweredSubopt T μ η η_L Θ F H P ω oracle err_nat θ₀ := by
    rw [avgExpectedOracleErr_apply, avgExpectedPoweredSubopt_apply]
    simp_rw [integral_const_mul, ← Finset.mul_sum]; ring
  have hd_nn : 0 ≤ Metric.diam Θ := Metric.diam_nonneg
  have hC_pos := hLoj.hC_H_pos
  rw [havg_eq, Real.sqrt_mul hC_pos.le, ← mul_assoc,
    ← Real.sqrt_mul (by positivity : 0 ≤ 8 * Metric.diam Θ * ρ * L_f1)]

/-- **Iteration complexity under Łojasiewicz error control**: choosing
`μ = c_μ / √(M (T + 1))` and `T + 1 ≥ izosgaComplexityThreshold` bounds the expected
Moreau-gradient norm by `ε + √(8 diam(Θ) ρ L_{f,1} C_H) · √(avgExpectedPoweredSubopt ...)`. -/
theorem cor_complexity_izosga_lojasiewicz {M : ℕ} [NeZero M]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {C_H η_L : ℝ} (hLoj : SatisfiesLojasiewicz F W_set Θ H P ω C_H η_L)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err_nat : ParamSpace S → Ω → ℝ}
    (hnat : NaturalSuboptimalityOracle F W_set Θ H P ω oracle err_nat)
    {B_F : ℝ} (hB_F_pos : 0 < B_F)
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    {L_f1 : ℝ} (hL_f1_nonneg : 0 ≤ L_f1)
    (hL_f1 : ∀ (W₁ W₂ : Ξ → SignalSpace M_U), AEStronglyMeasurable W₁ P →
      AEStronglyMeasurable W₂ P → (∀ᵐ ξ ∂P, W₁ ξ ∈ W_set) → (∀ᵐ ξ ∂P, W₂ ξ ∈ W_set) → ∀ θ ∈ Θ,
        ‖gradient (auxStageObjXi F H P ω W₁) θ - gradient (auxStageObjXi F H P ω W₂) θ‖ ≤
          L_f1 * ∫ ξ, ‖W₁ ξ - W₂ ξ‖ ∂P)
    {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hfwc : NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω))
    {θ₀ : ParamSpace S} (hθ₀ : θ₀ ∈ Θ) {c_μ ε : ℝ} (hc_μ : 0 < c_μ) (hε : 0 < ε)
    (T : ℕ) {Δ_f : ℝ}
    (hΔ_f : constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ) θ₀ -
        (-twoStageOptVal F W_set Θ H P ω) ≤ Δ_f)
    (hT : izosgaComplexityThreshold Θ Δ_f ρ B_F L_H0 L_H1 c_μ ε ≤ (T : ℝ) + 1)
    (herr_pow_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      (err_nat (izosgaIterate (c_μ / √((M : ℝ) * ((T : ℝ) + 1)))
        (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ path t)
        (ω (path t).1)) ^ η_L) (pathMeasure P T S)) :
    let μ := c_μ / √((M : ℝ) * ((T : ℝ) + 1))
    let η := izosgaTunedStepsize Δ_f B_F L_H0 ρ T S
    ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ))
          (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ∂(jointMeasure P T S) ≤
      ε + √(8 * Metric.diam Θ * ρ * L_f1 * C_H) *
        √(avgExpectedPoweredSubopt T μ η η_L Θ F H P ω oracle err_nat θ₀) := by
  intro μ η
  have horacle := hnat.toInexactOracle hA.hF_contDiff.continuous hA.hW_compact hLoj
  have herr_int : ∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
      C_H * (err_nat (izosgaIterate μ η Θ F H ω oracle θ₀ path t) (ω (path t).1)) ^ η_L)
      (pathMeasure P T S) := fun t ↦ (herr_pow_int t).const_mul C_H
  refine (remark_complexity_eps_bound (M := M) hA horacle hB_F_pos hB_F hL_f1_nonneg hL_f1
    hρ_pos hfwc hθ₀ hc_μ hε T hΔ_f hT herr_int).trans_eq ?_
  have havg_eq : avgExpectedOracleErr T μ η Θ F H P ω oracle
      (fun θ ω' ↦ C_H * (err_nat θ ω') ^ η_L) θ₀ =
      C_H * avgExpectedPoweredSubopt T μ η η_L Θ F H P ω oracle err_nat θ₀ := by
    rw [avgExpectedOracleErr_apply, avgExpectedPoweredSubopt_apply]
    simp_rw [integral_const_mul, ← Finset.mul_sum]; ring
  have hd_nn : 0 ≤ Metric.diam Θ := Metric.diam_nonneg
  have hC_pos := hLoj.hC_H_pos
  rw [havg_eq, Real.sqrt_mul hC_pos.le, ← mul_assoc,
    ← Real.sqrt_mul (by positivity : 0 ≤ 8 * Metric.diam Θ * ρ * L_f1)]

/-- **Iteration complexity under `TwoStageAssumptions`, `SatisfiesLojasiewicz`, and
`NaturalSuboptimalityOracle` alone**: derives `(B_F, L_{f,1}, ρ)` directly from
`TwoStageAssumptions` without auxiliary regularity binders. -/
theorem cor_complexity_izosga_lojasiewicz_exists {M : ℕ} [NeZero M]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {C_H η_L : ℝ} (hLoj : SatisfiesLojasiewicz F W_set Θ H P ω C_H η_L)
    {oracle : ParamSpace S → Ω → SignalSpace M_U} {err_nat : ParamSpace S → Ω → ℝ}
    (hnat : NaturalSuboptimalityOracle F W_set Θ H P ω oracle err_nat) :
    ∃ B_F L_f1 ρ : ℝ, 0 < B_F ∧ 0 < L_f1 ∧ 0 < ρ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ (firstStageObj F W_set H P ω) ∧
      ∀ {θ₀ : ParamSpace S}, θ₀ ∈ Θ → ∀ {c_μ ε : ℝ}, 0 < c_μ → 0 < ε →
        ∀ (T : ℕ) {Δ_f : ℝ},
          constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ) θ₀ -
              (-twoStageOptVal F W_set Θ H P ω) ≤ Δ_f →
          izosgaComplexityThreshold Θ Δ_f ρ B_F L_H0 L_H1 c_μ ε ≤ (T : ℝ) + 1 →
          (∀ t : Fin (T + 1), Integrable (fun path : SamplePath T Ξ S ↦
            (err_nat (izosgaIterate (c_μ / √((M : ℝ) * ((T : ℝ) + 1)))
              (izosgaTunedStepsize Δ_f B_F L_H0 ρ T S) Θ F H ω oracle θ₀ path t)
              (ω (path t).1)) ^ η_L) (pathMeasure P T S)) →
          let μ := c_μ / √((M : ℝ) * ((T : ℝ) + 1))
          let η := izosgaTunedStepsize Δ_f B_F L_H0 ρ T S
          ∫ q, ‖∇ (constrainedMoreauEnv Θ (firstStageObj F W_set H P ω) (2 * ρ))
                (izosgaIterate μ η Θ F H ω oracle θ₀ q.1 q.2)‖ ∂(jointMeasure P T S) ≤
            ε + √(8 * Metric.diam Θ * ρ * L_f1 * C_H) *
              √(avgExpectedPoweredSubopt T μ η η_L Θ F H P ω oracle err_nat θ₀) := by
  obtain ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hBF, hLf1, hfwc⟩ :=
    exists_convergence_constants hA
  refine ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hfwc, ?_⟩
  intro θ₀ hθ₀ c_μ ε hc_μ hε T Δ_f hΔ_f hT herr_pow_int
  exact cor_complexity_izosga_lojasiewicz (M := M) hA hLoj hnat hBF_pos hBF hLf1_pos.le hLf1
    hρ_pos hfwc hθ₀ hc_μ hε T hΔ_f hT herr_pow_int

end LojasiewiczTheorems
end LojasiewiczErrorControl

/-! ### 3. End-to-End Instantiations on Single- and Multi-Antenna Passive IRS Models -/

section PassiveIRSConvergenceWitnesses

/-- Strictly suboptimal feasible precoder `Wtilde = (1 / 2) e_0` (`‖Wtilde‖ = 1 / 2 < 1`) for the
single-antenna passive IRS weighted-sumrate model. -/
noncomputable def irsWitness_inexactOracle (_ : ParamSpace 1) (_ : Bool) : SignalSpace (1 * 1) :=
  EuclideanSpace.single 0 (1 / 2 : ℂ)

private lemma norm_irsWitness_inexactOracle (θ : ParamSpace 1) (b : Bool) :
    ‖irsWitness_inexactOracle θ b‖ = 1 / 2 := by
  have h : irsWitness_inexactOracle θ b = (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℂ) := by
    ext i; fin_cases i; simp [irsWitness_inexactOracle]
  rw [h, norm_smul, Real.norm_of_nonneg (by positivity),
    EuclideanSpace.orthonormal_single.norm_eq_one, mul_one]

/-- `irsWitness_inexactOracle` is genuinely inexact: at every phase `θ` and Rician state `b`, its
output has norm `1 / 2` and lies strictly outside the unit-circle `secondStageArgMax`. -/
theorem irsWitness_inexactOracle_not_mem_argMax (θ : ParamSpace 1) (b : Bool) :
    irsWitness_inexactOracle θ b ∉
      secondStageArgMax irsWitness_F irsWitness_W_set irsWitness_H θ b := by
  rw [irsWitness_secondStageArgMax_eq_sphere, Set.mem_ofPred_eq, norm_irsWitness_inexactOracle]
  norm_num

/-- Uniform Łojasiewicz inequality on the single-antenna passive IRS weighted-sumrate model:
despite the non-singleton complex circle `secondStageArgMax = {W | ‖W‖ = 1}`, `irsWitness_F`
satisfies `SatisfiesLojasiewicz` uniformly on `irsWitness_Θ × irsWitness_W_set` with
`C_H = 2 * log 2` and exponent `η_L = 1`. -/
theorem irsWitness_satisfiesLojasiewicz :
    SatisfiesLojasiewicz irsWitness_F irsWitness_W_set irsWitness_Θ irsWitness_H
      irsWitness_P id (2 * Real.log 2) 1 where
  hC_H_pos := mul_pos two_pos (Real.log_pos one_lt_two)
  hη_L_pos := zero_lt_one
  h_loj := Filter.Eventually.of_forall fun b θ _ W hW ↦ by
    dsimp only [id_eq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hW_le : ‖W‖ ≤ 1 := by simpa [irsWitness_W_set_def, mem_powerBall_iff] using hW
    have hdist_le : Metric.infDist W
        (secondStageArgMax irsWitness_F irsWitness_W_set irsWitness_H θ b) ≤ 1 - ‖W‖ := by
      rw [irsWitness_secondStageArgMax_eq_sphere]
      by_cases hW0 : W = 0
      · subst hW0
        let W1 : SignalSpace (1 * 1) := EuclideanSpace.single 0 (1 : ℂ)
        have hW1 : W1 ∈ {W' : SignalSpace (1 * 1) | ‖W'‖ = 1} := by
          simp [W1, EuclideanSpace.orthonormal_single.norm_eq_one]
        refine (Metric.infDist_le_dist_of_mem hW1).trans ?_
        rw [dist_zero_left, norm_zero, sub_zero, hW1]
      · have hWn_pos : 0 < ‖W‖ := norm_pos_iff.2 hW0
        let Wp : SignalSpace (1 * 1) := (‖W‖⁻¹ : ℝ) • W
        have hWp : Wp ∈ {W' : SignalSpace (1 * 1) | ‖W'‖ = 1} := by
          change ‖Wp‖ = 1
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hWn_pos.le),
            inv_mul_cancel₀ hWn_pos.ne']
        refine (Metric.infDist_le_dist_of_mem hWp).trans ?_
        have hsub : W - Wp = (1 - ‖W‖⁻¹ : ℝ) • W := by
          dsimp [Wp]; rw [sub_smul, one_smul]
        have hinv_ge : 1 ≤ ‖W‖⁻¹ := (one_le_inv₀ hWn_pos).2 hW_le
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.2 hinv_ge), neg_sub, sub_mul, inv_mul_cancel₀ hWn_pos.ne',
          one_mul]
    set a := ‖irsWitness_H θ b 0‖ ^ 2
    have ha_ge : 1 ≤ a := irsWitness_H_norm_sq_ge_one θ b
    have hnum_pos : 0 < 1 + a * ‖W‖ ^ 2 := by positivity
    have hden_pos : 0 < 1 + a := by linarith
    let W1 : SignalSpace (1 * 1) := EuclideanSpace.single 0 (1 : ℂ)
    have hW1_mem : W1 ∈ secondStageArgMax irsWitness_F irsWitness_W_set irsWitness_H θ b := by
      rw [irsWitness_secondStageArgMax_eq_sphere, Set.mem_ofPred_eq]
      simp [W1, EuclideanSpace.orthonormal_single.norm_eq_one]
    have hval_eq : secondStageVal irsWitness_F irsWitness_W_set irsWitness_H θ b =
        Real.log (1 + a) / Real.log 2 := by
      rw [← secondStageObj_eq_secondStageVal_of_mem hW1_mem, irsWitness_F_eq]
      have h1 : ‖W1‖ = 1 := by simp [W1, EuclideanSpace.orthonormal_single.norm_eq_one]
      rw [h1, one_pow, mul_one, Real.logb]
    have hFW_eq : irsWitness_F W (irsWitness_H θ b) = Real.log (1 + a * ‖W‖ ^ 2) / Real.log 2 := by
      rw [irsWitness_F_eq, Real.logb]
    have hlog_bound : a * (1 - ‖W‖ ^ 2) / (1 + a) ≤
        Real.log (1 + a) - Real.log (1 + a * ‖W‖ ^ 2) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos)
      rw [Real.log_div hnum_pos.ne' hden_pos.ne'] at h
      have hsub_eq : (1 + a * ‖W‖ ^ 2) / (1 + a) - 1 = -(a * (1 - ‖W‖ ^ 2) / (1 + a)) := by
        field_simp [hden_pos.ne']; ring
      linarith
    have hlin_le : (1 - ‖W‖) / 2 ≤ a * (1 - ‖W‖ ^ 2) / (1 + a) := by
      rw [div_le_div_iff₀ two_pos hden_pos]
      have h1 : 0 ≤ 1 - ‖W‖ := sub_nonneg.2 hW_le
      have h2 : 1 + a ≤ 2 * a := by linarith
      have h3 : (1 - ‖W‖) * (2 * a) ≤ (1 - ‖W‖) * (1 + ‖W‖) * (2 * a) :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right h1 (by linarith [norm_nonneg W])) (by positivity)
      calc (1 - ‖W‖) * (1 + a) ≤ (1 - ‖W‖) * (2 * a) := mul_le_mul_of_nonneg_left h2 h1
        _ ≤ (1 - ‖W‖) * (1 + ‖W‖) * (2 * a) := h3
        _ = a * (1 - ‖W‖ ^ 2) * 2 := by ring
    rw [Real.rpow_one, hval_eq, hFW_eq]
    have hgap : 1 - ‖W‖ ≤ (2 * Real.log 2) *
        (Real.log (1 + a) / Real.log 2 - Real.log (1 + a * ‖W‖ ^ 2) / Real.log 2) := by
      have hmul : (2 * Real.log 2) *
          (Real.log (1 + a) / Real.log 2 - Real.log (1 + a * ‖W‖ ^ 2) / Real.log 2) =
          2 * (Real.log (1 + a) - Real.log (1 + a * ‖W‖ ^ 2)) := by
        field_simp [hlog2.ne']
      rw [hmul]; linarith
    exact hdist_le.trans hgap

/-- `irsWitness_inexactOracle` satisfies `NaturalSuboptimalityOracle` on the single-antenna passive
IRS weighted-sumrate problem with constant suboptimality bound `err_nat = 5`. -/
theorem irsWitness_inexactSuboptimalityOracle :
    NaturalSuboptimalityOracle irsWitness_F irsWitness_W_set irsWitness_Θ irsWitness_H
      irsWitness_P id irsWitness_inexactOracle (fun _ _ ↦ 5) where
  horacle_meas := measurable_const
  herr_nat_meas := measurable_const
  horacle_mem := Filter.Eventually.of_forall fun b θ _ ↦ by
    dsimp only [id_eq]
    rw [irsWitness_W_set_def, mem_powerBall_iff, norm_irsWitness_inexactOracle]
    norm_num
  h_subopt := Filter.Eventually.of_forall fun b θ _ ↦ by
    dsimp only [id_eq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hval_le := irsWitness_secondStageVal_le_five θ b
    have hFW_nn : 0 ≤ irsWitness_F (irsWitness_inexactOracle θ b) (irsWitness_H θ b) := by
      rw [irsWitness_F_eq, Real.logb]
      have hprod_nn : 0 ≤ ‖irsWitness_H θ b 0‖ ^ 2 * ‖irsWitness_inexactOracle θ b‖ ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      exact div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    linarith

/-- End-to-end Moreau-envelope convergence instantiation on the single-antenna passive IRS
weighted-sumrate problem (`S = 1, M = 1, K = 1`) with an inexact precoder outside
`secondStageArgMax`. -/
theorem irsWitness_izosga_convergence :
    ∃ B_F L_f1 ρ : ℝ, 0 < B_F ∧ 0 < L_f1 ∧ 0 < ρ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ irsWitness_Θ
        (firstStageObj irsWitness_F irsWitness_W_set irsWitness_H irsWitness_P id) ∧
      ∀ {c_μ ε : ℝ}, 0 < c_μ → 0 < ε → ∀ (T : ℕ) {Δ_f : ℝ},
        constrainedMoreauEnv irsWitness_Θ
            (firstStageObj irsWitness_F irsWitness_W_set irsWitness_H irsWitness_P id) (2 * ρ) 0 -
          (-twoStageOptVal irsWitness_F irsWitness_W_set irsWitness_Θ
              irsWitness_H irsWitness_P id) ≤ Δ_f →
        izosgaComplexityThreshold irsWitness_Θ Δ_f ρ B_F 1 1 c_μ ε ≤ (T : ℝ) + 1 →
        let μ := c_μ / √(((1 : ℕ) : ℝ) * ((T : ℝ) + 1))
        let η := izosgaTunedStepsize Δ_f B_F 1 ρ T 1
        ∫ q, ‖∇ (constrainedMoreauEnv irsWitness_Θ
              (firstStageObj irsWitness_F irsWitness_W_set irsWitness_H irsWitness_P id) (2 * ρ))
              (izosgaIterate μ η irsWitness_Θ irsWitness_F irsWitness_H id
                irsWitness_inexactOracle 0 q.1 q.2)‖ ∂(jointMeasure irsWitness_P T 1) ≤
          ε + √(8 * Metric.diam irsWitness_Θ * ρ * L_f1 * (2 * Real.log 2) * 5) := by
  obtain ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hfwc, hbound⟩ :=
    cor_complexity_izosga_lojasiewicz_exists (M := 1) irsWitness_twoStageAssumptions
      irsWitness_satisfiesLojasiewicz irsWitness_inexactSuboptimalityOracle
  refine ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hfwc, ?_⟩
  intro c_μ ε hc_μ hε T Δ_f hΔ_f hT μ η
  have h0_mem : (0 : ParamSpace 1) ∈ irsWitness_Θ := irsWitness_firstStageObj_strict_variation.1
  have herr_int : ∀ t : Fin (T + 1), Integrable (fun _ : SamplePath T Bool 1 ↦ (5 : ℝ) ^ (1 : ℝ))
      (pathMeasure irsWitness_P T 1) := fun _ ↦ integrable_const _
  have hmain := hbound h0_mem hc_μ hε T hΔ_f hT herr_int
  refine hmain.trans_eq ?_
  have havg : avgExpectedPoweredSubopt T μ η 1 irsWitness_Θ irsWitness_F irsWitness_H
      irsWitness_P id irsWitness_inexactOracle (fun _ _ ↦ 5) 0 = 5 := by
    rw [avgExpectedPoweredSubopt_apply]
    have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    simp only [Real.rpow_one, integral_const, probReal_univ, one_smul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    field_simp [hT_pos.ne']
  have hd_nn : 0 ≤ Metric.diam irsWitness_Θ := Metric.diam_nonneg
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  rw [havg, ← Real.sqrt_mul (by positivity)]

/-- Strictly suboptimal feasible precoder `Wtilde = (1 / 2) e_0` (`‖Wtilde‖ = 1 / 2 < 1`) for the
multi-antenna, multi-element (`S = 2, M = 2, K = 1`) passive IRS weighted-sumrate model. -/
noncomputable def irsMultiWitness_inexactOracle (_ : ParamSpace 2) (_ : Bool) :
    SignalSpace (2 * 1) :=
  EuclideanSpace.single 0 (1 / 2 : ℂ)

private lemma norm_irsMultiWitness_inexactOracle (θ : ParamSpace 2) (b : Bool) :
    ‖irsMultiWitness_inexactOracle θ b‖ = 1 / 2 := by
  have h : irsMultiWitness_inexactOracle θ b =
      (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin (2 * 1)) (1 : ℂ) := by
    ext i; rw [irsMultiWitness_inexactOracle, PiLp.smul_apply]
    by_cases hi : i = 0 <;> simp [hi]
  rw [h, norm_smul, Real.norm_of_nonneg (by positivity),
    EuclideanSpace.orthonormal_single.norm_eq_one, mul_one]

/-- `irsMultiWitness_inexactOracle` is genuinely inexact: at every phase vector `θ` and Rician
state `b`, its output has norm `1 / 2` and lies strictly outside `secondStageArgMax`. -/
theorem irsMultiWitness_inexactOracle_not_mem_argMax (θ : ParamSpace 2) (b : Bool) :
    irsMultiWitness_inexactOracle θ b ∉
      secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H θ b := by
  rw [irsMultiWitness_secondStageArgMax_eq, Set.mem_ofPred_eq]
  rintro ⟨c, hc_norm, hW_eq⟩
  have hn1 : ‖irsMultiWitness_inexactOracle θ b‖ = 1 / 2 := norm_irsMultiWitness_inexactOracle θ b
  rw [hW_eq, norm_smul, hc_norm, one_mul, norm_unit_irsMultiWitness_H] at hn1
  norm_num at hn1

/-- Uniform Łojasiewicz error bound with exponent `η_L = 1 / 2` and constant `C_H = √(3 log 2)` on
the multi-antenna, multi-element (`S = 2, M = 2, K = 1`) passive IRS weighted-sumrate model. -/
theorem irsMultiWitness_satisfiesLojasiewicz :
    SatisfiesLojasiewicz irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_Θ
      irsMultiWitness_H irsWitness_P id (√(3 * Real.log 2)) (1 / 2) where
  hC_H_pos := Real.sqrt_pos.2 (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  hη_L_pos := by positivity
  h_loj := Filter.Eventually.of_forall fun b θ _ W hW ↦ by
    dsimp only [id_eq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hW_sq : ‖W‖ ^ 2 ≤ 1 := by
      rw [irsMultiWitness_W_set_def] at hW
      exact (mem_powerBall_iff_norm_sq_le zero_le_one).1 hW
    set h := irsMultiWitness_H θ b
    let u : SignalSpace (2 * 1) := (‖h‖⁻¹ : ℂ) • h
    have hu_norm : ‖u‖ = 1 := norm_unit_irsMultiWitness_H θ b
    set α : ℂ := ⟪u, W⟫_ℂ
    set r : ℝ := ‖α‖
    have hr_nn : 0 ≤ r := norm_nonneg α
    have horth := norm_sq_eq_inner_sq_add_norm_sub_proj_sq hu_norm W
    have hr_sq_le : r ^ 2 ≤ 1 := by linarith [sq_nonneg ‖W - α • u‖]
    have hr_le : r ≤ 1 := by nlinarith
    let c : ℂ := if α = 0 then 1 else α / (r : ℂ)
    have hc_norm_and_diff : ‖c‖ = 1 ∧ ‖α - c‖ = 1 - r := by
      by_cases hα0 : α = 0
      · have hr0 : r = 0 := by simp [r, hα0]
        simp [c, hα0, hr0]
      · have hr_pos : 0 < r := norm_pos_iff.2 hα0
        have hr_c_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr_pos.ne'
        have hc_eq : c = α / (r : ℂ) := by simp [c, hα0]
        have hc1 : ‖c‖ = 1 := by
          rw [hc_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_nn]
          exact div_self hr_pos.ne'
        have hsub : α - c = ((r - 1 : ℝ) : ℂ) * c := by
          rw [hc_eq, Complex.ofReal_sub, Complex.ofReal_one]
          field_simp [hr_c_ne]
        have hdiff : ‖α - c‖ = 1 - r := by
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith), hc1, mul_one]; ring
        exact ⟨hc1, hdiff⟩
    have hc_mem : c • u ∈
        secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H θ b := by
      rw [irsMultiWitness_secondStageArgMax_eq, Set.mem_ofPred_eq]
      exact ⟨c, hc_norm_and_diff.1, rfl⟩
    have hdist_sq : ‖W - c • u‖ ^ 2 ≤ 2 * (1 - r ^ 2) := by
      have hdecomp := norm_sub_smul_unit_sq hu_norm W c
      rw [hc_norm_and_diff.2] at hdecomp
      have h1 : (1 - r) ^ 2 + (‖W‖ ^ 2 - r ^ 2) ≤ (1 - r) ^ 2 + (1 - r ^ 2) := by linarith
      have h2 : (1 - r) ^ 2 + (1 - r ^ 2) = 2 * (1 - r) := by ring
      have h3 : 2 * (1 - r) ≤ 2 * (1 - r ^ 2) := by
        nlinarith [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
      linarith
    have hdist_le : Metric.infDist W
        (secondStageArgMax irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H θ b) ≤
        √(2 * (1 - r ^ 2)) := by
      refine (Metric.infDist_le_dist_of_mem hc_mem).trans ?_
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (W - c • u))]
      exact Real.sqrt_le_sqrt hdist_sq
    set a := ‖h‖ ^ 2
    have ha_ge : 2 ≤ a := irsMultiWitness_H_norm_sq_ge_two θ b
    have hnum_pos : 0 < 1 + a * r ^ 2 := by positivity
    have hden_pos : 0 < 1 + a := by linarith
    set gap := secondStageVal irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H θ b -
      irsMultiWitness_F W h
    have hgap_eq : gap = (Real.log (1 + a) - Real.log (1 + a * r ^ 2)) / Real.log 2 := by
      dsimp [gap]
      rw [irsMultiWitness_secondStageVal_eq, irsMultiWitness_F_eq, inner_irsMultiWitness_H_sq,
        Real.logb, Real.logb]
      change Real.log (1 + a) / Real.log 2 - Real.log (1 + a * r ^ 2) / Real.log 2 = _
      ring
    have hlog_bound : a * (1 - r ^ 2) / (1 + a) ≤
        Real.log (1 + a) - Real.log (1 + a * r ^ 2) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hnum_pos hden_pos)
      rw [Real.log_div hnum_pos.ne' hden_pos.ne'] at hlog
      have hsub_eq : (1 + a * r ^ 2) / (1 + a) - 1 = -(a * (1 - r ^ 2) / (1 + a)) := by
        field_simp [hden_pos.ne']; ring
      linarith
    have hrat_le : 2 * (1 - r ^ 2) / 3 ≤ a * (1 - r ^ 2) / (1 + a) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden_pos]
      have h1mr2 : 0 ≤ 1 - r ^ 2 := sub_nonneg.2 hr_sq_le
      nlinarith
    have hgap_ge : 2 * (1 - r ^ 2) ≤ (3 * Real.log 2) * gap := by
      rw [hgap_eq]
      have hmul : (3 * Real.log 2) *
          ((Real.log (1 + a) - Real.log (1 + a * r ^ 2)) / Real.log 2) =
          3 * (Real.log (1 + a) - Real.log (1 + a * r ^ 2)) := by
        field_simp [hlog2.ne']
      rw [hmul]; linarith
    refine hdist_le.trans ?_
    calc √(2 * (1 - r ^ 2)) ≤ √((3 * Real.log 2) * gap) := Real.sqrt_le_sqrt hgap_ge
      _ = √(3 * Real.log 2) * √gap := Real.sqrt_mul (by positivity) gap
      _ = √(3 * Real.log 2) * gap ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow gap]

/-- `irsMultiWitness_inexactOracle` satisfies `NaturalSuboptimalityOracle` on the multi-antenna
passive IRS weighted-sumrate problem with constant suboptimality bound `err_nat = 6`. -/
theorem irsMultiWitness_inexactSuboptimalityOracle :
    NaturalSuboptimalityOracle irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_Θ
      irsMultiWitness_H irsWitness_P id irsMultiWitness_inexactOracle (fun _ _ ↦ 6) where
  horacle_meas := measurable_const
  herr_nat_meas := measurable_const
  horacle_mem := Filter.Eventually.of_forall fun b θ _ ↦ by
    dsimp only [id_eq]
    rw [irsMultiWitness_W_set_def, mem_powerBall_iff, norm_irsMultiWitness_inexactOracle]
    norm_num
  h_subopt := Filter.Eventually.of_forall fun b θ _ ↦ by
    dsimp only [id_eq]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hval_le := irsMultiWitness_secondStageVal_le_six θ b
    have hFW_nn : 0 ≤ irsMultiWitness_F (irsMultiWitness_inexactOracle θ b)
        (irsMultiWitness_H θ b) := by
      rw [irsMultiWitness_F_eq, Real.logb]
      exact div_nonneg
        (Real.log_nonneg (by linarith [sq_nonneg ‖⟪irsMultiWitness_H θ b,
          irsMultiWitness_inexactOracle θ b⟫_ℂ‖])) hlog2.le
    linarith

/-- End-to-end Moreau-envelope convergence instantiation on the multi-antenna, multi-element
(`S = 2, M = 2, K = 1`) passive IRS weighted-sumrate model with Łojasiewicz exponent `η_L = 1 / 2`
and an inexact precoder outside `secondStageArgMax`. -/
theorem irsMultiWitness_izosga_convergence :
    ∃ B_F L_f1 ρ : ℝ, 0 < B_F ∧ 0 < L_f1 ∧ 0 < ρ ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ irsMultiWitness_Θ
        (firstStageObj irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H irsWitness_P id) ∧
      ∀ {c_μ ε : ℝ}, 0 < c_μ → 0 < ε → ∀ (T : ℕ) {Δ_f : ℝ},
        constrainedMoreauEnv irsMultiWitness_Θ
            (firstStageObj irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H
              irsWitness_P id) (2 * ρ) 0 -
          (-twoStageOptVal irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_Θ
              irsMultiWitness_H irsWitness_P id) ≤ Δ_f →
        izosgaComplexityThreshold irsMultiWitness_Θ Δ_f ρ B_F 2 2 c_μ ε ≤ (T : ℝ) + 1 →
        let μ := c_μ / √(((2 : ℕ) : ℝ) * ((T : ℝ) + 1))
        let η := izosgaTunedStepsize Δ_f B_F 2 ρ T 2
        ∫ q, ‖∇ (constrainedMoreauEnv irsMultiWitness_Θ
              (firstStageObj irsMultiWitness_F irsMultiWitness_W_set irsMultiWitness_H
                irsWitness_P id) (2 * ρ))
              (izosgaIterate μ η irsMultiWitness_Θ irsMultiWitness_F irsMultiWitness_H id
                irsMultiWitness_inexactOracle 0 q.1 q.2)‖ ∂(jointMeasure irsWitness_P T 2) ≤
          ε + √(8 * Metric.diam irsMultiWitness_Θ * ρ * L_f1 * √(3 * Real.log 2) * √6) := by
  obtain ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hfwc, hbound⟩ :=
    cor_complexity_izosga_lojasiewicz_exists (M := 2) irsMultiWitness_twoStageAssumptions
      irsMultiWitness_satisfiesLojasiewicz irsMultiWitness_inexactSuboptimalityOracle
  refine ⟨B_F, L_f1, ρ, hBF_pos, hLf1_pos, hρ_pos, hfwc, ?_⟩
  intro c_μ ε hc_μ hε T Δ_f hΔ_f hT μ η
  have h0_mem : (0 : ParamSpace 2) ∈ irsMultiWitness_Θ := by
    rw [irsMultiWitness_Θ_def]; exact Metric.mem_closedBall_self Real.pi_pos.le
  have herr_int : ∀ t : Fin (T + 1),
      Integrable (fun _ : SamplePath T Bool 2 ↦ (6 : ℝ) ^ (1 / 2 : ℝ))
        (pathMeasure irsWitness_P T 2) := fun _ ↦ integrable_const _
  have hmain := hbound h0_mem hc_μ hε T hΔ_f hT herr_int
  refine hmain.trans_eq ?_
  have havg : avgExpectedPoweredSubopt T μ η (1 / 2) irsMultiWitness_Θ irsMultiWitness_F
      irsMultiWitness_H irsWitness_P id irsMultiWitness_inexactOracle (fun _ _ ↦ 6) 0 = √6 := by
    rw [avgExpectedPoweredSubopt_apply, ← Real.sqrt_eq_rpow]
    have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    simp only [integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hT_pos.ne']
  have hd_nn : 0 ≤ Metric.diam irsMultiWitness_Θ := Metric.diam_nonneg
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  rw [havg, ← Real.sqrt_mul (by positivity)]

end PassiveIRSConvergenceWitnesses
end Papers.arxiv_2410_24154
