module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.BregmanTransport
public import Papers.arxiv_2406_08938.ConvergenceRates
public import Papers.arxiv_2406_08938.VariationalDuality
public import Papers.arxiv_2406_08938.WassersteinCalculus

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Bregman Proximal Gradient Scheme and Pushforward Absolute Continuity

Formalization of `appendix/proximal_gradient.tex` (L1–89) and `appendix/proofs.tex` (L339–458):

* `Papers.«arxiv-2406.08938».IsForwardBackwardStep`, `Papers.«arxiv-2406.08938».IsProxGradStep`:
  one-step Forward–Backward (`eq:forward_backward2`) and Proximal Gradient
  (`eq:prox_grad_scheme2`) predicates for extended-real regularizers
  `H : WassersteinSpace 2 E → EReal`.
* `Papers.«arxiv-2406.08938».proxGrad_objective_eq_shifted_backward`,
  `Papers.«arxiv-2406.08938».pushforwardCompatible_bregmanDiv_comp`,
  `Papers.«arxiv-2406.08938».prop_equivalence_schemes`: algebraic shift identity,
  pushforward-compatible change of variables, and full bidirectional equivalence between
  Forward–Backward and Proximal Gradient (`prop:equivalence_schemes`).
* `Papers.«arxiv-2406.08938».proxGrad_three_point_step`,
  `Papers.«arxiv-2406.08938».proxGrad_descent`,
  `Papers.«arxiv-2406.08938».proxGrad_one_step_progress`,
  `Papers.«arxiv-2406.08938».prop_cv_prox_grad`,
  `Papers.«arxiv-2406.08938».prop_cv_prox_grad_of_forwardBackward`: three-point descent
  (`eq:descent_forward_backward`), objective decrease, one-step Bregman-OT Lyapunov bound,
  global $O(1/k)$ / geometric-denominator convergence (`prop:cv_prox_grad`, including segment
  convexity remark `rk:3pt_ineq`), and the Forward–Backward corollary.
* `Papers.«arxiv-2406.08938».isRelConvexOn_sub_smul_of_isRelSmoothOn`,
  `Papers.«arxiv-2406.08938».strongConvexOn_sub_smul_of_isRelSmoothOn`,
  `Papers.«arxiv-2406.08938».abs_det_fderiv_pos_of_pos_inner`,
  `Papers.«arxiv-2406.08938».pushforward_absolutelyContinuous_of_injOn_det_ne_zero`,
  `Papers.«arxiv-2406.08938».lemma_pushforward_ac`: absolute continuity preservation under a
  relative-smooth mirror potential forward step (`lemma:pushforward_ac`, proved via IFT on
  `gradient (fenchelConjReal V)` and Ambrosio–Gigli–Savaré Lemma 5.5.3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section ProximalGradientEquivalence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- One step `(μ_k, S_next, ν_next, T_next, μ_next)` of the Bregman Forward–Backward scheme
(`eq:forward_backward2`, `appendix/proximal_gradient.tex:4–11`) with step size `τ` and gradient
`gG ∈ L²(μ_k)` for an extended-real regularizer `H : WassersteinSpace 2 E → EReal`. -/
def IsForwardBackwardStep
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    (H : WassersteinSpace 2 E → EReal) (τ : ℝ) (μ_k : WassersteinSpace 2 E)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (S_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (ν_next : WassersteinSpace 2 E)
    (T_next : Lp E 2 ((ν_next : ProbabilityMeasure E) : Measure E))
    (μ_next : WassersteinSpace 2 E) : Prop :=
  IsMinOn (fun S ↦ gateauxBregmanDiv (φ μ_k) S (idLp μ_k) + τ * ⟪gG, S - idLp μ_k⟫_ℝ)
    Set.univ S_next ∧
  ν_next = pushforwardMeasure μ_k S_next ∧
  IsMinOn (fun T ↦ (gateauxBregmanDiv (φ ν_next) T (idLp ν_next) : EReal) +
    (τ : EReal) * H (pushforwardMeasure ν_next T)) Set.univ T_next ∧
  μ_next = pushforwardMeasure ν_next T_next

/-- Definitional characterization of `IsForwardBackwardStep`. -/
theorem isForwardBackwardStep_def
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    (H : WassersteinSpace 2 E → EReal) (τ : ℝ) (μ_k : WassersteinSpace 2 E)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (S_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (ν_next : WassersteinSpace 2 E)
    (T_next : Lp E 2 ((ν_next : ProbabilityMeasure E) : Measure E))
    (μ_next : WassersteinSpace 2 E) :
    IsForwardBackwardStep φ H τ μ_k gG S_next ν_next T_next μ_next ↔
      IsMinOn (fun S ↦ gateauxBregmanDiv (φ μ_k) S (idLp μ_k) + τ * ⟪gG, S - idLp μ_k⟫_ℝ)
        Set.univ S_next ∧
      ν_next = pushforwardMeasure μ_k S_next ∧
      IsMinOn (fun T ↦ (gateauxBregmanDiv (φ ν_next) T (idLp ν_next) : EReal) +
        (τ : EReal) * H (pushforwardMeasure ν_next T)) Set.univ T_next ∧
      μ_next = pushforwardMeasure ν_next T_next :=
  Iff.rfl

/-- Unfolding `simp` lemma for `IsForwardBackwardStep`. -/
@[simp, grind =]
theorem isForwardBackwardStep_iff
    {φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ}
    {H : WassersteinSpace 2 E → EReal} {τ : ℝ} {μ_k : WassersteinSpace 2 E}
    {gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {S_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {ν_next : WassersteinSpace 2 E}
    {T_next : Lp E 2 ((ν_next : ProbabilityMeasure E) : Measure E)}
    {μ_next : WassersteinSpace 2 E} :
    IsForwardBackwardStep φ H τ μ_k gG S_next ν_next T_next μ_next ↔
      IsMinOn (fun S ↦ gateauxBregmanDiv (φ μ_k) S (idLp μ_k) + τ * ⟪gG, S - idLp μ_k⟫_ℝ)
        Set.univ S_next ∧
      ν_next = pushforwardMeasure μ_k S_next ∧
      IsMinOn (fun T ↦ (gateauxBregmanDiv (φ ν_next) T (idLp ν_next) : EReal) +
        (τ : EReal) * H (pushforwardMeasure ν_next T)) Set.univ T_next ∧
      μ_next = pushforwardMeasure ν_next T_next :=
  Iff.rfl

/-- One step `(μ_k, T_tilde, μ_next)` of the Bregman Proximal Gradient scheme
(`eq:prox_grad_scheme2`, `appendix/proximal_gradient.tex:13–18`). -/
def IsProxGradStep
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    (H : WassersteinSpace 2 E → EReal) (τ : ℝ) (μ_k : WassersteinSpace 2 E)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (μ_next : WassersteinSpace 2 E) : Prop :=
  IsMinOn (fun T ↦ ((gateauxBregmanDiv (φ μ_k) T (idLp μ_k) +
      τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
    (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde ∧
  μ_next = pushforwardMeasure μ_k T_tilde

/-- Definitional characterization of `IsProxGradStep`. -/
theorem isProxGradStep_def
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    (H : WassersteinSpace 2 E → EReal) (τ : ℝ) (μ_k : WassersteinSpace 2 E)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (μ_next : WassersteinSpace 2 E) :
    IsProxGradStep φ H τ μ_k gG T_tilde μ_next ↔
      IsMinOn (fun T ↦ ((gateauxBregmanDiv (φ μ_k) T (idLp μ_k) +
          τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
        (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde ∧
      μ_next = pushforwardMeasure μ_k T_tilde :=
  Iff.rfl

/-- Unfolding `simp` lemma for `IsProxGradStep`. -/
@[simp, grind =]
theorem isProxGradStep_iff
    {φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ}
    {H : WassersteinSpace 2 E → EReal} {τ : ℝ} {μ_k : WassersteinSpace 2 E}
    {gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {μ_next : WassersteinSpace 2 E} :
    IsProxGradStep φ H τ μ_k gG T_tilde μ_next ↔
      IsMinOn (fun T ↦ ((gateauxBregmanDiv (φ μ_k) T (idLp μ_k) +
          τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
        (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde ∧
      μ_next = pushforwardMeasure μ_k T_tilde :=
  Iff.rfl

private lemma gateauxGrad_pullbackReal_id'
    {F : WassersteinSpace 2 E → ℝ} {μ : WassersteinSpace 2 E}
    {gF : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hgF : HasTangentWassersteinGradAt (fun ρ ↦ (F ρ : EReal)) μ gF) :
    gateauxGrad (pullbackReal F μ) (idLp μ) = gF := by
  have helper : ∀ (ρ' : WassersteinSpace 2 E) (h : ρ' = pushforwardMeasure μ (idLp μ))
      (g' : Lp E 2 ((ρ' : ProbabilityMeasure E) : Measure E)),
      HasTangentWassersteinGradAt (fun η ↦ (F η : EReal)) ρ' g' →
      gateauxGrad (pullbackReal F μ) (idLp μ) = compLp μ (idLp μ) (h ▸ g') := by
    rintro _ rfl g' hg'; exact gateauxGrad_pullbackReal hg'
  rw [helper μ (pushforwardMeasure_idLp μ).symm gF hgF]
  apply Lp.ext_iff.2
  filter_upwards [compLp_ae_eq μ (idLp μ) ((pushforwardMeasure_idLp μ).symm ▸ gF),
    idLp_ae_eq μ] with y hy1 hy2
  rw [hy1, hy2, id_eq]
  have hfn : ∀ (ρ' : WassersteinSpace 2 E) (h : ρ' = pushforwardMeasure μ (idLp μ))
      (g' : Lp E 2 ((ρ' : ProbabilityMeasure E) : Measure E)),
      ((h ▸ g' : Lp E 2 ((pushforwardMeasure μ (idLp μ) : ProbabilityMeasure E) : Measure E)) :
        E → E) = (g' : E → E) := by rintro _ rfl _; rfl
  rw [hfn μ (pushforwardMeasure_idLp μ).symm gF]

private lemma hasGateauxDerivAt_bregmanDiv_add_inner
    {μ_k : WassersteinSpace 2 E}
    {φ_k : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ}
    {T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    (hφ_diff : GateauxDifferentiableAt ℝ φ_k T)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)) (τ : ℝ) :
    HasGateauxDerivAt
      (fun R ↦ gateauxBregmanDiv φ_k R (idLp μ_k) + τ * ⟪gG, R - idLp μ_k⟫_ℝ)
      (innerSL ℝ (gateauxGrad φ_k T - gateauxGrad φ_k (idLp μ_k) + τ • gG)) T := by
  intro v
  have h1 : HasLineDerivAt ℝ (fun R ↦ gateauxBregmanDiv φ_k R (idLp μ_k))
      (innerSL ℝ (gateauxGrad φ_k T - gateauxGrad φ_k (idLp μ_k)) v) T v := by
    have hexp : (fun t : ℝ ↦ gateauxBregmanDiv φ_k (T + t • v) (idLp μ_k)) =
        fun t : ℝ ↦ φ_k (T + t • v) - φ_k (idLp μ_k) -
          ⟪gateauxGrad φ_k (idLp μ_k), T - idLp μ_k⟫_ℝ -
          t * ⟪gateauxGrad φ_k (idLp μ_k), v⟫_ℝ := funext fun t ↦ by
      rw [gateauxBregmanDiv_def, add_sub_right_comm, inner_add_right, real_inner_smul_right]; ring
    change HasDerivAt (fun t : ℝ ↦ gateauxBregmanDiv φ_k (T + t • v) (idLp μ_k)) _ 0
    rw [hexp, innerSL_apply_apply, inner_sub_left]
    exact (((((hasGateauxDerivAt_innerSL_gateauxGrad hφ_diff v).sub_const
      (φ_k (idLp μ_k))).sub_const _).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const _))).congr_deriv (by simp [innerSL_apply_apply])
  have h2 : HasLineDerivAt ℝ (fun R ↦ τ * ⟪gG, R - idLp μ_k⟫_ℝ)
      (innerSL ℝ (τ • gG) v) T v := by
    have hexp : (fun t : ℝ ↦ τ * ⟪gG, (T + t • v) - idLp μ_k⟫_ℝ) =
        fun t : ℝ ↦ τ * ⟪gG, T - idLp μ_k⟫_ℝ + t * ⟪τ • gG, v⟫_ℝ := funext fun t ↦ by
      rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, real_inner_smul_left]; ring
    change HasDerivAt (fun t : ℝ ↦ τ * ⟪gG, (T + t • v) - idLp μ_k⟫_ℝ) _ 0
    rw [hexp, innerSL_apply_apply]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by simp)
  change HasDerivAt (fun t : ℝ ↦
      gateauxBregmanDiv φ_k (T + t • v) (idLp μ_k) + τ * ⟪gG, (T + t • v) - idLp μ_k⟫_ℝ) _ 0
  rw [innerSL_apply_apply, inner_add_left, ← innerSL_apply_apply, ← innerSL_apply_apply]
  exact h1.add h2

/-- **Algebraic and first-order objective shift equivalence** (`appendix/proofs.tex:341–350`):
when `∇ φ_{μ_k}(S_next) = ∇ φ_{μ_k}(id) - τ • gG`:
1. For all `T ∈ L²(μ_k)`, `D_{φ_{μ_k}}(T, id) + τ ⟪gG, T - id⟫` equals
   `D_{φ_{μ_k}}(T, S_next) + D_{φ_{μ_k}}(S_next, id) + τ ⟪gG, S_next - id⟫`.
2. Minimizing `T ↦ D_{φ_{μ_k}}(T, id) + τ (⟪gG, T - id⟫ + H(T_# μ_k))` over `L²(μ_k)` is
   unconditionally equivalent to minimizing `T ↦ D_{φ_{μ_k}}(T, S_next) + τ H(T_# μ_k)` over
   `L²(μ_k)`.
3. When `φ_{μ_k}` is Gâteaux differentiable at `T_tilde` and `H` has a tangent Wasserstein
   gradient `gH` at `(T_tilde)_# μ_k`, the first variation of the proximal-gradient objective
   equals `∇ φ_{μ_k}(T_tilde) + τ • (gH ∘ T_tilde) - ∇ φ_{μ_k}(S_next)`
   (`proofs.tex:343–346`). -/
theorem proxGrad_objective_eq_shifted_backward
    {μ_k : WassersteinSpace 2 E}
    (φ_k : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ)
    (gG S_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)) (τ : ℝ)
    (hs_foc : gateauxGrad φ_k S_next = gateauxGrad φ_k (idLp μ_k) - τ • gG) :
    (∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      gateauxBregmanDiv φ_k T (idLp μ_k) + τ * ⟪gG, T - idLp μ_k⟫_ℝ =
        gateauxBregmanDiv φ_k T S_next +
          (gateauxBregmanDiv φ_k S_next (idLp μ_k) + τ * ⟪gG, S_next - idLp μ_k⟫_ℝ)) ∧
    (∀ (H : WassersteinSpace 2 E → EReal)
        (T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)),
      IsMinOn (fun T ↦ ((gateauxBregmanDiv φ_k T (idLp μ_k) +
          τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
        (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde ↔
      IsMinOn (fun T ↦ (gateauxBregmanDiv φ_k T S_next : EReal) +
        (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde) ∧
    (∀ (H : WassersteinSpace 2 E → EReal)
        (T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
        (gH : Lp E 2 ((pushforwardMeasure μ_k T_tilde : ProbabilityMeasure E) : Measure E)),
      GateauxDifferentiableAt ℝ φ_k T_tilde →
      HasTangentWassersteinGradAt H (pushforwardMeasure μ_k T_tilde) gH →
      HasGateauxDerivAt (fun T ↦ gateauxBregmanDiv φ_k T (idLp μ_k) +
          τ * ⟪gG, T - idLp μ_k⟫_ℝ + τ * (H (pushforwardMeasure μ_k T)).toReal)
        (innerSL ℝ (gateauxGrad φ_k T_tilde +
          τ • compLp μ_k T_tilde gH - gateauxGrad φ_k S_next)) T_tilde) := by
  have hid (T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)) :
      gateauxBregmanDiv φ_k T (idLp μ_k) + τ * ⟪gG, T - idLp μ_k⟫_ℝ =
        gateauxBregmanDiv φ_k T S_next +
          (gateauxBregmanDiv φ_k S_next (idLp μ_k) + τ * ⟪gG, S_next - idLp μ_k⟫_ℝ) := by
    have h3 := gateauxBregmanDiv_three_point φ_k T S_next (idLp μ_k)
    have hg : gateauxGrad φ_k S_next - gateauxGrad φ_k (idLp μ_k) = -(τ • gG) := by
      rw [hs_foc]; abel
    have hlin : (T - idLp μ_k) - (S_next - idLp μ_k) = T - S_next := by abel
    rw [hg, inner_neg_left, real_inner_smul_left] at h3
    have hinner : ⟪gG, T - idLp μ_k⟫_ℝ - ⟪gG, S_next - idLp μ_k⟫_ℝ = ⟪gG, T - S_next⟫_ℝ := by
      rw [← inner_sub_right, hlin]
    have hmul_sub : τ * ⟪gG, T - idLp μ_k⟫_ℝ - τ * ⟪gG, S_next - idLp μ_k⟫_ℝ =
        τ * ⟪gG, T - S_next⟫_ℝ := by
      rw [← mul_sub, hinner]
    linarith [h3, hmul_sub]
  refine ⟨hid, fun H T_tilde ↦ ?_, fun H T_tilde gH hφ_diff hgH v ↦ ?_⟩
  · set c : ℝ := gateauxBregmanDiv φ_k S_next (idLp μ_k) + τ * ⟪gG, S_next - idLp μ_k⟫_ℝ
    have heq : ∀ T,
        ((gateauxBregmanDiv φ_k T (idLp μ_k) + τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T) =
        ((gateauxBregmanDiv φ_k T S_next : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T) + (c : EReal) := fun T ↦ by
      rw [hid T, EReal.coe_add]; ac_rfl
    constructor <;> intro hmin T _
    · have h : ((gateauxBregmanDiv φ_k T_tilde (idLp μ_k) +
          τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) ≤
          ((gateauxBregmanDiv φ_k T (idLp μ_k) + τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T) := hmin (mem_univ T)
      rw [heq T_tilde, heq T] at h
      exact (EReal.addLECancellable_coe c).add_le_add_iff_right.1 h
    · change ((gateauxBregmanDiv φ_k T_tilde (idLp μ_k) +
          τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) ≤
          ((gateauxBregmanDiv φ_k T (idLp μ_k) + τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T)
      rw [heq T_tilde, heq T]
      exact add_le_add (hmin (mem_univ T)) le_rfl
  · have h12 := hasGateauxDerivAt_bregmanDiv_add_inner hφ_diff gG τ v
    have h3 : HasLineDerivAt ℝ (fun T ↦ τ * (H (pushforwardMeasure μ_k T)).toReal)
        (innerSL ℝ (τ • compLp μ_k T_tilde gH) v) T_tilde v := by
      have hd := ((hasFDerivAt_toReal_pullbackFunctional hgH).hasGateauxDerivAt v).const_mul τ
      refine hd.congr_deriv ?_
      simp only [innerSL_apply_apply, real_inner_smul_left]
    change HasDerivAt (fun t : ℝ ↦ gateauxBregmanDiv φ_k (T_tilde + t • v) (idLp μ_k) +
        τ * ⟪gG, (T_tilde + t • v) - idLp μ_k⟫_ℝ +
        τ * (H (pushforwardMeasure μ_k (T_tilde + t • v))).toReal) _ 0
    refine (h12.add h3).congr_deriv ?_
    simp only [innerSL_apply_apply, hs_foc]
    have hvec : gateauxGrad φ_k T_tilde - gateauxGrad φ_k (idLp μ_k) + τ • gG +
        τ • compLp μ_k T_tilde gH =
        gateauxGrad φ_k T_tilde + τ • compLp μ_k T_tilde gH -
          (gateauxGrad φ_k (idLp μ_k) - τ • gG) := by abel
    rw [← inner_add_left, hvec]

/-- **Change-of-variables identity for pushforward-compatible Bregman divergences**
(`appendix/proofs.tex:356`): for `φ_μ = pullbackReal φ μ`,
`ν_next = pushforwardMeasure μ_k S_next`, and tangent Wasserstein gradient `gν` of `φ` at
`ν_next`:
1. `(T ∘ S_next)_# μ_k = T_# ν_next`, and
2. `D_{φ_{ν_next}}(T, id) = D_{φ_{μ_k}}(T ∘ S_next, S_next)`. -/
theorem pushforwardCompatible_bregmanDiv_comp
    (φ : WassersteinSpace 2 E → ℝ) {μ_k : WassersteinSpace 2 E}
    (S_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    {gν : Lp E 2 ((pushforwardMeasure μ_k S_next : ProbabilityMeasure E) : Measure E)}
    (hgν : HasTangentWassersteinGradAt (fun ρ ↦ (φ ρ : EReal))
      (pushforwardMeasure μ_k S_next) gν)
    (T : Lp E 2 ((pushforwardMeasure μ_k S_next : ProbabilityMeasure E) : Measure E)) :
    pushforwardMeasure μ_k (compLp μ_k S_next T) =
      pushforwardMeasure (pushforwardMeasure μ_k S_next) T ∧
    gateauxBregmanDiv (pullbackReal φ (pushforwardMeasure μ_k S_next)) T
        (idLp (pushforwardMeasure μ_k S_next)) =
      gateauxBregmanDiv (pullbackReal φ μ_k) (compLp μ_k S_next T) S_next := by
  let ν_next := pushforwardMeasure μ_k S_next
  let S_mk := (Lp.aestronglyMeasurable S_next).aemeasurable.mk S_next
  have hmp : MeasurePreserving S_mk ((μ_k : ProbabilityMeasure E) : Measure E)
      ((ν_next : ProbabilityMeasure E) : Measure E) :=
    measurePreserving_mk_pushforward S_next
  have hpush : pushforwardMeasure μ_k (compLp μ_k S_next T) = pushforwardMeasure ν_next T := by
    apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_pushforwardMeasure, coe_pushforwardMeasure]
    have hcomp_ae : (compLp μ_k S_next T : E → E) =ᵐ[((μ_k : ProbabilityMeasure E) : Measure E)]
        fun x ↦ T (S_mk x) := by
      filter_upwards [compLp_ae_eq μ_k S_next T,
        (Lp.aestronglyMeasurable S_next).aemeasurable.ae_eq_mk] with x hx1 hx2
      rw [hx1, hx2]
    have hT_mk := (Lp.aestronglyMeasurable T).aemeasurable
    calc ((μ_k : ProbabilityMeasure E) : Measure E).map (compLp μ_k S_next T)
        = ((μ_k : ProbabilityMeasure E) : Measure E).map (fun x ↦ T (S_mk x)) :=
          Measure.map_congr hcomp_ae
      _ = ((μ_k : ProbabilityMeasure E) : Measure E).map (fun x ↦ hT_mk.mk T (S_mk x)) :=
          Measure.map_congr (hmp.quasiMeasurePreserving.ae_eq_comp hT_mk.ae_eq_mk)
      _ = (((μ_k : ProbabilityMeasure E) : Measure E).map S_mk).map (hT_mk.mk T) :=
          (Measure.map_map hT_mk.measurable_mk hmp.measurable).symm
      _ = ((ν_next : ProbabilityMeasure E) : Measure E).map (hT_mk.mk T) := by rw [hmp.map_eq]
      _ = ((ν_next : ProbabilityMeasure E) : Measure E).map T :=
          Measure.map_congr hT_mk.ae_eq_mk.symm
  have hgrad_id : gateauxGrad (pullbackReal φ ν_next) (idLp ν_next) = gν :=
    gateauxGrad_pullbackReal_id' hgν
  have hgrad_S : gateauxGrad (pullbackReal φ μ_k) S_next = compLp μ_k S_next gν :=
    gateauxGrad_pullbackReal hgν
  have hinner : ⟪gν, T - idLp ν_next⟫_ℝ =
      ⟪compLp μ_k S_next gν, compLp μ_k S_next T - S_next⟫_ℝ := by
    have hcomp_id : compLp μ_k S_next (idLp ν_next) = S_next := by
      apply Lp.ext
      filter_upwards [compLp_ae_eq μ_k S_next (idLp ν_next),
        hmp.quasiMeasurePreserving.ae_eq_comp (idLp_ae_eq ν_next),
        (Lp.aestronglyMeasurable S_next).aemeasurable.ae_eq_mk] with x hx1 hx2 hxS
      simp only [Function.comp_apply, id_eq] at hx2
      rw [hx1, hxS, hx2]
    have hcomp_sub : compLp μ_k S_next (T - idLp ν_next) = compLp μ_k S_next T - S_next := by
      change Lp.compMeasurePreservingₗᵢ ℝ S_mk hmp (T - idLp ν_next) = _
      rw [map_sub]
      exact congrArg (compLp μ_k S_next T - ·) hcomp_id
    rw [← hcomp_sub]
    exact ((Lp.compMeasurePreservingₗᵢ ℝ S_mk hmp).inner_map_map gν (T - idLp ν_next)).symm
  refine ⟨hpush, ?_⟩
  rw [gateauxBregmanDiv_def, gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply,
    pullbackReal_apply, pullbackReal_apply, pushforwardMeasure_idLp, hpush, hgrad_id, hgrad_S,
    hinner]

/-- **Equivalence between Forward–Backward (`eq:forward_backward2`) and Proximal Gradient
(`eq:prox_grad_scheme2`)** (`prop:equivalence_schemes`, `appendix/proximal_gradient.tex:23–25`,
`appendix/proofs.tex:339–379`):
Under pushforward compatibility (`φ_μ = pullbackReal φ μ`), forward-step optimality
`∇ φ_{μ_k}(S_next) = ∇ φ_{μ_k}(id) - τ • gG` with `ν_next = (S_next)_# μ_k ≪ volume`, and
Brenier regularity of `G(ν_next)` (`prop:ot_map`):
1. Any minimizer `T_tilde` of `eq:prox_grad_scheme2` with `μ_next = (T_tilde)_# μ_k` yields a
   Bregman OT map `T_opt ∈ L²(ν_next)` from `ν_next` to `μ_next` solving the backward step
   `eq:forward_backward2` (`IsForwardBackwardStep`), with identical optimal values on `L²(ν_next)`
   and `L²(μ_k)` and `compLp μ_k S_next T_opt` also minimizing `eq:prox_grad_scheme2`.
2. Conversely, if `(S_next, ν_next, T_next, μ_next)` is any Forward–Backward step
   (`IsForwardBackwardStep`), then `T_tilde := compLp μ_k S_next T_next` solves
   `eq:prox_grad_scheme2` (`IsProxGradStep`) with the same `μ_next` (and when the `L²(μ_k)`
   minimizer is unique—e.g. under strict convexity of `φ_{μ_k}` and convexity of `H(·_# μ_k)`—any
   proximal-gradient minimizer equals `compLp μ_k S_next T_next`). -/
theorem prop_equivalence_schemes
    (φ : WassersteinSpace 2 E → ℝ) (G : WassersteinSpace 2 E → E → E)
    (H : WassersteinSpace 2 E → EReal) (τ : ℝ)
    {μ_k : WassersteinSpace 2 E}
    (gG S_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hs_min : IsMinOn (fun S ↦ gateauxBregmanDiv (pullbackReal φ μ_k) S (idLp μ_k) +
      τ * ⟪gG, S - idLp μ_k⟫_ℝ) Set.univ S_next)
    (hs_foc : gateauxGrad (pullbackReal φ μ_k) S_next =
      gateauxGrad (pullbackReal φ μ_k) (idLp μ_k) - τ • gG)
    (hν_ac : ((pushforwardMeasure μ_k S_next : ProbabilityMeasure E) : Measure E) ≪ volume)
    {gν : Lp E 2 ((pushforwardMeasure μ_k S_next : ProbabilityMeasure E) : Measure E)}
    (hgν : HasTangentWassersteinGradAt (fun ρ ↦ (φ ρ : EReal))
      (pushforwardMeasure μ_k S_next) gν)
    (hG_ae : (G (pushforwardMeasure μ_k S_next) : E → E) =ᵐ[((pushforwardMeasure μ_k S_next :
      ProbabilityMeasure E) : Measure E)] (gν : E → E))
    (hG_meas : Measurable (G (pushforwardMeasure μ_k S_next)))
    (hG_bij : Function.Bijective (G (pushforwardMeasure μ_k S_next)))
    (hG_ac : (((pushforwardMeasure μ_k S_next : ProbabilityMeasure E) : Measure E).map
      (G (pushforwardMeasure μ_k S_next))) ≪ volume) :
    (∀ {T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
        {μ_next : WassersteinSpace 2 E},
      IsProxGradStep (fun μ ↦ pullbackReal φ μ) H τ μ_k gG T_tilde μ_next →
      ∃ T_opt : Lp E 2 ((pushforwardMeasure μ_k S_next : ProbabilityMeasure E) : Measure E),
        IsForwardBackwardStep (fun μ ↦ pullbackReal φ μ) H τ μ_k gG S_next
          (pushforwardMeasure μ_k S_next) T_opt μ_next ∧
        IsProxGradStep (fun μ ↦ pullbackReal φ μ) H τ μ_k gG (compLp μ_k S_next T_opt) μ_next ∧
        (gateauxBregmanDiv (pullbackReal φ (pushforwardMeasure μ_k S_next)) T_opt
            (idLp (pushforwardMeasure μ_k S_next)) : EReal) +
          (τ : EReal) * H (pushforwardMeasure (pushforwardMeasure μ_k S_next) T_opt) =
        (gateauxBregmanDiv (pullbackReal φ μ_k) T_tilde S_next : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde)) ∧
    (∀ {T_next : Lp E 2 ((pushforwardMeasure μ_k S_next : ProbabilityMeasure E) : Measure E)}
        {μ_next : WassersteinSpace 2 E},
      IsForwardBackwardStep (fun μ ↦ pullbackReal φ μ) H τ μ_k gG S_next
          (pushforwardMeasure μ_k S_next) T_next μ_next →
      IsProxGradStep (fun μ ↦ pullbackReal φ μ) H τ μ_k gG
          (compLp μ_k S_next T_next) μ_next ∧
        ∀ {T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)},
          IsProxGradStep (fun μ ↦ pullbackReal φ μ) H τ μ_k gG T_tilde μ_next →
          (∀ R₁ R₂ : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
            IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal φ μ_k) T S_next : EReal) +
              (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ R₁ →
            IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal φ μ_k) T S_next : EReal) +
              (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ R₂ → R₁ = R₂) →
          T_tilde = compLp μ_k S_next T_next) := by
  let ν_next := pushforwardMeasure μ_k S_next
  have hshift := (proxGrad_objective_eq_shifted_backward (pullbackReal φ μ_k) gG S_next τ
    hs_foc).2.1 H
  have hcov : ∀ T : Lp E 2 ((ν_next : ProbabilityMeasure E) : Measure E),
      (gateauxBregmanDiv (pullbackReal φ ν_next) T (idLp ν_next) : EReal) +
        (τ : EReal) * H (pushforwardMeasure ν_next T) =
      (gateauxBregmanDiv (pullbackReal φ μ_k) (compLp μ_k S_next T) S_next : EReal) +
        (τ : EReal) * H (pushforwardMeasure μ_k (compLp μ_k S_next T)) := fun T ↦ by
    obtain ⟨h1, h2⟩ := pushforwardCompatible_bregmanDiv_comp φ S_next hgν T
    rw [h1, h2]
  have hG_mem : MemLp (G ν_next) 2 ((ν_next : ProbabilityMeasure E) : Measure E) :=
    (Lp.memLp gν).ae_eq hG_ae.symm
  have hOT_lower : ∀ (T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
      (μ_next : WassersteinSpace 2 E),
      μ_next = pushforwardMeasure μ_k T_tilde →
      ∃ T_opt : Lp E 2 ((ν_next : ProbabilityMeasure E) : Measure E),
        pushforwardMeasure ν_next T_opt = μ_next ∧
        gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next) ≤
          gateauxBregmanDiv (pullbackReal φ μ_k) T_tilde S_next := by
    intro T_tilde μ_next hμ_eq
    obtain ⟨_, T_opt_fn, _, _, _, hT_meas, _, hT_law, ⟨_, hT_val, _⟩, _⟩ :=
      exists_unique_bregmanOptimalCoupling φ G (ν := μ_next) hν_ac hG_meas hG_mem hG_bij hG_ac
    have hT_mem : MemLp T_opt_fn 2 ((ν_next : ProbabilityMeasure E) : Measure E) := by
      have hm : MemLp id 2 (((ν_next : ProbabilityMeasure E) : Measure E).map T_opt_fn) := by
        rw [hT_law.map_eq]; exact μ_next.hasFiniteMoment.memLp_id
      exact (memLp_map_measure_iff aestronglyMeasurable_id hT_meas.aemeasurable).1 hm
    let T_opt : Lp E 2 ((ν_next : ProbabilityMeasure E) : Measure E) := hT_mem.toLp T_opt_fn
    have hT_push : pushforwardMeasure ν_next T_opt = μ_next := by
      apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
      rw [coe_pushforwardMeasure, Measure.map_congr hT_mem.coeFn_toLp, hT_law.map_eq]
    have hγ_TS : IsCoupling
        (((μ_k : ProbabilityMeasure E) : Measure E).map fun x ↦ (T_tilde x, S_next x))
        ((μ_next : ProbabilityMeasure E) : Measure E)
        ((ν_next : ProbabilityMeasure E) : Measure E) := by
      have h := isCoupling_graphPair μ_k T_tilde S_next
      rwa [← hμ_eq] at h
    have hint_TS : ∫ z, ⟪G ν_next z.2, z.1 - z.2⟫_ℝ
        ∂(((μ_k : ProbabilityMeasure E) : Measure E).map fun x ↦ (T_tilde x, S_next x)) =
        ⟪gateauxGrad (pullbackReal φ μ_k) S_next, T_tilde - S_next⟫_ℝ := by
      rw [gateauxGrad_pullbackReal hgν]
      have hm_pair : AEMeasurable (fun x ↦ (T_tilde x, S_next x))
          ((μ_k : ProbabilityMeasure E) : Measure E) :=
        (Lp.aestronglyMeasurable T_tilde).aemeasurable.prodMk
          (Lp.aestronglyMeasurable S_next).aemeasurable
      have hm_int : AEStronglyMeasurable (fun z : E × E ↦ ⟪G ν_next z.2, z.1 - z.2⟫_ℝ)
          (((μ_k : ProbabilityMeasure E) : Measure E).map fun x ↦ (T_tilde x, S_next x)) :=
        (hG_mem.aestronglyMeasurable.comp_measurePreserving
          hγ_TS.measurePreserving_snd).inner
          (continuous_fst.sub continuous_snd).aestronglyMeasurable
      have hmp := (measurePreserving_mk_pushforward S_next).quasiMeasurePreserving
      have hae : (fun x ↦ ⟪G ν_next (S_next x), T_tilde x - S_next x⟫_ℝ) =ᵐ[((μ_k :
          ProbabilityMeasure E) : Measure E)]
          fun x ↦ ⟪gν (S_next x), T_tilde x - S_next x⟫_ℝ := by
        filter_upwards [hmp.ae_eq_comp hG_ae,
          (Lp.aestronglyMeasurable S_next).aemeasurable.ae_eq_mk] with x hx1 hx2
        simp only [Function.comp_apply] at hx1
        rw [← hx2] at hx1; rw [hx1]
      rw [integral_map hm_pair hm_int, integral_congr_ae hae,
        ← (inner_compLp_eq_integral μ_k S_next T_tilde gν).1]
    have hdiv_T_opt : gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next) =
        bregmanOptimalCost φ G μ_next ν_next := by
      have hγ_eq : ((ν_next : ProbabilityMeasure E) : Measure E).map (fun y ↦ (T_opt y, y)) =
          ((ν_next : ProbabilityMeasure E) : Measure E).map (fun y ↦ (T_opt_fn y, y)) :=
        Measure.map_congr (hT_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
      have hgrad_id : gateauxGrad (pullbackReal φ ν_next) (idLp ν_next) = gν :=
        gateauxGrad_pullbackReal_id' hgν
      have hint_opt : ∫ z, ⟪G ν_next z.2, z.1 - z.2⟫_ℝ
          ∂(((ν_next : ProbabilityMeasure E) : Measure E).map (fun y ↦ (T_opt y, y))) =
          ⟪gateauxGrad (pullbackReal φ ν_next) (idLp ν_next), T_opt - idLp ν_next⟫_ℝ := by
        rw [hgrad_id, L2.inner_def]
        have hm_pair : AEMeasurable (fun y ↦ (T_opt y, y))
            ((ν_next : ProbabilityMeasure E) : Measure E) :=
          (Lp.aestronglyMeasurable T_opt).aemeasurable.prodMk aemeasurable_id
        have hγ_opt : IsCoupling
            (((ν_next : ProbabilityMeasure E) : Measure E).map (fun y ↦ (T_opt y, y)))
            ((pushforwardMeasure ν_next T_opt : ProbabilityMeasure E) : Measure E)
            ((ν_next : ProbabilityMeasure E) : Measure E) :=
          isCoupling_map_prodMk_of_aemeasurable (Lp.aestronglyMeasurable T_opt).aemeasurable
            aemeasurable_id (coe_pushforwardMeasure ν_next T_opt).symm Measure.map_id
        have hm_int : AEStronglyMeasurable (fun z : E × E ↦ ⟪G ν_next z.2, z.1 - z.2⟫_ℝ)
            (((ν_next : ProbabilityMeasure E) : Measure E).map (fun y ↦ (T_opt y, y))) :=
          (hG_mem.aestronglyMeasurable.comp_measurePreserving
            hγ_opt.measurePreserving_snd).inner
            (continuous_fst.sub continuous_snd).aestronglyMeasurable
        have hae : (fun y ↦ ⟪G ν_next y, T_opt y - y⟫_ℝ) =ᵐ[((ν_next :
            ProbabilityMeasure E) : Measure E)]
            fun y ↦ ⟪gν y, (T_opt - idLp ν_next : Lp E 2 _) y⟫_ℝ := by
          filter_upwards [hG_ae, Lp.coeFn_sub T_opt (idLp ν_next), idLp_ae_eq ν_next]
            with y hy1 hy2 hy3
          rw [hy1, hy2, Pi.sub_apply, hy3, id_eq]
        rw [integral_map hm_pair hm_int, integral_congr_ae hae]
      rw [gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply, hT_push,
        pushforwardMeasure_idLp, ← hint_opt, hγ_eq]
      exact hT_val
    refine ⟨T_opt, hT_push, ?_⟩
    calc gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next)
        = bregmanOptimalCost φ G μ_next ν_next := hdiv_T_opt
      _ ≤ φ μ_next - φ ν_next - ∫ z, ⟪G ν_next z.2, z.1 - z.2⟫_ℝ
          ∂(((μ_k : ProbabilityMeasure E) : Measure E).map fun x ↦ (T_tilde x, S_next x)) :=
          bregmanOptimalCost_le_coupling hG_mem hγ_TS
      _ = gateauxBregmanDiv (pullbackReal φ μ_k) T_tilde S_next := by
          rw [hint_TS, gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply, ← hμ_eq]
  constructor
  · intro T_tilde μ_next hpg
    obtain ⟨hpg_min, hμ_eq⟩ := hpg
    have hmin_shift : IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal φ μ_k) T S_next : EReal) +
        (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde := (hshift T_tilde).1 hpg_min
    obtain ⟨T_opt, hT_push, hT_le⟩ := hOT_lower T_tilde μ_next hμ_eq
    have hopt_le_tilde :
        (gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next) : EReal) +
          (τ : EReal) * H (pushforwardMeasure ν_next T_opt) ≤
        (gateauxBregmanDiv (pullbackReal φ μ_k) T_tilde S_next : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) := by
      rw [hT_push, ← hμ_eq]
      exact add_le_add (EReal.coe_le_coe_iff.2 hT_le) le_rfl
    have htilde_le_comp :
        (gateauxBregmanDiv (pullbackReal φ μ_k) T_tilde S_next : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) ≤
        (gateauxBregmanDiv (pullbackReal φ μ_k) (compLp μ_k S_next T_opt) S_next : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k (compLp μ_k S_next T_opt)) :=
      hmin_shift (mem_univ _)
    have hval_eq :
        (gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next) : EReal) +
          (τ : EReal) * H (pushforwardMeasure ν_next T_opt) =
        (gateauxBregmanDiv (pullbackReal φ μ_k) T_tilde S_next : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) :=
      le_antisymm hopt_le_tilde (htilde_le_comp.trans_eq (hcov T_opt).symm)
    have hfb_min : IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal φ ν_next) T (idLp ν_next) :
        EReal) + (τ : EReal) * H (pushforwardMeasure ν_next T)) Set.univ T_opt := fun T _ ↦ by
      calc (gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next) : EReal) +
            (τ : EReal) * H (pushforwardMeasure ν_next T_opt)
          = (gateauxBregmanDiv (pullbackReal φ μ_k) T_tilde S_next : EReal) +
            (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) := hval_eq
        _ ≤ (gateauxBregmanDiv (pullbackReal φ μ_k) (compLp μ_k S_next T) S_next : EReal) +
            (τ : EReal) * H (pushforwardMeasure μ_k (compLp μ_k S_next T)) :=
            hmin_shift (mem_univ _)
        _ = (gateauxBregmanDiv (pullbackReal φ ν_next) T (idLp ν_next) : EReal) +
            (τ : EReal) * H (pushforwardMeasure ν_next T) := (hcov T).symm
    have hcomp_min : IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal φ μ_k) T S_next : EReal) +
        (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ (compLp μ_k S_next T_opt) :=
      fun T _ ↦ by
        calc (gateauxBregmanDiv (pullbackReal φ μ_k) (compLp μ_k S_next T_opt) S_next : EReal) +
              (τ : EReal) * H (pushforwardMeasure μ_k (compLp μ_k S_next T_opt))
            = (gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next) : EReal) +
              (τ : EReal) * H (pushforwardMeasure ν_next T_opt) := (hcov T_opt).symm
          _ = (gateauxBregmanDiv (pullbackReal φ μ_k) T_tilde S_next : EReal) +
              (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) := hval_eq
          _ ≤ (gateauxBregmanDiv (pullbackReal φ μ_k) T S_next : EReal) +
              (τ : EReal) * H (pushforwardMeasure μ_k T) := hmin_shift (mem_univ _)
    have hcomp_push : μ_next = pushforwardMeasure μ_k (compLp μ_k S_next T_opt) := by
      rw [(pushforwardCompatible_bregmanDiv_comp φ S_next hgν T_opt).1, hT_push]
    exact ⟨T_opt, ⟨hs_min, rfl, hfb_min, hT_push.symm⟩,
      ⟨(hshift _).2 hcomp_min, hcomp_push⟩, hval_eq⟩
  · intro T_next μ_next hfb
    obtain ⟨-, -, hfb_min, hμ_eq⟩ := hfb
    have hcomp_push : μ_next = pushforwardMeasure μ_k (compLp μ_k S_next T_next) := by
      rw [(pushforwardCompatible_bregmanDiv_comp φ S_next hgν T_next).1, hμ_eq]
    have hcomp_min : IsMinOn (fun T ↦ (gateauxBregmanDiv (pullbackReal φ μ_k) T S_next : EReal) +
        (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ (compLp μ_k S_next T_next) := by
      intro T_cand _
      obtain ⟨T_opt, hT_push, hT_le⟩ :=
        hOT_lower T_cand (pushforwardMeasure μ_k T_cand) rfl
      have h1 : (gateauxBregmanDiv (pullbackReal φ ν_next) T_next (idLp ν_next) : EReal) +
          (τ : EReal) * H (pushforwardMeasure ν_next T_next) ≤
          (gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next) : EReal) +
            (τ : EReal) * H (pushforwardMeasure ν_next T_opt) := hfb_min (mem_univ _)
      have h2 : (gateauxBregmanDiv (pullbackReal φ ν_next) T_opt (idLp ν_next) : EReal) +
          (τ : EReal) * H (pushforwardMeasure ν_next T_opt) ≤
          (gateauxBregmanDiv (pullbackReal φ μ_k) T_cand S_next : EReal) +
            (τ : EReal) * H (pushforwardMeasure μ_k T_cand) := by
        rw [hT_push]
        exact add_le_add (EReal.coe_le_coe_iff.2 hT_le) le_rfl
      calc (gateauxBregmanDiv (pullbackReal φ μ_k) (compLp μ_k S_next T_next) S_next : EReal) +
            (τ : EReal) * H (pushforwardMeasure μ_k (compLp μ_k S_next T_next))
          = (gateauxBregmanDiv (pullbackReal φ ν_next) T_next (idLp ν_next) : EReal) +
            (τ : EReal) * H (pushforwardMeasure ν_next T_next) := (hcov T_next).symm
        _ ≤ (gateauxBregmanDiv (pullbackReal φ μ_k) T_cand S_next : EReal) +
            (τ : EReal) * H (pushforwardMeasure μ_k T_cand) := h1.trans h2
    have hpg : IsProxGradStep (fun μ ↦ pullbackReal φ μ) H τ μ_k gG
        (compLp μ_k S_next T_next) μ_next :=
      ⟨(hshift _).2 hcomp_min, hcomp_push⟩
    refine ⟨hpg, fun {T_tilde} hpg_tilde huniq ↦ ?_⟩
    exact huniq T_tilde (compLp μ_k S_next T_next) ((hshift _).1 hpg_tilde.1) hcomp_min

end ProximalGradientEquivalence

section ProximalGradientConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Three-point descent step for the Bregman Proximal Gradient scheme**
(`eq:descent_forward_backward`, `appendix/proofs.tex:383–403`, and `rk:3pt_ineq`,
`appendix/proximal_gradient.tex:87`): for an extended-real regularizer `H`, assuming `H(·_# μ_k)`
is finite at `T_tilde`, segment-convex from `T_tilde` to `T`, and `G` is `L`-smooth relative to
`φ` at `T_tilde` with `0 < τ`, `τ ≤ 1 / L`:
`(G + H)(μ_{k+1}) ≤ H(T_# μ_k) + G(μ_k) + ⟪gG, T - id⟫ + (1 / τ) D_{φ_{μ_k}}(T, id)
  - (1 / τ) D_{φ_{μ_k}}(T, T_tilde)`. -/
theorem proxGrad_three_point_step
    (G : WassersteinSpace 2 E → ℝ) (H : WassersteinSpace 2 E → EReal)
    {μ_k : WassersteinSpace 2 E}
    {φ_k : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ_k)
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ φ_k T)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hgG : HasTangentWassersteinGradAt (fun ρ ↦ (G ρ : EReal)) μ_k gG)
    {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    {T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    (hmin : IsMinOn (fun T ↦ ((gateauxBregmanDiv φ_k T (idLp μ_k) +
        τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
      (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde)
    (hsmooth : gateauxBregmanDiv (pullbackReal G μ_k) T_tilde (idLp μ_k) ≤
      L * gateauxBregmanDiv φ_k T_tilde (idLp μ_k))
    (hH_bot : H (pushforwardMeasure μ_k T_tilde) ≠ ⊥)
    (hH_top : H (pushforwardMeasure μ_k T_tilde) ≠ ⊤)
    (T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hH_seg : ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure μ_k ((1 - t) • T_tilde + t • T)) ≤
        ((1 - t : ℝ) : EReal) * H (pushforwardMeasure μ_k T_tilde) +
          (t : EReal) * H (pushforwardMeasure μ_k T)) :
    (G (pushforwardMeasure μ_k T_tilde) : EReal) + H (pushforwardMeasure μ_k T_tilde) ≤
      H (pushforwardMeasure μ_k T) +
        ((G μ_k + ⟪gG, T - idLp μ_k⟫_ℝ +
          (1 / τ) * gateauxBregmanDiv φ_k T (idLp μ_k) -
          (1 / τ) * gateauxBregmanDiv φ_k T T_tilde : ℝ) : EReal) := by
  rcases eq_or_ne (H (pushforwardMeasure μ_k T)) ⊤ with hTtop | hTntop
  · rw [hTtop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  rcases eq_or_ne (H (pushforwardMeasure μ_k T)) ⊥ with hTbot | hTnbot
  · have hminT : ((gateauxBregmanDiv φ_k T_tilde (idLp μ_k) +
          τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) ≤
        ((gateauxBregmanDiv φ_k T (idLp μ_k) +
          τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T) := hmin (mem_univ T)
    rw [hTbot, EReal.mul_bot_of_pos (EReal.coe_pos.2 hτ), EReal.add_bot, le_bot_iff,
      ← EReal.coe_toReal hH_top hH_bot, ← EReal.coe_mul, ← EReal.coe_add] at hminT
    exact absurd hminT (EReal.coe_ne_bot _)
  set h_tilde : ℝ := (H (pushforwardMeasure μ_k T_tilde)).toReal
  set h_T : ℝ := (H (pushforwardMeasure μ_k T)).toReal
  have hh_tilde : H (pushforwardMeasure μ_k T_tilde) = (h_tilde : EReal) :=
    (EReal.coe_toReal hH_top hH_bot).symm
  have hh_T : H (pushforwardMeasure μ_k T) = (h_T : EReal) :=
    (EReal.coe_toReal hTntop hTnbot).symm
  let ψ : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → EReal :=
    fun R ↦ ((τ * ⟪gG, R - idLp μ_k⟫_ℝ : ℝ) : EReal) + (τ : EReal) * H (pushforwardMeasure μ_k R)
  have hmin_ψ : IsMinOn (fun R ↦ (gateauxBregmanDiv φ_k R (idLp μ_k) : EReal) + ψ R)
      Set.univ T_tilde := fun R hR ↦ by
    have h : ((gateauxBregmanDiv φ_k T_tilde (idLp μ_k) +
          τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) ≤
        ((gateauxBregmanDiv φ_k R (idLp μ_k) +
          τ * ⟪gG, R - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k R) := hmin hR
    dsimp only [ψ]
    rwa [EReal.coe_add, EReal.coe_add, add_assoc, add_assoc] at h
  have hψ_bot : ψ T_tilde ≠ ⊥ := by
    dsimp only [ψ]; rw [hh_tilde, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_bot _
  have hψ_top : ψ T_tilde ≠ ⊤ := by
    dsimp only [ψ]; rw [hh_tilde, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_top _
  have hψ_seg : ∀ t ∈ Icc (0 : ℝ) 1,
      ψ ((1 - t) • T_tilde + t • T) ≤ ((1 - t : ℝ) : EReal) * ψ T_tilde + (t : EReal) * ψ T := by
    intro t ht
    have hlin : (1 - t) • T_tilde + t • T - idLp μ_k =
        (1 - t) • (T_tilde - idLp μ_k) + t • (T - idLp μ_k) := by
      calc (1 - t) • T_tilde + t • T - idLp μ_k
          = (1 - t) • T_tilde + t • T - ((1 - t) + t) • idLp μ_k := by
              rw [sub_add_cancel, one_smul]
        _ = (1 - t) • (T_tilde - idLp μ_k) + t • (T - idLp μ_k) := by module
    have hlin_inner : τ * ⟪gG, (1 - t) • T_tilde + t • T - idLp μ_k⟫_ℝ =
        (1 - t) * (τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ) + t * (τ * ⟪gG, T - idLp μ_k⟫_ℝ) := by
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
    have hH_mul : (τ : EReal) * H (pushforwardMeasure μ_k ((1 - t) • T_tilde + t • T)) ≤
        ((1 - t : ℝ) : EReal) * ((τ : EReal) * H (pushforwardMeasure μ_k T_tilde)) +
          (t : EReal) * ((τ : EReal) * H (pushforwardMeasure μ_k T)) := by
      have hm := mul_le_mul_of_nonneg_left (hH_seg t ht) (EReal.coe_nonneg.2 hτ.le)
      rw [hh_tilde, hh_T] at hm ⊢
      refine hm.trans_eq ?_; norm_cast; ring
    have hdis1 : ((1 - t : ℝ) : EReal) * ψ T_tilde =
        (((1 - t) * (τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ) : ℝ) : EReal) +
          ((1 - t : ℝ) : EReal) * ((τ : EReal) * H (pushforwardMeasure μ_k T_tilde)) := by
      dsimp only [ψ]; rw [hh_tilde]; norm_cast; ring
    have hdis2 : (t : EReal) * ψ T =
        ((t * (τ * ⟪gG, T - idLp μ_k⟫_ℝ) : ℝ) : EReal) +
          (t : EReal) * ((τ : EReal) * H (pushforwardMeasure μ_k T)) := by
      dsimp only [ψ]; rw [hh_T]; norm_cast; ring
    dsimp only [ψ]
    rw [hlin_inner, EReal.coe_add, hdis1, hdis2]
    calc (((1 - t) * (τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ) +
            t * (τ * ⟪gG, T - idLp μ_k⟫_ℝ) : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k ((1 - t) • T_tilde + t • T))
        ≤ (((1 - t) * (τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ) +
            t * (τ * ⟪gG, T - idLp μ_k⟫_ℝ) : ℝ) : EReal) +
          (((1 - t : ℝ) : EReal) * ((τ : EReal) * H (pushforwardMeasure μ_k T_tilde)) +
            (t : EReal) * ((τ : EReal) * H (pushforwardMeasure μ_k T))) :=
          add_le_add le_rfl hH_mul
      _ = (((1 - t) * (τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ) : ℝ) : EReal) +
            ((1 - t : ℝ) : EReal) * ((τ : EReal) * H (pushforwardMeasure μ_k T_tilde)) +
          (((t * (τ * ⟪gG, T - idLp μ_k⟫_ℝ) : ℝ) : EReal) +
            (t : EReal) * ((τ : EReal) * H (pushforwardMeasure μ_k T))) := by
          rw [EReal.coe_add]; ac_rfl
  have h3pt := gateauxBregmanDiv_three_point_ineq_ereal_segment (hφ_diff T_tilde) hψ_bot hψ_top
    hmin_ψ hψ_seg
  have hdiv_nonneg : 0 ≤ gateauxBregmanDiv φ_k T_tilde (idLp μ_k) :=
    (convexOn_iff_gateauxBregmanDiv_nonneg hφ_diff).1 hφ_conv T_tilde (idLp μ_k)
  have hL_le : L ≤ 1 / τ := (le_div_iff₀ hτ).2 (by linarith [(le_div_iff₀ hL).1 hτL])
  have hg_id : gateauxGrad (pullbackReal G μ_k) (idLp μ_k) = gG :=
    gateauxGrad_pullbackReal_id' hgG
  have hG_step : G (pushforwardMeasure μ_k T_tilde) ≤
      G μ_k + ⟪gG, T_tilde - idLp μ_k⟫_ℝ +
        (1 / τ) * gateauxBregmanDiv φ_k T_tilde (idLp μ_k) := by
    rw [gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply, pushforwardMeasure_idLp,
      hg_id] at hsmooth
    linarith [mul_le_mul_of_nonneg_right hL_le hdiv_nonneg]
  have h3pt_real : τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ + τ * h_tilde +
      gateauxBregmanDiv φ_k T_tilde (idLp μ_k) + gateauxBregmanDiv φ_k T T_tilde ≤
      τ * ⟪gG, T - idLp μ_k⟫_ℝ + τ * h_T + gateauxBregmanDiv φ_k T (idLp μ_k) := by
    dsimp only [ψ] at h3pt
    rw [hh_tilde, hh_T, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h3pt
    linarith
  have hm := mul_le_mul_of_nonneg_left h3pt_real (inv_nonneg.2 hτ.le)
  have h1 : τ⁻¹ * (τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ + τ * h_tilde +
      gateauxBregmanDiv φ_k T_tilde (idLp μ_k) + gateauxBregmanDiv φ_k T T_tilde) =
      h_tilde + ⟪gG, T_tilde - idLp μ_k⟫_ℝ + (1 / τ) * gateauxBregmanDiv φ_k T_tilde (idLp μ_k) +
        (1 / τ) * gateauxBregmanDiv φ_k T T_tilde := by
    field_simp [hτ.ne']; ring
  have h2 : τ⁻¹ * (τ * ⟪gG, T - idLp μ_k⟫_ℝ + τ * h_T + gateauxBregmanDiv φ_k T (idLp μ_k)) =
      h_T + ⟪gG, T - idLp μ_k⟫_ℝ + (1 / τ) * gateauxBregmanDiv φ_k T (idLp μ_k) := by
    field_simp [hτ.ne']; ring
  rw [h1, h2] at hm
  rw [hh_tilde, hh_T, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Objective descent for the Bregman Proximal Gradient scheme**
(`prop:cv_prox_grad`, `appendix/proximal_gradient.tex:45–49`, `T = id` case):
`(G + H)(μ_{k+1}) ≤ (G + H)(μ_k) - (1 / τ) D_{φ_{μ_k}}(id, T_tilde) ≤ (G + H)(μ_k)`. -/
theorem proxGrad_descent
    (G : WassersteinSpace 2 E → ℝ) (H : WassersteinSpace 2 E → EReal)
    {μ_k : WassersteinSpace 2 E}
    {φ_k : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ_k)
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ φ_k T)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hgG : HasTangentWassersteinGradAt (fun ρ ↦ (G ρ : EReal)) μ_k gG)
    {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    {T_tilde : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    (hmin : IsMinOn (fun T ↦ ((gateauxBregmanDiv φ_k T (idLp μ_k) +
        τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
      (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde)
    (hsmooth : gateauxBregmanDiv (pullbackReal G μ_k) T_tilde (idLp μ_k) ≤
      L * gateauxBregmanDiv φ_k T_tilde (idLp μ_k))
    (hH_bot : H (pushforwardMeasure μ_k T_tilde) ≠ ⊥)
    (hH_top : H (pushforwardMeasure μ_k T_tilde) ≠ ⊤)
    (hH_seg : ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure μ_k ((1 - t) • T_tilde + t • idLp μ_k)) ≤
        ((1 - t : ℝ) : EReal) * H (pushforwardMeasure μ_k T_tilde) +
          (t : EReal) * H μ_k) :
    (G (pushforwardMeasure μ_k T_tilde) : EReal) + H (pushforwardMeasure μ_k T_tilde) ≤
      ((G μ_k : EReal) + H μ_k) -
        ((1 / τ) * gateauxBregmanDiv φ_k (idLp μ_k) T_tilde : EReal) ∧
    (G (pushforwardMeasure μ_k T_tilde) : EReal) + H (pushforwardMeasure μ_k T_tilde) ≤
      (G μ_k : EReal) + H μ_k := by
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure μ_k ((1 - t) • T_tilde + t • idLp μ_k)) ≤
        ((1 - t : ℝ) : EReal) * H (pushforwardMeasure μ_k T_tilde) +
          (t : EReal) * H (pushforwardMeasure μ_k (idLp μ_k)) := by
    simpa only [pushforwardMeasure_idLp] using hH_seg
  have hstep := proxGrad_three_point_step G H hφ_conv hφ_diff gG hgG hL hτ hτL hmin hsmooth
    hH_bot hH_top (idLp μ_k) hseg'
  rw [pushforwardMeasure_idLp, sub_self, inner_zero_right, gateauxBregmanDiv_self, mul_zero,
    add_zero, add_zero] at hstep
  have hdiv_nonneg : 0 ≤ (1 / τ) * gateauxBregmanDiv φ_k (idLp μ_k) T_tilde :=
    mul_nonneg (one_div_nonneg.2 hτ.le)
      ((convexOn_iff_gateauxBregmanDiv_nonneg hφ_diff).1 hφ_conv (idLp μ_k) T_tilde)
  rcases eq_or_ne (H μ_k) ⊤ with htop | hntop
  · rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    have htop_sub : (⊤ : EReal) - ((1 / τ) * gateauxBregmanDiv φ_k (idLp μ_k) T_tilde : EReal) =
        ⊤ := by
      exact EReal.top_sub_coe _
    rw [htop_sub]
    exact ⟨le_top, le_top⟩
  rcases eq_or_ne (H μ_k) ⊥ with hbot | hnbot
  · have hmin0 : ((gateauxBregmanDiv φ_k T_tilde (idLp μ_k) +
          τ * ⟪gG, T_tilde - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k T_tilde) ≤
        ((gateauxBregmanDiv φ_k (idLp μ_k) (idLp μ_k) +
          τ * ⟪gG, idLp μ_k - idLp μ_k⟫_ℝ : ℝ) : EReal) +
          (τ : EReal) * H (pushforwardMeasure μ_k (idLp μ_k)) := hmin (mem_univ (idLp μ_k))
    rw [pushforwardMeasure_idLp, hbot, EReal.mul_bot_of_pos (EReal.coe_pos.2 hτ), EReal.add_bot,
      le_bot_iff, ← EReal.coe_toReal hH_top hH_bot, ← EReal.coe_mul, ← EReal.coe_add] at hmin0
    exact absurd hmin0 (EReal.coe_ne_bot _)
  rw [← EReal.coe_toReal hntop hnbot, ← EReal.coe_toReal hH_top hH_bot] at hstep ⊢
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
  refine ⟨?_, ?_⟩
  · have hdiv_coe : (1 : EReal) / (τ : EReal) = ((1 / τ : ℝ) : EReal) :=
      (EReal.coe_div 1 τ).symm
    rw [← EReal.coe_add, ← EReal.coe_add, hdiv_coe, ← EReal.coe_mul, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith [hstep]
  · rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hstep, hdiv_nonneg]

/-- **One-step Lyapunov progress for the Bregman Proximal Gradient scheme**
(`appendix/proofs.tex:405–416`): under `SatisfiesBregmanTriangle φ` and `α`-relative convexity of
`G` along `((1 - t) id + t T_opt)_# μ_k`, with `F = G + H` (finite at `μ_{k+1}` and `ν`):
`(G + H)(μ_{k+1}) - (G + H)(ν) ≤ (1 / τ - α) D_{φ_{μ_k}}(T_opt, id)
  - (1 / τ) D_{φ_{μ_{k+1}}}(U_opt, id)`. -/
theorem proxGrad_one_step_progress
    (G : WassersteinSpace 2 E → ℝ) (H : WassersteinSpace 2 E → EReal)
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    {μ_k ν : WassersteinSpace 2 E}
    (hμk_ac : ((μ_k : ProbabilityMeasure E) : Measure E) ≪ volume)
    (htri : SatisfiesBregmanTriangle φ)
    (hφ_conv : ConvexOn ℝ Set.univ (φ μ_k))
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (φ μ_k) T)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hgG : HasTangentWassersteinGradAt (fun ρ ↦ (G ρ : EReal)) μ_k gG)
    {L τ α : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    {T_tilde T_opt : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {U_opt : Lp E 2 ((pushforwardMeasure μ_k T_tilde : ProbabilityMeasure E) : Measure E)}
    (hμk1_ac : ((pushforwardMeasure μ_k T_tilde : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hmin : IsMinOn (fun T ↦ ((gateauxBregmanDiv (φ μ_k) T (idLp μ_k) +
        τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
      (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde)
    (hsmooth : gateauxBregmanDiv (pullbackReal G μ_k) T_tilde (idLp μ_k) ≤
      L * gateauxBregmanDiv (φ μ_k) T_tilde (idLp μ_k))
    (hT_opt : IsBregmanTransportMin φ μ_k ν T_opt)
    (hU_opt : IsBregmanTransportMin φ (pushforwardMeasure μ_k T_tilde) ν U_opt)
    (hrel_conv : α * gateauxBregmanDiv (φ μ_k) T_opt (idLp μ_k) ≤
      gateauxBregmanDiv (pullbackReal G μ_k) T_opt (idLp μ_k))
    (hH_bot : H (pushforwardMeasure μ_k T_tilde) ≠ ⊥)
    (hH_top : H (pushforwardMeasure μ_k T_tilde) ≠ ⊤)
    (hHν_bot : H ν ≠ ⊥) (hHν_top : H ν ≠ ⊤)
    (hH_seg : ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure μ_k ((1 - t) • T_tilde + t • T_opt)) ≤
        ((1 - t : ℝ) : EReal) * H (pushforwardMeasure μ_k T_tilde) +
          (t : EReal) * H ν) :
    (G (pushforwardMeasure μ_k T_tilde) + (H (pushforwardMeasure μ_k T_tilde)).toReal) -
      (G ν + (H ν).toReal) ≤
      (1 / τ - α) * gateauxBregmanDiv (φ μ_k) T_opt (idLp μ_k) -
        (1 / τ) * gateauxBregmanDiv (φ (pushforwardMeasure μ_k T_tilde)) U_opt
          (idLp (pushforwardMeasure μ_k T_tilde)) := by
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure μ_k ((1 - t) • T_tilde + t • T_opt)) ≤
        ((1 - t : ℝ) : EReal) * H (pushforwardMeasure μ_k T_tilde) +
          (t : EReal) * H (pushforwardMeasure μ_k T_opt) := by
    simpa only [hT_opt.1] using hH_seg
  have hstep := proxGrad_three_point_step G H hφ_conv hφ_diff gG hgG hL hτ hτL hmin hsmooth
    hH_bot hH_top T_opt hseg'
  rw [hT_opt.1, ← EReal.coe_toReal hH_top hH_bot, ← EReal.coe_toReal hHν_top hHν_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
  have hg_id : gateauxGrad (pullbackReal G μ_k) (idLp μ_k) = gG :=
    gateauxGrad_pullbackReal_id' hgG
  rw [gateauxBregmanDiv_def (pullbackReal G μ_k), pullbackReal_apply, pullbackReal_apply,
    hT_opt.1, pushforwardMeasure_idLp, hg_id] at hrel_conv
  have htri_step := htri μ_k (pushforwardMeasure μ_k T_tilde) ν T_opt U_opt T_tilde
    hμk_ac hμk1_ac hT_opt hU_opt rfl
  have htri_mul := mul_le_mul_of_nonneg_left htri_step (one_div_nonneg.2 hτ.le)
  linarith

private lemma proxGrad_one_step_progress_seq
    (G : WassersteinSpace 2 E → ℝ) (H : WassersteinSpace 2 E → EReal)
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    {μ_k ν : WassersteinSpace 2 E}
    {T_tilde T_opt : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)}
    {μ_k1 : WassersteinSpace 2 E} (heq : pushforwardMeasure μ_k T_tilde = μ_k1)
    {U_opt : Lp E 2 ((μ_k1 : ProbabilityMeasure E) : Measure E)}
    (hμk_ac : ((μ_k : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hμk1_ac : ((μ_k1 : ProbabilityMeasure E) : Measure E) ≪ volume)
    (htri : SatisfiesBregmanTriangle φ)
    (hφ_conv : ConvexOn ℝ Set.univ (φ μ_k))
    (hφ_diff : ∀ T : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (φ μ_k) T)
    (gG : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E))
    (hgG : HasTangentWassersteinGradAt (fun ρ ↦ (G ρ : EReal)) μ_k gG)
    {L τ α : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L)
    (hmin : IsMinOn (fun T ↦ ((gateauxBregmanDiv (φ μ_k) T (idLp μ_k) +
        τ * ⟪gG, T - idLp μ_k⟫_ℝ : ℝ) : EReal) +
      (τ : EReal) * H (pushforwardMeasure μ_k T)) Set.univ T_tilde)
    (hsmooth : gateauxBregmanDiv (pullbackReal G μ_k) T_tilde (idLp μ_k) ≤
      L * gateauxBregmanDiv (φ μ_k) T_tilde (idLp μ_k))
    (hT_opt : IsBregmanTransportMin φ μ_k ν T_opt)
    (hU_opt : IsBregmanTransportMin φ μ_k1 ν U_opt)
    (hrel_conv : α * gateauxBregmanDiv (φ μ_k) T_opt (idLp μ_k) ≤
      gateauxBregmanDiv (pullbackReal G μ_k) T_opt (idLp μ_k))
    (hH_bot : H μ_k1 ≠ ⊥) (hH_top : H μ_k1 ≠ ⊤)
    (hHν_bot : H ν ≠ ⊥) (hHν_top : H ν ≠ ⊤)
    (hH_seg : ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure μ_k ((1 - t) • T_tilde + t • T_opt)) ≤
        ((1 - t : ℝ) : EReal) * H μ_k1 + (t : EReal) * H ν) :
    (G μ_k1 + (H μ_k1).toReal) - (G ν + (H ν).toReal) ≤
      (1 / τ - α) * gateauxBregmanDiv (φ μ_k) T_opt (idLp μ_k) -
        (1 / τ) * gateauxBregmanDiv (φ μ_k1) U_opt (idLp μ_k1) := by
  subst heq
  exact proxGrad_one_step_progress G H φ hμk_ac htri hφ_conv hφ_diff gG hgG hL hτ hτL
    hμk1_ac hmin hsmooth hT_opt hU_opt hrel_conv hH_bot hH_top hHν_bot hHν_top hH_seg

/-- **Convergence of Bregman Proximal Gradient** (`prop:cv_prox_grad`,
`appendix/proximal_gradient.tex:39–54`, `appendix/proofs.tex:381–421`):
for iterates `(μ_k)` of `eq:prox_grad_scheme2` (`IsProxGradStep`) with pushforward-compatible
Bregman potential `(φ_raw, φ_G)` satisfying `SatisfiesBregmanTriangle`, `L`-relative smoothness
of `G` along `((1 - t) id + t T_tilde_k)_# μ_k`, `α`-relative convexity of `G` along
`((1 - t) id + t T_opt_k)_# μ_k`, and segment convexity of `H` (`rk:3pt_ineq`):
1. For `0 ≤ α` and `τ * α < 1`,
   `(∀ k ≥ 1), (G + H)(μ_k) - (G + H)(ν) ≤ ((1 - α * τ) / (k * τ)) * W_{φ_raw}(ν, μ_0)`.
2. When `0 < α`, `(∀ k ≥ 1), (G + H)(μ_k) - (G + H)(ν) ≤
   (α / ((1 - τ * α)⁻¹ ^ k - 1)) * W_{φ_raw}(ν, μ_0) ≤
   ((1 - α * τ) / (k * τ)) * W_{φ_raw}(ν, μ_0)`. -/
theorem prop_cv_prox_grad
    (φ_raw : WassersteinSpace 2 E → ℝ) (φ_G : WassersteinSpace 2 E → E → E)
    (G : WassersteinSpace 2 E → ℝ) (H : WassersteinSpace 2 E → EReal)
    {μ : ℕ → WassersteinSpace 2 E} {ν : WassersteinSpace 2 E}
    {T_tilde T_opt gG gφ : ∀ k : ℕ, Lp E 2 ((μ k : ProbabilityMeasure E) : Measure E)}
    {L τ α : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L) (hα : 0 ≤ α) (hτα : τ * α < 1)
    (hμ_ac : ∀ k : ℕ, ((μ k : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hgφ : ∀ k : ℕ, HasTangentWassersteinGradAt (fun η ↦ (φ_raw η : EReal)) (μ k) (gφ k))
    (hφG_ae : ∀ k : ℕ, (φ_G (μ k) : E → E) =ᵐ[((μ k : ProbabilityMeasure E) : Measure E)]
      (gφ k : E → E))
    (hφG_meas : ∀ k : ℕ, Measurable (φ_G (μ k)))
    (hφG_bij : ∀ k : ℕ, Function.Bijective (φ_G (μ k)))
    (hφG_ac : ∀ k : ℕ, (((μ k : ProbabilityMeasure E) : Measure E).map (φ_G (μ k))) ≪ volume)
    (htri : SatisfiesBregmanTriangle (fun η ↦ pullbackReal φ_raw η))
    (hφ_conv : ∀ k : ℕ, ConvexOn ℝ Set.univ (pullbackReal φ_raw (μ k)))
    (hφ_diff : ∀ k : ℕ, ∀ T : Lp E 2 ((μ k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (pullbackReal φ_raw (μ k)) T)
    (hgG : ∀ k : ℕ, HasTangentWassersteinGradAt (fun ρ ↦ (G ρ : EReal)) (μ k) (gG k))
    (hpg : ∀ k : ℕ, IsProxGradStep (fun η ↦ pullbackReal φ_raw η) H τ (μ k) (gG k)
      (T_tilde k) (μ (k + 1)))
    (hsmooth : ∀ k : ℕ, IsRelSmoothAlongCurve L G φ_raw (μ k) (idLp (μ k)) (T_tilde k))
    (hT_opt : ∀ k : ℕ, IsBregmanTransportMin (fun η ↦ pullbackReal φ_raw η) (μ k) ν (T_opt k))
    (hrel_conv : ∀ k : ℕ, IsRelConvexAlongCurve α G φ_raw (μ k) (idLp (μ k)) (T_opt k))
    (hH_fin : ∀ k : ℕ, H (μ k) ≠ ⊥ ∧ H (μ k) ≠ ⊤)
    (hHν_fin : H ν ≠ ⊥ ∧ H ν ≠ ⊤)
    (hH_seg_id : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure (μ k) ((1 - t) • T_tilde k + t • idLp (μ k))) ≤
        ((1 - t : ℝ) : EReal) * H (μ (k + 1)) + (t : EReal) * H (μ k))
    (hH_seg_opt : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure (μ k) ((1 - t) • T_tilde k + t • T_opt k)) ≤
        ((1 - t : ℝ) : EReal) * H (μ (k + 1)) + (t : EReal) * H ν) :
    (∀ k : ℕ, 1 ≤ k →
      (G (μ k) + (H (μ k)).toReal) - (G ν + (H ν).toReal) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw φ_G ν (μ 0)) ∧
    (0 < α → ∀ k : ℕ, 1 ≤ k →
      (G (μ k) + (H (μ k)).toReal) - (G ν + (H ν).toReal) ≤
        (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw φ_G ν (μ 0) ∧
      (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw φ_G ν (μ 0) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw φ_G ν (μ 0)) := by
  let F_val : ℕ → ℝ := fun k ↦ G (μ k) + (H (μ k)).toReal
  let W_val : ℕ → ℝ := fun k ↦ bregmanOptimalCost φ_raw φ_G ν (μ k)
  have hW_eq (k : ℕ) : W_val k =
      gateauxBregmanDiv (pullbackReal φ_raw (μ k)) (T_opt k) (idLp (μ k)) :=
    bregmanOptimalCost_eq_of_isBregmanTransportMin φ_raw φ_G (hμ_ac k) (hgφ k) (hφG_ae k)
      (hφG_meas k) (hφG_bij k) (hφG_ac k) (hT_opt k)
  have hW_nonneg (k : ℕ) : 0 ≤ W_val k := by
    rw [hW_eq k]
    exact (convexOn_iff_gateauxBregmanDiv_nonneg (hφ_diff k)).1 (hφ_conv k) (T_opt k) (idLp (μ k))
  have hsmooth_step (k : ℕ) :
      gateauxBregmanDiv (pullbackReal G (μ k)) (T_tilde k) (idLp (μ k)) ≤
        L * gateauxBregmanDiv (pullbackReal φ_raw (μ k)) (T_tilde k) (idLp (μ k)) := by
    have hs := hsmooth k 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
    rwa [sub_self, zero_smul, one_smul, zero_add, sub_zero, one_smul, zero_smul, add_zero] at hs
  have hrel_step (k : ℕ) :
      α * gateauxBregmanDiv (pullbackReal φ_raw (μ k)) (T_opt k) (idLp (μ k)) ≤
        gateauxBregmanDiv (pullbackReal G (μ k)) (T_opt k) (idLp (μ k)) := by
    have hc := hrel_conv k 1 (right_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
    rwa [sub_self, zero_smul, one_smul, zero_add, sub_zero, one_smul, zero_smul, add_zero] at hc
  have hF_dec : ∀ k : ℕ, 1 ≤ k → F_val k ≤ F_val (k - 1) := by
    intro k hk
    cases k with
    | zero => exact absurd hk (by omega)
    | succ n =>
      have heq : pushforwardMeasure (μ n) (T_tilde n) = μ (n + 1) := (hpg n).2.symm
      have hH_n1 : H (pushforwardMeasure (μ n) (T_tilde n)) ≠ ⊥ ∧
          H (pushforwardMeasure (μ n) (T_tilde n)) ≠ ⊤ := by
        rw [heq]; exact hH_fin (n + 1)
      have hseg_id : ∀ t ∈ Icc (0 : ℝ) 1,
          H (pushforwardMeasure (μ n) ((1 - t) • T_tilde n + t • idLp (μ n))) ≤
            ((1 - t : ℝ) : EReal) * H (pushforwardMeasure (μ n) (T_tilde n)) +
              (t : EReal) * H (μ n) := by
        rw [heq]; exact hH_seg_id n
      have hd := (proxGrad_descent G H (hφ_conv n) (hφ_diff n) (gG n) (hgG n) hL hτ hτL
        (hpg n).1 (hsmooth_step n) hH_n1.1 hH_n1.2 hseg_id).2
      rw [heq, ← EReal.coe_toReal (hH_fin (n + 1)).2 (hH_fin (n + 1)).1,
        ← EReal.coe_toReal (hH_fin n).2 (hH_fin n).1,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hd
      change F_val (n + 1) ≤ F_val (n + 1 - 1)
      rw [Nat.add_sub_cancel]
      exact hd
  have hlyap (k : ℕ) :
      F_val (k + 1) - (G ν + (H ν).toReal) ≤ (1 / τ - α) * W_val k - (1 / τ) * W_val (k + 1) := by
    have hprog := proxGrad_one_step_progress_seq G H (fun η ↦ pullbackReal φ_raw η)
      (hpg k).2.symm (hμ_ac k) (hμ_ac (k + 1)) htri (hφ_conv k) (hφ_diff k) (gG k) (hgG k)
      hL hτ hτL (hpg k).1 (hsmooth_step k) (hT_opt k) (hT_opt (k + 1)) (hrel_step k)
      (hH_fin (k + 1)).1 (hH_fin (k + 1)).2 hHν_fin.1 hHν_fin.2 (hH_seg_opt k)
    rwa [← hW_eq k, ← hW_eq (k + 1)] at hprog
  have hαβ : α < 1 / τ := by rw [lt_div_iff₀ hτ]; linarith
  have hratio : (1 / τ) / (1 / τ - α) = (1 - τ * α)⁻¹ := by
    have h1 : 1 - τ * α ≠ 0 := by linarith
    field_simp [hτ.ne', h1]
  have hcoeff (k : ℕ) : (1 / τ - α) / (k : ℝ) = (1 - α * τ) / ((k : ℝ) * τ) := by
    field_simp [hτ.ne']
  refine ⟨fun k hk ↦ ?_, fun hα_pos k hk ↦ ?_⟩
  · have hnn := ineq_lu_nonneg hα hαβ hF_dec hW_nonneg hlyap hk
    rwa [hcoeff k] at hnn
  · have hpos := ineq_lu_pos hα_pos hαβ hF_dec hW_nonneg hlyap hk
    rwa [hratio, hcoeff k] at hpos

private lemma gateauxGrad_eq_of_isMinOn_forward
    {μ_k : WassersteinSpace 2 E}
    {φ_k : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E) → ℝ}
    {gG S_next : Lp E 2 ((μ_k : ProbabilityMeasure E) : Measure E)} {τ : ℝ}
    (hφ_diff : GateauxDifferentiableAt ℝ φ_k S_next)
    (hs_min : IsMinOn (fun S ↦ gateauxBregmanDiv φ_k S (idLp μ_k) + τ * ⟪gG, S - idLp μ_k⟫_ℝ)
      Set.univ S_next) :
    gateauxGrad φ_k S_next = gateauxGrad φ_k (idLp μ_k) - τ • gG := by
  have h0 : gateauxGrad (fun R ↦ gateauxBregmanDiv φ_k R (idLp μ_k) + τ * ⟪gG, R - idLp μ_k⟫_ℝ)
      S_next = 0 :=
    gateauxGrad_eq_zero_of_isLocalExtr (Or.inl (hs_min.isLocalMin Filter.univ_mem))
  have hgrad := gateauxGrad_eq_of_hasGateauxDerivAt
    (hasGateauxDerivAt_bregmanDiv_add_inner hφ_diff gG τ)
  rw [h0] at hgrad
  calc gateauxGrad φ_k S_next
      = (gateauxGrad φ_k S_next - gateauxGrad φ_k (idLp μ_k) + τ • gG) +
          (gateauxGrad φ_k (idLp μ_k) - τ • gG) := by abel
    _ = gateauxGrad φ_k (idLp μ_k) - τ • gG := by rw [← hgrad, zero_add]

/-- **Convergence of Bregman Forward–Backward scheme** (`prop:cv_prox_grad`,
`appendix/proximal_gradient.tex:40`): corollary of `prop_cv_prox_grad` for iterates of
`eq:forward_backward2` (`IsForwardBackwardStep`) under the regularity assumptions of
`prop_equivalence_schemes`. -/
theorem prop_cv_prox_grad_of_forwardBackward
    (φ_raw : WassersteinSpace 2 E → ℝ) (φ_G : WassersteinSpace 2 E → E → E)
    (G : WassersteinSpace 2 E → ℝ) (H : WassersteinSpace 2 E → EReal)
    {μ : ℕ → WassersteinSpace 2 E} {ν : WassersteinSpace 2 E}
    {S_next T_opt gG gφ : ∀ k : ℕ, Lp E 2 ((μ k : ProbabilityMeasure E) : Measure E)}
    {T_next gν : ∀ k : ℕ,
      Lp E 2 ((pushforwardMeasure (μ k) (S_next k) : ProbabilityMeasure E) : Measure E)}
    {L τ α : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hτL : τ ≤ 1 / L) (hα : 0 ≤ α) (hτα : τ * α < 1)
    (hμ_ac : ∀ k : ℕ, ((μ k : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hgφ : ∀ k : ℕ, HasTangentWassersteinGradAt (fun η ↦ (φ_raw η : EReal)) (μ k) (gφ k))
    (hφG_ae : ∀ k : ℕ, (φ_G (μ k) : E → E) =ᵐ[((μ k : ProbabilityMeasure E) : Measure E)]
      (gφ k : E → E))
    (hφG_meas : ∀ k : ℕ, Measurable (φ_G (μ k)))
    (hφG_bij : ∀ k : ℕ, Function.Bijective (φ_G (μ k)))
    (hφG_ac : ∀ k : ℕ, (((μ k : ProbabilityMeasure E) : Measure E).map (φ_G (μ k))) ≪ volume)
    (hν_ac : ∀ k : ℕ,
      ((pushforwardMeasure (μ k) (S_next k) : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hgν : ∀ k : ℕ, HasTangentWassersteinGradAt (fun ρ ↦ (φ_raw ρ : EReal))
      (pushforwardMeasure (μ k) (S_next k)) (gν k))
    (hφG_ν_ae : ∀ k : ℕ,
      (φ_G (pushforwardMeasure (μ k) (S_next k)) : E → E) =ᵐ[((pushforwardMeasure (μ k)
        (S_next k) : ProbabilityMeasure E) : Measure E)] (gν k : E → E))
    (hφG_ν_meas : ∀ k : ℕ, Measurable (φ_G (pushforwardMeasure (μ k) (S_next k))))
    (hφG_ν_bij : ∀ k : ℕ, Function.Bijective (φ_G (pushforwardMeasure (μ k) (S_next k))))
    (hφG_ν_ac : ∀ k : ℕ, (((pushforwardMeasure (μ k) (S_next k) : ProbabilityMeasure E) :
      Measure E).map (φ_G (pushforwardMeasure (μ k) (S_next k)))) ≪ volume)
    (htri : SatisfiesBregmanTriangle (fun η ↦ pullbackReal φ_raw η))
    (hφ_conv : ∀ k : ℕ, ConvexOn ℝ Set.univ (pullbackReal φ_raw (μ k)))
    (hφ_diff : ∀ k : ℕ, ∀ T : Lp E 2 ((μ k : ProbabilityMeasure E) : Measure E),
      GateauxDifferentiableAt ℝ (pullbackReal φ_raw (μ k)) T)
    (hgG : ∀ k : ℕ, HasTangentWassersteinGradAt (fun ρ ↦ (G ρ : EReal)) (μ k) (gG k))
    (hfb : ∀ k : ℕ, IsForwardBackwardStep (fun η ↦ pullbackReal φ_raw η) H τ (μ k) (gG k)
      (S_next k) (pushforwardMeasure (μ k) (S_next k)) (T_next k) (μ (k + 1)))
    (hsmooth : ∀ k : ℕ, IsRelSmoothAlongCurve L G φ_raw (μ k) (idLp (μ k))
      (compLp (μ k) (S_next k) (T_next k)))
    (hT_opt : ∀ k : ℕ, IsBregmanTransportMin (fun η ↦ pullbackReal φ_raw η) (μ k) ν (T_opt k))
    (hrel_conv : ∀ k : ℕ, IsRelConvexAlongCurve α G φ_raw (μ k) (idLp (μ k)) (T_opt k))
    (hH_fin : ∀ k : ℕ, H (μ k) ≠ ⊥ ∧ H (μ k) ≠ ⊤)
    (hHν_fin : H ν ≠ ⊥ ∧ H ν ≠ ⊤)
    (hH_seg_id : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure (μ k)
          ((1 - t) • compLp (μ k) (S_next k) (T_next k) + t • idLp (μ k))) ≤
        ((1 - t : ℝ) : EReal) * H (μ (k + 1)) + (t : EReal) * H (μ k))
    (hH_seg_opt : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      H (pushforwardMeasure (μ k)
          ((1 - t) • compLp (μ k) (S_next k) (T_next k) + t • T_opt k)) ≤
        ((1 - t : ℝ) : EReal) * H (μ (k + 1)) + (t : EReal) * H ν) :
    (∀ k : ℕ, 1 ≤ k →
      (G (μ k) + (H (μ k)).toReal) - (G ν + (H ν).toReal) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw φ_G ν (μ 0)) ∧
    (0 < α → ∀ k : ℕ, 1 ≤ k →
      (G (μ k) + (H (μ k)).toReal) - (G ν + (H ν).toReal) ≤
        (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw φ_G ν (μ 0) ∧
      (α / ((1 - τ * α)⁻¹ ^ k - 1)) * bregmanOptimalCost φ_raw φ_G ν (μ 0) ≤
        ((1 - α * τ) / ((k : ℝ) * τ)) * bregmanOptimalCost φ_raw φ_G ν (μ 0)) := by
  have hpg : ∀ k : ℕ, IsProxGradStep (fun η ↦ pullbackReal φ_raw η) H τ (μ k) (gG k)
      (compLp (μ k) (S_next k) (T_next k)) (μ (k + 1)) := fun k ↦
    ((prop_equivalence_schemes φ_raw φ_G H τ (gG k) (S_next k) (hfb k).1
      (gateauxGrad_eq_of_isMinOn_forward (hφ_diff k (S_next k)) (hfb k).1) (hν_ac k) (hgν k)
      (hφG_ν_ae k) (hφG_ν_meas k) (hφG_ν_bij k) (hφG_ν_ac k)).2 (hfb k)).1
  exact prop_cv_prox_grad φ_raw φ_G G H hL hτ hτL hα hτα hμ_ac hgφ hφG_ae hφG_meas hφG_bij
    hφG_ac htri hφ_conv hφ_diff hgG hpg hsmooth hT_opt hrel_conv hH_fin hHν_fin hH_seg_id
    hH_seg_opt

end ProximalGradientConvergence

section PushforwardAbsoluteContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Relative convexity of `V - τ U` under relative smoothness** (`appendix/proofs.tex:427–452`):
if `U : E → ℝ` is `L`-smooth relative to `V : E → ℝ` (`IsRelSmoothOn Set.univ L V U`) and `0 ≤ τ`,
then `u = V - τ • U` is `(1 - τ * L)`-convex relative to `V`. -/
theorem isRelConvexOn_sub_smul_of_isRelSmoothOn
    {V U : E → ℝ} {L τ : ℝ} (hV_diff : Differentiable ℝ V) (hU_diff : Differentiable ℝ U)
    (hsmooth : IsRelSmoothOn Set.univ L V U) (hτ : 0 ≤ τ) :
    IsRelConvexOn Set.univ (1 - τ * L) V (fun x ↦ V x - τ * U x) := by
  intro x _ y _
  have hsub := gateauxBregmanDiv_sub_mul_right (φ := U) (ψ := V) τ
    (hU_diff y).hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt
    (hV_diff y).hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt x
  have hU_le := mul_le_mul_of_nonneg_left (hsmooth x (mem_univ x) y (mem_univ y)) hτ
  rw [hsub]
  linarith

/-- **Strong convexity and injectivity of `u = V - τ U`** (`appendix/proofs.tex:452–455`):
if `V` is `η`-strongly convex (`0 < η`), `U` is `L`-smooth relative to `V`, `0 ≤ τ`, and
`τ * L < 1`, then `u = fun x ↦ V x - τ * U x` is `((1 - τ * L) * η)`-strongly convex, its
gradient `gradient u = fun x ↦ gradient V x - τ • gradient U x` is `((1 - τ * L) * η)`-strongly
monotone and **injective**, and at any point `x` where `gradient u` is differentiable, its
derivative `fderiv ℝ (gradient u) x` is coercive
(`((1 - τ * L) * η) * ‖v‖^2 ≤ ⟪fderiv ℝ (gradient u) x v, v⟫`). -/
theorem strongConvexOn_sub_smul_of_isRelSmoothOn
    {V U : E → ℝ} {η L τ : ℝ} (hη : 0 < η)
    (hV_diff : Differentiable ℝ V) (hU_diff : Differentiable ℝ U)
    (hV_sc : StrongConvexOn Set.univ η V) (hsmooth : IsRelSmoothOn Set.univ L V U)
    (hτ : 0 ≤ τ) (hτL : τ * L < 1) :
    StrongConvexOn Set.univ ((1 - τ * L) * η) (fun x ↦ V x - τ * U x) ∧
    (∀ x y : E, ((1 - τ * L) * η) * ‖x - y‖ ^ 2 ≤
      ⟪gradient (fun z ↦ V z - τ * U z) x - gradient (fun z ↦ V z - τ * U z) y, x - y⟫_ℝ) ∧
    Function.Injective (gradient (fun z ↦ V z - τ * U z)) ∧
    (∀ x : E, DifferentiableAt ℝ (gradient (fun z ↦ V z - τ * U z)) x →
      ∀ v : E, ((1 - τ * L) * η) * ‖v‖ ^ 2 ≤
        ⟪fderiv ℝ (gradient (fun z ↦ V z - τ * U z)) x v, v⟫_ℝ) := by
  let u : E → ℝ := fun z ↦ V z - τ * U z
  have hu_diff : Differentiable ℝ u := hV_diff.sub (hU_diff.const_mul τ)
  have hrel := isRelConvexOn_sub_smul_of_isRelSmoothOn hV_diff hU_diff hsmooth hτ
  have hV_gd : ∀ z : E, GateauxDifferentiableAt ℝ V z :=
    fun z ↦ (hV_diff z).hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt
  have hu_gd : ∀ z : E, GateauxDifferentiableAt ℝ u z :=
    fun z ↦ (hu_diff z).hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt
  have hconv_sub : ConvexOn ℝ Set.univ (fun z ↦ u z - (1 - τ * L) * V z) :=
    (relConvex_iff_convexOn hV_gd hu_gd).1 hrel
  have hV_conv : ConvexOn ℝ Set.univ (fun z ↦ V z - η / 2 * ‖z‖ ^ 2) :=
    strongConvexOn_iff_convex.1 hV_sc
  have h1τL : 0 < 1 - τ * L := sub_pos.2 hτL
  have hu_conv_norm : ConvexOn ℝ Set.univ (fun z ↦ u z - ((1 - τ * L) * η) / 2 * ‖z‖ ^ 2) := by
    have heq : (fun z ↦ u z - ((1 - τ * L) * η) / 2 * ‖z‖ ^ 2) =
        fun z ↦ (u z - (1 - τ * L) * V z) + (1 - τ * L) • (V z - η / 2 * ‖z‖ ^ 2) := by
      ext z; simp only [smul_eq_mul]; ring
    rw [heq]
    exact hconv_sub.add (hV_conv.smul h1τL.le)
  have hu_sc : StrongConvexOn Set.univ ((1 - τ * L) * η) u :=
    strongConvexOn_iff_convex.2 hu_conv_norm
  have hsecant : ∀ x y : E,
      u x + ⟪gradient u x, y - x⟫_ℝ + (((1 - τ * L) * η) / 2) * ‖y - x‖ ^ 2 ≤ u y := fun x y ↦ by
    have h := hu_sc.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
      (hu_diff x).hasFDerivAt.hasFDerivWithinAt
    rwa [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at h
  have hmono : ∀ x y : E,
      ((1 - τ * L) * η) * ‖x - y‖ ^ 2 ≤ ⟪gradient u x - gradient u y, x - y⟫_ℝ :=
    fun x y ↦ by
      have h1 := hsecant x y
      have h2 := hsecant y x
      have h1_neg : ⟪gradient u x, y - x⟫_ℝ = -⟪gradient u x, x - y⟫_ℝ := by
        rw [← neg_sub x y, inner_neg_right]
      rw [norm_sub_rev y x, h1_neg] at h1
      rw [inner_sub_left]
      linarith
  have hpos_mod : 0 < (1 - τ * L) * η := mul_pos h1τL hη
  have hinj : Function.Injective (gradient u) := fun x y hxy ↦ by
    have hm := hmono x y
    rw [hxy, sub_self, inner_zero_left] at hm
    have hsq0 : ‖x - y‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0))
  have hhess : ∀ x : E, DifferentiableAt ℝ (gradient u) x →
      ∀ v : E, ((1 - τ * L) * η) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient u) x v, v⟫_ℝ := by
    intro x hdx v
    have hderiv_line : HasDerivAt (fun t : ℝ ↦ ⟪gradient u (x + t • v), v⟫_ℝ)
        ⟪fderiv ℝ (gradient u) x v, v⟫_ℝ 0 := by
      have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        have h0 : HasDerivAt (fun t : ℝ ↦ x + t • v) ((1 : ℝ) • v) 0 :=
          ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
        simpa only [one_smul] using h0
      have hcomp : HasDerivAt (fun t : ℝ ↦ gradient u (x + t • v))
          (fderiv ℝ (gradient u) x v) 0 :=
        hdx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
      have hinner : HasDerivAt (fun t : ℝ ↦ ⟪gradient u (x + t • v), v⟫_ℝ)
          (⟪gradient u (x + (0 : ℝ) • v), (0 : E)⟫_ℝ + ⟪fderiv ℝ (gradient u) x v, v⟫_ℝ) 0 :=
        HasDerivAt.inner ℝ hcomp (hasDerivAt_const 0 v)
      refine hinner.congr_deriv ?_
      simp
    have hslope_ge : ∀ t : ℝ, 0 < t →
        ((1 - τ * L) * η) * ‖v‖ ^ 2 ≤
          t⁻¹ * (⟪gradient u (x + t • v), v⟫_ℝ - ⟪gradient u x, v⟫_ℝ) := fun t ht ↦ by
      have hm := hmono (x + t • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
        real_inner_smul_right, inner_sub_left] at hm
      have hbound : ((1 - τ * L) * η) * (t * ‖v‖ ^ 2) ≤
          ⟪gradient u (x + t • v), v⟫_ℝ - ⟪gradient u x, v⟫_ℝ := by
        exact le_of_mul_le_mul_left (by nlinarith :
          t * (((1 - τ * L) * η) * (t * ‖v‖ ^ 2)) ≤
            t * (⟪gradient u (x + t • v), v⟫_ℝ - ⟪gradient u x, v⟫_ℝ)) ht
      rw [← div_eq_inv_mul, le_div_iff₀ ht]
      linarith
    have hlim := hderiv_line.tendsto_slope_zero_right
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ by
      simpa only [slope_def_field, sub_zero, zero_add, zero_smul, add_zero, div_eq_inv_mul,
        smul_eq_mul] using hslope_ge t ht)
  exact ⟨hu_sc, hmono, hinj, hhess⟩

omit [CompleteSpace E] in
/-- On a finite-dimensional real inner product space, any continuous linear map `A : E →L[ℝ] E`
that is strictly positive (`∀ v ≠ 0, 0 < ⟪A v, v⟫_ℝ`) is injective with `A.det ≠ 0` and
`0 < |A.det|`. -/
theorem abs_det_fderiv_pos_of_pos_inner [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    Function.Injective A ∧ A.det ≠ 0 ∧ 0 < |A.det| := by
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hlt := hpos v hne
    rw [hv, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hker : LinearMap.ker (A : E →ₗ[ℝ] E) = ⊥ := LinearMap.ker_eq_bot.2 hinj
  have hdet_ne : A.det ≠ 0 := mt LinearMap.det_eq_zero_iff_ker_ne_bot.1 (not_not.2 hker)
  exact ⟨hinj, hdet_ne, abs_pos.2 hdet_ne⟩

omit [CompleteSpace E] in
/-- **Ambrosio–Gigli–Savaré Lemma 5.5.3 (pushforward absolute continuity)**
(`appendix/proximal_gradient.tex:72`, `appendix/proofs.tex:456`):
if `μ ≪ volume` on a finite-dimensional real inner product space `E`, `T : E → E` is measurable
and on a measurable set `s` of full `μ`-measure (`μ sᶜ = 0`) is differentiable with
`Set.InjOn T s` and `∀ x ∈ s, (fderiv ℝ T x).det ≠ 0`, then `μ.map T ≪ volume`. -/
theorem pushforward_absolutelyContinuous_of_injOn_det_ne_zero
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} (hμ : μ ≪ volume) {T : E → E} {s : Set E}
    (hs_meas : MeasurableSet s) (hs_ae : ∀ᵐ x ∂μ, x ∈ s)
    (hT_meas : Measurable T)
    (hT_diff : ∀ x ∈ s, DifferentiableAt ℝ T x)
    (hT_inj : Set.InjOn T s)
    (hT_det : ∀ x ∈ s, (fderiv ℝ T x).det ≠ 0) :
    μ.map T ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN_meas hN_vol ↦ ?_
  rw [Measure.map_apply hT_meas hN_meas]
  let E_N : Set E := s ∩ T ⁻¹' N
  have hE_meas : MeasurableSet E_N := hs_meas.inter (hT_meas hN_meas)
  have hE_fderiv : ∀ x ∈ E_N, HasFDerivWithinAt T (fderiv ℝ T x) E_N x :=
    fun x hx ↦ (hT_diff x hx.1).hasFDerivAt.hasFDerivWithinAt
  have hE_inj : Set.InjOn T E_N := hT_inj.mono inter_subset_left
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume)
    hE_meas hE_fderiv hE_inj
  have himg_vol : volume (T '' E_N) = 0 :=
    measure_mono_null (image_subset_iff.2 fun _ hx ↦ hx.2) hN_vol
  rw [himg_vol] at hjac
  have hae_det_zero : ∀ᵐ x ∂(volume.restrict E_N),
      ENNReal.ofReal |(fderiv ℝ T x).det| = 0 :=
    (lintegral_eq_zero_iff'
      (MeasureTheory.aemeasurable_ofReal_abs_det_fderivWithin volume hE_meas hE_fderiv)).1 hjac
  have hE_vol : volume E_N = 0 := by
    have h_ae_false : ∀ᵐ x ∂(volume.restrict E_N), False := by
      filter_upwards [hae_det_zero, MeasureTheory.ae_restrict_mem hE_meas] with x hx0 hxE
      have hdet_pos : 0 < |(fderiv ℝ T x).det| := abs_pos.2 (hT_det x hxE.1)
      exact (not_le_of_gt hdet_pos) (ENNReal.ofReal_eq_zero.1 hx0)
    have hnull : (volume.restrict E_N) Set.univ = 0 := by
      rw [ae_iff] at h_ae_false
      simpa only [not_false_eq_true, Set.ofPred_true] using h_ae_false
    rwa [Measure.restrict_apply_univ] at hnull
  have hE_μ : μ E_N = 0 := hμ hE_vol
  have hsub_ae : T ⁻¹' N ≤ᵐ[μ] (E_N : Set E) := by
    filter_upwards [hs_ae] with x hxs
    exact fun hxN ↦ ⟨hxs, hxN⟩
  exact measure_mono_null_ae hsub_ae hE_μ

/-- **Absolute continuity preservation under a mirror potential forward step**
(`lemma:pushforward_ac`, `appendix/proximal_gradient.tex:67–69`, `appendix/proofs.tex:423–457`):
let `μ ∈ P₂(E)` with `μ ≪ volume`, `V : E → ℝ` be `η`-strongly convex (`0 < η`) with
differentiable gradient, `U : E → ℝ` be `L`-smooth relative to `V` with differentiable gradient,
`0 ≤ τ`, and `τ * L < 1`. By `hasGradientAt_fenchelConjReal_of_strongConvexOn` and the inverse
function theorem `hasFDerivAt_gradient_fenchelConjReal_of_strongConvexOn`,
`gradient (fenchelConjReal V)` is inverse to `gradient V` and everywhere differentiable with
strictly positive-definite Jacobian, so for
`T = gradient (fenchelConjReal V) ∘ (gradient V - τ • gradient U)` with `T_Lp ∈ L²(μ)`
representing `T` `μ`-a.e., `μ.map T ≪ volume` and `(T_Lp)_# μ ≪ volume`. -/
theorem lemma_pushforward_ac [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : WassersteinSpace 2 E} (hμ : ((μ : ProbabilityMeasure E) : Measure E) ≪ volume)
    {V U : E → ℝ} {η L τ : ℝ} (hη : 0 < η)
    (hV_sc : StrongConvexOn Set.univ η V)
    (hV_diff : Differentiable ℝ V) (hU_diff : Differentiable ℝ U)
    (hV_grad_diff : ∀ x : E, DifferentiableAt ℝ (gradient V) x)
    (hU_grad_diff : ∀ x : E, DifferentiableAt ℝ (gradient U) x)
    (hsmooth : IsRelSmoothOn Set.univ L V U)
    (hτ : 0 ≤ τ) (hτL : τ * L < 1) :
    let T : E → E := fun x ↦ gradient (fenchelConjReal V) (gradient V x - τ • gradient U x)
    ((μ : ProbabilityMeasure E) : Measure E).map T ≪ volume ∧
      ∀ (T_Lp : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)),
        (T_Lp : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] T →
        ((pushforwardMeasure μ T_Lp : ProbabilityMeasure E) : Measure E) ≪ volume := by
  intro T
  let u : E → ℝ := fun z ↦ V z - τ * U z
  have hgu_eq : gradient u = fun z ↦ gradient V z - τ • gradient U z := by
    ext z
    have hfu : HasFDerivAt u (fderiv ℝ V z - τ • fderiv ℝ U z) z :=
      (hV_diff z).hasFDerivAt.sub ((hU_diff z).hasFDerivAt.const_mul τ)
    rw [gradient, hfu.fderiv, map_sub, map_smul, ← gradient, ← gradient]
  have hgu_diff : ∀ x : E, DifferentiableAt ℝ (gradient u) x := fun x ↦ by
    rw [hgu_eq]; exact (hV_grad_diff x).sub ((hU_grad_diff x).const_smul τ)
  obtain ⟨-, -, hgu_inj, hgu_hess⟩ :=
    strongConvexOn_sub_smul_of_isRelSmoothOn hη hV_diff hU_diff hV_sc hsmooth hτ hτL
  obtain ⟨-, -, -, hright, -, -⟩ :=
    hasGradientAt_fenchelConjReal_of_strongConvexOn hη hV_sc hV_diff
  have hinv_ift : ∀ y : E, DifferentiableAt ℝ (gradient (fenchelConjReal V)) y ∧
      (∀ v : E, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient (fenchelConjReal V)) y v, v⟫_ℝ) :=
    hasFDerivAt_gradient_fenchelConjReal_of_strongConvexOn hη hV_sc hV_diff hV_grad_diff
  have hinv_inj : Function.Injective (gradient (fenchelConjReal V)) :=
    Function.HasLeftInverse.injective ⟨gradient V, hright⟩
  have hT_eq : T = gradient (fenchelConjReal V) ∘ gradient u := by
    ext x; dsimp only [T, Function.comp_apply]; rw [hgu_eq]
  have hT_inj : Function.Injective T := by rw [hT_eq]; exact hinv_inj.comp hgu_inj
  have hT_diff : ∀ x : E, DifferentiableAt ℝ T x := fun x ↦ by
    rw [hT_eq]; exact (hinv_ift (gradient u x)).1.comp x (hgu_diff x)
  have hT_meas : Measurable T :=
    (continuous_iff_continuousAt.2 fun x ↦ (hT_diff x).continuousAt).measurable
  have h1τLη : 0 < (1 - τ * L) * η := mul_pos (sub_pos.2 hτL) hη
  have hT_det : ∀ x : E, (fderiv ℝ T x).det ≠ 0 := fun x ↦ by
    have hcomp_fd : fderiv ℝ T x =
        (fderiv ℝ (gradient (fenchelConjReal V)) (gradient u x)).comp
          (fderiv ℝ (gradient u) x) := by
      rw [hT_eq]; exact fderiv_comp x (hinv_ift (gradient u x)).1 (hgu_diff x)
    have hgu_det : (fderiv ℝ (gradient u) x).det ≠ 0 :=
      (abs_det_fderiv_pos_of_pos_inner (fderiv ℝ (gradient u) x) fun v hv ↦
        (mul_pos h1τLη (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hv))).trans_le
          (hgu_hess x (hgu_diff x) v)).2.1
    have hinv_det : (fderiv ℝ (gradient (fenchelConjReal V)) (gradient u x)).det ≠ 0 :=
      (abs_det_fderiv_pos_of_pos_inner (fderiv ℝ (gradient (fenchelConjReal V)) (gradient u x))
        (hinv_ift (gradient u x)).2).2.1
    rw [hcomp_fd]
    change LinearMap.det (((fderiv ℝ (gradient (fenchelConjReal V)) (gradient u x) :
      E →ₗ[ℝ] E).comp (fderiv ℝ (gradient u) x : E →ₗ[ℝ] E))) ≠ 0
    rw [LinearMap.det_comp]
    exact mul_ne_zero hinv_det hgu_det
  have hmap_ac : ((μ : ProbabilityMeasure E) : Measure E).map T ≪ volume :=
    pushforward_absolutelyContinuous_of_injOn_det_ne_zero hμ MeasurableSet.univ
      (.of_forall fun _ ↦ mem_univ _) hT_meas (fun x _ ↦ hT_diff x) hT_inj.injOn
      (fun x _ ↦ hT_det x)
  refine ⟨hmap_ac, fun T_Lp hT_ae ↦ ?_⟩
  rw [coe_pushforwardMeasure, Measure.map_congr hT_ae]
  exact hmap_ac

end PushforwardAbsoluteContinuity

end Papers.arxiv_2406_08938
