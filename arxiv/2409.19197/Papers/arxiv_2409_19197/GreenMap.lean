module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "Smoothness of linearization by mixing parameters of dichotomy, bounded growth and
   perturbation", arXiv:2409.19197, https://arxiv.org/abs/2409.19197, DOI:
   https://doi.org/10.1007/s00030-026-01264-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19197.Perturbation

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Green Integral Operators, Contraction Fixed Point, Intertwining, and Bijectivity

Construction of the half-line Green integral maps $w^*$, $\Gamma_{(\tau,\xi)}$, $z^*$, $G$, and
$H$ on $[0, \infty)$ over an arbitrary real Banach space `E`, together with initial-value
uniqueness, Banach contraction fixed-point theory on `ExpWeightedHalfLine b E`, flow intertwining
`(TC2)`, weighted norm coercivity `(TC3)`, and algebraic bijectivity:

## Main declarations

- `Papers.arxiv_2409_19197.conjW`, `Papers.arxiv_2409_19197.gammaCurve`,
  `Papers.arxiv_2409_19197.gammaMap`, `Papers.arxiv_2409_19197.conjZElem`,
  `Papers.arxiv_2409_19197.conjZ`, `Papers.arxiv_2409_19197.conjG`,
  `Papers.arxiv_2409_19197.conjH`: core Green integral operators, fixed-point maps, and conjugacy
  maps $w^*$, $\Gamma_{(\tau,\xi)}$, $z^*$, $G$, $H$.
- `Papers.arxiv_2409_19197.integrableOn_greenOp_f_nonlinFlow`,
  `Papers.arxiv_2409_19197.conjW_zero_eq`,
  `Papers.arxiv_2409_19197.hasDerivWithinAt_Ici_conjW`,
  `Papers.arxiv_2409_19197.eq_conjW_of_ivp`,
  `Papers.arxiv_2409_19197.continuousOn_conjW_fst`, `Papers.arxiv_2409_19197.norm_conjW_le`,
  `Papers.arxiv_2409_19197.memExpWeightedHalf_conjW`, `Papers.arxiv_2409_19197.conjW_cocycle`:
  integral, differential, initial-value uniqueness, growth, and cocycle properties of `conjW`.
- `Papers.arxiv_2409_19197.continuousOn_f_linEvol_add`,
  `Papers.arxiv_2409_19197.norm_gammaCurve_le`,
  `Papers.arxiv_2409_19197.memExpWeightedHalf_gammaCurve`,
  `Papers.arxiv_2409_19197.eval_gammaMap`, `Papers.arxiv_2409_19197.norm_gammaMap_le`,
  `Papers.arxiv_2409_19197.dist_gammaMap_le`,
  `Papers.arxiv_2409_19197.contractingWith_gammaMap`,
  `Papers.arxiv_2409_19197.gammaMap_conjZElem`,
  `Papers.arxiv_2409_19197.eq_conjZElem_of_isFixedPt`,
  `Papers.arxiv_2409_19197.conjZ_eq_integral`, `Papers.arxiv_2409_19197.norm_conjZElem_le`,
  `Papers.arxiv_2409_19197.conjZ_zero_eq`,
  `Papers.arxiv_2409_19197.hasDerivWithinAt_Ici_conjZ`,
  `Papers.arxiv_2409_19197.eq_conjZ_of_nonlocal_ivp`,
  `Papers.arxiv_2409_19197.conjZElem_cocycle`, `Papers.arxiv_2409_19197.conjZ_cocycle`:
  Banach contraction theorem for `gammaMap`, nonlocal IVP uniqueness, and properties of `conjZ`.
- `Papers.arxiv_2409_19197.conjH_linEvol_eq_add_conjZ`,
  `Papers.arxiv_2409_19197.conjH_linEvol_eq_add_integral`,
  `Papers.arxiv_2409_19197.conjH_linEvol`, `Papers.arxiv_2409_19197.conjG_nonlinFlow`:
  flow intertwining identities `(TC2)`.
- `Papers.arxiv_2409_19197.norm_conjH_sub_le`, `Papers.arxiv_2409_19197.norm_conjG_sub_le`,
  `Papers.arxiv_2409_19197.tendsto_norm_conjH_atTop`,
  `Papers.arxiv_2409_19197.tendsto_norm_conjG_atTop`: weighted bounds and norm coercivity `(TC3)`.
- `Papers.arxiv_2409_19197.conjH_conjG`, `Papers.arxiv_2409_19197.conjG_conjH`: inverse
  identities for `(TC1)` bijectivity.

## Source correspondence

Corresponds to `arXiv:2409.19197` (`Version_2025_nuevo.tex`),
Section 2.2 (`\eqref{homeos}`–`\eqref{Gamma}`) and Subsections 3.1–3.5 (`lines 884–1158`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2409_19197

open Dynamics

/-! ### 1. Core Definitions -/

section CoreDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Green integral map `w*(t; (τ, η)) = -∫_{0}^{∞} G(t, s) f(s, y(s, τ, η)) ds`. -/
noncomputable def conjW (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (t τ : ℝ) (η : E) : E :=
  -∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (nonlinFlow A f s τ η))

/-- Definitional expansion of `conjW`. -/
lemma conjW_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E) (t τ : ℝ) (η : E) :
    conjW A f P t τ η = -∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (nonlinFlow A f s τ η)) := rfl

/-- Unbundled Green integral curve `t ↦ ∫_{0}^{∞} G(t, s) f(s, Φ(s, τ) ξ + φ(s)) ds`. -/
noncomputable def gammaCurve (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (b τ : ℝ) (ξ : E) (φ : ExpWeightedHalfLine b E) (t : ℝ) : E :=
  ∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (linEvol A s τ ξ + φ.eval s))

/-- Definitional expansion of `gammaCurve`. -/
lemma gammaCurve_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (b τ : ℝ) (ξ : E) (φ : ExpWeightedHalfLine b E) (t : ℝ) :
    gammaCurve A f P b τ ξ φ t =
      ∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (linEvol A s τ ξ + φ.eval s)) := rfl

/-- Contraction operator `Γ_{(τ, ξ)} : ExpWeightedHalfLine b E → ExpWeightedHalfLine b E`,
returning `gammaCurve` in the weighted space when bounded and `0` otherwise. -/
noncomputable def gammaMap (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (b τ : ℝ) (ξ : E) (φ : ExpWeightedHalfLine b E) : ExpWeightedHalfLine b E :=
  @dite _ (MemExpWeightedHalf b (gammaCurve A f P b τ ξ φ)) (Classical.propDecidable _)
    (fun h ↦ ExpWeightedHalfLine.mkOfBound _ h.1 (Classical.choose h.2)
      (Classical.choose_spec h.2))
    (fun _ ↦ 0)

/-- Definitional expansion of `gammaMap`. -/
lemma gammaMap_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (b τ : ℝ) (ξ : E) (φ : ExpWeightedHalfLine b E) :
    gammaMap A f P b τ ξ φ =
      @dite _ (MemExpWeightedHalf b (gammaCurve A f P b τ ξ φ)) (Classical.propDecidable _)
        (fun h ↦ ExpWeightedHalfLine.mkOfBound _ h.1 (Classical.choose h.2)
          (Classical.choose_spec h.2))
        (fun _ ↦ 0) := rfl

/-- Fixed point element of `gammaMap A f P b τ ξ` in `ExpWeightedHalfLine b E` when a fixed point
exists, and `0` otherwise. -/
noncomputable def conjZElem (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (b τ : ℝ) (ξ : E) : ExpWeightedHalfLine b E :=
  @dite _ (∃ φ : ExpWeightedHalfLine b E, Function.IsFixedPt (gammaMap A f P b τ ξ) φ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional expansion of `conjZElem`. -/
lemma conjZElem_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E) (b τ : ℝ) (ξ : E) :
    conjZElem A f P b τ ξ =
      @dite _ (∃ φ : ExpWeightedHalfLine b E, Function.IsFixedPt (gammaMap A f P b τ ξ) φ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Pointwise evaluation `z*(t; (τ, ξ)) = (conjZElem A f P b τ ξ).eval t`. -/
noncomputable def conjZ (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (b t τ : ℝ) (ξ : E) : E :=
  (conjZElem A f P b τ ξ).eval t

/-- Definitional expansion of `conjZ`. -/
lemma conjZ_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E) (b t τ : ℝ) (ξ : E) :
    conjZ A f P b t τ ξ = (conjZElem A f P b τ ξ).eval t := rfl

/-- Backward topological conjugacy homeomorphism candidate `G(t, η) = η + w*(t; (t, η))`. -/
noncomputable def conjG (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (t : ℝ) (η : E) : E :=
  η + conjW A f P t t η

/-- Definitional expansion of `conjG`. -/
lemma conjG_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E) (t : ℝ) (η : E) :
    conjG A f P t η = η + conjW A f P t t η := rfl

/-- Forward topological conjugacy homeomorphism candidate `H(t, ξ) = ξ + z*(t; (t, ξ))`. -/
noncomputable def conjH (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E)
    (b t : ℝ) (ξ : E) : E :=
  ξ + conjZ A f P b t t ξ

/-- Definitional expansion of `conjH`. -/
lemma conjH_def (A : ℝ → E →L[ℝ] E) (f : ℝ → E → E) (P : ℝ → E →L[ℝ] E) (b t : ℝ) (ξ : E) :
    conjH A f P b t ξ = ξ + conjZ A f P b t t ξ := rfl

end CoreDefinitions

/-! ### 3.1 Properties of `conjW` -/

section ConjW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma eq_linEvol_of_hasDerivWithinAt_Ici {A : ℝ → E →L[ℝ] E}
    (hA : ContinuousOn A (Ici 0)) {γ : ℝ → E}
    (hγ_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt γ (A r (γ r)) (Ici 0) r)
    {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    γ t = linEvol A t τ (γ τ) := by
  let ψ : ℝ → E := fun r ↦ linEvol A τ r (γ r)
  have hψ_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt ψ 0 (Ici 0) r := fun r hr ↦ by
    have hd_evol := (hasDerivAt_linEvol_snd hA τ hr).hasDerivWithinAt (s := Ici 0)
    refine (hd_evol.clm_apply (hγ_deriv r hr)).congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply, neg_add_cancel]
  have hψ_const : ψ t = ψ τ :=
    (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hψ_deriv r hr).differentiableWithinAt)
      (fun r hr ↦ by
        rw [(hψ_deriv r hr).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 r hr)]
        simp)
      ht hτ
  have heq : linEvol A τ t (γ t) = γ τ := by
    simpa only [ψ, linEvol_diag hA τ, ContinuousLinearMap.id_apply] using hψ_const
  simpa only [linEvol_comp_symm_apply hA t τ] using congrArg (linEvol A t τ) heq

private lemma continuousOn_f_nonlinFlow {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hP1 : HasExpDecayLipOn f L_f θ) (τ : ℝ) (η : E) :
    ContinuousOn (fun s ↦ f s (nonlinFlow A f s τ η)) (Ici 0) :=
  hf_cont.comp
    (continuous_id.prodMk
      (continuous_nonlinFlow_fst hA hf_cont hP1.L_f_pos.le hP1.theta_nonneg
        (fun _ hr ↦ hP1.lip hr) τ η)).continuousOn
    fun _ hs ↦ ⟨hs, mem_univ _⟩

/-- Integrability of `s ↦ greenOp A P t s (f s (nonlinFlow A f s τ η))` on `(0, ∞)` for `0 ≤ t`. -/
theorem integrableOn_greenOp_f_nonlinFlow {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (ht : 0 ≤ t) (τ : ℝ) (η : E) :
    IntegrableOn (fun s ↦ greenOp A P t s (f s (nonlinFlow A f s τ η))) (Ioi 0) volume :=
  hd.greenOp_apply_integrableOn_of_norm_le hA (continuousOn_f_nonlinFlow hA hf_cont hP1 τ η)
    hδμα (fun _ hs ↦ hP2.bound hs _) ht

/-- Initial value formula for `conjW` at `t = 0`:
`w*(0; (τ, η)) = ∫_{0}^{∞} Φ(0, s) Q(s) f(s, y(s, τ, η)) ds`. -/
theorem conjW_zero_eq {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K α μ L_f θ M δ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (τ : ℝ) (η : E) :
    conjW A f P 0 τ η =
      ∫ s in Ioi (0 : ℝ),
        (linEvol A 0 s).comp (ContinuousLinearMap.id ℝ E - P s) (f s (nonlinFlow A f s τ η)) := by
  rw [conjW_def, hd.integral_greenOp_eq_sub hA (continuousOn_f_nonlinFlow hA hf_cont hP1 τ η)
    hδμα (fun _ hs ↦ hP2.bound hs _) le_rfl]
  simp only [Ioc_self, setIntegral_empty, zero_sub, neg_neg]

/-- Half-line differential equation for `t ↦ conjW A f P t τ η`:
`d/dt w*(t; (τ, η)) = A(t) w*(t; (τ, η)) - f(t, y(t, τ, η))` within `[0, ∞)`. -/
theorem hasDerivWithinAt_Ici_conjW {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (ht : 0 ≤ t) (τ : ℝ) (η : E) :
    HasDerivWithinAt (fun r ↦ conjW A f P r τ η)
      (A t (conjW A f P t τ η) - f t (nonlinFlow A f t τ η)) (Ici 0) t := by
  have hderiv := (hd.hasDerivWithinAt_Ici_integral_greenOp hA
    (continuousOn_f_nonlinFlow hA hf_cont hP1 τ η) hδμα (fun _ hs ↦ hP2.bound hs _) ht).neg
  refine hderiv.congr_deriv ?_
  simp only [conjW_def, map_neg]
  abel

/-- Uniqueness of `conjW` as the solution of the half-line initial value problem
`w'(t) = A(t) w(t) - f(t, y(t, τ, η))`,
`w(0) = ∫_{0}^{∞} Φ(0, s) Q(s) f(s, y(s, τ, η)) ds` (Section 3.1). -/
theorem eq_conjW_of_ivp {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) {τ : ℝ} {η : E} {w : ℝ → E}
    (hw_init : w 0 = ∫ s in Ioi (0 : ℝ),
      (linEvol A 0 s).comp (ContinuousLinearMap.id ℝ E - P s) (f s (nonlinFlow A f s τ η)))
    (hw_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt w (A t (w t) - f t (nonlinFlow A f t τ η)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), w t = conjW A f P t τ η := by
  intro t ht
  have hd_diff : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ w u - conjW A f P u τ η)
        (A r (w r - conjW A f P r τ η)) (Ici 0) r := fun r hr ↦ by
    refine ((hw_deriv r hr).sub
      (hasDerivWithinAt_Ici_conjW hA hf_cont hd hP1 hP2 hδμα hr τ η)).congr_deriv ?_
    rw [map_sub]
    abel
  have hlin := eq_linEvol_of_hasDerivWithinAt_Ici hA hd_diff ht le_rfl
  have h0 : w 0 - conjW A f P 0 τ η = 0 :=
    sub_eq_zero.mpr (hw_init.trans (conjW_zero_eq hA hf_cont hd hP1 hP2 hδμα τ η).symm)
  rw [h0, map_zero] at hlin
  exact sub_eq_zero.mp hlin

/-- Half-line continuity of `t ↦ conjW A f P t τ η` on `[0, ∞)`. -/
theorem continuousOn_conjW_fst {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K α μ L_f θ M δ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (τ : ℝ) (η : E) :
    ContinuousOn (fun t ↦ conjW A f P t τ η) (Ici 0) := by
  have hc : ContinuousOn (fun t ↦ -∫ s in Ioi (0 : ℝ),
      greenOp A P t s (f s (nonlinFlow A f s τ η))) (Ici 0) :=
    (hd.continuousOn_integral_greenOp hA (continuousOn_f_nonlinFlow hA hf_cont hP1 τ η)
      hδμα (fun _ hs ↦ hP2.bound hs _)).neg
  simpa only [conjW_def] using hc

/-- Exponential growth norm estimate for `conjW A f P t τ η` on `0 ≤ t`. -/
theorem norm_conjW_le {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K α μ L_f θ M δ t : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (ht : 0 ≤ t) (τ : ℝ) (η : E) :
    ‖conjW A f P t τ η‖ ≤
      (K * M / (α + μ + δ) + K * M / (α - (δ + μ))) * Real.exp ((μ + δ) * t) := by
  have hpos : 0 < α + μ + δ := by linarith [hd.alpha_pos, hd.mu_nonneg, hP2.delta_nonneg]
  rw [conjW_def, norm_neg]
  exact hd.norm_integral_greenOp_le hA (continuousOn_f_nonlinFlow hA hf_cont hP1 τ η) hpos
    hδμα (fun _ hs ↦ hP2.bound hs _) ht

private lemma exp_neg_mul_dichotomy_bound_le {K α μ M δ b t : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hα : 0 < α) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (ht : 0 ≤ t) {x : ℝ}
    (hx : x ≤ (K * M / (α + μ + δ) + K * M / (α - (δ + μ))) * Real.exp ((μ + δ) * t)) :
    Real.exp (-b * t) * x ≤ K * M / (α + μ + δ) + K * M / (α - (δ + μ)) := by
  have h1 : 0 < α + μ + δ := by linarith
  have h2 : 0 < α - (δ + μ) := sub_pos.mpr hδμα
  have hC_nn : 0 ≤ K * M / (α + μ + δ) + K * M / (α - (δ + μ)) := by positivity
  have hexp_le : Real.exp ((μ + δ - b) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  calc Real.exp (-b * t) * x
      ≤ Real.exp (-b * t) *
          ((K * M / (α + μ + δ) + K * M / (α - (δ + μ))) * Real.exp ((μ + δ) * t)) :=
        mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)
    _ = (K * M / (α + μ + δ) + K * M / (α - (δ + μ))) * Real.exp ((μ + δ - b) * t) := by
        rw [mul_left_comm, ← Real.exp_add, show -b * t + (μ + δ) * t = (μ + δ - b) * t by ring]
    _ ≤ (K * M / (α + μ + δ) + K * M / (α - (δ + μ))) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hC_nn
    _ = K * M / (α + μ + δ) + K * M / (α - (δ + μ)) := mul_one _

/-- Membership of `t ↦ conjW A f P t τ η` in `MemExpWeightedHalf b` when `δ + μ ≤ b` and
`δ + μ < α`. -/
theorem memExpWeightedHalf_conjW {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b) (τ : ℝ) (η : E) :
    MemExpWeightedHalf b (fun t ↦ conjW A f P t τ η) := by
  rw [memExpWeightedHalf_iff]
  refine ⟨continuousOn_conjW_fst hA hf_cont hd hP1 hP2 hδμα τ η,
    K * M / (α + μ + δ) + K * M / (α - (δ + μ)), fun t ht ↦ ?_⟩
  exact exp_neg_mul_dichotomy_bound_le (zero_le_one.trans hd.K_ge_one) hP2.M_pos.le
    hd.alpha_pos hd.mu_nonneg hP2.delta_nonneg hδμα hδμb ht
    (norm_conjW_le hA hf_cont hd hP1 hP2 hδμα ht τ η)

/-- Cocycle invariance `w*(t; (r, y(r, τ, η))) = w*(t; (τ, η))`. -/
theorem conjW_cocycle {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {L_f θ : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hP1 : HasExpDecayLipOn f L_f θ) (t r τ : ℝ) (η : E) :
    conjW A f P t r (nonlinFlow A f r τ η) = conjW A f P t τ η := by
  simp_rw [conjW_def, nonlinFlow_comp hA hf_cont hP1.L_f_pos.le hP1.theta_nonneg
    (fun _ hr ↦ hP1.lip hr)]

end ConjW

/-! ### 3.2 Contraction Mapping `gammaMap` and Fixed Point `conjZ` -/

section GammaAndConjZ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Half-line continuity of `s ↦ f s (linEvol A s τ ξ + φ.eval s)` on `[0, ∞)`. -/
theorem continuousOn_f_linEvol_add {A : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    {b : ℝ} (τ : ℝ) (ξ : E) (φ : ExpWeightedHalfLine b E) :
    ContinuousOn (fun s ↦ f s (linEvol A s τ ξ + φ.eval s)) (Ici 0) :=
  hf_cont.comp
    (continuous_id.prodMk
      ((((continuous_linEvol hA).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const).add φ.continuous_eval)).continuousOn
    fun _ hs ↦ ⟨hs, mem_univ _⟩

/-- Exponential growth bound on `gammaCurve A f P b τ ξ φ t` for `0 ≤ t`. -/
theorem norm_gammaCurve_le {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K α μ M δ b t : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hδμα : δ + μ < α) (ht : 0 ≤ t) (τ : ℝ) (ξ : E) (φ : ExpWeightedHalfLine b E) :
    ‖gammaCurve A f P b τ ξ φ t‖ ≤
      (K * M / (α + δ + μ) + K * M / (α - (δ + μ))) * Real.exp ((μ + δ) * t) := by
  have hpos : 0 < α + μ + δ := by linarith [hd.alpha_pos, hd.mu_nonneg, hP2.delta_nonneg]
  have hle := hd.norm_integral_greenOp_le hA (continuousOn_f_linEvol_add hA hf_cont τ ξ φ) hpos
    hδμα (fun _ hs ↦ hP2.bound hs _) ht
  simpa only [gammaCurve_def, add_right_comm α μ δ] using hle

/-- Exponentially weighted membership of `gammaCurve A f P b τ ξ φ` when `δ + μ < α` and
`δ + μ ≤ b`. -/
theorem memExpWeightedHalf_gammaCurve {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b) (τ : ℝ) (ξ : E) (φ : ExpWeightedHalfLine b E) :
    MemExpWeightedHalf b (gammaCurve A f P b τ ξ φ) := by
  rw [memExpWeightedHalf_iff]
  refine ⟨hd.continuousOn_integral_greenOp hA (continuousOn_f_linEvol_add hA hf_cont τ ξ φ)
    hδμα (fun _ hs ↦ hP2.bound hs _), K * M / (α + δ + μ) + K * M / (α - (δ + μ)),
    fun t ht ↦ ?_⟩
  rw [add_right_comm α δ μ]
  exact exp_neg_mul_dichotomy_bound_le (zero_le_one.trans hd.K_ge_one) hP2.M_pos.le
    hd.alpha_pos hd.mu_nonneg hP2.delta_nonneg hδμα hδμb ht
    (by simpa only [add_right_comm α μ δ] using
      norm_gammaCurve_le hA hf_cont hd hP2 hδμα ht τ ξ φ)

/-- Pointwise evaluation of `gammaMap` on `[0, ∞)` when `δ + μ < α` and `δ + μ ≤ b`. -/
theorem eval_gammaMap {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K α μ M δ b t : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b) (ht : 0 ≤ t) (τ : ℝ) (ξ : E)
    (φ : ExpWeightedHalfLine b E) :
    (gammaMap A f P b τ ξ φ).eval t = gammaCurve A f P b τ ξ φ t := by
  have hmem := memExpWeightedHalf_gammaCurve hA hf_cont hd hP2 hδμα hδμb τ ξ φ
  rw [gammaMap_def, dite_eq_left hmem, ExpWeightedHalfLine.eval_mkOfBound, max_eq_left ht]

/-- Weighted Banach-space norm bound on `gammaMap A f P b τ ξ φ`. -/
theorem norm_gammaMap_le {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E} {K α μ M δ b : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP2 : HasExpGrowthBoundOn f M δ)
    (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b) (τ : ℝ) (ξ : E) (φ : ExpWeightedHalfLine b E) :
    ‖gammaMap A f P b τ ξ φ‖ ≤ K * M / (α + δ + μ) + K * M / (α - (δ + μ)) := by
  rw [ExpWeightedHalfLine.norm_le]
  intro t ht
  rw [eval_gammaMap hA hf_cont hd hP2 hδμα hδμb ht τ ξ φ, add_right_comm α δ μ]
  exact exp_neg_mul_dichotomy_bound_le (zero_le_one.trans hd.K_ge_one) hP2.M_pos.le
    hd.alpha_pos hd.mu_nonneg hP2.delta_nonneg hδμα hδμb ht
    (by simpa only [add_right_comm α μ δ] using
      norm_gammaCurve_le hA hf_cont hd hP2 hδμα ht τ ξ φ)

private lemma exp_neg_mul_contraction_le {K α μ L_f θ b t C x : ℝ} (hK : 0 ≤ K)
    (hL : 0 ≤ L_f) (hC : 0 ≤ C) (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b)
    (hpos_sub : 0 < α - μ + θ - b) (ht : 0 ≤ t)
    (hx : x ≤ (K * (L_f * C) / (α + μ + (b - θ)) +
        K * (L_f * C) / (α - ((b - θ) + μ))) * Real.exp ((μ + (b - θ)) * t)) :
    Real.exp (-b * t) * x ≤ (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * C := by
  have hq_nn : 0 ≤ (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * C := by
    positivity
  have hexp_le : Real.exp ((μ - θ) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμθ) ht)
  calc Real.exp (-b * t) * x
      ≤ Real.exp (-b * t) *
          ((K * (L_f * C) / (α + μ + (b - θ)) +
            K * (L_f * C) / (α - ((b - θ) + μ))) * Real.exp ((μ + (b - θ)) * t)) :=
        mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _)
    _ = ((K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * C) *
          Real.exp ((μ - θ) * t) := by
        have h1 : α + μ + (b - θ) = α + μ - θ + b := by ring
        have h2 : α - ((b - θ) + μ) = α - μ + θ - b := by ring
        rw [h1, h2, mul_left_comm, ← Real.exp_add,
          show -b * t + (μ + (b - θ)) * t = (μ - θ) * t by ring]
        ring
    _ ≤ ((K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * C) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le hq_nn
    _ = (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * C := mul_one _

/-- Lipschitz contraction bound for `gammaMap A f P b τ ξ` in `ExpWeightedHalfLine b E`. -/
theorem dist_gammaMap_le {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (τ : ℝ) (ξ : E) (φ₁ φ₂ : ExpWeightedHalfLine b E) :
    dist (gammaMap A f P b τ ξ φ₁) (gammaMap A f P b τ ξ φ₂) ≤
      (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * dist φ₁ φ₂ := by
  rw [ExpWeightedHalfLine.dist_le]
  intro t ht
  rw [eval_gammaMap hA hf_cont hd hP2 hδμα hδμb ht,
    eval_gammaMap hA hf_cont hd hP2 hδμα hδμb ht, dist_eq_norm]
  let g1 : ℝ → E := fun s ↦ f s (linEvol A s τ ξ + φ₁.eval s)
  let g2 : ℝ → E := fun s ↦ f s (linEvol A s τ ξ + φ₂.eval s)
  have hg1_cont : ContinuousOn g1 (Ici 0) := continuousOn_f_linEvol_add hA hf_cont τ ξ φ₁
  have hg2_cont : ContinuousOn g2 (Ici 0) := continuousOn_f_linEvol_add hA hf_cont τ ξ φ₂
  have hi1 : IntegrableOn (fun s ↦ greenOp A P t s (g1 s)) (Ioi 0) volume :=
    hd.greenOp_apply_integrableOn_of_norm_le hA hg1_cont hδμα (fun _ hs ↦ hP2.bound hs _) ht
  have hi2 : IntegrableOn (fun s ↦ greenOp A P t s (g2 s)) (Ioi 0) volume :=
    hd.greenOp_apply_integrableOn_of_norm_le hA hg2_cont hδμα (fun _ hs ↦ hP2.bound hs _) ht
  have hsub : gammaCurve A f P b τ ξ φ₁ t - gammaCurve A f P b τ ξ φ₂ t =
      ∫ s in Ioi (0 : ℝ), greenOp A P t s ((g1 - g2) s) := by
    simp only [gammaCurve_def]
    rw [← integral_sub hi1 hi2]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (map_sub _ _ _).symm
  have hg_bd : ∀ s ≥ 0, ‖(g1 - g2) s‖ ≤ (L_f * dist φ₁ φ₂) * Real.exp ((b - θ) * s) :=
    fun s hs ↦ by
      have hlip := hP1.lip hs (linEvol A s τ ξ + φ₁.eval s) (linEvol A s τ ξ + φ₂.eval s)
      rw [add_sub_add_left_eq_sub] at hlip
      have hdist : ‖φ₁.eval s - φ₂.eval s‖ ≤ Real.exp (b * s) * dist φ₁ φ₂ := by
        simpa only [dist_eq_norm] using ExpWeightedHalfLine.dist_eval_le_exp_mul_dist φ₁ φ₂ hs
      calc ‖(g1 - g2) s‖
          ≤ L_f * Real.exp (-θ * s) * (Real.exp (b * s) * dist φ₁ φ₂) :=
            hlip.trans (mul_le_mul_of_nonneg_left hdist
              (mul_nonneg hP1.L_f_pos.le (Real.exp_nonneg _)))
        _ = (L_f * dist φ₁ φ₂) * (Real.exp (-θ * s) * Real.exp (b * s)) := by ring
        _ = (L_f * dist φ₁ φ₂) * Real.exp ((b - θ) * s) := by
            rw [← Real.exp_add, show -θ * s + b * s = (b - θ) * s by ring]
  have hnorm := hd.norm_integral_greenOp_le hA (hg1_cont.sub hg2_cont) (by linarith) (by linarith)
    hg_bd ht
  rw [← hsub] at hnorm
  exact exp_neg_mul_contraction_le (zero_le_one.trans hd.K_ge_one) hP1.L_f_pos.le dist_nonneg
    hμθ hpos_add hpos_sub ht hnorm

/-- Contraction witness `ContractingWith` for `gammaMap A f P b τ ξ` in
`ExpWeightedHalfLine b E`. -/
theorem contractingWith_gammaMap {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (τ : ℝ) (ξ : E) :
    ContractingWith
      ⟨K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b),
        add_nonneg
          (div_nonneg (mul_nonneg (zero_le_one.trans hd.K_ge_one) hP1.L_f_pos.le) hpos_add.le)
          (div_nonneg (mul_nonneg (zero_le_one.trans hd.K_ge_one) hP1.L_f_pos.le) hpos_sub.le)⟩
      (gammaMap A f P b τ ξ) := by
  refine ⟨by exact_mod_cast hq, lipschitzWith_iff_dist_le_mul.mpr fun φ₁ φ₂ ↦ ?_⟩
  exact dist_gammaMap_le hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub τ ξ φ₁ φ₂

/-- Fixed-point property `gammaMap A f P b τ ξ (conjZElem A f P b τ ξ) = conjZElem A f P b τ ξ`. -/
theorem gammaMap_conjZElem {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (τ : ℝ) (ξ : E) :
    Function.IsFixedPt (gammaMap A f P b τ ξ) (conjZElem A f P b τ ξ) := by
  have hc := contractingWith_gammaMap hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq τ ξ
  have hex : ∃ φ : ExpWeightedHalfLine b E, Function.IsFixedPt (gammaMap A f P b τ ξ) φ :=
    ⟨hc.fixedPoint (gammaMap A f P b τ ξ), hc.fixedPoint_isFixedPt⟩
  rw [conjZElem_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Uniqueness of the fixed point of `gammaMap A f P b τ ξ`. -/
theorem eq_conjZElem_of_isFixedPt {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    {τ : ℝ} {ξ : E} {φ : ExpWeightedHalfLine b E}
    (hφ : Function.IsFixedPt (gammaMap A f P b τ ξ) φ) :
    φ = conjZElem A f P b τ ξ := by
  have hc := contractingWith_gammaMap hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq τ ξ
  exact hc.fixedPoint_unique' hφ
    (gammaMap_conjZElem hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq τ ξ)

/-- Integral fixed-point equation for `conjZ` on `0 ≤ t`. -/
theorem conjZ_eq_integral {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (ht : 0 ≤ t) (τ : ℝ) (ξ : E) :
    conjZ A f P b t τ ξ =
      ∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (linEvol A s τ ξ + conjZ A f P b s τ ξ)) := by
  have hfix := gammaMap_conjZElem hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq τ ξ
  rw [conjZ_def, ← hfix.eq, eval_gammaMap hA hf_cont hd hP2 hδμα hδμb ht τ ξ _, gammaCurve_def]
  simp_rw [conjZ_def]

/-- Exponentially weighted norm bound on `conjZElem A f P b τ ξ`. -/
theorem norm_conjZElem_le {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (τ : ℝ) (ξ : E) :
    ‖conjZElem A f P b τ ξ‖ ≤ K * M / (α + δ + μ) + K * M / (α - (δ + μ)) := by
  have hfix := gammaMap_conjZElem hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq τ ξ
  rw [← hfix.eq]
  exact norm_gammaMap_le hA hf_cont hd hP2 hδμα hδμb τ ξ (conjZElem A f P b τ ξ)

/-- Half-line continuity of `s ↦ f s (linEvol A s τ ξ + φ.eval s)` on `[0, ∞)`. -/
theorem continuousOn_f_linEvol_add_conjZ (A P : ℝ → E →L[ℝ] E) {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (b τ : ℝ) (ξ : E) :
    ContinuousOn (fun s ↦ f s (linEvol A s τ ξ + conjZ A f P b s τ ξ)) (Ici 0) := by
  simpa only [conjZ_def] using
    continuousOn_f_linEvol_add hA hf_cont τ ξ (conjZElem A f P b τ ξ)

/-- Nonlocal initial value formula for `conjZ` at `t = 0`. -/
theorem conjZ_zero_eq {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (τ : ℝ) (ξ : E) :
    conjZ A f P b 0 τ ξ =
      -∫ s in Ioi (0 : ℝ),
        (linEvol A 0 s).comp (ContinuousLinearMap.id ℝ E - P s)
          (f s (linEvol A s τ ξ + conjZ A f P b s τ ξ)) := by
  rw [conjZ_eq_integral hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq le_rfl τ ξ,
    hd.integral_greenOp_eq_sub hA (continuousOn_f_linEvol_add_conjZ A P hA hf_cont b τ ξ)
      hδμα (fun _ hs ↦ hP2.bound hs _) le_rfl]
  simp only [Ioc_self, setIntegral_empty, zero_sub]

/-- Half-line differential equation for `t ↦ conjZ A f P b t τ ξ`. -/
theorem hasDerivWithinAt_Ici_conjZ {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (ht : 0 ≤ t) (τ : ℝ) (ξ : E) :
    HasDerivWithinAt (fun r ↦ conjZ A f P b r τ ξ)
      (A t (conjZ A f P b t τ ξ) + f t (linEvol A t τ ξ + conjZ A f P b t τ ξ)) (Ici 0) t := by
  have hderiv := hd.hasDerivWithinAt_Ici_integral_greenOp hA
    (continuousOn_f_linEvol_add_conjZ A P hA hf_cont b τ ξ) hδμα (fun _ hs ↦ hP2.bound hs _) ht
  have heq : ∀ r ∈ Ici (0 : ℝ),
      conjZ A f P b r τ ξ =
        ∫ s in Ioi (0 : ℝ), greenOp A P r s (f s (linEvol A s τ ξ + conjZ A f P b s τ ξ)) :=
    fun r hr ↦ conjZ_eq_integral hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq hr τ ξ
  have hderiv' := hderiv.congr_of_eventuallyEq
    (eventually_nhdsWithin_of_forall heq) (heq t ht)
  simpa only [← heq t ht] using hderiv'

/-- Uniqueness of `conjZ` as the weighted solution of the nonlocal initial value problem
`z'(t) = A(t) z(t) + f(t, Φ(t, τ) ξ + z(t))`,
`z(0) = -∫_{0}^{∞} Φ(0, s) Q(s) f(s, Φ(s, τ) ξ + z(s)) ds` (`\eqref{sistemaz}`, Section 3.2). -/
theorem eq_conjZ_of_nonlocal_ivp {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    {τ : ℝ} {ξ : E} {z : ℝ → E} (hz_mem : MemExpWeightedHalf b z)
    (hz_init : z 0 = -∫ s in Ioi (0 : ℝ),
      (linEvol A 0 s).comp (ContinuousLinearMap.id ℝ E - P s) (f s (linEvol A s τ ξ + z s)))
    (hz_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z (A t (z t) + f t (linEvol A t τ ξ + z t)) (Ici 0) t) :
    ∀ t ∈ Ici (0 : ℝ), z t = conjZ A f P b t τ ξ := by
  let z_elem : ExpWeightedHalfLine b E :=
    ExpWeightedHalfLine.mkOfBound z hz_mem.1 (Classical.choose hz_mem.2)
      (Classical.choose_spec hz_mem.2)
  have hz_eval : ∀ s ≥ 0, z_elem.eval s = z s := fun s hs ↦ by
    rw [ExpWeightedHalfLine.eval_mkOfBound, max_eq_left hs]
  have hg_eq : ∀ s ≥ 0, f s (linEvol A s τ ξ + z_elem.eval s) = f s (linEvol A s τ ξ + z s) :=
    fun s hs ↦ by rw [hz_eval s hs]
  have hg_cont : ContinuousOn (fun s ↦ f s (linEvol A s τ ξ + z_elem.eval s)) (Ici 0) :=
    continuousOn_f_linEvol_add hA hf_cont τ ξ z_elem
  have hu0 : gammaCurve A f P b τ ξ z_elem 0 = z 0 := by
    rw [gammaCurve_def, hd.integral_greenOp_eq_sub hA hg_cont hδμα (fun _ hs ↦ hP2.bound hs _)
      le_rfl, Ioc_self, setIntegral_empty, zero_sub, hz_init]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by rw [hg_eq s hs.le]
  have hd_diff : ∀ r ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ z u - gammaCurve A f P b τ ξ z_elem u)
        (A r (z r - gammaCurve A f P b τ ξ z_elem r)) (Ici 0) r := fun r hr ↦ by
    have hd_u := hd.hasDerivWithinAt_Ici_integral_greenOp hA hg_cont hδμα
      (fun _ hs ↦ hP2.bound hs _) hr
    rw [hg_eq r hr] at hd_u
    refine ((hz_deriv r hr).sub hd_u).congr_deriv ?_
    simp only [gammaCurve_def, map_sub]
    abel
  have hz_curve : ∀ r ≥ 0, z r = gammaCurve A f P b τ ξ z_elem r := fun r hr ↦ by
    have hlin := eq_linEvol_of_hasDerivWithinAt_Ici hA hd_diff hr le_rfl
    rw [sub_eq_zero.mpr hu0.symm, map_zero] at hlin
    exact sub_eq_zero.mp hlin
  have hfix : Function.IsFixedPt (gammaMap A f P b τ ξ) z_elem := by
    change gammaMap A f P b τ ξ z_elem = z_elem
    ext ⟨r, hr⟩
    have h1 := eval_gammaMap hA hf_cont hd hP2 hδμα hδμb hr τ ξ z_elem
    rw [ExpWeightedHalfLine.eval_of_nonneg _ hr] at h1
    rw [h1, ← hz_curve r hr, ← hz_eval r hr, ExpWeightedHalfLine.eval_of_nonneg _ hr]
  have helem := eq_conjZElem_of_isFixedPt hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add
    hpos_sub hq hfix
  intro t ht
  rw [← hz_eval t ht, helem, conjZ_def]

/-- Cocycle invariance `conjZElem A f P b r (linEvol A r τ ξ) = conjZElem A f P b τ ξ`. -/
theorem conjZElem_cocycle {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (b r τ : ℝ) (ξ : E) :
    conjZElem A f P b r (linEvol A r τ ξ) = conjZElem A f P b τ ξ := by
  let buildElem (c : ℝ → E) : ExpWeightedHalfLine b E :=
    @dite _ (MemExpWeightedHalf b c) (Classical.propDecidable _)
      (fun h ↦ ExpWeightedHalfLine.mkOfBound _ h.1 (Classical.choose h.2)
        (Classical.choose_spec h.2))
      (fun _ ↦ 0)
  let chooseFix (Γ : ExpWeightedHalfLine b E → ExpWeightedHalfLine b E) :
      ExpWeightedHalfLine b E :=
    @dite _ (∃ φ : ExpWeightedHalfLine b E, Function.IsFixedPt Γ φ)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)
  have hgamma : gammaMap A f P b r (linEvol A r τ ξ) = gammaMap A f P b τ ξ := by
    ext1 φ
    have hcurve : gammaCurve A f P b r (linEvol A r τ ξ) φ = gammaCurve A f P b τ ξ φ := by
      ext1 t
      simp_rw [gammaCurve_def, linEvol_comp_apply hA]
    rw [gammaMap_def, gammaMap_def]
    exact congrArg buildElem hcurve
  rw [conjZElem_def, conjZElem_def]
  exact congrArg chooseFix hgamma

/-- Cocycle invariance `z*(t; (r, Φ(r, τ) ξ)) = z*(t; (τ, ξ))` for `conjZ`. -/
theorem conjZ_cocycle {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (b t r τ : ℝ) (ξ : E) :
    conjZ A f P b t r (linEvol A r τ ξ) = conjZ A f P b t τ ξ := by
  simp only [conjZ_def, conjZElem_cocycle hA]

end GammaAndConjZ

/-! ### 3.3 Flow Intertwining Identities -/

section PropertyTC2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Shifted perturbation formula `H(t, Φ(t, τ) ξ) = Φ(t, τ) ξ + z*(t; (τ, ξ))`. -/
theorem conjH_linEvol_eq_add_conjZ {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    (hA : ContinuousOn A (Ici 0)) (b t τ : ℝ) (ξ : E) :
    conjH A f P b t (linEvol A t τ ξ) = linEvol A t τ ξ + conjZ A f P b t τ ξ := by
  rw [conjH_def, conjZ_cocycle hA]

/-- Integral representation
`H(t, Φ(t, τ) ξ) = Φ(t, τ) ξ + ∫_{0}^{∞} G(t, s) f(s, H(s, Φ(s, τ) ξ)) ds` for `0 ≤ t`. -/
theorem conjH_linEvol_eq_add_integral {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (ht : 0 ≤ t) (τ : ℝ) (ξ : E) :
    conjH A f P b t (linEvol A t τ ξ) =
      linEvol A t τ ξ +
        ∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (conjH A f P b s (linEvol A s τ ξ))) := by
  rw [conjH_linEvol_eq_add_conjZ hA,
    conjZ_eq_integral hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq ht τ ξ]
  simp_rw [← conjH_linEvol_eq_add_conjZ hA]

/-- Forward flow intertwining `H(t, Φ(t, τ) ξ) = y(t, τ, H(τ, ξ))` for `0 ≤ t` and `0 ≤ τ`. -/
theorem conjH_linEvol {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b t τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (ξ : E) :
    conjH A f P b t (linEvol A t τ ξ) = nonlinFlow A f t τ (conjH A f P b τ ξ) := by
  let γ : ℝ → E := fun r ↦ linEvol A r τ ξ + conjZ A f P b r τ ξ
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    ((((continuous_linEvol hA).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const).add (conjZElem A f P b τ ξ).continuous_eval).continuousOn
  have hγ_init : γ τ = conjH A f P b τ ξ := by
    simp only [γ, linEvol_diag hA τ, ContinuousLinearMap.id_apply, conjH_def]
  have hγ_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt γ (A r (γ r) + f r (γ r)) (Ici 0) r :=
    fun r hr ↦ by
      have hd1 := (linEvol_hasDerivAt_apply hA hr τ ξ).hasDerivWithinAt (s := Ici 0)
      have hd2 := hasDerivWithinAt_Ici_conjZ hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add
        hpos_sub hq hr τ ξ
      refine (hd1.add hd2).congr_deriv ?_
      simp only [γ, map_add]
      abel
  have huniq := eq_nonlinFlow_of_hasDerivWithinAt_Ici hA hf_cont hP1.L_f_pos.le hP1.theta_nonneg
    (fun _ hr ↦ hP1.lip hr) hτ hγ_cont hγ_init hγ_deriv t ht
  simpa only [γ, ← conjH_linEvol_eq_add_conjZ hA b t τ ξ] using huniq

/-- Backward flow intertwining `G(t, y(t, τ, η)) = Φ(t, τ) G(τ, η)` for `0 ≤ t` and `0 ≤ τ`. -/
theorem conjG_nonlinFlow {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ t τ : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (η : E) :
    conjG A f P t (nonlinFlow A f t τ η) = linEvol A t τ (conjG A f P τ η) := by
  let γ : ℝ → E := fun r ↦ nonlinFlow A f r τ η + conjW A f P r τ η
  have hγ_eq : ∀ r : ℝ, conjG A f P r (nonlinFlow A f r τ η) = γ r := fun r ↦ by
    rw [conjG_def, conjW_cocycle hA hf_cont hP1 r r τ η]
  have hγ_deriv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt γ (A r (γ r)) (Ici 0) r :=
    fun r hr ↦ by
      have hd1 := (hasDerivAt_nonlinFlow hA hf_cont hP1.L_f_pos.le hP1.theta_nonneg
        (fun _ hr' ↦ hP1.lip hr') τ η hr).hasDerivWithinAt (s := Ici 0)
      have hd2 := hasDerivWithinAt_Ici_conjW hA hf_cont hd hP1 hP2 hδμα hr τ η
      refine (hd1.add hd2).congr_deriv ?_
      simp only [γ, map_add]
      abel
  have hlin := eq_linEvol_of_hasDerivWithinAt_Ici hA hγ_deriv ht hτ
  rw [← hγ_eq t] at hlin
  simpa only [γ, nonlinFlow_self, conjG_def] using hlin

end PropertyTC2

/-! ### 3.4 Weighted Bounds and Norm Coercivity -/

section PropertyTC3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exponentially weighted bound on `conjH A f P b t ξ - ξ` for `0 ≤ t`. -/
theorem norm_conjH_sub_le {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (ht : 0 ≤ t) (ξ : E) :
    ‖conjH A f P b t ξ - ξ‖ ≤
      (K * M / (α + δ + μ) + K * M / (α - (δ + μ))) * Real.exp (b * t) := by
  have hsub : conjH A f P b t ξ - ξ = (conjZElem A f P b t ξ).eval t := by
    rw [conjH_def, add_sub_cancel_left, conjZ_def]
  rw [hsub]
  calc ‖(conjZElem A f P b t ξ).eval t‖
      ≤ Real.exp (b * t) * ‖conjZElem A f P b t ξ‖ :=
        ExpWeightedHalfLine.norm_eval_le_exp_mul_norm _ ht
    _ ≤ Real.exp (b * t) * (K * M / (α + δ + μ) + K * M / (α - (δ + μ))) :=
        mul_le_mul_of_nonneg_left
          (norm_conjZElem_le hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq t ξ)
          (Real.exp_nonneg _)
    _ = (K * M / (α + δ + μ) + K * M / (α - (δ + μ))) * Real.exp (b * t) := mul_comm _ _

/-- Exponential growth bound on `conjG A f P t η - η` for `0 ≤ t`. -/
theorem norm_conjG_sub_le {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (ht : 0 ≤ t) (η : E) :
    ‖conjG A f P t η - η‖ ≤
      (K * M / (α + μ + δ) + K * M / (α - (δ + μ))) * Real.exp ((μ + δ) * t) := by
  rw [conjG_def, add_sub_cancel_left]
  exact norm_conjW_le hA hf_cont hd hP1 hP2 hδμα ht t η

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma tendsto_norm_add_pert_atTop {g : E → E} {C : ℝ}
    (hbd : ∀ x : E, ‖g x - x‖ ≤ C) :
    Tendsto (fun x : E ↦ ‖g x‖) (comap norm atTop) atTop := by
  have hlow : ∀ x : E, ‖x‖ + -C ≤ ‖g x‖ := fun x ↦ by
    have htri : ‖x‖ ≤ ‖g x‖ + ‖g x - x‖ := by
      calc ‖x‖ = ‖g x - (g x - x)‖ := by simp only [sub_sub_cancel]
        _ ≤ ‖g x‖ + ‖g x - x‖ := norm_sub_le _ _
    linarith [hbd x]
  refine tendsto_atTop_mono hlow ?_
  exact (tendsto_comap : Tendsto (norm : E → ℝ) (comap norm atTop) atTop).atTop_add
    tendsto_const_nhds

/-- Norm coercivity for `conjH`: `‖conjH A f P b t ξ‖ → ∞` as `‖ξ‖ → ∞` for `0 ≤ t`. -/
theorem tendsto_norm_conjH_atTop {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1) (ht : 0 ≤ t) :
    Tendsto (fun ξ : E ↦ ‖conjH A f P b t ξ‖) (comap norm atTop) atTop :=
  tendsto_norm_add_pert_atTop
    (norm_conjH_sub_le hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq ht)

/-- Norm coercivity for `conjG`: `‖conjG A f P t η‖ → ∞` as `‖η‖ → ∞` for `0 ≤ t`. -/
theorem tendsto_norm_conjG_atTop {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (ht : 0 ≤ t) :
    Tendsto (fun η : E ↦ ‖conjG A f P t η‖) (comap norm atTop) atTop :=
  tendsto_norm_add_pert_atTop (norm_conjG_sub_le hA hf_cont hd hP1 hP2 hδμα ht)

end PropertyTC3

/-! ### 3.5 Bijectivity -/

section Bijectivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Right inverse identity `conjH A f P b t (conjG A f P t η) = η` for `0 ≤ t`. -/
theorem conjH_conjG {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (ht : 0 ≤ t) (η : E) :
    conjH A f P b t (conjG A f P t η) = η := by
  let y : ℝ → E := fun s ↦ nonlinFlow A f s t η
  let ξ₀ : E := conjG A f P t η
  let ω : ℝ → E := fun s ↦ conjH A f P b s (conjG A f P s (y s)) - y s
  have hG_eq : ∀ s ≥ 0, conjG A f P s (y s) = linEvol A s t ξ₀ := fun s hs ↦
    conjG_nonlinFlow hA hf_cont hd hP1 hP2 hδμα hs ht η
  have hω_eq_wz : ∀ s ≥ 0, ω s = conjW A f P s t η + conjZ A f P b s t ξ₀ := fun s hs ↦ by
    dsimp only [ω]
    rw [hG_eq s hs, conjH_linEvol_eq_add_conjZ hA, ← hG_eq s hs, conjG_def,
      conjW_cocycle hA hf_cont hP1 s s t η]
    abel
  have hmem_w := memExpWeightedHalf_conjW hA hf_cont hd hP1 hP2 hδμα hδμb t η
  have hmem_z : MemExpWeightedHalf b (fun s ↦ conjZ A f P b s t ξ₀) := by
    rw [memExpWeightedHalf_iff]
    refine ⟨(conjZElem A f P b t ξ₀).continuous_eval.continuousOn,
      ‖conjZElem A f P b t ξ₀‖, fun s hs ↦ ?_⟩
    simpa only [conjZ_def] using ExpWeightedHalfLine.exp_neg_mul_norm_eval_le _ hs
  have hmem_ω : MemExpWeightedHalf b ω := by
    rw [memExpWeightedHalf_iff]
    have hsum := hmem_w.add hmem_z
    rw [memExpWeightedHalf_iff] at hsum
    refine ⟨hsum.1.congr (fun s hs ↦ hω_eq_wz s hs), hsum.2.choose, fun s hs ↦ ?_⟩
    rw [hω_eq_wz s hs]
    exact hsum.2.choose_spec s hs
  let ω_elem : ExpWeightedHalfLine b E :=
    ExpWeightedHalfLine.mkOfBound ω hmem_ω.1 (Classical.choose hmem_ω.2)
      (Classical.choose_spec hmem_ω.2)
  have hω_int : ∀ s ≥ 0,
      ω s = ∫ r in Ioi (0 : ℝ),
        greenOp A P s r (f r (conjH A f P b r (conjG A f P r (y r))) - f r (y r)) :=
    fun s hs ↦ by
      have hi1 : IntegrableOn
          (fun r ↦ greenOp A P s r (f r (conjH A f P b r (linEvol A r t ξ₀)))) (Ioi 0) volume := by
        have hg_cont : ContinuousOn (fun r ↦ f r (conjH A f P b r (linEvol A r t ξ₀))) (Ici 0) :=
          (continuousOn_f_linEvol_add_conjZ A P hA hf_cont b t ξ₀).congr
            fun r _ ↦ by rw [conjH_linEvol_eq_add_conjZ hA]
        exact hd.greenOp_apply_integrableOn_of_norm_le hA hg_cont hδμα
          (fun _ hr ↦ hP2.bound hr _) hs
      have hi2 := integrableOn_greenOp_f_nonlinFlow hA hf_cont hd hP1 hP2 hδμα hs t η
      have hH_int := conjH_linEvol_eq_add_integral hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add
        hpos_sub hq hs t ξ₀
      have hG_sub : conjG A f P s (y s) - y s = conjW A f P s t η := by
        rw [conjG_def, conjW_cocycle hA hf_cont hP1 s s t η]
        abel
      have hlin_split : ω s = (conjG A f P s (y s) - y s) +
          ∫ r in Ioi (0 : ℝ), greenOp A P s r (f r (conjH A f P b r (linEvol A r t ξ₀))) := by
        dsimp only [ω]
        rw [hG_eq s hs, hH_int, ← hG_eq s hs]
        abel
      rw [hlin_split, hG_sub, conjW_def, add_comm (-∫ _ in Ioi 0, _), ← sub_eq_add_neg,
        ← integral_sub hi1 hi2]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [hG_eq r hr.le, map_sub]
  have hω_norm_le : ‖ω_elem‖ ≤
      (K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b)) * ‖ω_elem‖ := by
    rw [ExpWeightedHalfLine.norm_le]
    intro s hs
    rw [ExpWeightedHalfLine.eval_mkOfBound, max_eq_left hs]
    let g1 : ℝ → E := fun r ↦ f r (conjH A f P b r (conjG A f P r (y r)))
    let g2 : ℝ → E := fun r ↦ f r (y r)
    have hg1_cont : ContinuousOn g1 (Ici 0) :=
      (continuousOn_f_linEvol_add_conjZ A P hA hf_cont b t ξ₀).congr fun r hr ↦ by
        dsimp only [g1]
        rw [hG_eq r hr, conjH_linEvol_eq_add_conjZ hA]
    have hg2_cont : ContinuousOn g2 (Ici 0) := continuousOn_f_nonlinFlow hA hf_cont hP1 t η
    have hg_bd : ∀ r ≥ 0, ‖(g1 - g2) r‖ ≤ (L_f * ‖ω_elem‖) * Real.exp ((b - θ) * r) :=
      fun r hr ↦ by
        have hlip : ‖(g1 - g2) r‖ ≤ L_f * Real.exp (-θ * r) * ‖ω r‖ := hP1.lip hr _ _
        have hω_r : ‖ω r‖ ≤ Real.exp (b * r) * ‖ω_elem‖ := by
          have h := ExpWeightedHalfLine.norm_eval_le_exp_mul_norm ω_elem hr
          simpa only [ω_elem, ExpWeightedHalfLine.eval_mkOfBound, max_eq_left hr] using h
        calc ‖(g1 - g2) r‖
            ≤ L_f * Real.exp (-θ * r) * (Real.exp (b * r) * ‖ω_elem‖) :=
              hlip.trans (mul_le_mul_of_nonneg_left hω_r
                (mul_nonneg hP1.L_f_pos.le (Real.exp_nonneg _)))
          _ = (L_f * ‖ω_elem‖) * (Real.exp (-θ * r) * Real.exp (b * r)) := by ring
          _ = (L_f * ‖ω_elem‖) * Real.exp ((b - θ) * r) := by
              rw [← Real.exp_add, show -θ * r + b * r = (b - θ) * r by ring]
    have hint_bd := hd.norm_integral_greenOp_le hA (hg1_cont.sub hg2_cont)
      (by linarith) (by linarith) hg_bd hs
    have hint_eq : ω s = ∫ r in Ioi (0 : ℝ), greenOp A P s r ((g1 - g2) r) := hω_int s hs
    rw [← hint_eq] at hint_bd
    exact exp_neg_mul_contraction_le (zero_le_one.trans hd.K_ge_one) hP1.L_f_pos.le
      (norm_nonneg _) hμθ hpos_add hpos_sub hs hint_bd
  have hω_zero : ‖ω_elem‖ = 0 := by nlinarith [norm_nonneg ω_elem]
  have hω_t : ‖ω t‖ ≤ 0 := by
    have h := ExpWeightedHalfLine.norm_eval_le_exp_mul_norm ω_elem ht
    simpa only [ω_elem, ExpWeightedHalfLine.eval_mkOfBound, max_eq_left ht, hω_zero,
      mul_zero] using h
  have hω_t0 : ω t = 0 := norm_le_zero_iff.mp hω_t
  dsimp only [ω, y] at hω_t0
  rw [nonlinFlow_self] at hω_t0
  exact sub_eq_zero.mp hω_t0

/-- Left inverse identity `conjG A f P t (conjH A f P b t ξ) = ξ` for `0 ≤ t`. -/
theorem conjG_conjH {A P : ℝ → E →L[ℝ] E} {f : ℝ → E → E}
    {K α μ L_f θ M δ b t : ℝ} (hA : ContinuousOn A (Ici 0))
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hd : HasNonuniformExpDichotomyWith A P K α μ) (hP1 : HasExpDecayLipOn f L_f θ)
    (hP2 : HasExpGrowthBoundOn f M δ) (hδμα : δ + μ < α) (hδμb : δ + μ ≤ b)
    (hμθ : μ ≤ θ) (hpos_add : 0 < α + μ - θ + b) (hpos_sub : 0 < α - μ + θ - b)
    (hq : K * L_f / (α + μ - θ + b) + K * L_f / (α - μ + θ - b) < 1)
    (ht : 0 ≤ t) (ξ : E) :
    conjG A f P t (conjH A f P b t ξ) = ξ := by
  let η₀ : E := conjH A f P b t ξ
  have hW_eq : conjW A f P t t η₀ =
      -∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (conjH A f P b s (linEvol A s t ξ))) := by
    rw [conjW_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [← conjH_linEvol hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add hpos_sub hq hs.le ht ξ]
  have hH_eq := conjH_linEvol_eq_add_integral hA hf_cont hd hP1 hP2 hδμα hδμb hμθ hpos_add
    hpos_sub hq ht t ξ
  rw [linEvol_diag hA t, ContinuousLinearMap.id_apply] at hH_eq
  rw [conjG_def, hW_eq]
  change η₀ + -∫ s in Ioi (0 : ℝ), greenOp A P t s (f s (conjH A f P b s (linEvol A s t ξ))) = ξ
  rw [show η₀ = conjH A f P b t ξ from rfl, hH_eq, add_neg_cancel_right]

end Bijectivity

end Papers.arxiv_2409_19197
