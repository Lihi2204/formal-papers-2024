/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Karris, Evangelos A. Nikitopoulos,
   Ioannis G. Kevrekidis, Seungjoon Lee, Alexander Cloninger, "Using Linearized Optimal
   Transport to Predict the Evolution of Stochastic Particle Systems", arXiv:2408.01857,
   https://arxiv.org/abs/2408.01857. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01857.WassersteinEulerLocal
public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Global Wasserstein Euler Error (`arXiv:2408.01857`, §3.2)

This module formalizes the second half of Section 3.2 (`L456–484` and `L550–630`) of Karris,
Nikitopoulos, Kevrekidis, Lee, and Cloninger, *Using Linearized Optimal Transport to Predict the
Evolution of Stochastic Particle Systems*, `arXiv:2408.01857` (2025-11-16):

1. **Global `C²` characteristic ODE flow (`thm:w2-euler-global-error`, L466–470, L551–574)**:
   `clampIcc`, `characteristicGlobalFlow`, `characteristicGlobalFlow_contDiffOn`,
   `characteristicGlobalFlow_hasDerivWithinAt`, `eqOn_characteristicGlobalFlow`,
   `characteristicGlobalFlow_exists_unique`, `characteristicGlobalFlow_eq_nonautFlow`,
   and `eq_map_characteristicGlobalFlow`.
2. **Global Wasserstein Euler error (`thm:w2-euler-global-error`, L456–484, L550–630)**:
   - `wasserstein_euler_iterative_step` (`eqn:w2-euler-global-iterative`, L581);
   - `w2_euler_global_error_zero_lip_counterexample` (counterexample witness at `L₁ + L₂ = 0`,
     where denominator `2(L₁ + L₂) = 0` and `¬ (0 < H * (L₁ + L₂))` while
     `W₂(μ_{(1)}, μ₁) = 1/2 > 0`);
   - `w2_euler_global_error_of_pos`, `w2_euler_global_error_of_lip_eq_zero`, and the unified
     repaired `w2_euler_global_error`.

## Main declarations

* `Papers.arxiv_2408_01857.characteristicGlobalFlow`,
  `Papers.arxiv_2408_01857.characteristicGlobalFlow_exists_unique`,
  `Papers.arxiv_2408_01857.characteristicGlobalFlow_eq_nonautFlow`,
  `Papers.arxiv_2408_01857.eq_map_characteristicGlobalFlow`
* `Papers.arxiv_2408_01857.wasserstein_euler_iterative_step`,
  `Papers.arxiv_2408_01857.w2_euler_global_error_zero_lip_counterexample`,
  `Papers.arxiv_2408_01857.w2_euler_global_error_of_pos`,
  `Papers.arxiv_2408_01857.w2_euler_global_error_of_lip_eq_zero`,
  `Papers.arxiv_2408_01857.w2_euler_global_error`

## Source correspondence

* `ArXivSubmission20251116.tex` (`L456–484`, `L550–630`, §3.2):
  `thm:w2-euler-global-error` and `eqn:w2-euler-global-iterative`.

## Formalization Notes

* `thm:w2-euler-global-error` (`L459`, `L481`, `L621`, `L627`): division by `2(L₁ + L₂)` requires
  `0 < L₁ + L₂`; disproved at `L₁ + L₂ = 0` and repaired across both regimes. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01857

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ContDiff ENNReal NNReal

section GlobalCharacteristicFlow

/-- Clamping map `clampIcc a b t := max a (min t b)` restricting real times `t` to `[a, b]`. -/
@[nolint defsWithUnderscore]
def clampIcc (a b t : ℝ) : ℝ :=
  max a (min t b)

/-- Definitional unfolding of `clampIcc`. -/
theorem clampIcc_def (a b t : ℝ) : clampIcc a b t = max a (min t b) := by
  rfl

/-- For `a ≤ b`, `clampIcc a b t` always belongs to `Icc a b`. -/
theorem clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) : clampIcc a b t ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

/-- `clampIcc a b` acts as the identity on `Icc a b`. -/
@[simp]
theorem clampIcc_eq_self {a b t : ℝ} (ht : t ∈ Icc a b) : clampIcc a b t = t := by
  rw [clampIcc_def, min_eq_left ht.2, max_eq_right ht.1]

/-- Continuity of `clampIcc a b`. -/
theorem continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_id.min continuous_const)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Joint continuity of the time-clamped field
`(t, x) ↦ F (clampIcc 0 T t) (μ (clampIcc 0 T t)) x`. -/
theorem continuous_clampedField {T : ℝ} (hT : 0 ≤ T)
    (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ)) :
    Continuous (Function.uncurry fun r z ↦ F (clampIcc 0 T r) (μ (clampIcc 0 T r)) z) := by
  have hmaps : MapsTo (fun p : ℝ × E ↦ (clampIcc 0 T p.1, p.2)) univ (Icc 0 T ×ˢ univ) :=
    fun p _ ↦ ⟨clampIcc_mem_Icc hT p.1, trivial⟩
  have hp_cont : Continuous (fun p : ℝ × E ↦ (clampIcc 0 T p.1, p.2)) :=
    ((continuous_clampIcc 0 T).comp continuous_fst).prodMk continuous_snd
  rw [← continuousOn_univ]
  exact hv_cd.continuousOn.comp hp_cont.continuousOn hmaps

omit [NormedSpace ℝ E] in
/-- Uniform spatial Lipschitz constant for the time-clamped field. -/
theorem lipschitzWith_clampedField {T : ℝ} (hT : 0 ≤ T)
    (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖) (r : ℝ) :
    LipschitzWith ⟨L₁, hL₁⟩ fun z ↦ F (clampIcc 0 T r) (μ (clampIcc 0 T r)) z :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact hF_lip (clampIcc 0 T r) (clampIcc_mem_Icc hT r) (μ (clampIcc 0 T r)) x₁ x₂

/-- Uniform norm bound along `0` for the time-clamped field on `[0, T]`. -/
theorem exists_bound_zero_clampedField {T : ℝ} (hT : 0 ≤ T)
    (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ)) :
    ∃ B : ℝ, ∀ r, ‖F (clampIcc 0 T r) (μ (clampIcc 0 T r)) 0‖ ≤ B := by
  have hcont : ContinuousOn (fun t ↦ F t (μ t) (0 : E)) (Icc 0 T) :=
    hv_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ ⟨ht, trivial⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact ⟨B, fun t ↦ hB (clampIcc 0 T t) (clampIcc_mem_Icc hT t)⟩

variable [CompleteSpace E]

/-- **Global characteristic flow of `v_t = F(t, μ_t)`** (`thm:w2-euler-global-error`, L466–470):
constructed via `ODE.nonautonomousFlow` applied to the time-clamped field
`t ↦ F (clampIcc 0 T t) (μ (clampIcc 0 T t))`. On `[0, T]` this yields the unique global `C²`
solution to `γ s s x = x` and `d/dt γ s t x = F(t, μ_t)(γ s t x)`. -/
@[nolint defsWithUnderscore]
def characteristicGlobalFlow
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (s t : ℝ) (x : E) : E :=
  ODE.nonautonomousFlow (fun r z ↦ F (clampIcc 0 T r) (μ (clampIcc 0 T r)) z)
    (continuous_clampedField hT F μ hv_cd) (lipschitzWith_clampedField hT F hL₁ μ hF_lip)
    (exists_bound_zero_clampedField hT F μ hv_cd) s t x

/-- Definitional unfolding of `characteristicGlobalFlow`. -/
theorem characteristicGlobalFlow_def
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (s t : ℝ) (x : E) :
    characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s t x =
      ODE.nonautonomousFlow (fun r z ↦ F (clampIcc 0 T r) (μ (clampIcc 0 T r)) z)
        (continuous_clampedField hT F μ hv_cd) (lipschitzWith_clampedField hT F hL₁ μ hF_lip)
        (exists_bound_zero_clampedField hT F μ hv_cd) s t x := by
  rfl

/-- Initial condition `characteristicGlobalFlow ... s s x = x`. -/
@[simp]
theorem characteristicGlobalFlow_self
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (s : ℝ) (x : E) :
    characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s s x = x :=
  ODE.nonautonomousFlow_self _ _ _ _ s x

/-- Two-time semigroup identity for `characteristicGlobalFlow`. -/
theorem characteristicGlobalFlow_trans
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (r s t : ℝ) (x : E) :
    characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s t
      (characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd r s x) =
      characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd r t x :=
  ODE.nonautonomousFlow_trans _ _ _ _ r s t x

/-- Joint continuity of `characteristicGlobalFlow` in `(s, t, x)`. -/
theorem characteristicGlobalFlow_continuous
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ)) :
    Continuous fun p : (ℝ × ℝ) × E ↦
      characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd p.1.1 p.1.2 p.2 :=
  ODE.continuous_nonautonomousFlow _ (continuous_clampedField hT F μ hv_cd)
    (lipschitzWith_clampedField hT F hL₁ μ hF_lip) (exists_bound_zero_clampedField hT F μ hv_cd)

/-- Global derivative identity for `characteristicGlobalFlow` against the clamped velocity
field. -/
theorem characteristicGlobalFlow_hasDerivAt_clamped
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (s t : ℝ) (x : E) :
    HasDerivAt (fun r ↦ characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s r x)
      (F (clampIcc 0 T t) (μ (clampIcc 0 T t))
        (characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s t x)) t :=
  ODE.hasDerivAt_nonautonomousFlow _ (continuous_clampedField hT F μ hv_cd)
    (lipschitzWith_clampedField hT F hL₁ μ hF_lip) (exists_bound_zero_clampedField hT F μ hv_cd)
    s t x

/-- On `[0, T]`, `characteristicGlobalFlow` solves the characteristic ODE with velocity
`F t (μ t)`. -/
theorem characteristicGlobalFlow_hasDerivWithinAt
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (s : ℝ) (x : E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s r x)
      (F t (μ t) (characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s t x)) (Icc 0 T) t := by
  simpa only [clampIcc_eq_self ht] using
    (characteristicGlobalFlow_hasDerivAt_clamped hT F hL₁ μ hF_lip hv_cd s t x).hasDerivWithinAt

/-- Integral representation of `characteristicGlobalFlow` on `[0, T]`. -/
theorem characteristicGlobalFlow_eq_integral
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : E) :
    characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s t x =
      x + ∫ r in s..t,
        F r (μ r) (characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s r x) := by
  have hint := ODE.nonautonomousFlow_eq_integral
    (fun r z ↦ F (clampIcc 0 T r) (μ (clampIcc 0 T r)) z)
    (continuous_clampedField hT F μ hv_cd) (lipschitzWith_clampedField hT F hL₁ μ hF_lip)
    (exists_bound_zero_clampedField hT F μ hv_cd) s t x
  rw [characteristicGlobalFlow_def, hint]
  congr 1
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  have hr_mem : r ∈ Icc 0 T := (uIcc_subset_Icc hs ht) hr
  rw [clampIcc_eq_self hr_mem, characteristicGlobalFlow_def]

/-- **Second-order smoothness (`ContDiffOn ℝ 2`)** of `characteristicGlobalFlow` on `[0, T]`
for `T > 0`, obtained by lifting `ContDiffOn ℝ 1` of `(t, x) ↦ F t (μ t) x` along the ODE. -/
theorem characteristicGlobalFlow_contDiffOn
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (s : ℝ) (x : E) :
    ContDiffOn ℝ 2 (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t x)
      (Icc 0 T) := by
  let γ : ℝ → E := fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t x
  let G : ℝ × E → E := Function.uncurry fun t z ↦ F t (μ t) z
  have huniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hdiff : DifferentiableOn ℝ γ (Icc 0 T) := fun t ht ↦
    (characteristicGlobalFlow_hasDerivWithinAt hT.le F hL₁ μ hF_lip hv_cd s x
      ht).differentiableWithinAt
  have hderiv_eq : EqOn (derivWithin γ (Icc 0 T)) (fun t ↦ G (t, γ t)) (Icc 0 T) := fun t ht ↦
    (characteristicGlobalFlow_hasDerivWithinAt hT.le F hL₁ μ hF_lip hv_cd s x ht).derivWithin
      (huniq t ht)
  have hγ_cont : ContinuousOn γ (Icc 0 T) := hdiff.continuousOn
  have hGγ_cont : ContinuousOn (fun t ↦ G (t, γ t)) (Icc 0 T) :=
    hv_cd.continuousOn.comp (continuousOn_id.prodMk hγ_cont) fun t ht ↦ ⟨ht, trivial⟩
  have hγ_cd1 : ContDiffOn ℝ 1 γ (Icc 0 T) :=
    (contDiffOn_one_iff_derivWithin huniq).2 ⟨hdiff, hGγ_cont.congr hderiv_eq⟩
  have hpair_cd1 : ContDiffOn ℝ 1 (fun t ↦ (t, γ t)) (Icc 0 T) := contDiffOn_id.prodMk hγ_cd1
  have hGγ_cd1 : ContDiffOn ℝ 1 (fun t ↦ G (t, γ t)) (Icc 0 T) :=
    hv_cd.comp hpair_cd1 fun t ht ↦ ⟨ht, trivial⟩
  change ContDiffOn ℝ ((1 : ℕ∞ω) + 1) γ (Icc 0 T)
  rw [contDiffOn_succ_iff_derivWithin huniq]
  refine ⟨hdiff, fun h ↦ by simp at h, hGγ_cd1.congr hderiv_eq⟩

/-- **Uniqueness on subintervals `[a, b] ⊆ [0, T]`** among `ContinuousOn` curves solving
`HasDerivWithinAt η (F t (μ t) (η t)) (Icc a b) t` (in particular among `C²` solutions). -/
theorem eqOn_characteristicGlobalFlow
    {T : ℝ} (hT : 0 ≤ T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    {a b s : ℝ} (hsub : Icc a b ⊆ Icc 0 T) (hs : s ∈ Icc a b)
    {η : ℝ → E} (hη_cont : ContinuousOn η (Icc a b))
    (hη_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt η (F t (μ t) (η t)) (Icc a b) t) :
    EqOn η (fun t ↦ characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s t (η s)) (Icc a b) := by
  let v_cl : ℝ → E → E := fun r z ↦ F (clampIcc 0 T r) (μ (clampIcc 0 T r)) z
  have hv_cl_lip := lipschitzWith_clampedField hT F hL₁ μ hF_lip
  have hη_deriv_cl : ∀ t ∈ Icc a b, HasDerivWithinAt η (v_cl t (η t)) (Icc a b) t := fun t ht ↦ by
    simpa only [v_cl, clampIcc_eq_self (hsub ht)] using hη_deriv t ht
  have hγ_cont : ContinuousOn (fun t ↦ characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s t (η s))
      (Icc a b) :=
    (ODE.continuous_nonautonomousFlow_right _ (continuous_clampedField hT F μ hv_cd)
      hv_cl_lip (exists_bound_zero_clampedField hT F μ hv_cd) s (η s)).continuousOn
  have hγ_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun r ↦ characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s r (η s))
        (v_cl t (characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s t (η s))) (Icc a b) t :=
    fun t _ ↦ (characteristicGlobalFlow_hasDerivAt_clamped hT F hL₁ μ hF_lip hv_cd s t
      (η s)).hasDerivWithinAt
  intro t ht
  rcases le_total s t with hst | hts
  · have hsub_st : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have hnhds : ∀ r ∈ Ico s t, Icc a b ∈ 𝓝[Ici r] r := fun r hr ↦
      mem_of_superset (inter_mem_nhdsWithin (Ici r) (Iio_mem_nhds hr.2))
        fun u hu ↦ hsub_st ⟨hr.1.trans hu.1, hu.2.le⟩
    have hd := dist_le_of_trajectories_ODE (K := ⟨L₁, hL₁⟩) (δ := 0) hv_cl_lip
      (hη_cont.mono hsub_st)
      (fun r hr ↦ (hη_deriv_cl r (hsub_st ⟨hr.1, hr.2.le⟩)).mono_of_mem_nhdsWithin (hnhds r hr))
      (hγ_cont.mono hsub_st)
      (fun r hr ↦ (hγ_deriv r (hsub_st ⟨hr.1, hr.2.le⟩)).mono_of_mem_nhdsWithin (hnhds r hr))
      (by simp) t ⟨hst, le_rfl⟩
    rw [zero_mul] at hd
    exact dist_le_zero.1 hd
  · have hsub_ts : Icc t s ⊆ Icc a b := Icc_subset_Icc ht.1 hs.2
    let v_neg : ℝ → E → E := fun r z ↦ -v_cl (-r) z
    have hv_neg_lip : ∀ r, LipschitzWith ⟨L₁, hL₁⟩ (v_neg r) :=
      fun r ↦ (hv_cl_lip (-r)).neg
    let η' : ℝ → E := fun r ↦ η (-r)
    let γ' : ℝ → E := fun r ↦ characteristicGlobalFlow hT F hL₁ μ hF_lip hv_cd s (-r) (η s)
    have hneg_maps : MapsTo (Neg.neg : ℝ → ℝ) (Icc (-s) (-t)) (Icc a b) :=
      fun r hr ↦ hsub_ts ⟨le_neg.mp hr.2, neg_le.mp hr.1⟩
    have hη'_cont : ContinuousOn η' (Icc (-s) (-t)) :=
      hη_cont.comp continuousOn_neg hneg_maps
    have hγ'_cont : ContinuousOn γ' (Icc (-s) (-t)) :=
      hγ_cont.comp continuousOn_neg hneg_maps
    have hη'_deriv : ∀ r ∈ Ico (-s) (-t), HasDerivWithinAt η' (v_neg r (η' r)) (Ici r) r := by
      intro r hr
      have hr_mem : r ∈ Icc (-s) (-t) := ⟨hr.1, hr.2.le⟩
      have hd := (hη_deriv_cl (-r) (hneg_maps hr_mem)).scomp r (hasDerivWithinAt_neg r _)
        hneg_maps
      have hcomp_s : HasDerivWithinAt η' (v_neg r (η' r)) (Icc (-s) (-t)) r := by
        simpa only [η', v_neg, Function.comp_def, neg_smul, one_smul] using hd
      refine hcomp_s.mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (inter_mem_nhdsWithin (Ici r) (Iio_mem_nhds hr.2))
        fun u hu ↦ ⟨hr.1.trans hu.1, hu.2.le⟩
    have hγ'_deriv : ∀ r ∈ Ico (-s) (-t), HasDerivWithinAt γ' (v_neg r (γ' r)) (Ici r) r := by
      intro r _
      have hd := (characteristicGlobalFlow_hasDerivAt_clamped hT F hL₁ μ hF_lip hv_cd s (-r)
        (η s)).scomp r (hasDerivAt_id r).neg
      simpa only [γ', v_cl, v_neg, Function.comp_def, neg_one_smul] using hd.hasDerivWithinAt
    have hd := dist_le_of_trajectories_ODE (K := ⟨L₁, hL₁⟩) (δ := 0) hv_neg_lip
      hη'_cont hη'_deriv hγ'_cont hγ'_deriv (by simp [η', γ']) (-t) ⟨neg_le_neg hts, le_rfl⟩
    rw [zero_mul] at hd
    simpa only [η', γ', neg_neg] using dist_le_zero.1 hd

/-- **Existence and uniqueness of `C²` characteristic ODE curves** (`thm:w2-euler-global-error`,
L466–470): for every `x : E` (and hence `(μ 0)`-a.e. `x`),
`γ x := characteristicGlobalFlow ... 0 · x` is the unique `C²` curve on `[0, T]` solving
`γ 0 = x` and `d/dt γ t = F(t, μ_t)(γ t)`. -/
theorem characteristicGlobalFlow_exists_unique
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ)) :
    ∀ x : E, ∃ γ : ℝ → E,
      γ 0 = x ∧
      ContDiffOn ℝ 2 γ (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt γ (F t (μ t) (γ t)) (Icc 0 T) t) ∧
      ∀ η : ℝ → E, η 0 = x → ContinuousOn η (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt η (F t (μ t) (η t)) (Icc 0 T) t) →
        EqOn η γ (Icc 0 T) := by
  intro x
  refine ⟨fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd 0 t x,
    characteristicGlobalFlow_self hT.le F hL₁ μ hF_lip hv_cd 0 x,
    characteristicGlobalFlow_contDiffOn hT F hL₁ μ hF_lip hv_cd 0 x,
    fun t ht ↦ characteristicGlobalFlow_hasDerivWithinAt hT.le F hL₁ μ hF_lip hv_cd 0 x ht,
    fun η hη₀ hη_cont hη_deriv ↦ ?_⟩
  simpa only [hη₀] using eqOn_characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd
    subset_rfl ⟨le_rfl, hT.le⟩ hη_cont hη_deriv

section ContinuityFlowBridge

variable [FiniteDimensional ℝ E] [BorelSpace E]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Under `thm:w2-euler-global-error` regularity hypotheses, `v t x := F t (μ t) x` is a local
Carathéodory field on `[0, T]` (fulfilling `eqn:8dot1dot8`, L568–572). -/
theorem isLocalCaratheodoryField_of_contDiffOn_lip
    {T : ℝ} (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (hv_meas : Measurable (Function.uncurry fun t x ↦ F t (μ t) x)) :
    ODE.IsLocalCaratheodoryField (fun t x ↦ F t (μ t) x) 0 T := by
  refine isLocalCaratheodoryField_of_bounds hv_meas fun B hBc ↦ ?_
  have hcomp : IsCompact (Icc (0 : ℝ) T ×ˢ B) := isCompact_Icc.prod hBc
  have hcont : ContinuousOn (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ B) :=
    hv_cd.continuousOn.mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨M_B, hMB⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨fun _ ↦ M_B, fun _ ↦ L₁, integrableOn_const (hs := measure_Ioo_lt_top.ne),
    integrableOn_const (hs := measure_Ioo_lt_top.ne), ?_⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine .of_forall fun t ht ↦ ⟨fun x hx ↦ hMB (t, x) ⟨Ioo_subset_Icc_self ht, hx⟩,
    fun x _ y _ ↦ hF_lip t (Ioo_subset_Icc_self ht) (μ t) x y⟩

/-- Agreement between `characteristicGlobalFlow` and `ODE.nonautFlow` on `[s, T]`. -/
theorem characteristicGlobalFlow_eq_nonautFlow
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (hv_meas : Measurable (Function.uncurry fun t x ↦ F t (μ t) x))
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Icc s T) (x : E) :
    characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t x =
      ODE.nonautFlow (fun r z ↦ F r (μ r) z) s T s x t := by
  have hv_loc := isLocalCaratheodoryField_of_contDiffOn_lip F μ hF_lip hv_cd hv_meas
  have hγ_cont : ContinuousOn (fun r ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s r x)
      (Icc s T) :=
    (ODE.continuous_nonautonomousFlow_right _ (continuous_clampedField hT.le F μ hv_cd)
      (lipschitzWith_clampedField hT.le F hL₁ μ hF_lip)
      (exists_bound_zero_clampedField hT.le F μ hv_cd) s x).continuousOn
  have hγ_int : ∀ r ∈ Icc s T,
      characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s r x =
        x + ∫ u in s..r, F u (μ u) (characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s u x) :=
    fun r hr ↦ characteristicGlobalFlow_eq_integral hT.le F hL₁ μ hF_lip hv_cd
      ⟨hs.1, hs.2.le⟩ ⟨hs.1.trans hr.1, hr.2⟩ x
  exact eqOn_nonautFlow_of_integral_of_isLocalCaratheodoryField hv_loc (Icc_subset_Icc_left hs.1)
    ⟨le_rfl, hs.2.le⟩ hγ_cont hγ_int ht

/-- Pushforward representation `μ t = (characteristicGlobalFlow ... s t)_# (μ s)` for all
`s ∈ [0, T)` and `t ∈ [s, T]`. -/
theorem eq_map_characteristicGlobalFlow
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun r ↦ ((μ r : ProbabilityMeasure E) : Measure E))
      (fun r z ↦ F r (μ r) z) 0 T)
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht : t ∈ Icc s T) :
    ((μ t : ProbabilityMeasure E) : Measure E) =
      ((μ s : ProbabilityMeasure E) : Measure E).map
        (characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t) := by
  have hv_loc := isLocalCaratheodoryField_of_contDiffOn_lip F μ hF_lip hv_cd
    hc.measurable_velocity
  have hrep := eq_map_nonautFlow_of_isContinuityEquation_Ico hs ht hμ hc hv_loc
  refine hrep.trans (Measure.map_congr (ae_of_all _ fun x ↦ ?_))
  exact (characteristicGlobalFlow_eq_nonautFlow hT F hL₁ μ hF_lip hv_cd
    hc.measurable_velocity hs ht x).symm

end ContinuityFlowBridge

section SecondDerivContinuity

variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
private lemma iteratedDerivWithin_Icc_eq_of_subset
    {a b : ℝ} (hab : a < b) {T : ℝ} (hsub : Icc a b ⊆ Icc 0 T)
    {f : ℝ → E} (hf : ContDiffOn ℝ 2 f (Icc 0 T)) {r : ℝ} (hr : r ∈ Icc a b) :
    iteratedDerivWithin 2 f (Icc a b) r = iteratedDerivWithin 2 f (Icc 0 T) r := by
  have hT : 0 < T := lt_of_lt_of_le (lt_of_le_of_lt (hsub (left_mem_Icc.mpr hab.le)).1 hab)
    (hsub (right_mem_Icc.mpr hab.le)).2
  have huniq_ab : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have huniq_0T : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hf_diff : DifferentiableOn ℝ f (Icc 0 T) := hf.differentiableOn (by simp)
  have hf₁_diff : DifferentiableOn ℝ (derivWithin f (Icc 0 T)) (Icc 0 T) :=
    (hf.derivWithin huniq_0T (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableOn (by simp)
  have h1_eq : EqOn (derivWithin f (Icc a b)) (derivWithin f (Icc 0 T)) (Icc a b) := fun s hs ↦
    ((hf_diff s (hsub hs)).hasDerivWithinAt.mono hsub).derivWithin (huniq_ab s hs)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_one,
    derivWithin_congr h1_eq (h1_eq hr), iteratedDerivWithin_succ', iteratedDerivWithin_one]
  exact ((hf₁_diff r (hsub hr)).hasDerivWithinAt.mono hsub).derivWithin (huniq_ab r hr)

omit [FiniteDimensional ℝ E] in
private lemma iteratedDerivWithin_characteristicGlobalFlow_eq_fderivWithin
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (s : ℝ) (x : E) {r : ℝ} (hr : r ∈ Icc 0 T) :
    iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t x) (Icc 0 T) r =
      fderivWithin ℝ (Function.uncurry fun t z ↦ F t (μ t) z) (Icc 0 T ×ˢ univ)
        (r, characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s r x)
        (1, F r (μ r) (characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s r x)) := by
  let γ : ℝ → E := fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t x
  let G : ℝ × E → E := Function.uncurry fun t z ↦ F t (μ t) z
  have huniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hderiv_eq : EqOn (derivWithin γ (Icc 0 T)) (fun t ↦ G (t, γ t)) (Icc 0 T) := fun t ht ↦
    (characteristicGlobalFlow_hasDerivWithinAt hT.le F hL₁ μ hF_lip hv_cd s x ht).derivWithin
      (huniq t ht)
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_one,
    derivWithin_congr hderiv_eq (hderiv_eq hr)]
  have hG_diff : DifferentiableWithinAt ℝ G (Icc 0 T ×ˢ univ) (r, γ r) :=
    (hv_cd.differentiableOn (by simp)) (r, γ r) ⟨hr, trivial⟩
  have hpair_deriv : HasDerivWithinAt (fun t ↦ (t, γ t)) (1, G (r, γ r)) (Icc 0 T) r :=
    (hasDerivWithinAt_id r (Icc 0 T)).prodMk
      (characteristicGlobalFlow_hasDerivWithinAt hT.le F hL₁ μ hF_lip hv_cd s x hr)
  have hmaps : MapsTo (fun t ↦ (t, γ t)) (Icc 0 T) (Icc 0 T ×ˢ univ) := fun t ht ↦ ⟨ht, trivial⟩
  exact (hG_diff.hasFDerivWithinAt.comp_hasDerivWithinAt r hpair_deriv hmaps).derivWithin
    (huniq r hr)

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_iteratedDerivWithin_characteristicGlobalFlow
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (s : ℝ) :
    ContinuousOn (fun q : ℝ × E ↦
      iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t q.2) (Icc 0 T) q.1)
      (Icc 0 T ×ˢ univ) := by
  let G : ℝ × E → E := Function.uncurry fun t z ↦ F t (μ t) z
  let DF : ℝ × E → (ℝ × E) →L[ℝ] E := fderivWithin ℝ G (Icc 0 T ×ˢ univ)
  let flow : ℝ × E → ℝ × E :=
    fun q ↦ (q.1, characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s q.1 q.2)
  have hDF_cont : ContinuousOn DF (Icc 0 T ×ˢ univ) :=
    hv_cd.continuousOn_fderivWithin ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) le_rfl
  have hflow_cont : Continuous flow :=
    continuous_fst.prodMk ((characteristicGlobalFlow_continuous hT.le F hL₁ μ hF_lip hv_cd).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  have hmaps : MapsTo flow (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun q hq ↦ ⟨hq.1, trivial⟩
  have hrhs_cont : ContinuousOn (fun q : ℝ × E ↦ DF (flow q) (1, G (flow q))) (Icc 0 T ×ˢ univ) :=
    (hDF_cont.comp hflow_cont.continuousOn hmaps).clm_apply
      (continuousOn_const.prodMk (hv_cd.continuousOn.comp hflow_cont.continuousOn hmaps))
  refine hrhs_cont.congr fun q hq ↦ ?_
  exact iteratedDerivWithin_characteristicGlobalFlow_eq_fderivWithin hT F hL₁ μ hF_lip hv_cd
    s q.2 hq.1

omit [CompleteSpace E] [MeasurableSpace E] in
private lemma continuous_iSup_of_continuousOn_Icc_prod
    {a b : ℝ} (hab : a ≤ b) {h : ℝ → E → ℝ}
    (hh : ContinuousOn (Function.uncurry h) (Icc a b ×ˢ univ)) :
    Continuous fun y : E ↦ ⨆ r : Icc a b, h r y := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let K : Set (ℝ × E) := Icc a b ×ˢ closedBall y₀ 1
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall y₀ 1)
  have hhK : UniformContinuousOn (Function.uncurry h) K :=
    hKc.uniformContinuousOn_of_continuous (hh.mono (prod_mono subset_rfl (subset_univ _)))
  rw [Metric.uniformContinuousOn_iff] at hhK
  obtain ⟨δ, hδ, hδ_unif⟩ := hhK (ε / 2) (by linarith)
  refine ⟨min δ 1, lt_min hδ one_pos, fun y hy ↦ ?_⟩
  have hy_ball : y ∈ closedBall y₀ 1 := mem_closedBall.2 (hy.trans_le (min_le_right δ 1)).le
  have hy0_ball : y₀ ∈ closedBall y₀ 1 := mem_closedBall_self zero_le_one
  have hpt (r : Icc a b) : |h r y - h r y₀| < ε / 2 := by
    have hdist : dist ((r : ℝ), y) ((r : ℝ), y₀) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hy.trans_le (min_le_left δ 1)
    simpa only [Real.dist_eq, Function.uncurry_apply_pair] using
      hδ_unif (r, y) ⟨r.2, hy_ball⟩ (r, y₀) ⟨r.2, hy0_ball⟩ hdist
  have hcomp_I : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hne : Nonempty (Icc a b) := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  have hbdd (z : E) : BddAbove (range fun r : Icc a b ↦ h r z) := by
    have hcont_z : Continuous fun r : Icc a b ↦ h r z :=
      (hh.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun r hr ↦ ⟨hr, trivial⟩)).domRestrict
    exact (isCompact_range hcont_z).bddAbove
  have h_le₁ : (⨆ r : Icc a b, h r y) ≤ (⨆ r : Icc a b, h r y₀) + ε / 2 := by
    refine ciSup_le fun r ↦ ?_
    have h1 : h r y ≤ h r y₀ + ε / 2 := by linarith [(abs_lt.1 (hpt r)).2]
    exact h1.trans (add_le_add (le_ciSup (hbdd y₀) r) le_rfl)
  have h_le₂ : (⨆ r : Icc a b, h r y₀) ≤ (⨆ r : Icc a b, h r y) + ε / 2 := by
    refine ciSup_le fun r ↦ ?_
    have h1 : h r y₀ ≤ h r y + ε / 2 := by linarith [(abs_lt.1 (hpt r)).1]
    exact h1.trans (add_le_add (le_ciSup (hbdd y) r) le_rfl)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma continuous_iSup_sq_iteratedDerivWithin_characteristicGlobalFlow
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (μ : ℝ → TauCeti.WassersteinSpace 2 E)
    (hF_lip : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc 0 T) (s : ℝ) :
    Continuous fun y : E ↦
      ⨆ r : Icc a b, ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t y)
        (Icc a b) r‖ ^ 2 := by
  let h : ℝ → E → ℝ := fun r y ↦ ‖iteratedDerivWithin 2
    (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip hv_cd s t y) (Icc a b) r‖ ^ 2
  refine continuous_iSup_of_continuousOn_Icc_prod (h := h) hab.le ?_
  have hcont_0T := (continuousOn_iteratedDerivWithin_characteristicGlobalFlow
    hT F hL₁ μ hF_lip hv_cd s).mono (prod_mono hsub Subset.rfl)
  refine (hcont_0T.norm.pow 2).congr ?_
  rintro ⟨r, y⟩ ⟨hr, _⟩
  have hcd := characteristicGlobalFlow_contDiffOn hT F hL₁ μ hF_lip hv_cd s y
  simp only [h, Function.uncurry_apply_pair, Pi.pow_apply]
  rw [iteratedDerivWithin_Icc_eq_of_subset hab hsub hcd hr]

end SecondDerivContinuity

end GlobalCharacteristicFlow

section GlobalErrorBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_of_lipschitz (σ : TauCeti.WassersteinSpace 2 E) {f : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖) :
    MemLp f 2 ((σ : ProbabilityMeasure E) : Measure E) := by
  have hcont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
    calc dist (f y) (f x) = ‖f y - f x‖ := dist_eq_norm _ _
      _ ≤ L * ‖y - x‖ := hf y x
      _ ≤ L * (ε / (L + 1)) :=
          mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy.le) hL
      _ < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hmaj : MemLp (fun x : E ↦ ‖f 0‖ + L * ‖x‖) 2 ((σ : ProbabilityMeasure E) : Measure E) :=
    (memLp_const (‖f 0‖)).add ((σ.hasFiniteMoment.memLp_id.norm).const_mul L)
  refine hmaj.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ ‖f 0‖ + L * ‖x‖ := add_nonneg (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))
  simpa only [Real.norm_of_nonneg hnn] using
    (norm_le_insert' (f x) (f 0)).trans (add_le_add le_rfl (by simpa using hf x 0))

/-- **Iterative Euler global-error step (`eqn:w2-euler-global-iterative`, L581)**:
under the hypotheses of `thm:w2-euler-global-error`, for `0 < H` and `t_n + H ≤ T` (`t_n = nH`),
`W₂(μ_{(n+1)}, μ_{t_{n+1}}) ≤ (1 + H(L₁ + L₂)) W₂(μ_{(n)}, μ_{t_n}) + (H² / 2) M`. -/
theorem wasserstein_euler_iterative_step
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁)
    (htan : ∀ t ∈ Icc 0 T, ∀ ν : TauCeti.WassersteinSpace 2 E,
      MemWassersteinTangentSpace ((ν : ProbabilityMeasure E) : Measure E) (F t ν))
    (hF_lip₁ : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hF_lip₂ : ∀ t ∈ Icc 0 T, ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 E,
      (eLpNorm (fun x ↦ F t ν₁ x - F t ν₂ x) 2 ((ν₁ : ProbabilityMeasure E) : Measure E)).toReal ≤
        L₂ * dist ν₁ ν₂)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E}
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E))
      (fun t x ↦ F t (μ t) x) 0 T)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (hM_int : Integrable (fun x ↦ ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
        (Icc 0 T) r‖ ^ 2)
      ((μ 0 : ProbabilityMeasure E) : Measure E))
    {H : ℝ} (hH : 0 < H) (n : ℕ) (hn : ((n + 1 : ℕ) : ℝ) * H ≤ T) :
    let t_n : ℝ := (n : ℝ) * H
    let μ_n : TauCeti.WassersteinSpace 2 E := wassersteinEulerSeq F H (μ 0) n
    let M : ℝ := Real.sqrt (∫ x, ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2
      ∂((μ 0 : ProbabilityMeasure E) : Measure E))
    dist (wassersteinEulerSeq F H (μ 0) (n + 1)) (μ (((n + 1 : ℕ) : ℝ) * H)) ≤
      (1 + H * (L₁ + L₂)) * dist μ_n (μ t_n) + (H ^ 2 / 2) * M := by
  intro t_n μ_n M
  have ht_n_nn : 0 ≤ t_n := mul_nonneg (Nat.cast_nonneg n) hH.le
  have ht_n_add : t_n + H = ((n + 1 : ℕ) : ℝ) * H := by
    simp only [t_n, Nat.cast_add, Nat.cast_one]; ring
  have ht_n_mem : t_n ∈ Icc 0 T := ⟨ht_n_nn, by linarith⟩
  have ht_nH_le : t_n + H ≤ T := by linarith [ht_n_add]
  have hmem_n : MemLp (F t_n μ_n) 2 ((μ_n : ProbabilityMeasure E) : Measure E) :=
    (htan t_n ht_n_mem μ_n).memLp
  have hmem_tn_on_n : MemLp (F t_n (μ t_n)) 2 ((μ_n : ProbabilityMeasure E) : Measure E) :=
    memLp_of_lipschitz μ_n hL₁ (hF_lip₁ t_n ht_n_mem (μ t_n))
  have hmem_tn : MemLp (F t_n (μ t_n)) 2 ((μ t_n : ProbabilityMeasure E) : Measure E) :=
    memLp_of_lipschitz (μ t_n) hL₁ (hF_lip₁ t_n ht_n_mem (μ t_n))
  let B : TauCeti.WassersteinSpace 2 E := MeasureTheory.tangentPushforward μ_n (F t_n (μ t_n)) H
  let C : TauCeti.WassersteinSpace 2 E :=
    MeasureTheory.tangentPushforward (μ t_n) (F t_n (μ t_n)) H
  have htri : dist (wassersteinEulerSeq F H (μ 0) (n + 1)) (μ (t_n + H)) ≤
      dist (wassersteinEulerSeq F H (μ 0) (n + 1)) B + dist B C + dist C (μ (t_n + H)) := by
    calc dist (wassersteinEulerSeq F H (μ 0) (n + 1)) (μ (t_n + H))
        ≤ dist (wassersteinEulerSeq F H (μ 0) (n + 1)) B + dist B (μ (t_n + H)) :=
            dist_triangle _ _ _
      _ ≤ dist (wassersteinEulerSeq F H (μ 0) (n + 1)) B +
            (dist B C + dist C (μ (t_n + H))) :=
            add_le_add le_rfl (dist_triangle _ _ _)
      _ = dist (wassersteinEulerSeq F H (μ 0) (n + 1)) B + dist B C + dist C (μ (t_n + H)) :=
            (add_assoc _ _ _).symm
  -- Term (*): error from changing the vector field at μ_n to that at μ_{t_n}
  have hstar : dist (wassersteinEulerSeq F H (μ 0) (n + 1)) B ≤ (H * L₂) * dist μ_n (μ t_n) := by
    let Tmap : E → E := fun x ↦ x + H • F t_n μ_n x
    let Smap : E → E := fun x ↦ x + H • F t_n (μ t_n) x
    have hT_mem : MemLp Tmap 2 ((μ_n : ProbabilityMeasure E) : Measure E) :=
      μ_n.hasFiniteMoment.memLp_id.add (hmem_n.const_smul H)
    have hS_mem : MemLp Smap 2 ((μ_n : ProbabilityMeasure E) : Measure E) :=
      μ_n.hasFiniteMoment.memLp_id.add (hmem_tn_on_n.const_smul H)
    have hmap_n : ((wassersteinEulerSeq F H (μ 0) (n + 1) : ProbabilityMeasure E) : Measure E) =
        ((μ_n : ProbabilityMeasure E) : Measure E).map Tmap :=
      coe_wassersteinEulerSeq_succ F H (μ 0) n hmem_n
    have hmap_B : ((B : ProbabilityMeasure E) : Measure E) =
        ((μ_n : ProbabilityMeasure E) : Measure E).map Smap := by
      dsimp only [B]
      rw [MeasureTheory.tangentPushforward_of_memLp _ _ hmem_tn_on_n,
        MeasureTheory.coe_wassersteinPushforwardLinear]
    have hle := dist_map_le_toReal_eLpNorm_sub hT_mem hS_mem hmap_n hmap_B
    have hsub_eq : (fun x ↦ Tmap x - Smap x) = H • (fun x ↦ F t_n μ_n x - F t_n (μ t_n) x) := by
      ext x; simp only [Tmap, Smap, Pi.smul_apply, smul_sub]; abel
    rw [hsub_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg H), abs_of_pos hH] at hle
    exact hle.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hF_lip₂ t_n ht_n_mem μ_n (μ t_n)) hH.le)
  -- Term (†): spatial Lipschitz contraction of id + H • F(t_n, μ_{t_n})
  have hdag : dist B C ≤ (1 + H * L₁) * dist μ_n (μ t_n) := by
    let Smap : E → E := fun x ↦ x + H • F t_n (μ t_n) x
    let K : ℝ≥0 := ⟨1 + H * L₁, by positivity⟩
    have hK_lip : LipschitzWith K Smap := by
      refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      calc dist (Smap x₁) (Smap x₂)
          = ‖(x₁ - x₂) + H • (F t_n (μ t_n) x₁ - F t_n (μ t_n) x₂)‖ := by
            rw [dist_eq_norm]; dsimp only [Smap]; simp only [smul_sub]; abel_nf
        _ ≤ ‖x₁ - x₂‖ + ‖H • (F t_n (μ t_n) x₁ - F t_n (μ t_n) x₂)‖ := norm_add_le _ _
        _ = ‖x₁ - x₂‖ + H * ‖F t_n (μ t_n) x₁ - F t_n (μ t_n) x₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg hH.le]
        _ ≤ ‖x₁ - x₂‖ + H * (L₁ * ‖x₁ - x₂‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (hF_lip₁ t_n ht_n_mem (μ t_n) x₁ x₂) hH.le)
        _ = (K : ℝ) * dist x₁ x₂ := by
            have hK : (K : ℝ) = 1 + H * L₁ := rfl
            rw [dist_eq_norm, hK]; ring
    have hmap_B : ((B : ProbabilityMeasure E) : Measure E) =
        ((μ_n : ProbabilityMeasure E) : Measure E).map Smap := by
      dsimp only [B]
      rw [MeasureTheory.tangentPushforward_of_memLp _ _ hmem_tn_on_n,
        MeasureTheory.coe_wassersteinPushforwardLinear]
    have hmap_C : ((C : ProbabilityMeasure E) : Measure E) =
        ((μ t_n : ProbabilityMeasure E) : Measure E).map Smap := by
      dsimp only [C]
      rw [MeasureTheory.tangentPushforward_of_memLp _ _ hmem_tn,
        MeasureTheory.coe_wassersteinPushforwardLinear]
    exact dist_map_le_lipschitz_mul hK_lip.continuous.measurable hK_lip hmap_B hmap_C
  -- Term (‡): second-order local truncation error via global characteristic flow
  have hddag : dist C (μ (t_n + H)) ≤ (H ^ 2 / 2) * M := by
    let γ : E → ℝ → E :=
      fun y s ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd t_n s y
    have hsub_tH : Icc t_n (t_n + H) ⊆ Icc 0 T := Icc_subset_Icc ht_n_nn ht_nH_le
    have hv_loc := isLocalCaratheodoryField_of_contDiffOn_lip F μ hF_lip₁ hv_cd
      hc.measurable_velocity
    let M₂_loc : E → ℝ := fun y ↦
      ⨆ r : Icc t_n (t_n + H), ‖iteratedDerivWithin 2 (γ y) (Icc t_n (t_n + H)) r‖ ^ 2
    let M₂_glob : E → ℝ := fun x ↦ ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2
    have hM₂_loc_cont : Continuous M₂_loc :=
      continuous_iSup_sq_iteratedDerivWithin_characteristicGlobalFlow
        hT F hL₁ μ hF_lip₁ hv_cd (by linarith) hsub_tH t_n
    let φ : E → E := characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t_n
    have hφ_cont : Continuous φ :=
      (characteristicGlobalFlow_continuous hT.le F hL₁ μ hF_lip₁ hv_cd).comp
        ((continuous_const.prodMk continuous_const).prodMk continuous_id)
    have hmap_tn : ((μ t_n : ProbabilityMeasure E) : Measure E) =
        ((μ 0 : ProbabilityMeasure E) : Measure E).map φ :=
      eq_map_characteristicGlobalFlow hT F hL₁ μ hF_lip₁ hv_cd hμ hc ⟨le_rfl, hT⟩ ht_n_mem
    have hcomp_eq (x : E) : M₂_loc (φ x) =
        ⨆ r : Icc t_n (t_n + H), ‖iteratedDerivWithin 2
          (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
          (Icc 0 T) r‖ ^ 2 := by
      refine iSup_congr fun r ↦ ?_
      have hγ_eq : γ (φ x) =
          fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x := by
        ext t; exact characteristicGlobalFlow_trans hT.le F hL₁ μ hF_lip₁ hv_cd 0 t_n t x
      rw [hγ_eq]
      rw [iteratedDerivWithin_Icc_eq_of_subset (by linarith) hsub_tH
        (characteristicGlobalFlow_contDiffOn hT F hL₁ μ hF_lip₁ hv_cd 0 x) r.2]
    have hcomp_le (x : E) : M₂_loc (φ x) ≤ M₂_glob x := by
      rw [hcomp_eq x]
      have hcomp_I : CompactSpace (Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
      have hne_sub : Nonempty (Icc t_n (t_n + H)) := ⟨⟨t_n, left_mem_Icc.mpr (by linarith)⟩⟩
      have hcont_0T : Continuous fun r : Icc 0 T ↦ ‖iteratedDerivWithin 2
          (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
          (Icc 0 T) r‖ ^ 2 := by
        have hcd := characteristicGlobalFlow_contDiffOn hT F hL₁ μ hF_lip₁ hv_cd 0 x
        have hcont_d2 : ContinuousOn (iteratedDerivWithin 2
            (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T))
            (Icc 0 T) :=
          ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2)
            (uniqueDiffOn_Icc hT)).1 hcd).1 2 le_rfl
        exact (hcont_d2.domRestrict.norm).pow 2
      have hbdd : BddAbove (range fun r : Icc 0 T ↦ ‖iteratedDerivWithin 2
          (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
          (Icc 0 T) r‖ ^ 2) := (isCompact_range hcont_0T).bddAbove
      exact ciSup_le fun r ↦ le_ciSup hbdd ⟨r.1, hsub_tH r.2⟩
    have hcomp_nn (x : E) : 0 ≤ M₂_loc (φ x) := by
      have hcomp_I : CompactSpace (Icc t_n (t_n + H)) :=
        isCompact_iff_compactSpace.mp isCompact_Icc
      have hcd := characteristicGlobalFlow_contDiffOn hT F hL₁ μ hF_lip₁ hv_cd t_n (φ x)
      have hcont_sub : Continuous fun r : Icc t_n (t_n + H) ↦
          ‖iteratedDerivWithin 2 (γ (φ x)) (Icc t_n (t_n + H)) r‖ ^ 2 := by
        have hcd_sub := hcd.mono hsub_tH
        have hcont_d2 := ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n := 2)
          (uniqueDiffOn_Icc (by linarith))).1 hcd_sub).1 2 le_rfl
        exact (hcont_d2.domRestrict.norm).pow 2
      have hbdd : BddAbove (range fun r : Icc t_n (t_n + H) ↦
          ‖iteratedDerivWithin 2 (γ (φ x)) (Icc t_n (t_n + H)) r‖ ^ 2) :=
        (isCompact_range hcont_sub).bddAbove
      exact (sq_nonneg _).trans (le_ciSup hbdd ⟨t_n, left_mem_Icc.mpr (by linarith)⟩)
    have hcomp_int : Integrable (fun x ↦ M₂_loc (φ x))
        ((μ 0 : ProbabilityMeasure E) : Measure E) := by
      refine hM_int.mono' (hM₂_loc_cont.comp hφ_cont).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hcomp_nn x)]
      exact hcomp_le x
    have hM₂_int : Integrable M₂_loc ((μ t_n : ProbabilityMeasure E) : Measure E) := by
      rw [hmap_tn]
      exact (integrable_map_measure hM₂_loc_cont.aestronglyMeasurable
        hφ_cont.measurable.aemeasurable).2 hcomp_int
    have hlte := (wasserstein_euler_lte_second_order_of_isLocalCaratheodoryField hμ hc hv_loc
      ht_n_mem hH ht_nH_le (ae_of_all _ fun y ↦
        characteristicGlobalFlow_self hT.le F hL₁ μ hF_lip₁ hv_cd t_n y)
      (ae_of_all _ fun y s hs ↦
        (characteristicGlobalFlow_hasDerivWithinAt hT.le F hL₁ μ hF_lip₁ hv_cd t_n y
          (hsub_tH hs)).mono hsub_tH)
      (ae_of_all _ fun y ↦
        (characteristicGlobalFlow_contDiffOn hT F hL₁ μ hF_lip₁ hv_cd t_n y).mono hsub_tH)
      hM₂_int).2
    have hint_le : ∫ y, M₂_loc y ∂((μ t_n : ProbabilityMeasure E) : Measure E) ≤
        ∫ x, M₂_glob x ∂((μ 0 : ProbabilityMeasure E) : Measure E) := by
      rw [hmap_tn, integral_map hφ_cont.measurable.aemeasurable hM₂_loc_cont.aestronglyMeasurable]
      exact integral_mono hcomp_int hM_int hcomp_le
    rw [dist_comm]
    exact hlte.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_le) (by positivity))
  calc dist (wassersteinEulerSeq F H (μ 0) (n + 1)) (μ (((n + 1 : ℕ) : ℝ) * H))
      = dist (wassersteinEulerSeq F H (μ 0) (n + 1)) (μ (t_n + H)) := by rw [ht_n_add]
    _ ≤ dist (wassersteinEulerSeq F H (μ 0) (n + 1)) B + dist B C + dist C (μ (t_n + H)) := htri
    _ ≤ (H * L₂) * dist μ_n (μ t_n) + (1 + H * L₁) * dist μ_n (μ t_n) + (H ^ 2 / 2) * M :=
        add_le_add (add_le_add hstar hdag) hddag
    _ = (1 + H * (L₁ + L₂)) * dist μ_n (μ t_n) + (H ^ 2 / 2) * M := by ring

/-- **Counterexample to `thm:w2-euler-global-error` (`L₁ + L₂ = 0`, L456–484)**:
for `E = ℝ`, `T = 1`, `H = 1`, `n = 1`, `L₁ = L₂ = 0`, `F(t, ν)(x) = t`, and
`μ_t = δ_{t²/2}`, ALL standing hypotheses of `thm:w2-euler-global-error` hold (with `M = 1`),
yet `2 * (L₁ + L₂) = 0` (the L481 denominator vanishes) and `¬ (0 < H * (L₁ + L₂))` (the L621
positivity condition fails), while `W₂(μ_{(1)}, μ_1) = 1/2 > 0`. -/
theorem w2_euler_global_error_zero_lip_counterexample :
    let T : ℝ := 1
    let H : ℝ := 1
    let L₁ : ℝ := 0
    let L₂ : ℝ := 0
    let F : ℝ → TauCeti.WassersteinSpace 2 ℝ → ℝ → ℝ := fun t _ _ ↦ t
    let μ : ℝ → TauCeti.WassersteinSpace 2 ℝ :=
      fun t ↦ TauCeti.WassersteinSpace.mk (diracProba (t ^ 2 / 2))
        (TauCeti.hasFiniteMoment_dirac 2 (t ^ 2 / 2))
    ∃ (hT : 0 < T) (hL₁ : 0 ≤ L₁)
      (hF_lip₁ : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
      (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ)),
      0 ≤ L₂ ∧
      (∀ t ∈ Icc 0 T, ∀ ν : TauCeti.WassersteinSpace 2 ℝ,
        MemWassersteinTangentSpace ((ν : ProbabilityMeasure ℝ) : Measure ℝ) (F t ν)) ∧
      (∀ t ∈ Icc 0 T, ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 ℝ,
        (eLpNorm (fun x ↦ F t ν₁ x - F t ν₂ x) 2
          ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)).toReal ≤ L₂ * dist ν₁ ν₂) ∧
      AbsolutelyContinuousOnInterval μ 0 T ∧
      TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure ℝ) : Measure ℝ))
        (fun t x ↦ F t (μ t) x) 0 T ∧
      Integrable (fun x ↦ ⨆ r : Icc 0 T,
        ‖iteratedDerivWithin 2
          (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
          (Icc 0 T) r‖ ^ 2)
        ((μ 0 : ProbabilityMeasure ℝ) : Measure ℝ) ∧
      let M : ℝ := Real.sqrt (∫ x, ⨆ r : Icc 0 T,
        ‖iteratedDerivWithin 2
          (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2
        ∂((μ 0 : ProbabilityMeasure ℝ) : Measure ℝ))
      0 < H ∧ ((1 : ℕ) : ℝ) * H ≤ T ∧ M = 1 ∧
      2 * (L₁ + L₂) = 0 ∧ ¬ (0 < H * (L₁ + L₂)) ∧
      dist (wassersteinEulerSeq F H (μ 0) 1) (μ ((1 : ℕ) * H)) = (1 : ℝ) / 2 ∧
      (0 : ℝ) < dist (wassersteinEulerSeq F H (μ 0) 1) (μ ((1 : ℕ) * H)) := by
  intro T H L₁ L₂ F μ
  have hT : 0 < T := zero_lt_one
  have hL₁ : 0 ≤ L₁ := le_rfl
  have hL₂ : 0 ≤ L₂ := le_rfl
  have htan : ∀ t ∈ Icc 0 T, ∀ ν : TauCeti.WassersteinSpace 2 ℝ,
      MemWassersteinTangentSpace ((ν : ProbabilityMeasure ℝ) : Measure ℝ) (F t ν) :=
    fun t _ ν ↦ MeasureTheory.memWassersteinTangentSpace_const _ t
  have hF_lip₁ : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖ := by
    intro t _ ν x₁ x₂; simp [F, L₁]
  have hF_lip₂ : ∀ t ∈ Icc 0 T, ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 ℝ,
      (eLpNorm (fun x ↦ F t ν₁ x - F t ν₂ x) 2
        ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)).toReal ≤ L₂ * dist ν₁ ν₂ := by
    intro t _ ν₁ ν₂; simp [F, L₂]
  have hdirac_coe (x : ℝ) :
      ((diracProba x : ProbabilityMeasure ℝ) : Measure ℝ) = Measure.dirac x :=
    Measure.ext fun s hs ↦ by
      rw [MeasureTheory.diracProba_toMeasure_apply' x hs, Measure.dirac_apply' x hs]
  have hdist_dirac (a b : ℝ) :
      dist (TauCeti.WassersteinSpace.mk (diracProba a)
        (TauCeti.hasFiniteMoment_dirac 2 a))
        (TauCeti.WassersteinSpace.mk (diracProba b)
          (TauCeti.hasFiniteMoment_dirac 2 b)) = |a - b| := by
    rw [TauCeti.WassersteinSpace.dist_def]
    have ha : ((TauCeti.WassersteinSpace.mk (diracProba a)
        (TauCeti.hasFiniteMoment_dirac 2 a) : ProbabilityMeasure ℝ) : Measure ℝ) =
        Measure.dirac a :=
      (congrArg ProbabilityMeasure.toMeasure
        (TauCeti.WassersteinSpace.coe_mk (diracProba a) _)).trans (hdirac_coe a)
    have hb : ((TauCeti.WassersteinSpace.mk (diracProba b)
        (TauCeti.hasFiniteMoment_dirac 2 b) : ProbabilityMeasure ℝ) : Measure ℝ) =
        Measure.dirac b :=
      (congrArg ProbabilityMeasure.toMeasure
        (TauCeti.WassersteinSpace.coe_mk (diracProba b) _)).trans (hdirac_coe b)
    calc (TauCeti.wassersteinEDist 2
            ((TauCeti.WassersteinSpace.mk (diracProba a)
              (TauCeti.hasFiniteMoment_dirac 2 a) : ProbabilityMeasure ℝ) : Measure ℝ)
            ((TauCeti.WassersteinSpace.mk (diracProba b)
              (TauCeti.hasFiniteMoment_dirac 2 b) : ProbabilityMeasure ℝ) : Measure ℝ)).toReal
        = (TauCeti.wassersteinEDist 2 (Measure.dirac a) (Measure.dirac b)).toReal := by
            congr 2
      _ = |a - b| := by
            rw [TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, Real.dist_eq,
              ENNReal.toReal_ofReal (abs_nonneg _)]
  have hμ : AbsolutelyContinuousOnInterval μ 0 T := by
    have hγ_cd : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ 2 / 2) (uIcc 0 T) :=
      ((contDiff_id.pow 2).div_const 2).contDiffOn
    have hγ_ac : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t ^ 2 / 2) 0 T :=
      hγ_cd.absolutelyContinuousOnInterval
    have hdirac_lip : LipschitzWith 1 (fun x : ℝ ↦
        TauCeti.WassersteinSpace.mk (diracProba x)
          (TauCeti.hasFiniteMoment_dirac 2 x)) :=
      LipschitzWith.of_dist_le_mul fun a b ↦
        (hdist_dirac a b).trans_le (by rw [NNReal.coe_one, one_mul, Real.dist_eq])
    exact hdirac_lip.comp_absolutelyContinuousOnInterval hγ_ac
  have hc : TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure ℝ) : Measure ℝ))
      (fun t x ↦ F t (μ t) x) 0 T := by
    have hcoe : (fun t ↦ ((μ t : ProbabilityMeasure ℝ) : Measure ℝ)) =
        fun t ↦ Measure.dirac (t ^ 2 / 2) := by
      funext t
      exact (congrArg ProbabilityMeasure.toMeasure
        (TauCeti.WassersteinSpace.coe_mk (diracProba (t ^ 2 / 2)) _)).trans
        (hdirac_coe (t ^ 2 / 2))
    rw [hcoe]
    refine TauCeti.isContinuityEquation_dirac ((continuous_id.pow 2).div_const 2).measurable
      (((contDiff_id.pow 2).div_const 2).contDiffOn.absolutelyContinuousOnInterval)
      continuous_fst.measurable (.of_forall fun t _ ↦ ?_)
    simpa [F, mul_comm] using (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
  have hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ) := by
    have heq : (Function.uncurry fun t x ↦ F t (μ t) x) = Prod.fst := rfl
    rw [heq]
    exact contDiff_fst.contDiffOn
  have hflow_on_Icc (x : ℝ) :
      EqOn (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
        (fun t ↦ x + t ^ 2 / 2) (Icc 0 T) := by
    have hη := eqOn_characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd subset_rfl
      ⟨le_rfl, hT.le⟩ (η := fun t : ℝ ↦ x + t ^ 2 / 2)
      ((continuous_const.add ((continuous_id.pow 2).div_const 2)).continuousOn)
      (fun r _ ↦ ?_)
    · intro t ht
      have h0 : x + (0 : ℝ) ^ 2 / 2 = x := by norm_num
      have h1 := (hη ht).symm
      rwa [h0] at h1
    · have hd : HasDerivAt (fun s : ℝ ↦ x + s ^ 2 / 2) r r :=
        (((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)).const_add x
      exact hd.hasDerivWithinAt
  have hd2_eq (x : ℝ) {r : ℝ} (hr : r ∈ Icc 0 T) :
      iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r = 1 := by
    rw [iteratedDerivWithin_congr (hflow_on_Icc x) hr]
    have h1 : EqOn (derivWithin (fun t : ℝ ↦ x + t ^ 2 / 2) (Icc 0 T)) id (Icc 0 T) := by
      intro s hs
      have hd : HasDerivAt (fun u : ℝ ↦ x + u ^ 2 / 2) s s :=
        (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)).const_add x
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT s hs)
    rw [iteratedDerivWithin_succ', iteratedDerivWithin_one, derivWithin_congr h1 (h1 hr)]
    exact (hasDerivAt_id r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT r hr)
  have hsup_eq (x : ℝ) :
      (⨆ r : Icc 0 T, ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2) =
        1 := by
    have heq : (fun r : Icc 0 T ↦ ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2) =
        fun _ ↦ (1 : ℝ) := by
      ext r; rw [hd2_eq x r.2]; norm_num
    have hne : Nonempty (Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT.le⟩⟩
    rw [heq, ciSup_const]
  have hM_int : Integrable (fun x ↦ ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
        (Icc 0 T) r‖ ^ 2)
      ((μ 0 : ProbabilityMeasure ℝ) : Measure ℝ) := by
    simp_rw [hsup_eq]
    exact integrable_const _
  refine ⟨hT, hL₁, hF_lip₁, hv_cd, hL₂, htan, hF_lip₂, hμ, hc, hM_int, ?_⟩
  have hM_val : Real.sqrt (∫ x, ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2
      ∂((μ 0 : ProbabilityMeasure ℝ) : Measure ℝ)) = 1 := by
    simp_rw [hsup_eq]
    simp
  have hseq1 : wassersteinEulerSeq F H (μ 0) 1 = μ 0 := by
    apply TauCeti.WassersteinSpace.ext
    apply ProbabilityMeasure.toMeasure_injective
    have hmem0 : MemLp (F ((0 : ℕ) * H) (wassersteinEulerSeq F H (μ 0) 0)) 2
        ((wassersteinEulerSeq F H (μ 0) 0 : ProbabilityMeasure ℝ) : Measure ℝ) := by
      simpa using (htan 0 ⟨le_rfl, hT.le⟩ (μ 0)).memLp
    rw [coe_wassersteinEulerSeq_succ F H (μ 0) 0 hmem0]
    simp [F]
  have hdist_val : dist (wassersteinEulerSeq F H (μ 0) 1) (μ ((1 : ℕ) * H)) = (1 : ℝ) / 2 := by
    rw [hseq1]
    exact (hdist_dirac ((0 : ℝ) ^ 2 / 2) ((((1 : ℕ) : ℝ) * H) ^ 2 / 2)).trans (by norm_num [H])
  refine ⟨zero_lt_one, by norm_num [T, H], hM_val, by norm_num [L₁, L₂],
    by norm_num [H, L₁, L₂], hdist_val, ?_⟩
  rw [hdist_val]
  norm_num

private lemma discrete_gronwall_of_pos {a : ℕ → ℝ} {α β : ℝ}
    (ha₀ : a 0 = 0) (hα : 0 < α) (hβ : 0 ≤ β) (N : ℕ)
    (hstep : ∀ k : ℕ, k < N → a (k + 1) ≤ (1 + α) * a k + β) :
    a N ≤ (β / α) * (Real.exp ((N : ℝ) * α) - 1) := by
  have haux : ∀ n ≤ N, a n ≤ (β / α) * (Real.exp ((n : ℝ) * α) - 1) := by
    intro n hn
    induction n with
    | zero => simp [ha₀]
    | succ k ih =>
        have hkN : k < N := hn
        have hk_le : k ≤ N := hkN.le
        have hstep_k := hstep k hkN
        have hih := ih hk_le
        have h1α_nn : 0 ≤ 1 + α := by linarith
        have hexp_ge : 1 ≤ Real.exp ((k : ℝ) * α) :=
          Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hα.le)
        calc a (k + 1) ≤ (1 + α) * a k + β := hstep_k
          _ ≤ (1 + α) * ((β / α) * (Real.exp ((k : ℝ) * α) - 1)) + β :=
              add_le_add (mul_le_mul_of_nonneg_left hih h1α_nn) le_rfl
          _ = (1 + α) * (β / α) * Real.exp ((k : ℝ) * α) - β / α := by
              field_simp [hα.ne']; ring
          _ ≤ Real.exp α * (β / α) * Real.exp ((k : ℝ) * α) - β / α := by
              have hle : (1 + α) * (β / α) * Real.exp ((k : ℝ) * α) ≤
                  Real.exp α * (β / α) * Real.exp ((k : ℝ) * α) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp α])
                    (div_nonneg hβ hα.le))
                  (Real.exp_pos _).le
              linarith
          _ = (β / α) * (Real.exp (((k + 1 : ℕ) : ℝ) * α) - 1) := by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm ((k : ℝ) * α) α,
                Real.exp_add]
              ring
  exact haux N le_rfl

private lemma discrete_gronwall_of_zero {a : ℕ → ℝ} {β : ℝ} (ha₀ : a 0 = 0) (N : ℕ)
    (hstep : ∀ k : ℕ, k < N → a (k + 1) ≤ a k + β) :
    a N ≤ (N : ℝ) * β := by
  have haux : ∀ n ≤ N, a n ≤ (n : ℝ) * β := by
    intro n hn
    induction n with
    | zero => simp [ha₀]
    | succ k ih =>
        have hkN : k < N := hn
        have hk_le : k ≤ N := hkN.le
        calc a (k + 1) ≤ a k + β := hstep k hkN
          _ ≤ (k : ℝ) * β + β := add_le_add (ih hk_le) le_rfl
          _ = ((k + 1 : ℕ) : ℝ) * β := by
              rw [Nat.cast_add, Nat.cast_one]; ring
  exact haux N le_rfl

/-- **Repaired Global Wasserstein Euler Error (`thm:w2-euler-global-error`, L456–484) for
`0 < L₁ + L₂`**: gives the exponential Grönwall bound
`W₂(μ_{(n)}, μ_{t_n}) ≤ (H * M / (2 * (L₁ + L₂))) * (exp (n * H * (L₁ + L₂)) - 1)` for all
`n` with `n * H ≤ T`. -/
theorem w2_euler_global_error_of_pos
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL_pos : 0 < L₁ + L₂)
    (htan : ∀ t ∈ Icc 0 T, ∀ ν : TauCeti.WassersteinSpace 2 E,
      MemWassersteinTangentSpace ((ν : ProbabilityMeasure E) : Measure E) (F t ν))
    (hF_lip₁ : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hF_lip₂ : ∀ t ∈ Icc 0 T, ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 E,
      (eLpNorm (fun x ↦ F t ν₁ x - F t ν₂ x) 2 ((ν₁ : ProbabilityMeasure E) : Measure E)).toReal ≤
        L₂ * dist ν₁ ν₂)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E}
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E))
      (fun t x ↦ F t (μ t) x) 0 T)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (hM_int : Integrable (fun x ↦ ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
        (Icc 0 T) r‖ ^ 2)
      ((μ 0 : ProbabilityMeasure E) : Measure E))
    {H : ℝ} (hH : 0 < H) (n : ℕ) (hn : (n : ℝ) * H ≤ T) :
    let M : ℝ := Real.sqrt (∫ x, ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2
      ∂((μ 0 : ProbabilityMeasure E) : Measure E))
    dist (wassersteinEulerSeq F H (μ 0) n) (μ ((n : ℝ) * H)) ≤
      (H * M / (2 * (L₁ + L₂))) * (Real.exp ((n : ℝ) * H * (L₁ + L₂)) - 1) := by
  intro M
  let a : ℕ → ℝ := fun k ↦ dist (wassersteinEulerSeq F H (μ 0) k) (μ ((k : ℝ) * H))
  have ha₀ : a 0 = 0 := by simp [a]
  have hstep : ∀ k : ℕ, k < n →
      a (k + 1) ≤ (1 + H * (L₁ + L₂)) * a k + (H ^ 2 / 2) * M := by
    intro k hk
    have hkT : ((k + 1 : ℕ) : ℝ) * H ≤ T := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      exact (mul_le_mul_of_nonneg_right hk1_le hH.le).trans hn
    exact wasserstein_euler_iterative_step hT F hL₁ htan hF_lip₁ hF_lip₂ hμ hc hv_cd hM_int
      hH k hkT
  have hgron := discrete_gronwall_of_pos ha₀ (mul_pos hH hL_pos) (by positivity) n hstep
  refine hgron.trans_eq ?_
  have hrw₁ : (H ^ 2 / 2 * M) / (H * (L₁ + L₂)) = H * M / (2 * (L₁ + L₂)) := by
    field_simp [hH.ne', hL_pos.ne']
  have hrw₂ : (n : ℝ) * (H * (L₁ + L₂)) = (n : ℝ) * H * (L₁ + L₂) := by ring
  rw [hrw₁, hrw₂]

/-- **Repaired Global Wasserstein Euler Error (`thm:w2-euler-global-error`, L456–484) for
`L₁ + L₂ = 0`**: gives the sharp linear-in-`n` bound `n * H² * M / 2`. -/
theorem w2_euler_global_error_of_lip_eq_zero
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL_zero : L₁ + L₂ = 0)
    (htan : ∀ t ∈ Icc 0 T, ∀ ν : TauCeti.WassersteinSpace 2 E,
      MemWassersteinTangentSpace ((ν : ProbabilityMeasure E) : Measure E) (F t ν))
    (hF_lip₁ : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hF_lip₂ : ∀ t ∈ Icc 0 T, ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 E,
      (eLpNorm (fun x ↦ F t ν₁ x - F t ν₂ x) 2 ((ν₁ : ProbabilityMeasure E) : Measure E)).toReal ≤
        L₂ * dist ν₁ ν₂)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E}
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E))
      (fun t x ↦ F t (μ t) x) 0 T)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (hM_int : Integrable (fun x ↦ ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
        (Icc 0 T) r‖ ^ 2)
      ((μ 0 : ProbabilityMeasure E) : Measure E))
    {H : ℝ} (hH : 0 < H) (n : ℕ) (hn : (n : ℝ) * H ≤ T) :
    let M : ℝ := Real.sqrt (∫ x, ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2
      ∂((μ 0 : ProbabilityMeasure E) : Measure E))
    dist (wassersteinEulerSeq F H (μ 0) n) (μ ((n : ℝ) * H)) ≤ (n : ℝ) * H ^ 2 * M / 2 := by
  intro M
  let a : ℕ → ℝ := fun k ↦ dist (wassersteinEulerSeq F H (μ 0) k) (μ ((k : ℝ) * H))
  have ha₀ : a 0 = 0 := by simp [a]
  have hstep : ∀ k : ℕ, k < n → a (k + 1) ≤ a k + (H ^ 2 / 2) * M := by
    intro k hk
    have hkT : ((k + 1 : ℕ) : ℝ) * H ≤ T := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      exact (mul_le_mul_of_nonneg_right hk1_le hH.le).trans hn
    have h1 := wasserstein_euler_iterative_step hT F hL₁ htan hF_lip₁ hF_lip₂ hμ hc hv_cd
      hM_int hH k hkT
    simpa only [hL_zero, mul_zero, add_zero, one_mul] using h1
  refine (discrete_gronwall_of_zero ha₀ n hstep).trans_eq ?_
  ring

/-- **Unified Repaired Global Wasserstein Euler Error (`thm:w2-euler-global-error`, L456–484)**:
handles all `L₁, L₂ ≥ 0` (together with `characteristicGlobalFlow_exists_unique` for `C²`
characteristic curves), establishing the sharp `L₁ + L₂ = 0` linear bound `(n * H² * M / 2)` and
the `L₁ + L₂ > 0` exponential Grönwall bound `(H * M / (2 * (L₁ + L₂))) * (exp(nH(L₁ + L₂)) - 1)`.
-/
theorem w2_euler_global_error
    {T : ℝ} (hT : 0 < T) (F : ℝ → TauCeti.WassersteinSpace 2 E → E → E)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (htan : ∀ t ∈ Icc 0 T, ∀ ν : TauCeti.WassersteinSpace 2 E,
      MemWassersteinTangentSpace ((ν : ProbabilityMeasure E) : Measure E) (F t ν))
    (hF_lip₁ : ∀ t ∈ Icc 0 T, ∀ ν, ∀ x₁ x₂, ‖F t ν x₁ - F t ν x₂‖ ≤ L₁ * ‖x₁ - x₂‖)
    (hF_lip₂ : ∀ t ∈ Icc 0 T, ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 2 E,
      (eLpNorm (fun x ↦ F t ν₁ x - F t ν₂ x) 2 ((ν₁ : ProbabilityMeasure E) : Measure E)).toReal ≤
        L₂ * dist ν₁ ν₂)
    {μ : ℝ → TauCeti.WassersteinSpace 2 E}
    (hμ : AbsolutelyContinuousOnInterval μ 0 T)
    (hc : TauCeti.IsContinuityEquation (fun t ↦ ((μ t : ProbabilityMeasure E) : Measure E))
      (fun t x ↦ F t (μ t) x) 0 T)
    (hv_cd : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ F t (μ t) x) (Icc 0 T ×ˢ univ))
    (hM_int : Integrable (fun x ↦ ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x)
        (Icc 0 T) r‖ ^ 2)
      ((μ 0 : ProbabilityMeasure E) : Measure E))
    {H : ℝ} (hH : 0 < H) (n : ℕ) (hn : (n : ℝ) * H ≤ T) :
    let M : ℝ := Real.sqrt (∫ x, ⨆ r : Icc 0 T,
      ‖iteratedDerivWithin 2
        (fun t ↦ characteristicGlobalFlow hT.le F hL₁ μ hF_lip₁ hv_cd 0 t x) (Icc 0 T) r‖ ^ 2
      ∂((μ 0 : ProbabilityMeasure E) : Measure E))
    dist (wassersteinEulerSeq F H (μ 0) n) (μ ((n : ℝ) * H)) ≤
      if L₁ + L₂ = 0 then (n : ℝ) * H ^ 2 * M / 2
      else (H * M / (2 * (L₁ + L₂))) * (Real.exp ((n : ℝ) * H * (L₁ + L₂)) - 1) := by
  intro M
  by_cases hL0 : L₁ + L₂ = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hL0 h]
    exact w2_euler_global_error_of_lip_eq_zero hT F hL₁ hL0 htan hF_lip₁ hF_lip₂ hμ hc hv_cd
      hM_int hH n hn
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL0]
    have hL_pos : 0 < L₁ + L₂ := lt_of_le_of_ne (add_nonneg hL₁ hL₂) (Ne.symm hL0)
    exact w2_euler_global_error_of_pos hT F hL₁ hL_pos htan hF_lip₁ hF_lip₂ hμ hc hv_cd
      hM_int hH n hn

end GlobalErrorBound

end Papers.arxiv_2408_01857
