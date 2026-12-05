module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueke Pu, Wenli Zhou, Dongfen Bian, "Linear
   stability analysis of the Couette flow for the 2D Euler-Poisson system", arXiv:2401.17102,
   https://arxiv.org/abs/2401.17102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.17102/README.md.
-/

public import Papers.arxiv_2401_17102.SymmODE
public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Parametric $C^2$ Regularity for Dyson Series, Duhamel Integrals, and Euler–Poisson Generators

This module develops global $C^2$ parametric regularity on $\mathbb{R} \times \mathbb{R}$ for
time-ordered Dyson series, two-parameter linear propagators, and Duhamel variation-of-constants
integrals, and specializes the theory to the linearized ion and electron Couette–Poisson systems
for nonzero horizontal modes $k \neq 0$.

## Main declarations

* `Papers.«arxiv-2401.17102».hasFDerivAt_of_partials`,
  `Papers.«arxiv-2401.17102».contDiff_one_of_partials`,
  `Papers.«arxiv-2401.17102».contDiff_succ_of_partials`:
  coordinate partial-derivative criteria for $C^1$ and $C^{n+1}$ regularity on $\mathbb{R}^2$.
* `Papers.«arxiv-2401.17102».contDiff_nat_parametric_intervalIntegral`,
  `Papers.«arxiv-2401.17102».contDiff_two_parametric_intervalIntegral`:
  joint $(t, \xi)$ $C^n$ and $C^2$ regularity of parametric interval integrals
  $(t, \xi) \mapsto \int_0^t G(s, \xi)\,ds$.
* `Papers.«arxiv-2401.17102».hasDerivAt_parametric_dysonSeriesLeft_snd`,
  `Papers.«arxiv-2401.17102».contDiff_one_parametric_dysonSeriesLeft`,
  `Papers.«arxiv-2401.17102».contDiff_one_parametric_dysonSeries`,
  `Papers.«arxiv-2401.17102».contDiff_two_parametric_dysonSeriesLeft`,
  `Papers.«arxiv-2401.17102».contDiff_two_parametric_dysonSeries`,
  `Papers.«arxiv-2401.17102».contDiff_two_symmPropagator_right`,
  `Papers.«arxiv-2401.17102».contDiff_two_symmDuhamel`:
  exact Duhamel $\xi$-derivative identity and joint $C^2$ $(t, \xi)$-regularity for Dyson series,
  propagators, and inhomogeneous linear Duhamel trajectories in real Banach algebras and Banach
  spaces.
* `Papers.«arxiv-2401.17102».contDiff_stripAlpha_prod`,
  `Papers.«arxiv-2401.17102».contDiff_two_stripAlpha`,
  `Papers.«arxiv-2401.17102».contDiff_two_ionLMat`,
  `Papers.«arxiv-2401.17102».contDiff_two_electronLMat`,
  `Papers.«arxiv-2401.17102».contDiff_two_ionForcingVec`,
  `Papers.«arxiv-2401.17102».contDiff_two_electronForcingVec`,
  `Papers.«arxiv-2401.17102».contDiff_two_ionPropagator_right`,
  `Papers.«arxiv-2401.17102».contDiff_two_electronPropagator_right`,
  `Papers.«arxiv-2401.17102».contDiff_two_ionDuhamel_forcing`,
  `Papers.«arxiv-2401.17102».contDiff_two_ionDuhamel`,
  `Papers.«arxiv-2401.17102».contDiff_two_electronDuhamel_forcing`,
  `Papers.«arxiv-2401.17102».contDiff_two_electronDuhamel`:
  $C^2$ regularity in $(t, \xi)$ for the sheared symbol $\alpha(t, k, \xi)$, the ion and electron
  symmetrized generators $L_\pm(t, \xi)$, the forcing vector $M_\pm(t, \xi)$, and the corresponding
  ion and electron Duhamel solutions for $k \neq 0$.

## Source correspondence

* Section 3 (`\label{se:3}`), eqs. `\eqref{eq:ddt}`–`\eqref{eq:srt}` ↔ `contDiff_two_ionLMat`,
  `contDiff_two_ionForcingVec`, `contDiff_two_ionDuhamel`.
* Section 4 (`\label{se:4}`), eqs. `\eqref{eepeq:ddt}`–`\eqref{eepeq:srt}` ↔
  `contDiff_two_electronLMat`, `contDiff_two_electronForcingVec`, `contDiff_two_electronDuhamel`.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_17102

open MeasureTheory Filter
open scoped Topology ContDiff Interval

/-! ### Partial Derivatives and Joint Smoothness on `ℝ × ℝ` -/

section PartialsToContDiff

private lemma contDiff_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {f g : E → F}
    (hf : ContDiff ℝ n f) (h : ∀ x, g x = f x) : ContDiff ℝ n g :=
  contDiffOn_univ.1 ((contDiffOn_univ.2 hf).congr fun x _ ↦ h x)

private def linearOfPartials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) : (ℝ × ℝ) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

private lemma linearOfPartials_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (p : ℝ × ℝ) : linearOfPartials u v p = p.1 • u + p.2 • v := by
  simp [linearOfPartials]

private lemma contDiff_linearOfPartials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {ft fξ : ℝ × ℝ → E}
    (hft : ContDiff ℝ n ft) (hfξ : ContDiff ℝ n fξ) :
    ContDiff ℝ n (fun q ↦ linearOfPartials (ft q) (fξ q)) := by
  let L₁ : E →L[ℝ] (ℝ × ℝ) →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L₂ : E →L[ℝ] (ℝ × ℝ) →L[ℝ] E :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact (L₁.contDiff.comp hft).add (L₂.contDiff.comp hfξ)

/-- Assembles `HasFDerivAt` at `q₀ : ℝ × ℝ` from everywhere-defined `t`-derivatives with
`ContinuousAt ft q₀` and the partial `ξ`-derivative at `q₀`. -/
theorem hasFDerivAt_of_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f ft fξ : ℝ × ℝ → E} {q₀ : ℝ × ℝ} (hft_c : ContinuousAt ft q₀)
    (hft : ∀ t ξ, HasDerivAt (fun τ ↦ f (τ, ξ)) (ft (t, ξ)) t)
    (hfξ : HasDerivAt (fun η ↦ f (q₀.1, η)) (fξ q₀) q₀.2) :
    HasFDerivAt f
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ft q₀) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (fξ q₀)) q₀ := by
  change HasFDerivAt f (linearOfPartials (ft q₀) (fξ q₀)) q₀
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set c₂ : ℝ := c / 2
  have hc₂ : 0 < c₂ := half_pos hc
  have hft_ev : ∀ᶠ q in 𝓝 q₀, dist (ft q) (ft q₀) < c₂ :=
    hft_c.tendsto (Metric.ball_mem_nhds (ft q₀) hc₂)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 hft_ev
  have hfξ_ev : ∀ᶠ η in 𝓝 q₀.2,
      ‖f (q₀.1, η) - f (q₀.1, q₀.2) - (η - q₀.2) • fξ q₀‖ ≤ c₂ * ‖η - q₀.2‖ :=
    Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hfξ) hc₂
  have hfξ_prod : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀,
      ‖f (q₀.1, q.2) - f q₀ - (q.2 - q₀.2) • fξ q₀‖ ≤ c₂ * ‖q.2 - q₀.2‖ := by
    simpa only [Prod.mk.eta] using continuousAt_snd.eventually hfξ_ev
  filter_upwards [Metric.ball_mem_nhds q₀ hδ₁, hfξ_prod] with q hq_ball hq_ξ
  have hq_dist : max (dist q.1 q₀.1) (dist q.2 q₀.2) < δ₁ := by
    simpa only [Metric.mem_ball, Prod.dist_eq] using hq_ball
  have hq1_ball : q.1 ∈ Metric.ball q₀.1 δ₁ := lt_of_le_of_lt (le_max_left _ _) hq_dist
  have hq2_ball : q.2 ∈ Metric.ball q₀.2 δ₁ := lt_of_le_of_lt (le_max_right _ _) hq_dist
  have hq0_ball : q₀.1 ∈ Metric.ball q₀.1 δ₁ := Metric.mem_ball_self hδ₁
  have hmvt :
      ‖(f (q.1, q.2) - q.1 • ft q₀) - (f (q₀.1, q.2) - q₀.1 • ft q₀)‖ ≤
        c₂ * ‖q.1 - q₀.1‖ := by
    refine (convex_ball q₀.1 δ₁).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ ↦ f (τ, q.2) - τ • ft q₀) (f' := fun τ ↦ ft (τ, q.2) - ft q₀)
      (fun τ _ ↦ ?_) (fun τ hτ ↦ ?_) hq0_ball hq1_ball
    · exact ((hft τ q.2).sub ((hasDerivAt_id' τ).smul_const (ft q₀))).hasDerivWithinAt.congr_deriv
        (by simp)
    · have hτ_mem : (τ, q.2) ∈ Metric.ball q₀ δ₁ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (Metric.mem_ball.1 hτ) hq2_ball
      rw [← dist_eq_norm]
      exact (hball hτ_mem).le
  have hmvt' : ‖f (q.1, q.2) - f (q₀.1, q.2) - (q.1 - q₀.1) • ft q₀‖ ≤ c₂ * ‖q.1 - q₀.1‖ := by
    refine le_trans (le_of_eq (congrArg norm ?_)) hmvt
    rw [sub_smul]
    abel
  have hsplit : f q - f q₀ - linearOfPartials (ft q₀) (fξ q₀) (q - q₀) =
      (f (q.1, q.2) - f (q₀.1, q.2) - (q.1 - q₀.1) • ft q₀) +
        (f (q₀.1, q.2) - f q₀ - (q.2 - q₀.2) • fξ q₀) := by
    rw [linearOfPartials_apply, Prod.fst_sub, Prod.snd_sub]
    abel
  calc ‖f q - f q₀ - linearOfPartials (ft q₀) (fξ q₀) (q - q₀)‖
      ≤ ‖f (q.1, q.2) - f (q₀.1, q.2) - (q.1 - q₀.1) • ft q₀‖ +
          ‖f (q₀.1, q.2) - f q₀ - (q.2 - q₀.2) • fξ q₀‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ c₂ * ‖q.1 - q₀.1‖ + c₂ * ‖q.2 - q₀.2‖ := add_le_add hmvt' hq_ξ
    _ ≤ c₂ * ‖q - q₀‖ + c₂ * ‖q - q₀‖ := by
        have h1 : ‖q.1 - q₀.1‖ ≤ ‖q - q₀‖ := norm_fst_le (q - q₀)
        have h2 : ‖q.2 - q₀.2‖ ≤ ‖q - q₀‖ := norm_snd_le (q - q₀)
        gcongr
    _ = c * ‖q - q₀‖ := by simp only [c₂]; ring

/-- A function `f : ℝ × ℝ → E` whose coordinate partial derivatives `ft` and `fξ` exist everywhere
and are jointly continuous on `ℝ × ℝ` is `C¹` on `ℝ × ℝ`. -/
theorem contDiff_one_of_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f ft fξ : ℝ × ℝ → E} (hft_c : Continuous ft) (hfξ_c : Continuous fξ)
    (hft : ∀ t ξ, HasDerivAt (fun τ ↦ f (τ, ξ)) (ft (t, ξ)) t)
    (hfξ : ∀ t ξ, HasDerivAt (fun η ↦ f (t, η)) (fξ (t, ξ)) ξ) :
    ContDiff ℝ 1 f := by
  refine contDiff_one_iff_hasFDerivAt.2 ⟨fun q ↦ linearOfPartials (ft q) (fξ q), ?_, fun q ↦ ?_⟩
  · exact (contDiff_linearOfPartials (contDiff_zero.2 hft_c) (contDiff_zero.2 hfξ_c)).continuous
  · exact hasFDerivAt_of_partials hft_c.continuousAt hft (hfξ q.1 q.2)

/-- A function `f : ℝ × ℝ → E` whose coordinate partial derivatives `ft` and `fξ` exist everywhere
and are both `C^n` on `ℝ × ℝ` is `C^(n + 1)` on `ℝ × ℝ`. -/
theorem contDiff_succ_of_partials {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f ft fξ : ℝ × ℝ → E} (hft_cd : ContDiff ℝ n ft) (hfξ_cd : ContDiff ℝ n fξ)
    (hft : ∀ t ξ, HasDerivAt (fun τ ↦ f (τ, ξ)) (ft (t, ξ)) t)
    (hfξ : ∀ t ξ, HasDerivAt (fun η ↦ f (t, η)) (fξ (t, ξ)) ξ) :
    ContDiff ℝ (n + 1 : ℕ) f := by
  rw [Nat.cast_add, Nat.cast_one]
  refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun q ↦ linearOfPartials (ft q) (fξ q),
    contDiff_linearOfPartials hft_cd hfξ_cd, fun q ↦ ?_⟩
  exact hasFDerivAt_of_partials hft_cd.continuous.continuousAt hft (hfξ q.1 q.2)

end PartialsToContDiff

/-! ### Parametric Interval Integrals -/

section ParametricIntervalIntegral

private lemma hasDerivAt_intervalIntegral_right_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : ℝ × ℝ → E} (hG : ContDiff ℝ 1 G) (t ξ : ℝ) :
    HasDerivAt (fun η ↦ ∫ s in (0 : ℝ)..t, G (s, η))
      (∫ s in (0 : ℝ)..t, fderiv ℝ G (s, ξ) (0, 1)) ξ := by
  let swapCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hG' : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ G (swapCLE p)) := hG.comp swapCLE.contDiff
  have hderiv := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ hG'.contDiffOn
    (Set.subset_univ _ : {ξ} ×ˢ Set.uIcc 0 t ⊆ Set.univ)).2
  refine hderiv.congr_deriv (intervalIntegral.integral_congr fun s _ ↦ ?_)
  have hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ G (swapCLE p))
      ((fderiv ℝ G (s, ξ)).comp (swapCLE : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) (ξ, s) :=
    (hG.differentiable_one (s, ξ)).hasFDerivAt.comp (ξ, s) swapCLE.hasFDerivAt
  rw [hfd.fderiv]
  rfl

/-- For every `n : ℕ`, if `G : ℝ × ℝ → E` is `C^n`, then the parametric interval integral
`(t, ξ) ↦ ∫ s in (0 : ℝ)..t, G (s, ξ)` is `C^n` on `ℝ × ℝ`. -/
theorem contDiff_nat_parametric_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ) {G : ℝ × ℝ → E} (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, G (s, q.2)) := by
  induction n generalizing G with
  | zero =>
    refine contDiff_zero.2 ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q : ℝ × ℝ ↦ fun s ↦ G (s, q.2))
      (hG.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      continuous_fst
  | succ n ih =>
    have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast Nat.succ_pos n)
    have hGn : ContDiff ℝ n G := hG.of_le (by exact_mod_cast Nat.le_succ n)
    have hGξ : ContDiff ℝ n (fun q : ℝ × ℝ ↦ fderiv ℝ G q (0, 1)) := by
      have hfd : ContDiff ℝ n (fderiv ℝ G) :=
        hG.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)
      exact hfd.clm_apply contDiff_const
    have hIξ : ContDiff ℝ n
        (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, fderiv ℝ G (s, q.2) (0, 1)) := ih hGξ
    refine contDiff_succ_of_partials hGn hIξ (fun t ξ ↦ ?_) (fun t ξ ↦ ?_)
    · have hcont : Continuous (fun s ↦ G (s, ξ)) :=
        hG.continuous.comp (continuous_id.prodMk continuous_const)
      exact (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
    · exact hasDerivAt_intervalIntegral_right_of_contDiff hG1 t ξ

/-- If `G : ℝ × ℝ → E` is `C²`, then the parametric interval integral
`(t, ξ) ↦ ∫ s in (0 : ℝ)..t, G (s, ξ)` is `C²` on `ℝ × ℝ`. -/
theorem contDiff_two_parametric_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : ℝ × ℝ → E} (hG : ContDiff ℝ 2 G) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, G (s, q.2)) :=
  contDiff_nat_parametric_intervalIntegral 2 hG

end ParametricIntervalIntegral

/-! ### Parametric `C¹` and `C²` Regularity for Dyson Series -/

section ParametricDyson

private lemma dysonSeries_eq_unop_dysonSeriesLeft {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) (t : ℝ) :
    TauCeti.dysonSeries p t =
      (MulOpposite.opContinuousLinearEquiv ℝ).symm
        (TauCeti.dysonSeriesLeft (fun s ↦ MulOpposite.op (p s)) t) := by
  let e : B ≃L[ℝ] Bᵐᵒᵖ := MulOpposite.opContinuousLinearEquiv ℝ
  have hop : Continuous (fun s ↦ MulOpposite.op (p s)) := MulOpposite.continuous_op.comp hp
  have hderiv : ∀ s, HasDerivAt
      (fun τ ↦ e.symm (TauCeti.dysonSeriesLeft (fun r ↦ MulOpposite.op (p r)) τ))
      (e.symm (TauCeti.dysonSeriesLeft (fun r ↦ MulOpposite.op (p r)) s) * p s) s := by
    intro s
    have h1 := TauCeti.hasDerivAt_dysonSeriesLeft hop s
    have h2 := e.symm.hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    change MulOpposite.unop
        (MulOpposite.op (p s) * TauCeti.dysonSeriesLeft (fun r ↦ MulOpposite.op (p r)) s) =
      MulOpposite.unop (TauCeti.dysonSeriesLeft (fun r ↦ MulOpposite.op (p r)) s) * p s
    rw [MulOpposite.unop_mul, MulOpposite.unop_op]
  have heq := TauCeti.eq_mul_dysonSeries hp hderiv t
  simpa [e] using heq.symm

/-- Exact Duhamel $\xi$-derivative of the parametric left Dyson series
`η ↦ TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, η)) t` for a `C¹` generator `L : ℝ × ℝ → B`. -/
theorem hasDerivAt_parametric_dysonSeriesLeft_snd {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {L : ℝ × ℝ → B} (hL : ContDiff ℝ 1 L) (t ξ₀ : ℝ) :
    HasDerivAt (fun η ↦ TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, η)) t)
      (TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, ξ₀)) t *
        ∫ s in (0 : ℝ)..t,
          TauCeti.dysonSeries (fun τ ↦ -L (τ, ξ₀)) s *
            fderiv ℝ L (s, ξ₀) (0, 1) *
            TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, ξ₀)) s) ξ₀ := by
  let X : ℝ × ℝ → B := fun q ↦ TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, q.2)) q.1
  let Y : ℝ × ℝ → B := fun q ↦ TauCeti.dysonSeries (fun τ ↦ -L (τ, q.2)) q.1
  let Lξ : ℝ × ℝ → B := fun q ↦ fderiv ℝ L q (0, 1)
  have hL_slice : ∀ ξ, Continuous (fun τ ↦ L (τ, ξ)) := fun ξ ↦
    hL.continuous.comp (continuous_id.prodMk continuous_const)
  have hX_c : Continuous X := by
    have hcont : Continuous fun q : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, q.1)) q.2 :=
      TauCeti.continuous_parametric_dysonSeriesLeft (p := fun ξ τ ↦ L (τ, ξ))
        (hL.continuous.comp continuous_swap)
    simpa only [X, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      hcont.comp continuous_swap
  have hY_c : Continuous Y := by
    have hcont : Continuous fun q : ℝ × ℝ ↦ TauCeti.dysonSeries (fun τ ↦ -L (τ, q.1)) q.2 :=
      TauCeti.continuous_parametric_dysonSeries (p := fun ξ τ ↦ -L (τ, ξ))
        (hL.continuous.neg.comp continuous_swap)
    simpa only [Y, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      hcont.comp continuous_swap
  have hLξ_c : Continuous Lξ :=
    (hL.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hLξ_d : ∀ s ξ, HasDerivAt (fun η ↦ L (s, η)) (Lξ (s, ξ)) ξ := fun s ξ ↦
    (hL.differentiable_one (s, ξ)).hasFDerivAt.comp_hasDerivAt ξ
      ((hasDerivAt_const ξ s).prodMk (hasDerivAt_id ξ))
  have hdiff_eq : ∀ η, X (t, η) - X (t, ξ₀) =
      X (t, ξ₀) * ∫ s in (0 : ℝ)..t, Y (s, ξ₀) * (L (s, η) - L (s, ξ₀)) * X (s, η) := by
    intro η
    have hφ : ∀ s, HasDerivAt (fun τ ↦ Y (τ, ξ₀) * X (τ, η))
        (Y (s, ξ₀) * (L (s, η) - L (s, ξ₀)) * X (s, η)) s := fun s ↦ by
      have hneg : (-fun τ ↦ L (τ, ξ₀)) = (fun τ ↦ -L (τ, ξ₀)) := rfl
      have hY_d := TauCeti.hasDerivAt_dysonSeries (hL_slice ξ₀).neg s
      rw [hneg] at hY_d
      have hX_d := TauCeti.hasDerivAt_dysonSeriesLeft (hL_slice η) s
      refine (hY_d.mul hX_d).congr_deriv ?_
      dsimp only [X, Y]
      noncomm_ring
    have hint_c : Continuous (fun s ↦ Y (s, ξ₀) * (L (s, η) - L (s, ξ₀)) * X (s, η)) :=
      ((hY_c.comp (continuous_id.prodMk continuous_const)).mul
        ((hL_slice η).sub (hL_slice ξ₀))).mul
        (hX_c.comp (continuous_id.prodMk continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ s)
      (hint_c.intervalIntegrable 0 t)
    have h0 : Y (0, ξ₀) * X (0, η) = 1 := by
      simp [Y, X]
    rw [h0] at hftc
    have hcomm := (ContinuousLinearMap.mul ℝ B (X (t, ξ₀))).intervalIntegral_comp_comm
      (hint_c.intervalIntegrable (μ := volume) 0 t)
    simp only [ContinuousLinearMap.mul_apply'] at hcomm
    rw [hftc, mul_sub, mul_one, ← mul_assoc]
    have hinv : X (t, ξ₀) * Y (t, ξ₀) = 1 :=
      TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (hL_slice ξ₀) t
    rw [hinv, one_mul]
  have hslope_eq : ∀ η, slope (fun r ↦ X (t, r)) ξ₀ η =
      X (t, ξ₀) * ∫ s in (0 : ℝ)..t,
        Y (s, ξ₀) * slope (fun r ↦ L (s, r)) ξ₀ η * X (s, η) := by
    intro η
    rw [slope_def_module, hdiff_eq η, ← mul_smul_comm,
      ← intervalIntegral.integral_smul (η - ξ₀)⁻¹
        (fun s ↦ Y (s, ξ₀) * (L (s, η) - L (s, ξ₀)) * X (s, η))]
    refine congrArg (X (t, ξ₀) * ·) (intervalIntegral.integral_congr fun s _ ↦ ?_)
    rw [slope_def_module, ← smul_mul_assoc,
      mul_smul_comm (η - ξ₀)⁻¹ (Y (s, ξ₀)) (L (s, η) - L (s, ξ₀))]
  rw [hasDerivAt_iff_tendsto_slope]
  have hmul_lim : Tendsto (fun η ↦ X (t, ξ₀) * ∫ s in (0 : ℝ)..t,
        Y (s, ξ₀) * slope (fun r ↦ L (s, r)) ξ₀ η * X (s, η))
      (𝓝[≠] ξ₀)
      (𝓝 (X (t, ξ₀) * ∫ s in (0 : ℝ)..t, Y (s, ξ₀) * Lξ (s, ξ₀) * X (s, ξ₀))) := by
    refine tendsto_const_nhds.mul ?_
    obtain ⟨CY, hCY⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      (hY_c.comp (continuous_id.prodMk continuous_const)).continuousOn (s := Set.uIcc 0 t)
    obtain ⟨CX, hCX⟩ :=
      (isCompact_uIcc.prod (isCompact_closedBall ξ₀ 1)).exists_bound_of_continuousOn
        hX_c.continuousOn
    obtain ⟨CL, hCL⟩ :=
      (isCompact_uIcc.prod (isCompact_closedBall ξ₀ 1)).exists_bound_of_continuousOn
        hLξ_c.continuousOn
    set CY' : ℝ := max CY 0
    set CX' : ℝ := max CX 0
    set CL' : ℝ := max CL 0
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ CY' * CL' * CX') ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun η ↦ ?_
      have hcont_s : Continuous
          (fun s ↦ Y (s, ξ₀) * slope (fun r ↦ L (s, r)) ξ₀ η * X (s, η)) := by
        simp only [slope_def_module]
        exact ((hY_c.comp (continuous_id.prodMk continuous_const)).mul
          (continuous_const.smul ((hL_slice η).sub (hL_slice ξ₀)))).mul
          (hX_c.comp (continuous_id.prodMk continuous_const))
      exact hcont_s.continuousOn.aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds ξ₀ zero_lt_one)] with η hη
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs_u : s ∈ Set.uIcc 0 t := Set.uIoc_subset_uIcc hs
      have hY_bd : ‖Y (s, ξ₀)‖ ≤ CY' := (hCY s hs_u).trans (le_max_left _ _)
      have hX_bd : ‖X (s, η)‖ ≤ CX' := (hCX (s, η) ⟨hs_u, hη⟩).trans (le_max_left _ _)
      have hL_bd : ‖slope (fun r ↦ L (s, r)) ξ₀ η‖ ≤ CL' := by
        by_cases hη₀ : η = ξ₀
        · subst hη₀; simp [slope_same, CL']
        · have hmvt : ‖L (s, η) - L (s, ξ₀)‖ ≤ CL' * ‖η - ξ₀‖ :=
            (convex_closedBall ξ₀ 1).norm_image_sub_le_of_norm_hasDerivWithin_le
              (f := fun r ↦ L (s, r)) (f' := fun r ↦ Lξ (s, r))
              (fun r _ ↦ (hLξ_d s r).hasDerivWithinAt)
              (fun r hr ↦ (hCL (s, r) ⟨hs_u, hr⟩).trans (le_max_left _ _))
              (Metric.mem_closedBall_self zero_le_one) hη
          rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs]
          calc |η - ξ₀|⁻¹ * ‖L (s, η) - L (s, ξ₀)‖
              ≤ |η - ξ₀|⁻¹ * (CL' * ‖η - ξ₀‖) := by gcongr
            _ = CL' := by
                rw [Real.norm_eq_abs]
                field_simp [abs_ne_zero.2 (sub_ne_zero.2 hη₀)]
      calc ‖Y (s, ξ₀) * slope (fun r ↦ L (s, r)) ξ₀ η * X (s, η)‖
          ≤ ‖Y (s, ξ₀) * slope (fun r ↦ L (s, r)) ξ₀ η‖ * ‖X (s, η)‖ := norm_mul_le _ _
        _ ≤ (‖Y (s, ξ₀)‖ * ‖slope (fun r ↦ L (s, r)) ξ₀ η‖) * ‖X (s, η)‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ (CY' * CL') * CX' := by gcongr
        _ = CY' * CL' * CX' := rfl
    · refine Filter.Eventually.of_forall fun s _ ↦ ?_
      have hL_lim : Tendsto (fun η ↦ slope (fun r ↦ L (s, r)) ξ₀ η) (𝓝[≠] ξ₀) (𝓝 (Lξ (s, ξ₀))) :=
        hasDerivAt_iff_tendsto_slope.1 (hLξ_d s ξ₀)
      have hX_lim : Tendsto (fun η ↦ X (s, η)) (𝓝[≠] ξ₀) (𝓝 (X (s, ξ₀))) :=
        ((hX_c.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
      exact (tendsto_const_nhds.mul hL_lim).mul hX_lim
  exact hmul_lim.congr (fun η ↦ (hslope_eq η).symm)

/-- Joint $(t, \xi)$ $C^1$ regularity of the parametric left Dyson series
`q ↦ TauCeti.dysonSeriesLeft (fun t ↦ L (t, q.2)) q.1` for a $C^1$ generator `L : ℝ × ℝ → B`. -/
theorem contDiff_one_parametric_dysonSeriesLeft {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {L : ℝ × ℝ → B} (hL : ContDiff ℝ 1 L) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (fun t ↦ L (t, q.2)) q.1) := by
  let X : ℝ × ℝ → B := fun q ↦ TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, q.2)) q.1
  let Y : ℝ × ℝ → B := fun q ↦ TauCeti.dysonSeries (fun τ ↦ -L (τ, q.2)) q.1
  let Lξ : ℝ × ℝ → B := fun q ↦ fderiv ℝ L q (0, 1)
  have hX_c : Continuous X := by
    have hcont : Continuous fun q : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, q.1)) q.2 :=
      TauCeti.continuous_parametric_dysonSeriesLeft (p := fun ξ τ ↦ L (τ, ξ))
        (hL.continuous.comp continuous_swap)
    simpa only [X, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      hcont.comp continuous_swap
  have hY_c : Continuous Y := by
    have hcont : Continuous fun q : ℝ × ℝ ↦ TauCeti.dysonSeries (fun τ ↦ -L (τ, q.1)) q.2 :=
      TauCeti.continuous_parametric_dysonSeries (p := fun ξ τ ↦ -L (τ, ξ))
        (hL.continuous.neg.comp continuous_swap)
    simpa only [Y, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      hcont.comp continuous_swap
  have hLξ_c : Continuous Lξ :=
    (hL.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let ft : ℝ × ℝ → B := fun q ↦ L q * X q
  let G : ℝ × ℝ → B := fun q ↦ Y q * Lξ q * X q
  let fξ : ℝ × ℝ → B := fun q ↦ X q * ∫ s in (0 : ℝ)..q.1, G (s, q.2)
  have hft_c : Continuous ft := hL.continuous.mul hX_c
  have hG_c : Continuous G := (hY_c.mul hLξ_c).mul hX_c
  have hfξ_c : Continuous fξ := by
    refine hX_c.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q : ℝ × ℝ ↦ fun s ↦ G (s, q.2))
      (hG_c.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))) continuous_fst
  refine contDiff_one_of_partials hft_c hfξ_c (fun t ξ ↦ ?_) (fun t ξ ↦ ?_)
  · exact TauCeti.hasDerivAt_dysonSeriesLeft
      (hL.continuous.comp (continuous_id.prodMk continuous_const)) t
  · exact hasDerivAt_parametric_dysonSeriesLeft_snd hL t ξ

/-- Joint $(t, \xi)$ $C^1$ regularity of the parametric right Dyson series
`q ↦ TauCeti.dysonSeries (fun t ↦ L (t, q.2)) q.1` for a $C^1$ generator `L : ℝ × ℝ → B`. -/
theorem contDiff_one_parametric_dysonSeries {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {L : ℝ × ℝ → B} (hL : ContDiff ℝ 1 L) :
    ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ TauCeti.dysonSeries (fun t ↦ L (t, q.2)) q.1) := by
  let e : B ≃L[ℝ] Bᵐᵒᵖ := MulOpposite.opContinuousLinearEquiv ℝ
  have hLop : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ MulOpposite.op (L q)) := e.contDiff.comp hL
  have hleft := contDiff_one_parametric_dysonSeriesLeft hLop
  refine contDiff_congr (e.symm.contDiff.comp hleft) fun q ↦ ?_
  exact dysonSeries_eq_unop_dysonSeriesLeft
    (hL.continuous.comp (continuous_id.prodMk continuous_const)) q.1

/-- Joint $(t, \xi)$ $C^2$ regularity of the parametric left Dyson series
`q ↦ TauCeti.dysonSeriesLeft (fun t ↦ L (t, q.2)) q.1` for a $C^2$ generator `L : ℝ × ℝ → B`. -/
theorem contDiff_two_parametric_dysonSeriesLeft {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {L : ℝ × ℝ → B} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (fun t ↦ L (t, q.2)) q.1) := by
  have hL1 : ContDiff ℝ 1 L := hL.of_le (by norm_num)
  let X : ℝ × ℝ → B := fun q ↦ TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, q.2)) q.1
  let Y : ℝ × ℝ → B := fun q ↦ TauCeti.dysonSeries (fun τ ↦ -L (τ, q.2)) q.1
  let Lξ : ℝ × ℝ → B := fun q ↦ fderiv ℝ L q (0, 1)
  have hX1 : ContDiff ℝ 1 X := contDiff_one_parametric_dysonSeriesLeft hL1
  have hY1 : ContDiff ℝ 1 Y := contDiff_one_parametric_dysonSeries hL1.neg
  have hLξ1 : ContDiff ℝ 1 Lξ :=
    (hL.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const
  let ft : ℝ × ℝ → B := fun q ↦ L q * X q
  let G : ℝ × ℝ → B := fun q ↦ Y q * Lξ q * X q
  let I : ℝ × ℝ → B := fun q ↦ ∫ s in (0 : ℝ)..q.1, G (s, q.2)
  let fξ : ℝ × ℝ → B := fun q ↦ X q * I q
  have hft_cd : ContDiff ℝ 1 ft := hL1.mul hX1
  have hG_cd : ContDiff ℝ 1 G := (hY1.mul hLξ1).mul hX1
  have hI_cd : ContDiff ℝ 1 I := contDiff_nat_parametric_intervalIntegral 1 hG_cd
  have hfξ_cd : ContDiff ℝ 1 fξ := hX1.mul hI_cd
  refine contDiff_succ_of_partials (n := 1) hft_cd hfξ_cd (fun t ξ ↦ ?_) (fun t ξ ↦ ?_)
  · exact TauCeti.hasDerivAt_dysonSeriesLeft
      (hL.continuous.comp (continuous_id.prodMk continuous_const)) t
  · exact hasDerivAt_parametric_dysonSeriesLeft_snd hL1 t ξ

/-- Joint $(t, \xi)$ $C^2$ regularity of the parametric right Dyson series
`q ↦ TauCeti.dysonSeries (fun t ↦ L (t, q.2)) q.1` for a $C^2$ generator `L : ℝ × ℝ → B`. -/
theorem contDiff_two_parametric_dysonSeries {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] [CompleteSpace B] {L : ℝ × ℝ → B} (hL : ContDiff ℝ 2 L) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ TauCeti.dysonSeries (fun t ↦ L (t, q.2)) q.1) := by
  let e : B ≃L[ℝ] Bᵐᵒᵖ := MulOpposite.opContinuousLinearEquiv ℝ
  have hLop : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ MulOpposite.op (L q)) := e.contDiff.comp hL
  have hleft := contDiff_two_parametric_dysonSeriesLeft hLop
  refine contDiff_congr (e.symm.contDiff.comp hleft) fun q ↦ ?_
  exact dysonSeries_eq_unop_dysonSeriesLeft
    (hL.continuous.comp (continuous_id.prodMk continuous_const)) q.1

/-- Joint $(t, \xi)$ $C^2$ regularity of the general inhomogeneous Duhamel solution
`q ↦ TauCeti.linearPropagator (fun τ ↦ L (τ, q.2)) q.1 0 (aIn q.2) + ∫ s in 0..q.1, ...`
for $C^2$ generator `L`, initial data `aIn`, and forcing `forcing`. -/
theorem contDiff_two_symmDuhamel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {L : ℝ × ℝ → (E →L[ℝ] E)} (hL : ContDiff ℝ 2 L)
    {aIn : ℝ → E} (haIn : ContDiff ℝ 2 aIn)
    {forcing : ℝ × ℝ → E} (hforcing : ContDiff ℝ 2 forcing) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      TauCeti.linearPropagator (fun τ ↦ L (τ, q.2)) q.1 0 (aIn q.2) +
        ∫ s in (0 : ℝ)..q.1,
          TauCeti.linearPropagator (fun τ ↦ L (τ, q.2)) q.1 s (forcing (s, q.2))) := by
  let X : ℝ × ℝ → (E →L[ℝ] E) := fun q ↦ TauCeti.dysonSeriesLeft (fun τ ↦ L (τ, q.2)) q.1
  let Y : ℝ × ℝ → (E →L[ℝ] E) := fun q ↦ TauCeti.dysonSeries (fun τ ↦ -L (τ, q.2)) q.1
  have hX : ContDiff ℝ 2 X := contDiff_two_parametric_dysonSeriesLeft hL
  have hY : ContDiff ℝ 2 Y := contDiff_two_parametric_dysonSeries hL.neg
  have hhom : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ X q (aIn q.2)) :=
    hX.clm_apply (haIn.comp contDiff_snd)
  have hG : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Y q (forcing q)) := hY.clm_apply hforcing
  have hI : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, Y (s, q.2) (forcing (s, q.2))) :=
    contDiff_two_parametric_intervalIntegral hG
  have hinhom : ContDiff ℝ 2
      (fun q : ℝ × ℝ ↦ X q (∫ s in (0 : ℝ)..q.1, Y (s, q.2) (forcing (s, q.2)))) :=
    hX.clm_apply hI
  refine contDiff_congr (hhom.add hinhom) fun q ↦ ?_
  have hint_c : Continuous (fun s ↦ Y (s, q.2) (forcing (s, q.2))) :=
    hG.continuous.comp (continuous_id.prodMk continuous_const)
  have hcomm := (X q).intervalIntegral_comp_comm (hint_c.intervalIntegrable (μ := volume) 0 q.1)
  rw [TauCeti.linearPropagator_zero_right]
  change _ = X q (aIn q.2) + X q (∫ s in (0 : ℝ)..q.1, Y (s, q.2) (forcing (s, q.2)))
  rw [← hcomm]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [TauCeti.linearPropagator_def, mul_apply_eq_comp]
  rfl

end ParametricDyson

/-! ### Specializations to Ion and Electron Systems (`k ≠ 0`) -/

section IonAndElectronSpecializations

/-- Joint $(t, \xi)$ $C^n$ regularity of the sheared Laplacian symbol `stripAlpha` for any
smoothness order `n : ℕ∞ω` and mode `k : ℤ`. -/
theorem contDiff_stripAlpha_prod (k : ℤ) {n : ℕ∞ω} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ stripAlpha q.1 k q.2) := by
  have hpoly : ContDiff ℝ n (fun q : ℝ × ℝ ↦ (k : ℝ) ^ 2 + (q.2 - (k : ℝ) * q.1) ^ 2) := by
    fun_prop
  exact contDiff_congr hpoly fun q ↦ stripAlpha_apply q.1 k q.2

/-- Joint $(t, \xi)$ $C^2$ regularity of `stripAlpha` for mode `k : ℤ`. -/
theorem contDiff_two_stripAlpha {k : ℤ} :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ stripAlpha q.1 k q.2) :=
  contDiff_stripAlpha_prod k

private lemma contDiff_symmGeneratorCLM_prod {n : ℕ∞ω} {h m p : ℝ × ℝ → ℝ}
    (hh : ContDiff ℝ n h) (hm : ContDiff ℝ n m) (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦
      symmGeneratorCLM (fun t ↦ h (t, q.2)) (fun t ↦ m (t, q.2)) (fun t ↦ p (t, q.2)) q.1) := by
  have h1 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      (ContinuousLinearMap.inl ℝ ℂ ℂ).comp
        ((-(h q)) • ContinuousLinearMap.fst ℝ ℂ ℂ -
          (m q) • ContinuousLinearMap.snd ℝ ℂ ℂ)) :=
    (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℂ (ℂ × ℂ)
      (ContinuousLinearMap.inl ℝ ℂ ℂ)).contDiff.comp
      ((hh.neg.smul contDiff_const).sub (hm.smul contDiff_const))
  have h2 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      (ContinuousLinearMap.inr ℝ ℂ ℂ).comp
        ((p q) • ContinuousLinearMap.fst ℝ ℂ ℂ +
          (h q) • ContinuousLinearMap.snd ℝ ℂ ℂ)) :=
    (ContinuousLinearMap.compL ℝ (ℂ × ℂ) ℂ (ℂ × ℂ)
      (ContinuousLinearMap.inr ℝ ℂ ℂ)).contDiff.comp
      ((hp.smul contDiff_const).add (hh.smul contDiff_const))
  refine contDiff_congr (h1.add h2) fun q ↦ ?_
  ext v <;> simp [symmGeneratorCLM_apply, Complex.real_smul, neg_mul]

private lemma contDiff_ionH_prod {k : ℤ} (hk : k ≠ 0) {n : ℕ∞ω} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ ionH k q.2 q.1) := by
  have hnum : ContDiff ℝ n (fun q : ℝ × ℝ ↦ -2 * (k : ℝ) * (q.2 - (k : ℝ) * q.1)) := by
    fun_prop
  have hden : ContDiff ℝ n (fun q : ℝ × ℝ ↦ 4 * stripAlpha q.1 k q.2) :=
    contDiff_const.mul (contDiff_stripAlpha_prod k)
  have hdiv := hnum.div hden (fun q ↦ mul_ne_zero (by norm_num) (stripAlpha_pos q.1 hk q.2).ne')
  exact contDiff_congr hdiv fun q ↦ ionH_apply k q.2 q.1

private lemma contDiff_ionM_prod (p : IonParams) {k : ℤ} (hk : k ≠ 0) {n : ℕ∞ω} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ ionM p k q.2 q.1) := by
  have hsq : ContDiff ℝ n (fun q : ℝ × ℝ ↦ Real.sqrt (stripAlpha q.1 k q.2)) :=
    ContDiff.sqrt (contDiff_stripAlpha_prod k) (fun q ↦ (stripAlpha_pos q.1 hk q.2).ne')
  exact contDiff_congr (contDiff_const.mul hsq) fun q ↦ ionM_apply p k q.2 q.1

private lemma contDiff_ionP_prod (p : IonParams) {k : ℤ} (hk : k ≠ 0) {n : ℕ∞ω} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ ionP p k q.2 q.1) := by
  have hα : ContDiff ℝ n (fun q : ℝ × ℝ ↦ stripAlpha q.1 k q.2) := contDiff_stripAlpha_prod k
  have hsq : ContDiff ℝ n (fun q : ℝ × ℝ ↦ Real.sqrt (stripAlpha q.1 k q.2)) :=
    ContDiff.sqrt hα (fun q ↦ (stripAlpha_pos q.1 hk q.2).ne')
  have h1 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      (4 * Real.pi * p.e ^ 2 / Real.sqrt (p.m_pos * p.T_pos)) *
        (Real.sqrt (stripAlpha q.1 k q.2) /
          (stripAlpha q.1 k q.2 + 4 * Real.pi * p.e ^ 2 / p.T_neg))) :=
    contDiff_const.mul (hsq.div (hα.add contDiff_const) (fun q ↦
      (add_pos_of_pos_of_nonneg (stripAlpha_pos q.1 hk q.2)
        (div_nonneg (by positivity) p.hT_neg.le)).ne'))
  have h2 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      Real.sqrt (p.m_pos / p.T_pos) *
        (2 * (k : ℝ) ^ 2 / (stripAlpha q.1 k q.2 * Real.sqrt (stripAlpha q.1 k q.2)))) :=
    contDiff_const.mul (contDiff_const.div (hα.mul hsq) (fun q ↦
      mul_ne_zero (stripAlpha_pos q.1 hk q.2).ne'
        (Real.sqrt_pos.2 (stripAlpha_pos q.1 hk q.2)).ne'))
  have h3 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      Real.sqrt (p.T_pos / p.m_pos) * Real.sqrt (stripAlpha q.1 k q.2)) :=
    contDiff_const.mul hsq
  exact contDiff_congr ((h1.add h2).add h3) fun q ↦ ionP_apply p k q.2 q.1

/-- Joint $(t, \xi)$ $C^2$ regularity of the ion linear generator `ionLMat p k q.2 q.1` for
`k ≠ 0`. -/
theorem contDiff_two_ionLMat (p : IonParams) {k : ℤ} (hk : k ≠ 0) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ionLMat p k q.2 q.1) := by
  have hsymm := contDiff_symmGeneratorCLM_prod
    (contDiff_ionH_prod (n := 2) hk) (contDiff_ionM_prod p (n := 2) hk)
    (contDiff_ionP_prod p (n := 2) hk)
  exact contDiff_congr hsymm fun q ↦ ionLMat_def p k q.2 q.1

private lemma contDiff_electronH_prod {k : ℤ} (hk : k ≠ 0) {n : ℕ∞ω} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ electronH k q.2 q.1) :=
  contDiff_congr (contDiff_ionH_prod hk) fun q ↦ electronH_def k q.2 q.1

private lemma contDiff_electronM_prod (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) {n : ℕ∞ω} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ electronM p k q.2 q.1) := by
  have hsq : ContDiff ℝ n (fun q : ℝ × ℝ ↦ Real.sqrt (stripAlpha q.1 k q.2)) :=
    ContDiff.sqrt (contDiff_stripAlpha_prod k) (fun q ↦ (stripAlpha_pos q.1 hk q.2).ne')
  exact contDiff_congr (contDiff_const.mul hsq) fun q ↦ electronM_apply p k q.2 q.1

private lemma contDiff_electronP_prod (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) {n : ℕ∞ω} :
    ContDiff ℝ n (fun q : ℝ × ℝ ↦ electronP p k q.2 q.1) := by
  have hα : ContDiff ℝ n (fun q : ℝ × ℝ ↦ stripAlpha q.1 k q.2) := contDiff_stripAlpha_prod k
  have hsq : ContDiff ℝ n (fun q : ℝ × ℝ ↦ Real.sqrt (stripAlpha q.1 k q.2)) :=
    ContDiff.sqrt hα (fun q ↦ (stripAlpha_pos q.1 hk q.2).ne')
  have h1 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      (4 * Real.pi * p.e ^ 2) / (Real.sqrt p.m_neg * Real.sqrt (stripAlpha q.1 k q.2))) :=
    contDiff_const.div (contDiff_const.mul hsq) (fun q ↦
      mul_ne_zero (Real.sqrt_pos.2 p.hm_neg).ne'
        (Real.sqrt_pos.2 (stripAlpha_pos q.1 hk q.2)).ne')
  have h2 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      (2 * (k : ℝ) ^ 2 * Real.sqrt p.m_neg) /
        (stripAlpha q.1 k q.2 * Real.sqrt (stripAlpha q.1 k q.2))) :=
    contDiff_const.div (hα.mul hsq) (fun q ↦
      mul_ne_zero (stripAlpha_pos q.1 hk q.2).ne'
        (Real.sqrt_pos.2 (stripAlpha_pos q.1 hk q.2)).ne')
  have h3 : ContDiff ℝ n (fun q : ℝ × ℝ ↦
      Real.sqrt (1 / p.m_neg) * Real.sqrt (stripAlpha q.1 k q.2)) :=
    contDiff_const.mul hsq
  exact contDiff_congr ((h1.add h2).add h3) fun q ↦ electronP_apply p k q.2 q.1

/-- Joint $(t, \xi)$ $C^2$ regularity of the electron linear generator `electronLMat p k q.2 q.1`
for `k ≠ 0`. -/
theorem contDiff_two_electronLMat (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ electronLMat p k q.2 q.1) := by
  have hsymm := contDiff_symmGeneratorCLM_prod
    (contDiff_electronH_prod (n := 2) hk) (contDiff_electronM_prod p (n := 2) hk)
    (contDiff_electronP_prod p (n := 2) hk)
  exact contDiff_congr hsymm fun q ↦ electronLMat_def p k q.2 q.1

/-- Joint $(t, \xi)$ $C^2$ regularity of the forcing vector `ionForcingVec k q.2 q.1` for
`k ≠ 0`. -/
theorem contDiff_two_ionForcingVec {k : ℤ} (hk : k ≠ 0) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ionForcingVec k q.2 q.1) := by
  have hpow : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (stripAlpha q.1 k q.2) ^ (7 / 4 : ℝ)) :=
    (contDiff_stripAlpha_prod k).rpow contDiff_const
      (fun q ↦ (stripAlpha_pos q.1 hk q.2).ne')
  have hreal : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      (2 * (k : ℝ) ^ 2) / (stripAlpha q.1 k q.2) ^ (7 / 4 : ℝ)) :=
    contDiff_const.div hpow (fun q ↦ (Real.rpow_pos_of_pos (stripAlpha_pos q.1 hk q.2) _).ne')
  have hcpx : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      -(((2 * (k : ℝ) ^ 2) / (stripAlpha q.1 k q.2) ^ (7 / 4 : ℝ) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hreal).neg
  exact contDiff_congr (contDiff_const.prodMk hcpx) fun q ↦ ionForcingVec_apply k q.2 q.1

/-- Joint $(t, \xi)$ $C^2$ regularity of the electron forcing vector `electronForcingVec k q.2 q.1`
for `k ≠ 0`. -/
theorem contDiff_two_electronForcingVec {k : ℤ} (hk : k ≠ 0) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ electronForcingVec k q.2 q.1) :=
  contDiff_congr (contDiff_two_ionForcingVec hk) fun q ↦ electronForcingVec_def k q.2 q.1

private lemma ionPropagator_eq_linearPropagator (p : IonParams) (k : ℤ) (ξ t s : ℝ) :
    ionPropagator p k ξ t s = TauCeti.linearPropagator (fun τ ↦ ionLMat p k ξ τ) t s := by
  have hL : symmGeneratorCLM (ionH k ξ) (ionM p k ξ) (ionP p k ξ) =
      fun τ ↦ ionLMat p k ξ τ :=
    funext fun τ ↦ (ionLMat_def p k ξ τ).symm
  rw [ionPropagator_def, symmPropagator_def, hL]

private lemma electronPropagator_eq_linearPropagator (p : ElectronParams) (k : ℤ) (ξ t s : ℝ) :
    electronPropagator p k ξ t s =
      TauCeti.linearPropagator (fun τ ↦ electronLMat p k ξ τ) t s := by
  have hL : symmGeneratorCLM (electronH k ξ) (electronM p k ξ) (electronP p k ξ) =
      fun τ ↦ electronLMat p k ξ τ :=
    funext fun τ ↦ (electronLMat_def p k ξ τ).symm
  rw [electronPropagator_def, symmPropagator_def, hL]

/-- Joint $(t, \xi)$ $C^2$ regularity of a two-parameter linear propagator with fixed initial
time `s : ℝ` for a $C^2$ generator `L : ℝ × ℝ → (E →L[ℝ] E)`. -/
theorem contDiff_two_symmPropagator_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {L : ℝ × ℝ → (E →L[ℝ] E)} (hL : ContDiff ℝ 2 L) (s : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ TauCeti.linearPropagator (fun τ ↦ L (τ, q.2)) q.1 s) := by
  have hX := contDiff_two_parametric_dysonSeriesLeft hL
  have hY := (contDiff_two_parametric_dysonSeries hL.neg).comp
    ((contDiff_const (c := s)).prodMk (contDiff_snd : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ q.2)))
  refine contDiff_congr (hX.mul hY) fun q ↦ ?_
  rw [TauCeti.linearPropagator_def]
  rfl

/-- Joint $(t, \xi)$ $C^2$ regularity of `ionPropagator p k q.2 q.1 s` for `k ≠ 0` and fixed
`s : ℝ`. -/
theorem contDiff_two_ionPropagator_right (p : IonParams) {k : ℤ} (hk : k ≠ 0) (s : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ ionPropagator p k q.2 q.1 s) :=
  contDiff_congr (contDiff_two_symmPropagator_right (contDiff_two_ionLMat p hk) s)
    fun q ↦ ionPropagator_eq_linearPropagator p k q.2 q.1 s

/-- Joint $(t, \xi)$ $C^2$ regularity of `electronPropagator p k q.2 q.1 s` for `k ≠ 0` and fixed
`s : ℝ`. -/
theorem contDiff_two_electronPropagator_right (p : ElectronParams) {k : ℤ} (hk : k ≠ 0) (s : ℝ) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ electronPropagator p k q.2 q.1 s) :=
  contDiff_congr (contDiff_two_symmPropagator_right (contDiff_two_electronLMat p hk) s)
    fun q ↦ electronPropagator_eq_linearPropagator p k q.2 q.1 s

/-- Joint $(t, \xi)$ $C^2$ regularity of the ion Duhamel solution for arbitrary $C^2$ initial data
`aIn` and $C^2$ forcing `forcing`, when `k ≠ 0`. -/
theorem contDiff_two_ionDuhamel_forcing (p : IonParams) {k : ℤ} (hk : k ≠ 0)
    {aIn : ℝ → ℂ × ℂ} (haIn : ContDiff ℝ 2 aIn)
    {forcing : ℝ × ℝ → ℂ × ℂ} (hforcing : ContDiff ℝ 2 forcing) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      ionPropagator p k q.2 q.1 0 (aIn q.2) +
        ∫ s in (0 : ℝ)..q.1, ionPropagator p k q.2 q.1 s (forcing (s, q.2))) := by
  refine contDiff_congr (contDiff_two_symmDuhamel (contDiff_two_ionLMat p hk) haIn hforcing)
    fun q ↦ ?_
  rw [ionPropagator_eq_linearPropagator]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [ionPropagator_eq_linearPropagator]

/-- Joint $(t, \xi)$ $C^2$ regularity of the ion Duhamel solution with $C^2$ initial data `aIn`
and $C^2$ vorticity-density datum `fIn`, when `k ≠ 0`. -/
theorem contDiff_two_ionDuhamel (p : IonParams) {k : ℤ} (hk : k ≠ 0)
    {aIn : ℝ → ℂ × ℂ} (haIn : ContDiff ℝ 2 aIn)
    {fIn : ℝ → ℂ} (hfIn : ContDiff ℝ 2 fIn) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      ionPropagator p k q.2 q.1 0 (aIn q.2) +
        ∫ s in (0 : ℝ)..q.1,
          ionPropagator p k q.2 q.1 s (fIn q.2 • ionForcingVec k q.2 s)) := by
  have hforcing : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ fIn q.2 • ionForcingVec k q.2 q.1) :=
    ContDiff.smul (f := fun q : ℝ × ℝ ↦ fIn q.2)
      (g := fun q : ℝ × ℝ ↦ ionForcingVec k q.2 q.1)
      (hfIn.comp contDiff_snd) (contDiff_two_ionForcingVec hk)
  exact contDiff_two_ionDuhamel_forcing p hk haIn hforcing

/-- Joint $(t, \xi)$ $C^2$ regularity of the electron Duhamel solution for arbitrary $C^2$ initial
data `aIn` and $C^2$ forcing `forcing`, when `k ≠ 0`. -/
theorem contDiff_two_electronDuhamel_forcing (p : ElectronParams) {k : ℤ} (hk : k ≠ 0)
    {aIn : ℝ → ℂ × ℂ} (haIn : ContDiff ℝ 2 aIn)
    {forcing : ℝ × ℝ → ℂ × ℂ} (hforcing : ContDiff ℝ 2 forcing) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      electronPropagator p k q.2 q.1 0 (aIn q.2) +
        ∫ s in (0 : ℝ)..q.1, electronPropagator p k q.2 q.1 s (forcing (s, q.2))) := by
  refine contDiff_congr (contDiff_two_symmDuhamel (contDiff_two_electronLMat p hk) haIn hforcing)
    fun q ↦ ?_
  rw [electronPropagator_eq_linearPropagator]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by rw [electronPropagator_eq_linearPropagator]

/-- Joint $(t, \xi)$ $C^2$ regularity of the electron Duhamel solution with $C^2$ initial data
`aIn` and $C^2$ vorticity-density datum `fIn`, when `k ≠ 0`. -/
theorem contDiff_two_electronDuhamel (p : ElectronParams) {k : ℤ} (hk : k ≠ 0)
    {aIn : ℝ → ℂ × ℂ} (haIn : ContDiff ℝ 2 aIn)
    {fIn : ℝ → ℂ} (hfIn : ContDiff ℝ 2 fIn) :
    ContDiff ℝ 2 (fun q : ℝ × ℝ ↦
      electronPropagator p k q.2 q.1 0 (aIn q.2) +
        ∫ s in (0 : ℝ)..q.1,
          electronPropagator p k q.2 q.1 s (fIn q.2 • electronForcingVec k q.2 s)) := by
  have hforcing : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ fIn q.2 • electronForcingVec k q.2 q.1) :=
    ContDiff.smul (f := fun q : ℝ × ℝ ↦ fIn q.2)
      (g := fun q : ℝ × ℝ ↦ electronForcingVec k q.2 q.1)
      (hfIn.comp contDiff_snd) (contDiff_two_electronForcingVec hk)
  exact contDiff_two_electronDuhamel_forcing p hk haIn hforcing

end IonAndElectronSpecializations

end Papers.arxiv_2401_17102

end
