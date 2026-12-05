/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2402_02356.CentralizedSVRGMeasures

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Centralized SVRG Inner-Loop Algorithm and Progress Lemma (`arXiv:2402.02356v1`)

Formalizes the centralized proximal SVRG inner loop (`centSvrgInnerStep`, `centSvrgTapeW`,
`centSvrgStep`, `centSvrgTrace`), existence/uniqueness of the composite minimizer
(`existsUnique_minimizer_of_strongConvex`), and the single-epoch progress lemma `lem_SVRG`
(`appendix.tex:1148`) under standard Lean axioms.

## Main declarations

* `centSvrgInnerStep`, `centSvrgTapeW`, `centSvrgStep`, `centSvrgTrace`: centralized SVRG
  step, finite-tape rollout, epoch exit, and outer-loop trace.
* `existsUnique_minimizer_of_strongConvex`: unique minimizer of `f + ψ` when `0 < σf + σψ`.
* `lem_SVRG` (`appendix.tex:1148`): single-epoch geometric suboptimality bound for any unbiased
  variance-reduced estimator (`t₀ = 1` and `2 ≤ t₀`).

## Source correspondence

* `appendix.tex:1145-1152`: `lem_SVRG`.

## Formalization Notes

* `appendix.tex:1149`: the text writes `satisfies with \tilde{\nabla}_t = \nabla f(w_t)`,
  meaning unbiasedness `𝔼[\tilde{\nabla}_t] = \nabla f(w_t)` together with the variance bound
  `𝔼[‖\tilde{\nabla}_t - \nabla f(w_t)‖²] ≤ Q ‖w_0 - w_t‖²`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

private lemma aesm_of_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (φ : α → ℝ) : AEStronglyMeasurable φ μ :=
  Measurable.aestronglyMeasurable fun _ _ ↦ (Set.to_countable _).measurableSet

section CentSVRGAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single proximal inner step of centralized SVRG (`appendix.tex:1148`):
`w⁺ = prox_{η, ψ}(w - η • gradEst w0 w ω)`. -/
def centSvrgInnerStep {Ω : Type*} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (gradEst : H → H → Ω → H) (w0 : H) (ω : Ω) (w : H) : H :=
  TauCeti.proximalMap (fun z ↦ (ψ z : EReal)) ⟨η, hη⟩ (w - η • gradEst w0 w ω)

/-- `k`-step centralized SVRG inner trajectory `w^k` driven by a finite draw tape
`ξ : Fin k → Ω`. -/
def centSvrgTapeW {Ω : Type*} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (gradEst : H → H → Ω → H) (w0 : H) : (k : ℕ) → (Fin k → Ω) → H
  | 0, _ => w0
  | k + 1, ξ => centSvrgInnerStep ψ η hη gradEst w0 (ξ (Fin.last k))
      (centSvrgTapeW ψ η hη gradEst w0 k (fun s ↦ ξ s.castSucc))

@[simp] theorem centSvrgTapeW_zero {Ω : Type*} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (gradEst : H → H → Ω → H) (w0 : H) (ξ : Fin 0 → Ω) :
    centSvrgTapeW ψ η hη gradEst w0 0 ξ = w0 := by rfl

@[simp] theorem centSvrgTapeW_snoc {Ω : Type*} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (gradEst : H → H → Ω → H) (w0 : H) (k : ℕ) (ξ₀ : Fin k → Ω) (ω : Ω) :
    centSvrgTapeW ψ η hη gradEst w0 (k + 1) (Fin.snoc ξ₀ ω) =
      centSvrgInnerStep ψ η hη gradEst w0 ω (centSvrgTapeW ψ η hη gradEst w0 k ξ₀) := by
  simp only [centSvrgTapeW, Fin.snoc_last]; congr 2; ext s; simp [Fin.snoc_castSucc]

/-- One full centralized SVRG epoch output `w⁺ = w^{T+1}` at epoch sample `e = ⟨T, ξ⟩`. -/
def centSvrgStep {Ω : Type*} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (gradEst : H → H → Ω → H) (w0 : H) (e : CentEpochSample Ω) : H :=
  centSvrgTapeW ψ η hη gradEst w0 (e.1 + 1) e.2

/-- Outer-loop iterate `y^K` after `K` centralized SVRG epochs from `y0`. -/
def centSvrgTrace {Ω : Type*} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (gradEst : H → H → Ω → H) (y0 : H) : (K : ℕ) → (Fin K → CentEpochSample Ω) → H
  | 0, _ => y0
  | K + 1, ξ => centSvrgStep ψ η hη gradEst
      (centSvrgTrace ψ η hη gradEst y0 K (fun j ↦ ξ j.castSucc)) (ξ (Fin.last K))

@[simp] theorem centSvrgTrace_zero {Ω : Type*} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (gradEst : H → H → Ω → H) (y0 : H) (ξ : Fin 0 → CentEpochSample Ω) :
    centSvrgTrace ψ η hη gradEst y0 0 ξ = y0 := by rfl

@[simp] theorem centSvrgTrace_snoc {Ω : Type*} (ψ : H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (gradEst : H → H → Ω → H) (y0 : H) (K : ℕ) (ξ₀ : Fin K → CentEpochSample Ω)
    (e : CentEpochSample Ω) :
    centSvrgTrace ψ η hη gradEst y0 (K + 1) (Fin.snoc (α := fun _ ↦ CentEpochSample Ω) ξ₀ e) =
      centSvrgStep ψ η hη gradEst (centSvrgTrace ψ η hη gradEst y0 K ξ₀) e := by
  simp only [centSvrgTrace, Fin.snoc_last]; congr 2
  exact funext fun j ↦ by simp [Fin.snoc_castSucc]

end CentSVRGAlgorithm

section CentSVRGConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Existence and uniqueness of the composite global minimizer `x*` of `F = f + ψ` when
`0 < σf + σψ`. -/
theorem existsUnique_minimizer_of_strongConvex [CompleteSpace H] {f ψ : H → ℝ} {g : H → H}
    {L σf σψ : ℝ} (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_strong : StrongConvexOn univ σf f) (hψ_strong : StrongConvexOn univ σψ ψ)
    (hψ_cont : Continuous ψ) (hσf : 0 ≤ σf) (hσψ : 0 ≤ σψ) (hσ : 0 < σf + σψ) :
    ∃! xStar : H, IsMinOn (fun x ↦ f x + ψ x) univ xStar := by
  have _ := hσf; have _ := strongConvexOn_zero.mp (hψ_strong.mono hσψ)
  have hF_strong : StrongConvexOn univ (σf + σψ) (fun x ↦ f x + ψ x) :=
    ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ by
      have h1 := hf_strong.2 hx hy ha hb hab; have h2 := hψ_strong.2 hx hy ha hb hab
      simp only [smul_eq_mul] at h1 h2 ⊢; linarith⟩
  have hF_lsc : LowerSemicontinuousOn (fun x ↦ f x + ψ x) univ :=
    (hf_smooth.continuous.add hψ_cont).continuousOn.lowerSemicontinuousOn
  let zeroE : H → EReal := fun _ ↦ (0 : EReal)
  have hz_epi : Convex ℝ {p : H × ℝ | zeroE p.1 ≤ p.2} := by
    rw [show {p : H × ℝ | zeroE p.1 ≤ p.2} =
      {p | (if p.1 ∈ univ then ((0 : H → ℝ) p.1 : EReal) else ⊤) ≤ p.2} by ext p; simp [zeroE]]
    exact TauCeti.convexOn_iff_convex_epigraph_ite.mp (convexOn_const (0 : ℝ) convex_univ)
  obtain ⟨xStar, ⟨_, hmin⟩, huniq⟩ := TauCeti.existsUnique_isMinOn_compositeObj_of_strongConvexOn
    (G := fun x ↦ f x + ψ x) (ψ := zeroE) isClosed_univ (subset_univ _)
    (TauCeti.isProper_coe (0 : H → ℝ)) lowerSemicontinuous_const hz_epi hσ hF_strong hF_lsc
  have hdom : {x : H | zeroE x ≠ ⊤} = univ := by ext x; simp [zeroE]
  have hobj : TauCeti.compositeObj (fun x ↦ f x + ψ x) zeroE = fun x ↦ f x + ψ x := by
    ext x; simp [TauCeti.compositeObj_def, zeroE]
  rw [hdom, hobj] at hmin
  exact ⟨xStar, hmin, fun y hy ↦ huniq y ⟨EReal.coe_ne_top _, by rwa [hdom, hobj]⟩⟩

private lemma inner_le_mul_norm_sq_add_inv {η : ℝ} (hη : 0 < η) (a b : H) :
    ⟪a, b⟫ ≤ η * ‖a‖ ^ 2 + (4 * η)⁻¹ * ‖b‖ ^ 2 := by
  have hcs := real_inner_le_norm a b
  have hsq : 0 ≤ (Real.sqrt η * ‖a‖ - (2 * Real.sqrt η)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
  have hsη : (Real.sqrt η) ^ 2 = η := Real.sq_sqrt hη.le
  have hcross : 2 * (Real.sqrt η * ‖a‖) * ((2 * Real.sqrt η)⁻¹ * ‖b‖) = ‖a‖ * ‖b‖ := by
    field_simp [(Real.sqrt_pos.mpr hη).ne']
  have hpow : ((2 * Real.sqrt η)⁻¹) ^ 2 = (4 * η)⁻¹ := by rw [inv_pow, mul_pow, hsη]; ring
  rw [sub_sq, mul_pow, mul_pow, hsη, hpow, hcross] at hsq; linarith

private lemma norm_sub_sq_le_two_add_two (a b c : H) :
    ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  rw [show a - c = (a - b) + (b - c) by abel, norm_add_sq_real]
  have := real_inner_le_norm (a - b) (b - c); nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖)]

private lemma half_L_sub_inv_four_η_le_zero {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hηL : η ≤ (2 * L)⁻¹) : L / 2 - (4 * η)⁻¹ ≤ 0 := by
  by_cases hL0 : L = 0
  · subst hL0; rw [zero_div]; linarith [show 0 < (4 * η)⁻¹ by positivity]
  · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hinv : 2 * L ≤ η⁻¹ := by rwa [le_inv_comm₀ (by positivity) hη]
    linarith [show (4 * η)⁻¹ = η⁻¹ / 4 by ring]

private lemma centSvrgInnerStep_pointwise [CompleteSpace H] {Ω : Type*} {f ψ : H → ℝ} {g : H → H}
    {L σf σψ η : ℝ} (hf_smooth : TauCeti.HasLipschitzGrad L f g)
    (hf_strong : StrongConvexOn univ σf f) (hψ_strong : StrongConvexOn univ σψ ψ)
    (hψ_cont : Continuous ψ) (hη : 0 < η) (hσψ : 0 ≤ σψ)
    (gradEst : H → H → Ω → H) (w0 w u : H) (ω : Ω) :
    let wNext := centSvrgInnerStep ψ η hη.le gradEst w0 ω w
    let err := gradEst w0 w ω - g w
    (f wNext + ψ wNext) - (f u + ψ u) ≤
      (2 * η)⁻¹ * ‖w - u‖ ^ 2 - ((1 + σψ * η) / (2 * η)) * ‖wNext - u‖ ^ 2 -
        (σf / 2) * ‖w - u‖ ^ 2 + (L / 2 - (2 * η)⁻¹) * ‖wNext - w‖ ^ 2 +
        ⟪err, w - wNext⟫ - ⟪err, w - u⟫ := by
  intro wNext err
  have hsmooth := hf_smooth.apply_le_add_inner_add_div_norm_sq w wNext
  have hsc_f := hf_strong.add_inner_add_half_le_of_hasFDerivAt (hf_smooth.hasFDerivAt w) u
  have hmd := (mirror_desc hψ_strong hψ_cont hη hσψ (gradEst w0 w ω) w u).1
  change ⟪gradEst w0 w ω, w - u⟫ + ψ wNext - ψ u ≤ ⟪gradEst w0 w ω, w - wNext⟫ +
    ‖u - w‖ ^ 2 / (2 * η) - (1 + σψ * η) * ‖u - wNext‖ ^ 2 / (2 * η) -
    ‖w - wNext‖ ^ 2 / (2 * η) at hmd
  rw [show gradEst w0 w ω = g w + err by dsimp [err]; abel, inner_add_left, inner_add_left] at hmd
  have hgin : ⟪g w, wNext - w⟫ - ⟪g w, u - w⟫ - ⟪g w, w - u⟫ + ⟪g w, w - wNext⟫ = 0 := by
    simp only [inner_sub_right]; ring
  rw [norm_sub_rev u w] at hsc_f
  rw [norm_sub_rev u w, norm_sub_rev u wNext, norm_sub_rev w wNext, div_eq_inv_mul (‖w - u‖ ^ 2),
    show (1 + σψ * η) * ‖wNext - u‖ ^ 2 / (2 * η) =
      ((1 + σψ * η) / (2 * η)) * ‖wNext - u‖ ^ 2 by ring,
    div_eq_inv_mul (‖wNext - w‖ ^ 2)] at hmd
  linarith [hsmooth, hsc_f, hmd, hgin]

private lemma centSvrgInnerStep_bound [CompleteSpace H] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f ψ : H → ℝ} {g : H → H} {L σf σψ Q η : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_strong : StrongConvexOn univ σf f)
    (hψ_strong : StrongConvexOn univ σψ ψ) (hψ_cont : Continuous ψ)
    (hη : 0 < η) (hηL : η ≤ (2 * L)⁻¹) (hσψ : 0 ≤ σψ) (gradEst : H → H → Ω → H)
    (hunbiased : ∀ w0 w : H, ∫ ω, gradEst w0 w ω ∂μ = g w)
    (hvar : ∀ w0 w : H, ∫ ω, ‖gradEst w0 w ω - g w‖ ^ 2 ∂μ ≤ Q * ‖w0 - w‖ ^ 2)
    (w0 w u : H) :
    let wNext := fun ω ↦ centSvrgInnerStep ψ η hη.le gradEst w0 ω w
    ∫ ω, ((f (wNext ω) + ψ (wNext ω)) - (f u + ψ u)) ∂μ ≤
      (2 * η)⁻¹ * ‖w - u‖ ^ 2 - ((1 + σψ * η) / (2 * η)) * ∫ ω, ‖wNext ω - u‖ ^ 2 ∂μ -
        (σf / 2) * ‖w - u‖ ^ 2 + η * Q * ‖w0 - w‖ ^ 2 := by
  intro wNext
  have hL_coeff := half_L_sub_inv_four_η_le_zero hf_smooth.1 hη hηL
  have hpt : ∀ ω : Ω, (f (wNext ω) + ψ (wNext ω)) - (f u + ψ u) ≤
      (2 * η)⁻¹ * ‖w - u‖ ^ 2 - ((1 + σψ * η) / (2 * η)) * ‖wNext ω - u‖ ^ 2 -
        (σf / 2) * ‖w - u‖ ^ 2 + η * ‖gradEst w0 w ω - g w‖ ^ 2 -
        ⟪gradEst w0 w ω - g w, w - u⟫ := fun ω ↦ by
    have h1 := centSvrgInnerStep_pointwise hf_smooth hf_strong hψ_strong hψ_cont hη hσψ
      gradEst w0 w u ω
    have hy := inner_le_mul_norm_sq_add_inv hη (gradEst w0 w ω - g w) (w - wNext ω)
    rw [norm_sub_rev w (wNext ω)] at hy
    have hquad : (L / 2 - (2 * η)⁻¹) * ‖wNext ω - w‖ ^ 2 + (4 * η)⁻¹ * ‖wNext ω - w‖ ^ 2 ≤ 0 := by
      rw [← add_mul, show L / 2 - (2 * η)⁻¹ + (4 * η)⁻¹ = L / 2 - (4 * η)⁻¹ by
        field_simp [hη.ne']; ring]
      exact mul_nonpos_of_nonpos_of_nonneg hL_coeff (sq_nonneg _)
    dsimp only [wNext] at h1 hy hquad ⊢; linarith [h1, hy, hquad]
  have hint := integral_mono (μ := μ) .of_finite .of_finite hpt
  have herr0 : ∫ ω, ⟪gradEst w0 w ω - g w, w - u⟫ ∂μ = 0 := by
    rw [show (fun ω ↦ ⟪gradEst w0 w ω - g w, w - u⟫) =
        fun ω ↦ (innerSL ℝ (w - u)) (gradEst w0 w ω - g w) by
        ext ω; simp only [innerSL_apply_apply, real_inner_comm],
      (innerSL ℝ (w - u)).integral_comp_comm .of_finite, integral_sub .of_finite .of_finite,
      hunbiased w0 w, integral_const, probReal_univ, one_smul, sub_self, map_zero]
  conv_rhs at hint =>
    rw [integral_sub .of_finite .of_finite, herr0, sub_zero, integral_add .of_finite .of_finite,
      integral_sub .of_finite .of_finite, integral_sub .of_finite .of_finite, integral_const,
      integral_const]; simp only [probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  linarith [hint, mul_le_mul_of_nonneg_left (hvar w0 w) hη.le]

private lemma centSvrgInnerStep_bound_zero [CompleteSpace H] {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f ψ : H → ℝ} {g : H → H} {L σf σψ Q η : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_strong : StrongConvexOn univ σf f)
    (hψ_strong : StrongConvexOn univ σψ ψ) (hψ_cont : Continuous ψ)
    (hη : 0 < η) (hηL : η ≤ (2 * L)⁻¹) (hσf : 0 ≤ σf) (hσψ : 0 ≤ σψ)
    (gradEst : H → H → Ω → H)
    (hvar : ∀ w0 w : H, ∫ ω, ‖gradEst w0 w ω - g w‖ ^ 2 ∂μ ≤ Q * ‖w0 - w‖ ^ 2) (w0 u : H) :
    let wNext := fun ω ↦ centSvrgInnerStep ψ η hη.le gradEst w0 ω w0
    ∫ ω, ((f (wNext ω) + ψ (wNext ω)) - (f u + ψ u)) ∂μ ≤
      -(4 * η)⁻¹ * ∫ ω, ‖wNext ω - w0‖ ^ 2 ∂μ + η⁻¹ * ∫ ω, ⟪w0 - wNext ω, w0 - u⟫ ∂μ -
        ((σf + σψ) / 4) * ∫ ω, ‖wNext ω - u‖ ^ 2 ∂μ := by
  intro wNext
  rcases subsingleton_or_nontrivial H with _ | _
  · have h0 : ∀ ω, wNext ω = u := fun _ ↦ Subsingleton.elim _ _
    simp [h0, Subsingleton.elim w0 u]
  · have hσf_le_L := hf_strong.le_of_hasLipschitzGrad hf_smooth
    have hv0 : ∫ ω, ‖gradEst w0 w0 ω - g w0‖ ^ 2 ∂μ = 0 :=
      le_antisymm (by simpa using hvar w0 w0) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae : ∀ᵐ ω ∂μ, gradEst w0 w0 ω - g w0 = 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        .of_finite).mp hv0] with ω hω
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
    have hL_coeff : L / 2 + σf / 2 - (2 * η)⁻¹ ≤ (4 * η)⁻¹ := by
      by_cases hL0 : L = 0
      · subst hL0; have : σf = 0 := le_antisymm hσf_le_L hσf; subst this
        rw [zero_div]; linarith [show 0 < (2 * η)⁻¹ + (4 * η)⁻¹ by positivity]
      · have hL_pos : 0 < L := lt_of_le_of_ne hf_smooth.1 (Ne.symm hL0)
        have hinv : 2 * L ≤ η⁻¹ := by rwa [le_inv_comm₀ (by positivity) hη]
        linarith [show (2 * η)⁻¹ + (4 * η)⁻¹ = 3 * η⁻¹ / 4 by ring]
    have hae_le : ∀ᵐ ω ∂μ, (f (wNext ω) + ψ (wNext ω)) - (f u + ψ u) ≤
        -(4 * η)⁻¹ * ‖wNext ω - w0‖ ^ 2 + η⁻¹ * ⟪w0 - wNext ω, w0 - u⟫ -
          ((σf + σψ) / 4) * ‖wNext ω - u‖ ^ 2 := by
      filter_upwards [hae] with ω hω
      have h1 := centSvrgInnerStep_pointwise hf_smooth hf_strong hψ_strong hψ_cont hη hσψ
        gradEst w0 w0 u ω
      dsimp only at h1; rw [hω] at h1; simp only [inner_zero_left, add_zero, sub_zero] at h1
      have htri := norm_sub_sq_le_two_add_two (wNext ω) w0 u
      have hσf_bnd : -(σf / 2) * ‖w0 - u‖ ^ 2 ≤
          -(σf / 4) * ‖wNext ω - u‖ ^ 2 + (σf / 2) * ‖wNext ω - w0‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left (by linarith :
          ‖wNext ω - u‖ ^ 2 / 2 - ‖wNext ω - w0‖ ^ 2 ≤ ‖w0 - u‖ ^ 2) hσf]
      have hpol : 2 * ⟪w0 - wNext ω, w0 - u⟫ =
          ‖wNext ω - w0‖ ^ 2 + ‖w0 - u‖ ^ 2 - ‖wNext ω - u‖ ^ 2 := by
        rw [show wNext ω - u = (w0 - u) - (w0 - wNext ω) by abel,
          norm_sub_sq_real (w0 - u) (w0 - wNext ω), norm_sub_rev w0 (wNext ω),
          real_inner_comm]; ring
      have hpol_η : (2 * η)⁻¹ * (‖w0 - u‖ ^ 2 - ‖wNext ω - u‖ ^ 2) =
          -(2 * η)⁻¹ * ‖wNext ω - w0‖ ^ 2 + η⁻¹ * ⟪w0 - wNext ω, w0 - u⟫ := by
        field_simp [hη.ne']; linarith [hpol]
      have hstep_comb := mul_le_mul_of_nonneg_right (show L / 2 - (2 * η)⁻¹ + σf / 2 ≤
        -(4 * η)⁻¹ + (2 * η)⁻¹ by linarith [(show -(4 * η)⁻¹ + (2 * η)⁻¹ = (4 * η)⁻¹ by
          field_simp [hη.ne']; ring)]) (sq_nonneg ‖wNext ω - w0‖)
      have hψ_half : ((1 + σψ * η) / (2 * η)) * ‖wNext ω - u‖ ^ 2 =
          (2 * η)⁻¹ * ‖wNext ω - u‖ ^ 2 + (σψ / 2) * ‖wNext ω - u‖ ^ 2 := by field_simp [hη.ne']
      have hψ_bnd : (σψ / 4) * ‖wNext ω - u‖ ^ 2 ≤ (σψ / 2) * ‖wNext ω - u‖ ^ 2 := by
        nlinarith [mul_nonneg hσψ (sq_nonneg ‖wNext ω - u‖)]
      dsimp only [wNext] at h1 hσf_bnd hpol_η hstep_comb hψ_half hψ_bnd ⊢
      linarith [h1, hσf_bnd, hpol_η, hstep_comb, hψ_half, hψ_bnd]
    have hint := integral_mono_ae (μ := μ) .of_finite .of_finite hae_le
    conv_rhs at hint => rw [integral_sub .of_finite .of_finite, integral_add .of_finite .of_finite,
      integral_const_mul, integral_const_mul, integral_const_mul]
    exact hint

private lemma centSvrgTapeW_growth [CompleteSpace H] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f ψ : H → ℝ} {g : H → H} {L σf σψ Q η : ℝ} {t₀ : ℕ}
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_strong : StrongConvexOn univ σf f)
    (hψ_strong : StrongConvexOn univ σψ ψ) (hψ_cont : Continuous ψ)
    (hη : 0 < η) (hηL : η ≤ (2 * L)⁻¹) (hσf : 0 ≤ σf) (hσψ : 0 ≤ σψ)
    (hQ : 0 ≤ Q) (ht₀ : 0 < t₀) (hηQ : 4 * Q * (t₀ : ℝ) * η ^ 2 ≤ 1)
    (gradEst : H → H → Ω → H) (hunbiased : ∀ w0 w : H, ∫ ω, gradEst w0 w ω ∂μ = g w)
    (hvar : ∀ w0 w : H, ∫ ω, ‖gradEst w0 w ω - g w‖ ^ 2 ∂μ ≤ Q * ‖w0 - w‖ ^ 2)
    {xStar : H} (hxStar : IsMinOn (fun x ↦ f x + ψ x) univ xStar) (w0 : H) (t : ℕ) :
    let wTape := fun s ξ ↦ centSvrgTapeW ψ η hη.le gradEst w0 s ξ
    ∫ ξ, ‖wTape t ξ - xStar‖ ^ 2 ∂centTapeMeasure t μ ≤
      2 * ‖w0 - xStar‖ ^ 2 * (1 + (t₀ : ℝ)⁻¹) ^ t := by
  intro wTape
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  have hQ_p : 4 * Q * η ^ 2 ≤ (t₀ : ℝ)⁻¹ := by
    rw [show 4 * Q * η ^ 2 = (4 * Q * (t₀ : ℝ) * η ^ 2) * (t₀ : ℝ)⁻¹ by field_simp [ht₀_pos.ne']]
    exact mul_le_of_le_one_left (inv_nonneg.mpr ht₀_pos.le) hηQ
  set D : ℕ → ℝ := fun s ↦ ∫ ξ, ‖wTape s ξ - xStar‖ ^ 2 ∂centTapeMeasure s μ
  have hrec : ∀ s : ℕ, D (s + 1) ≤ (1 + (t₀ : ℝ)⁻¹) * D s + (t₀ : ℝ)⁻¹ * ‖w0 - xStar‖ ^ 2 := by
    intro s
    have hstep : ∀ ξ₀ : Fin s → Ω, 0 ≤ (2 * η)⁻¹ * ‖wTape s ξ₀ - xStar‖ ^ 2 -
        ((1 + σψ * η) / (2 * η)) * ∫ ω, ‖wTape (s + 1) (Fin.snoc ξ₀ ω) - xStar‖ ^ 2 ∂μ -
        (σf / 2) * ‖wTape s ξ₀ - xStar‖ ^ 2 + η * Q * ‖w0 - wTape s ξ₀‖ ^ 2 := fun ξ₀ ↦ by
      have h0 : (0 : ℝ) ≤ ∫ ω, ((f (wTape (s + 1) (Fin.snoc ξ₀ ω)) +
          ψ (wTape (s + 1) (Fin.snoc ξ₀ ω))) - (f xStar + ψ xStar)) ∂μ :=
        integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _))
      have hb := centSvrgInnerStep_bound μ hf_smooth hf_strong hψ_strong hψ_cont hη hηL hσψ
        gradEst hunbiased hvar w0 (wTape s ξ₀) xStar
      dsimp only [wTape] at h0 hb ⊢; simp_rw [centSvrgTapeW_snoc] at h0 ⊢; exact h0.trans hb
    have := isProbabilityMeasure_centTapeMeasure s μ
    have hint_step := integral_mono (μ := centTapeMeasure s μ) (integrable_const (0 : ℝ)) .of_finite
      hstep
    rw [integral_zero] at hint_step
    conv_rhs at hint_step => rw [integral_add .of_finite .of_finite, integral_sub .of_finite
      .of_finite, integral_sub .of_finite .of_finite, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    have hDs : ∫ ξ, ‖wTape s ξ - xStar‖ ^ 2 ∂centTapeMeasure s μ = D s := rfl
    have hDs1 : ∫ ξ₀, (∫ ω, ‖wTape (s + 1) (Fin.snoc ξ₀ ω) - xStar‖ ^ 2 ∂μ)
        ∂centTapeMeasure s μ = D (s + 1) :=
      (integral_centTapeMeasure_succ s μ (fun ξ ↦ ‖wTape (s + 1) ξ - xStar‖ ^ 2)).symm
    rw [hDs, hDs1] at hint_step
    have hw0_bnd : ∫ ξ₀, ‖w0 - wTape s ξ₀‖ ^ 2 ∂centTapeMeasure s μ ≤
        2 * D s + 2 * ‖w0 - xStar‖ ^ 2 := by
      have hi := integral_mono (μ := centTapeMeasure s μ) .of_finite .of_finite
        (fun ξ₀ : Fin s → Ω ↦ norm_sub_sq_le_two_add_two w0 xStar (wTape s ξ₀))
      rw [integral_add .of_finite .of_finite, integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
      simp_rw [norm_sub_rev xStar] at hi; rw [hDs] at hi; linarith [hi]
    have hD_nn : 0 ≤ D s := integral_nonneg fun _ ↦ sq_nonneg _
    have hle_coeff : (2 * η)⁻¹ ≤ (1 + σψ * η) / (2 * η) := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (mul_nonneg hσψ hη.le))
    have hσψ_ge : (2 * η)⁻¹ * D (s + 1) ≤ ((1 + σψ * η) / (2 * η)) * D (s + 1) :=
      mul_le_mul_of_nonneg_right hle_coeff (integral_nonneg fun _ ↦ sq_nonneg _)
    have h1 : (2 * η)⁻¹ * D (s + 1) ≤
        (2 * η)⁻¹ * D s + η * Q * (2 * D s + 2 * ‖w0 - xStar‖ ^ 2) := by
      linarith [hint_step, hσψ_ge, show 0 ≤ (σf / 2) * D s from mul_nonneg (by positivity) hD_nn,
        mul_le_mul_of_nonneg_left hw0_bnd (mul_nonneg hη.le hQ)]
    have h2 : D (s + 1) ≤ (1 + 4 * Q * η ^ 2) * D s + 4 * Q * η ^ 2 * ‖w0 - xStar‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * η)
      rwa [show 2 * η * ((2 * η)⁻¹ * D (s + 1)) = D (s + 1) by field_simp [hη.ne'],
        show 2 * η * ((2 * η)⁻¹ * D s + η * Q * (2 * D s + 2 * ‖w0 - xStar‖ ^ 2)) =
          (1 + 4 * Q * η ^ 2) * D s + 4 * Q * η ^ 2 * ‖w0 - xStar‖ ^ 2 by
        field_simp [hη.ne']; ring] at hmul
    linarith [mul_le_mul_of_nonneg_right (by linarith : 1 + 4 * Q * η ^ 2 ≤ 1 + (t₀ : ℝ)⁻¹) hD_nn,
      mul_le_mul_of_nonneg_right hQ_p (sq_nonneg ‖w0 - xStar‖)]
  have hshift : ∀ s : ℕ, D s + ‖w0 - xStar‖ ^ 2 ≤ 2 * ‖w0 - xStar‖ ^ 2 * (1 + (t₀ : ℝ)⁻¹) ^ s := by
    intro s; induction s with
    | zero =>
      have := isProbabilityMeasure_centTapeMeasure 0 μ
      simp [D, wTape, integral_const, probReal_univ]; linarith
    | succ s ih =>
      have hs := hrec s
      calc D (s + 1) + ‖w0 - xStar‖ ^ 2 ≤ (1 + (t₀ : ℝ)⁻¹) * (D s + ‖w0 - xStar‖ ^ 2) := by linarith
        _ ≤ (1 + (t₀ : ℝ)⁻¹) * (2 * ‖w0 - xStar‖ ^ 2 * (1 + (t₀ : ℝ)⁻¹) ^ s) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = 2 * ‖w0 - xStar‖ ^ 2 * (1 + (t₀ : ℝ)⁻¹) ^ (s + 1) := by rw [pow_succ]; ring
  linarith [hshift t, sq_nonneg ‖w0 - xStar‖]

private lemma centSvrgTapeW_F_abs_le [CompleteSpace H] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f ψ : H → ℝ} {g : H → H} {L σf σψ Q η : ℝ}
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_strong : StrongConvexOn univ σf f)
    (hψ_strong : StrongConvexOn univ σψ ψ) (hψ_cont : Continuous ψ)
    (hη : 0 < η) (hηL : η ≤ (2 * L)⁻¹) (hσf : 0 ≤ σf) (hσψ : 0 ≤ σψ) (hQ : 0 ≤ Q)
    (gradEst : H → H → Ω → H)
    (hvar : ∀ w0 w : H, ∫ ω, ‖gradEst w0 w ω - g w‖ ^ 2 ∂μ ≤ Q * ‖w0 - w‖ ^ 2)
    {xStar : H} (hxStar : IsMinOn (fun x ↦ f x + ψ x) univ xStar) (w0 u : H) (t : ℕ) :
    let wTape := fun s ξ ↦ centSvrgTapeW ψ η hη.le gradEst w0 s ξ
    let Dstar := fun s ↦ ∫ ξ, ‖wTape s ξ - xStar‖ ^ 2 ∂centTapeMeasure s μ
    ∫ ξ, |(f (wTape (t + 1) ξ) + ψ (wTape (t + 1) ξ)) - (f u + ψ u)|
        ∂centTapeMeasure (t + 1) μ ≤
      |(f xStar + ψ xStar) - (f u + ψ u)| + (η⁻¹ + 3 * η * Q) * Dstar t +
        3 * η * Q * ‖w0 - xStar‖ ^ 2 := by
  intro wTape Dstar
  have hL_coeff := half_L_sub_inv_four_η_le_zero hf_smooth.1 hη hηL
  have hpt : ∀ w : H, ∀ ω : Ω,
      let wNext := centSvrgInnerStep ψ η hη.le gradEst w0 ω w
      |(f wNext + ψ wNext) - (f u + ψ u)| ≤ |(f xStar + ψ xStar) - (f u + ψ u)| +
        η⁻¹ * ‖w - xStar‖ ^ 2 + (3 * η / 2) * ‖gradEst w0 w ω - g w‖ ^ 2 := fun w ω ↦ by
    intro wNext
    have hlow : (f xStar + ψ xStar) - (f u + ψ u) ≤ (f wNext + ψ wNext) - (f u + ψ u) := by
      linarith [show f xStar + ψ xStar ≤ f wNext + ψ wNext from hxStar (mem_univ _)]
    have h1 := centSvrgInnerStep_pointwise hf_smooth hf_strong hψ_strong hψ_cont hη hσψ
      gradEst w0 w xStar ω
    have hy1 := inner_le_mul_norm_sq_add_inv hη (gradEst w0 w ω - g w) (w - wNext)
    rw [norm_sub_rev w wNext] at hy1
    have hy2 := inner_le_mul_norm_sq_add_inv (by positivity : 0 < η / 2)
      (-(gradEst w0 w ω - g w)) (w - xStar)
    rw [inner_neg_left, norm_neg, show (4 * (η / 2))⁻¹ = (2 * η)⁻¹ by ring] at hy2
    have hquad : (L / 2 - (2 * η)⁻¹) * ‖wNext - w‖ ^ 2 + (4 * η)⁻¹ * ‖wNext - w‖ ^ 2 ≤ 0 := by
      rw [← add_mul, show L / 2 - (2 * η)⁻¹ + (4 * η)⁻¹ = L / 2 - (4 * η)⁻¹ by
        field_simp [hη.ne']; ring]
      exact mul_nonpos_of_nonpos_of_nonneg hL_coeff (sq_nonneg _)
    have hupp_x : (f wNext + ψ wNext) - (f xStar + ψ xStar) ≤
        η⁻¹ * ‖w - xStar‖ ^ 2 + (3 * η / 2) * ‖gradEst w0 w ω - g w‖ ^ 2 := by
      have hσf_nn : 0 ≤ (σf / 2) * ‖w - xStar‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have hσψ_nn : 0 ≤ ((1 + σψ * η) / (2 * η)) * ‖wNext - xStar‖ ^ 2 :=
        mul_nonneg (div_nonneg (by nlinarith) (by positivity)) (sq_nonneg _)
      have h2x : (2 * η)⁻¹ * ‖w - xStar‖ ^ 2 + (2 * η)⁻¹ * ‖w - xStar‖ ^ 2 =
          η⁻¹ * ‖w - xStar‖ ^ 2 := by rw [← add_mul]; field_simp [hη.ne']; ring
      have hη_add : η * ‖gradEst w0 w ω - g w‖ ^ 2 + (η / 2) * ‖gradEst w0 w ω - g w‖ ^ 2 =
          (3 * η / 2) * ‖gradEst w0 w ω - g w‖ ^ 2 := by ring
      dsimp only [wNext] at h1 hy1 hy2 hquad hσψ_nn ⊢
      linarith [h1, hy1, hy2, hquad, hσf_nn, hσψ_nn, h2x, hη_add]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : 0 ≤ η⁻¹ * ‖w - xStar‖ ^ 2 + (3 * η / 2) * ‖gradEst w0 w ω - g w‖ ^ 2 := by positivity
      linarith [hlow, neg_le_abs ((f xStar + ψ xStar) - (f u + ψ u))]
    · linarith [hupp_x, le_abs_self ((f xStar + ψ xStar) - (f u + ψ u))]
  rw [integral_centTapeMeasure_succ]
  have hfiber : ∀ ξ₀ : Fin t → Ω,
      ∫ ω, |(f (wTape (t + 1) (Fin.snoc ξ₀ ω)) + ψ (wTape (t + 1) (Fin.snoc ξ₀ ω))) -
          (f u + ψ u)| ∂μ ≤
        |(f xStar + ψ xStar) - (f u + ψ u)| + η⁻¹ * ‖wTape t ξ₀ - xStar‖ ^ 2 +
          (3 * η / 2) * Q * (2 * ‖wTape t ξ₀ - xStar‖ ^ 2 + 2 * ‖w0 - xStar‖ ^ 2) := fun ξ₀ ↦ by
    have hm := integral_mono (μ := μ) .of_finite .of_finite (fun ω ↦ hpt (wTape t ξ₀) ω)
    rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_const,
      integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, one_mul,
      integral_const_mul] at hm
    have htri : ‖w0 - wTape t ξ₀‖ ^ 2 ≤ 2 * ‖wTape t ξ₀ - xStar‖ ^ 2 + 2 * ‖w0 - xStar‖ ^ 2 := by
      simpa only [norm_sub_rev w0 (wTape t ξ₀), norm_sub_rev xStar w0] using
        norm_sub_sq_le_two_add_two (wTape t ξ₀) xStar w0
    have hv := mul_le_mul_of_nonneg_left ((hvar w0 (wTape t ξ₀)).trans
      (mul_le_mul_of_nonneg_left htri hQ)) (by positivity : 0 ≤ 3 * η / 2)
    simp only [wTape, centSvrgTapeW_snoc] at hm ⊢; nlinarith
  have := isProbabilityMeasure_centTapeMeasure t μ
  have hout := integral_mono (μ := centTapeMeasure t μ) .of_finite .of_finite hfiber
  rw [integral_add .of_finite .of_finite, integral_add .of_finite .of_finite, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
    integral_add .of_finite .of_finite, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hout
  have hD : ∫ ξ₀, ‖wTape t ξ₀ - xStar‖ ^ 2 ∂centTapeMeasure t μ = Dstar t := rfl
  rw [hD] at hout; linarith [hout]

private lemma integrable_tape_sq_of_Dstar {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : unitInterval} {wTape : (s : ℕ) → (Fin s → Ω) → H} {xStar : H} {Dstar : ℕ → ℝ}
    (hDstar_def : ∀ s, Dstar s = ∫ ξ, ‖wTape s ξ - xStar‖ ^ 2 ∂centTapeMeasure s μ)
    (hint : Integrable Dstar (geometricMeasure p)) (v : H) :
    Integrable (fun t : ℕ ↦ ∫ ξ, ‖wTape t ξ - v‖ ^ 2 ∂centTapeMeasure t μ)
      (geometricMeasure p) := by
  refine ((hint.const_mul 2).add (integrable_const (2 * ‖xStar - v‖ ^ 2))).mono'
    MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have := isProbabilityMeasure_centTapeMeasure t μ
  have hm := integral_mono (μ := centTapeMeasure t μ) .of_finite .of_finite
    (fun ξ : Fin t → Ω ↦ norm_sub_sq_le_two_add_two (wTape t ξ) xStar v)
  rwa [integral_add .of_finite .of_finite, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, ← hDstar_def t] at hm

private lemma integrable_epoch_sq_of_Dstar {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {p : unitInterval} {wTape : (s : ℕ) → (Fin s → Ω) → H} {xStar : H} {Dstar : ℕ → ℝ}
    (hDstar_def : ∀ s, Dstar s = ∫ ξ, ‖wTape s ξ - xStar‖ ^ 2 ∂centTapeMeasure s μ)
    (hint : Integrable (fun t : ℕ ↦ Dstar (t + 1)) (geometricMeasure p)) (v : H) :
    Integrable (fun e : CentEpochSample Ω ↦ ‖wTape (e.1 + 1) e.2 - v‖ ^ 2)
      (centEpochMeasure μ p) := by
  rw [integrable_centEpochMeasure_iff_geometric]
  refine ((hint.const_mul 2).add (integrable_const (2 * ‖xStar - v‖ ^ 2))).mono'
    MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := isProbabilityMeasure_centTapeMeasure (t + 1) μ
  have hm := integral_mono (μ := centTapeMeasure (t + 1) μ) .of_finite .of_finite
    (fun ξ : Fin (t + 1) → Ω ↦ norm_sub_sq_le_two_add_two (wTape (t + 1) ξ) xStar v)
  rwa [integral_add .of_finite .of_finite, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, ← hDstar_def (t + 1)] at hm

/-- **Centralized SVRG Inner-Epoch Lemma (`appendix.tex:1148`, `lem:SVRG`)**:
For any unbiased stochastic gradient estimator `gradEst` satisfying
`𝔼[‖gradEst w0 w - g w‖²] ≤ Q ‖w0 - w‖²`, any `0 < t₀` (geometric rate `p = 1 / t₀`), and any
stepsize `0 < η ≤ (2 L)⁻¹` with `4 Q t₀ η² ≤ 1`, the random epoch output `w⁺` satisfies
`𝔼[F(w⁺) - F u] ≤ -(4 t₀ η)⁻¹ 𝔼[‖w⁺ - w0‖²] + (t₀ η)⁻¹ 𝔼[⟪w0 - w⁺, w0 - u⟫] - (σ / 4) 𝔼[‖w⁺ - u‖²]`
(proved under standard Lean axioms for both `t₀ = 1` and `2 ≤ t₀`). -/
theorem lem_SVRG [CompleteSpace H] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f ψ : H → ℝ} {g : H → H} {L σf σψ Q η : ℝ} {t₀ : ℕ}
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_strong : StrongConvexOn univ σf f)
    (hψ_strong : StrongConvexOn univ σψ ψ) (hψ_cont : Continuous ψ)
    (hσf : 0 ≤ σf) (hσψ : 0 ≤ σψ) (hσ : 0 < σf + σψ) (hQ : 0 ≤ Q) (ht₀ : 0 < t₀)
    (hη : 0 < η) (hηL : η ≤ (2 * L)⁻¹) (hηQ : 4 * Q * (t₀ : ℝ) * η ^ 2 ≤ 1)
    (gradEst : H → H → Ω → H)
    (hunbiased : ∀ w0 w : H, ∫ ω, gradEst w0 w ω ∂μ = g w)
    (hvar : ∀ w0 w : H, ∫ ω, ‖gradEst w0 w ω - g w‖ ^ 2 ∂μ ≤ Q * ‖w0 - w‖ ^ 2)
    (w0 u : H) :
    let p : unitInterval := ⟨(t₀ : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg t₀),
      inv_le_one_of_one_le₀ (by exact_mod_cast ht₀)⟩
    let F : H → ℝ := fun x ↦ f x + ψ x
    let wPlus : CentEpochSample Ω → H := centSvrgStep ψ η hη.le gradEst w0
    Integrable (fun e ↦ F (wPlus e) - F u) (centEpochMeasure μ p) ∧
      Integrable (fun e ↦ ‖wPlus e - w0‖ ^ 2) (centEpochMeasure μ p) ∧
      Integrable (fun e ↦ ‖wPlus e - u‖ ^ 2) (centEpochMeasure μ p) ∧
      Integrable (fun e ↦ ⟪w0 - wPlus e, w0 - u⟫) (centEpochMeasure μ p) ∧
      ∫ e, (F (wPlus e) - F u) ∂centEpochMeasure μ p ≤
        -(4 * (t₀ : ℝ) * η)⁻¹ * ∫ e, ‖wPlus e - w0‖ ^ 2 ∂centEpochMeasure μ p +
          ((t₀ : ℝ) * η)⁻¹ * ∫ e, ⟪w0 - wPlus e, w0 - u⟫ ∂centEpochMeasure μ p -
          ((σf + σψ) / 4) * ∫ e, ‖wPlus e - u‖ ^ 2 ∂centEpochMeasure μ p := by
  intro p F wPlus
  have := isProbabilityMeasure_centEpochMeasure μ p
  have := measurableSingletonClass_centEpochSample Ω
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  have hp_pos : 0 < (p : ℝ) := inv_pos.mpr ht₀_pos
  have hp_ne : p ≠ 0 := fun h0 ↦ by have : (p : ℝ) = 0 := congrArg Subtype.val h0; linarith
  by_cases ht1 : t₀ = 1
  · subst ht1
    have hp1 : p = 1 := Subtype.ext (by simp [p])
    have hgeom1 : geometricMeasure p = Measure.dirac 0 :=
      hp1 ▸ TauCeti.Probability.geometricMeasure_one
    have hint_of : ∀ φ : CentEpochSample Ω → ℝ, Integrable φ (centEpochMeasure μ p) := fun φ ↦ by
      rw [integrable_centEpochMeasure_iff_geometric, hgeom1]; exact integrable_dirac eNorm_lt_top
    have ht1_eq : ∀ φ : CentEpochSample Ω → ℝ,
        ∫ e, φ e ∂centEpochMeasure μ p = ∫ ω : Ω, φ ⟨0, Fin.snoc Fin.elim0 ω⟩ ∂μ := fun φ ↦ by
      rw [integral_centEpochMeasure_eq_geometric μ p (hint_of φ), hgeom1, integral_dirac,
        integral_centTapeMeasure_succ 0 μ (fun ξ ↦ φ ⟨0, ξ⟩)]
      have := isProbabilityMeasure_centTapeMeasure 0 μ
      simp_rw [fun ξ₀ : Fin 0 → Ω ↦ Subsingleton.elim ξ₀ Fin.elim0]
      simp [integral_const, probReal_univ]
    refine ⟨hint_of _, hint_of _, hint_of _, hint_of _, ?_⟩
    rw [ht1_eq, ht1_eq, ht1_eq, ht1_eq]
    simp_rw [show ∀ ω : Ω, wPlus ⟨0, Fin.snoc Fin.elim0 ω⟩ =
        centSvrgInnerStep ψ η hη.le gradEst w0 ω w0 from fun _ ↦ by
      simp [wPlus, centSvrgStep, centSvrgTapeW_snoc], Nat.cast_one, one_mul, mul_one]
    exact centSvrgInnerStep_bound_zero μ hf_smooth hf_strong hψ_strong hψ_cont hη hηL hσf hσψ
      gradEst hvar w0 u
  · have ht2 : 2 ≤ t₀ := by omega
    have hp_le_half : (p : ℝ) ≤ 1 / 2 :=
      ((inv_le_inv₀ ht₀_pos (by norm_num : (0 : ℝ) < 2)).mpr
        (by exact_mod_cast ht2)).trans_eq (by norm_num)
    obtain ⟨xStar, hxStar, _⟩ := existsUnique_minimizer_of_strongConvex hf_smooth hf_strong
      hψ_strong hψ_cont hσf hσψ hσ
    have hpow_int : Integrable (fun t : ℕ ↦ (1 + (t₀ : ℝ)⁻¹) ^ t) (geometricMeasure p) := by
      rw [TauCeti.Probability.integrable_pow_geometricMeasure_iff hp_ne,
        show (1 - (p : ℝ)) * (1 + (t₀ : ℝ)⁻¹) = 1 - (p : ℝ) ^ 2 by
          change (1 - (p : ℝ)) * (1 + (p : ℝ)) = 1 - (p : ℝ) ^ 2; ring,
        abs_of_nonneg (by nlinarith [p.2.1, p.2.2])]
      nlinarith [sq_pos_of_pos hp_pos]
    set wTape : (s : ℕ) → (Fin s → Ω) → H := centSvrgTapeW ψ η hη.le gradEst w0
    set Dstar : ℕ → ℝ := fun s ↦ ∫ ξ, ‖wTape s ξ - xStar‖ ^ 2 ∂centTapeMeasure s μ
    have hDstar_le : ∀ s : ℕ, Dstar s ≤ 2 * ‖w0 - xStar‖ ^ 2 * (1 + (t₀ : ℝ)⁻¹) ^ s :=
      fun s ↦ centSvrgTapeW_growth μ hf_smooth hf_strong hψ_strong hψ_cont hη hηL hσf hσψ hQ
        ht₀ hηQ gradEst hunbiased hvar hxStar w0 s
    have hint_Dstar : Integrable Dstar (geometricMeasure p) :=
      (hpow_int.const_mul (2 * ‖w0 - xStar‖ ^ 2)).mono'
        MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hDstar_le t)
    have hint_Dstar_succ : Integrable (fun t : ℕ ↦ Dstar (t + 1)) (geometricMeasure p) :=
      (hpow_int.const_mul (2 * (1 + (t₀ : ℝ)⁻¹) * ‖w0 - xStar‖ ^ 2)).mono'
        MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact (hDstar_le (t + 1)).trans_eq (by rw [pow_succ]; ring))
    have hint_norm_u : Integrable (fun e ↦ ‖wPlus e - u‖ ^ 2) (centEpochMeasure μ p) :=
      integrable_epoch_sq_of_Dstar μ (fun _ ↦ rfl) hint_Dstar_succ u
    have hint_norm_w0 : Integrable (fun e ↦ ‖wPlus e - w0‖ ^ 2) (centEpochMeasure μ p) :=
      integrable_epoch_sq_of_Dstar μ (fun _ ↦ rfl) hint_Dstar_succ w0
    have hint_inn : Integrable (fun e ↦ ⟪w0 - wPlus e, w0 - u⟫) (centEpochMeasure μ p) := by
      refine ((hint_norm_w0.add (integrable_const (‖w0 - u‖ ^ 2))).div_const 2).mono'
        (aesm_of_countable _ _) (ae_of_all _ fun e ↦ ?_)
      have hcs := abs_real_inner_le_norm (w0 - wPlus e) (w0 - u)
      rw [norm_sub_rev w0 (wPlus e)] at hcs
      simp only [Pi.add_apply]
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (‖wPlus e - w0‖ - ‖w0 - u‖)]
    have hint_F : Integrable (fun e ↦ F (wPlus e) - F u) (centEpochMeasure μ p) := by
      rw [integrable_centEpochMeasure_iff_geometric]
      refine (((integrable_const |(f xStar + ψ xStar) - (f u + ψ u)|).add
          (hint_Dstar.const_mul (η⁻¹ + 3 * η * Q))).add
        (integrable_const (3 * η * Q * ‖w0 - xStar‖ ^ 2))).mono'
        MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa only [Pi.add_apply, Real.norm_eq_abs, F, wPlus, centSvrgStep, wTape, Dstar] using
        centSvrgTapeW_F_abs_le μ hf_smooth hf_strong hψ_strong hψ_cont hη hηL hσf hσψ hQ
          gradEst hvar hxStar w0 u t
    refine ⟨hint_F, hint_norm_w0, hint_norm_u, hint_inn, ?_⟩
    set A : ℕ → ℝ := fun s ↦ ∫ ξ, ‖wTape s ξ - u‖ ^ 2 ∂centTapeMeasure s μ
    set B : ℕ → ℝ := fun s ↦ ∫ ξ, ‖wTape s ξ - w0‖ ^ 2 ∂centTapeMeasure s μ
    have hint_A := integrable_tape_sq_of_Dstar μ (fun _ ↦ rfl) hint_Dstar u
    have hint_B := integrable_tape_sq_of_Dstar μ (fun _ ↦ rfl) hint_Dstar w0
    have hint_A1 : Integrable (fun t ↦ A (t + 1)) (geometricMeasure p) := by
      simpa only [A, wPlus, centSvrgStep, wTape, Real.norm_eq_abs, abs_sq] using
        (integrable_centEpochMeasure_iff_geometric μ p (fun e ↦ ‖wPlus e - u‖ ^ 2)).mp hint_norm_u
    have hint_B1 : Integrable (fun t ↦ B (t + 1)) (geometricMeasure p) := by
      simpa only [B, wPlus, centSvrgStep, wTape, Real.norm_eq_abs, abs_sq] using
        (integrable_centEpochMeasure_iff_geometric μ p (fun e ↦ ‖wPlus e - w0‖ ^ 2)).mp hint_norm_w0
    have hstep_t : ∀ t : ℕ, ∫ ξ, (F (wPlus ⟨t, ξ⟩) - F u) ∂centTapeMeasure (t + 1) μ ≤
        (2 * η)⁻¹ * A t - (2 * η)⁻¹ * A (t + 1) - (σψ / 2) * A (t + 1) - (σf / 2) * A t +
          η * Q * B t := fun t ↦ by
      have hξ : ∀ ξ₀ : Fin t → Ω, ∫ ω, (F (wTape (t + 1) (Fin.snoc ξ₀ ω)) - F u) ∂μ ≤
          (2 * η)⁻¹ * ‖wTape t ξ₀ - u‖ ^ 2 - ((1 + σψ * η) / (2 * η)) *
            ∫ ω, ‖wTape (t + 1) (Fin.snoc ξ₀ ω) - u‖ ^ 2 ∂μ -
          (σf / 2) * ‖wTape t ξ₀ - u‖ ^ 2 + η * Q * ‖w0 - wTape t ξ₀‖ ^ 2 := fun ξ₀ ↦ by
        have hb := centSvrgInnerStep_bound μ hf_smooth hf_strong hψ_strong hψ_cont hη hηL hσψ
          gradEst hunbiased hvar w0 (wTape t ξ₀) u
        dsimp only [F, wTape] at hb ⊢; simpa only [centSvrgTapeW_snoc] using hb
      have := isProbabilityMeasure_centTapeMeasure t μ
      have hi := integral_mono (μ := centTapeMeasure t μ) .of_finite .of_finite hξ
      conv_rhs at hi =>
        rw [integral_add .of_finite .of_finite, integral_sub .of_finite .of_finite,
          integral_sub .of_finite .of_finite,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      rw [integral_centTapeMeasure_succ t μ (fun ξ ↦ F (wPlus ⟨t, ξ⟩) - F u),
        show (fun ξ₀ : Fin t → Ω ↦ ∫ ω, (F (wPlus ⟨t, Fin.snoc ξ₀ ω⟩) - F u) ∂μ) =
          fun ξ₀ ↦ ∫ ω, (F (wTape (t + 1) (Fin.snoc ξ₀ ω)) - F u) ∂μ from rfl]
      rw [← integral_centTapeMeasure_succ t μ (fun ξ ↦ ‖wTape (t + 1) ξ - u‖ ^ 2),
        show ∫ ξ₀, ‖w0 - wTape t ξ₀‖ ^ 2 ∂centTapeMeasure t μ = B t by
          simp_rw [norm_sub_rev w0]; rfl] at hi
      linarith [hi, show ((1 + σψ * η) / (2 * η)) * A (t + 1) =
        (2 * η)⁻¹ * A (t + 1) + (σψ / 2) * A (t + 1) by field_simp [hη.ne']]
    have hIA12 : Integrable (fun t ↦ (2 * η)⁻¹ * A t - (2 * η)⁻¹ * A (t + 1))
        (geometricMeasure p) := (hint_A.const_mul _).sub (hint_A1.const_mul _)
    have hIA123 : Integrable (fun t ↦ (2 * η)⁻¹ * A t - (2 * η)⁻¹ * A (t + 1) -
        (σψ / 2) * A (t + 1)) (geometricMeasure p) := hIA12.sub (hint_A1.const_mul _)
    have hIA1234 : Integrable (fun t ↦ (2 * η)⁻¹ * A t - (2 * η)⁻¹ * A (t + 1) -
        (σψ / 2) * A (t + 1) - (σf / 2) * A t) (geometricMeasure p) :=
      hIA123.sub (hint_A.const_mul _)
    have hgeom_F := integral_mono ((integrable_centEpochMeasure_iff_geometric μ p _).mp hint_F
      |>.mono' MeasureTheory.AEStronglyMeasurable.of_discrete
        (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _))
      (hIA1234.add (hint_B.const_mul (η * Q))) hstep_t
    simp only [Pi.add_apply] at hgeom_F
    change ∫ t, (∫ ξ, (F (wPlus ⟨t, ξ⟩) - F u) ∂centTapeMeasure (t + 1) μ) ∂geometricMeasure p ≤
      ∫ t, ((2 * η)⁻¹ * A t - (2 * η)⁻¹ * A (t + 1) - (σψ / 2) * A (t + 1) -
        (σf / 2) * A t + η * Q * B t) ∂geometricMeasure p at hgeom_F
    rw [integral_add hIA1234 (hint_B.const_mul _), integral_sub hIA123 (hint_A.const_mul _),
      integral_sub hIA12 (hint_A1.const_mul _),
      integral_sub (hint_A.const_mul _) (hint_A1.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hgeom_F
    have hA_eq := geometricMeasure_integral_eq hp_ne hint_A
    have hB_eq := geometricMeasure_integral_eq hp_ne hint_B
    change ∫ t, A t ∂geometricMeasure p =
      (1 - (p : ℝ)) * ∫ t, A (t + 1) ∂geometricMeasure p + (p : ℝ) * A 0 at hA_eq
    change ∫ t, B t ∂geometricMeasure p =
      (1 - (p : ℝ)) * ∫ t, B (t + 1) ∂geometricMeasure p + (p : ℝ) * B 0 at hB_eq
    have hA0 : A 0 = ‖w0 - u‖ ^ 2 := by
      have := isProbabilityMeasure_centTapeMeasure 0 μ
      simp [A, wTape, integral_const, probReal_univ]
    have hB0 : B 0 = 0 := by have := isProbabilityMeasure_centTapeMeasure 0 μ; simp [B, wTape]
    have hAdiff : ∫ t, A t ∂geometricMeasure p - ∫ t, A (t + 1) ∂geometricMeasure p =
        (p : ℝ) * (‖w0 - u‖ ^ 2 - ∫ t, A (t + 1) ∂geometricMeasure p) := by rw [hA_eq, hA0]; ring
    have hB_le : ∫ t, B t ∂geometricMeasure p ≤ ∫ t, B (t + 1) ∂geometricMeasure p := by
      rw [hB_eq, hB0, mul_zero, add_zero]
      exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (sub_le_self 1 p.2.1)
    have hA_ge : (1 / 2 : ℝ) * ∫ t, A (t + 1) ∂geometricMeasure p ≤
        ∫ t, A t ∂geometricMeasure p := by
      rw [hA_eq, hA0]
      have hIA1_nn : 0 ≤ ∫ t, A (t + 1) ∂geometricMeasure p :=
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith [hp_le_half, mul_nonneg p.2.1 (sq_nonneg ‖w0 - u‖)]
    have hpol_int : ‖w0 - u‖ ^ 2 - ∫ t, A (t + 1) ∂geometricMeasure p =
        -∫ t, B (t + 1) ∂geometricMeasure p + 2 * ∫ t,
          (∫ ξ, ⟪w0 - wTape (t + 1) ξ, w0 - u⟫ ∂centTapeMeasure (t + 1) μ) ∂geometricMeasure p := by
      have hint_I1 : Integrable (fun t : ℕ ↦
          ∫ ξ, ⟪w0 - wTape (t + 1) ξ, w0 - u⟫ ∂centTapeMeasure (t + 1) μ) (geometricMeasure p) :=
        ((integrable_centEpochMeasure_iff_geometric μ p
          (fun e ↦ ⟪w0 - wPlus e, w0 - u⟫)).mp hint_inn).mono'
          MeasureTheory.AEStronglyMeasurable.of_discrete
          (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)
      have hsub_eq : ∀ t : ℕ, ‖w0 - u‖ ^ 2 - A (t + 1) = -B (t + 1) +
          2 * ∫ ξ, ⟪w0 - wTape (t + 1) ξ, w0 - u⟫ ∂centTapeMeasure (t + 1) μ := fun t ↦ by
        have := isProbabilityMeasure_centTapeMeasure (t + 1) μ
        have hpt : ∀ ξ : Fin (t + 1) → Ω, ‖w0 - u‖ ^ 2 - ‖wTape (t + 1) ξ - u‖ ^ 2 =
            -‖wTape (t + 1) ξ - w0‖ ^ 2 + 2 * ⟪w0 - wTape (t + 1) ξ, w0 - u⟫ := fun ξ ↦ by
          rw [show wTape (t + 1) ξ - u = (w0 - u) - (w0 - wTape (t + 1) ξ) by abel,
            norm_sub_sq_real (w0 - u) (w0 - wTape (t + 1) ξ),
            norm_sub_rev w0 (wTape (t + 1) ξ), real_inner_comm]; ring
        have hI := integral_congr_ae (ae_of_all (centTapeMeasure (t + 1) μ) hpt)
        rwa [integral_sub .of_finite .of_finite, integral_const, probReal_univ, smul_eq_mul,
          one_mul, integral_add .of_finite .of_finite, integral_neg, integral_const_mul] at hI
      have hint_negB1 : Integrable (fun t : ℕ ↦ -B (t + 1)) (geometricMeasure p) := hint_B1.neg
      have hint_2I1 : Integrable (fun t : ℕ ↦ 2 * ∫ ξ, ⟪w0 - wTape (t + 1) ξ, w0 - u⟫
          ∂centTapeMeasure (t + 1) μ) (geometricMeasure p) := hint_I1.const_mul 2
      have hgeom_eq := integral_congr_ae (ae_of_all (geometricMeasure p) hsub_eq)
      rwa [integral_sub (integrable_const _) hint_A1, integral_const, probReal_univ, smul_eq_mul,
        one_mul, integral_add hint_negB1 hint_2I1, integral_neg, integral_const_mul] at hgeom_eq
    have hQ_coeff : η * Q ≤ (4 * (t₀ : ℝ) * η)⁻¹ := by
      rw [show η * Q = (4 * Q * (t₀ : ℝ) * η ^ 2) * (4 * (t₀ : ℝ) * η)⁻¹ by
        field_simp [ht₀_pos.ne', hη.ne']]
      exact mul_le_of_le_one_left (by positivity) hηQ
    have hB1_nn : 0 ≤ ∫ t, B (t + 1) ∂geometricMeasure p :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    rw [integral_centEpochMeasure_eq_geometric μ p hint_F,
      integral_centEpochMeasure_eq_geometric μ p hint_norm_w0,
      integral_centEpochMeasure_eq_geometric μ p hint_norm_u,
      integral_centEpochMeasure_eq_geometric μ p hint_inn]
    have hQ_bnd := (mul_le_mul_of_nonneg_left hB_le (mul_nonneg hη.le hQ)).trans
      (mul_le_mul_of_nonneg_right hQ_coeff hB1_nn)
    have hσf_bnd : -(σf / 2) * ∫ t, A t ∂geometricMeasure p ≤
        -(σf / 4) * ∫ t, A (t + 1) ∂geometricMeasure p := by
      nlinarith [mul_le_mul_of_nonneg_left hA_ge (by positivity : 0 ≤ σf / 2)]
    have hA1_nn : 0 ≤ ∫ t, A (t + 1) ∂geometricMeasure p :=
      integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hσψ_bnd : -(σψ / 2) * ∫ t, A (t + 1) ∂geometricMeasure p ≤
        -(σψ / 4) * ∫ t, A (t + 1) ∂geometricMeasure p := by nlinarith [mul_nonneg hσψ hA1_nn]
    have hpull : (2 * η)⁻¹ * ∫ t, A t ∂geometricMeasure p -
          (2 * η)⁻¹ * ∫ t, A (t + 1) ∂geometricMeasure p =
        -(((t₀ : ℝ) * η)⁻¹ / 2) * ∫ t, B (t + 1) ∂geometricMeasure p + ((t₀ : ℝ) * η)⁻¹ * ∫ t,
          (∫ ξ, ⟪w0 - wTape (t + 1) ξ, w0 - u⟫ ∂centTapeMeasure (t + 1) μ) ∂geometricMeasure p := by
      rw [← mul_sub, hAdiff, hpol_int, ← mul_assoc, show (2 * η)⁻¹ * (p : ℝ) = ((t₀ : ℝ) * η)⁻¹ / 2
        by change (2 * η)⁻¹ * (t₀ : ℝ)⁻¹ = ((t₀ : ℝ) * η)⁻¹ / 2; field_simp [ht₀_pos.ne', hη.ne']]
      ring
    rw [show (fun t : ℕ ↦ ∫ ξ, ‖wPlus ⟨t, ξ⟩ - w0‖ ^ 2 ∂centTapeMeasure (t + 1) μ) =
        fun t ↦ B (t + 1) from rfl,
      show (fun t : ℕ ↦ ∫ ξ, ‖wPlus ⟨t, ξ⟩ - u‖ ^ 2 ∂centTapeMeasure (t + 1) μ) =
        fun t ↦ A (t + 1) from rfl,
      show (fun t : ℕ ↦ ∫ ξ, ⟪w0 - wPlus ⟨t, ξ⟩, w0 - u⟫ ∂centTapeMeasure (t + 1) μ) =
        fun t ↦ ∫ ξ, ⟪w0 - wTape (t + 1) ξ, w0 - u⟫ ∂centTapeMeasure (t + 1) μ from rfl]
    linarith [hgeom_F, hpull, hQ_bnd, hσf_bnd, hσψ_bnd,
      show -(((t₀ : ℝ) * η)⁻¹ / 2) * ∫ t, B (t + 1) ∂geometricMeasure p +
          (4 * (t₀ : ℝ) * η)⁻¹ * ∫ t, B (t + 1) ∂geometricMeasure p =
        -(4 * (t₀ : ℝ) * η)⁻¹ * ∫ t, B (t + 1) ∂geometricMeasure p by
          rw [← add_mul]; congr 1; field_simp [ht₀_pos.ne', hη.ne']; ring,
      show ((σf + σψ) / 4) * ∫ t, A (t + 1) ∂geometricMeasure p = (σf / 4) *
        ∫ t, A (t + 1) ∂geometricMeasure p + (σψ / 4) * ∫ t, A (t + 1) ∂geometricMeasure p by ring]

end CentSVRGConvergence

end Papers.arxiv_2402_02356

end
