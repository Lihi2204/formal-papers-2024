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
public import Papers.arxiv_2402_02356.CentralizedSVRGInner

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Centralized SVRG Outer-Loop Convergence and Minibatch Theorem (`arXiv:2402.02356v1`)

Formalizes the repaired centralized SVRG outer-loop convergence theorem (`centralized_svrg_theorem`,
`appendix.tex:1154`) and its finite-sum minibatch specialization on `ProblemSpec`
(`centSvrgMinibatchGradEst`, `centralized_svrg_minibatch_theorem`).

## Main declarations

* `centralized_svrg_theorem` (`appendix.tex:1154`): linear convergence of `𝔼[F(y^{k+1}) - F(x*)]`
  for general unbiased estimators with `𝔼[‖gradEst w0 w - g w‖²] ≤ Q ‖w0 - w‖²`.
* `unifCentBatchMeasure`, `centSvrgMinibatchGradEst`, `centSvrgMinibatchGradEst_unbiased`,
  `centSvrgMinibatchGradEst_variance_le`: uniform finite-sum minibatch estimator on `ProblemSpec`
  with `Q = P.ℓ₁ * P.ℓ₂ / b`.
* `centralized_svrg_minibatch_theorem`: centralized minibatch SVRG rate on `ProblemSpec`.

## Source correspondence

* `appendix.tex:1154-1184`: `centralized_svrg_theorem` and finite-sum specialization.

## Formalization Notes

* `appendix.tex:1157, 1172-1179`: the theorem statement writes `𝔼[F(y^k) - F(y^0)]` bounded in
  terms of `f(y^0) - f(x*)`, whereas the proof bounds `𝔼[F(y^{k+1}) - F(x*)]` in terms of
  `F(y^0) - F(x*)` (see `ErrataAndWitnesses.counterexample_centralized_svrg_smooth_only`).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section CentSVRGConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma aesm_of_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (φ : α → ℝ) : AEStronglyMeasurable φ μ :=
  Measurable.aestronglyMeasurable fun _ _ ↦ (Set.to_countable _).measurableSet

private lemma centSvrg_outer_step [CompleteSpace H] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f ψ : H → ℝ} {g : H → H} {L σf σψ Q η : ℝ} {t₀ : ℕ}
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_strong : StrongConvexOn univ σf f)
    (hψ_strong : StrongConvexOn univ σψ ψ) (hψ_cont : Continuous ψ)
    (hσf : 0 ≤ σf) (hσψ : 0 ≤ σψ) (hσ : 0 < σf + σψ) (hQ : 0 ≤ Q) (ht₀ : 0 < t₀)
    (hη : 0 < η) (hηL : η ≤ (2 * L)⁻¹) (hηQ : 4 * Q * (t₀ : ℝ) * η ^ 2 ≤ 1)
    (gradEst : H → H → Ω → H) (hunbiased : ∀ w0 w : H, ∫ ω, gradEst w0 w ω ∂μ = g w)
    (hvar : ∀ w0 w : H, ∫ ω, ‖gradEst w0 w ω - g w‖ ^ 2 ∂μ ≤ Q * ‖w0 - w‖ ^ 2) (xStar w0 : H) :
    let p : unitInterval := ⟨(t₀ : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg t₀),
      inv_le_one_of_one_le₀ (by exact_mod_cast ht₀)⟩
    let F : H → ℝ := fun x ↦ f x + ψ x
    let σ : ℝ := σf + σψ
    let c : ℝ := (t₀ : ℝ) * η * σ
    let wPlus := centSvrgStep ψ η hη.le gradEst w0
    Integrable (fun e ↦ F (wPlus e) - F xStar) (centEpochMeasure μ p) ∧
      Integrable (fun e ↦ ‖wPlus e - xStar‖ ^ 2) (centEpochMeasure μ p) ∧
      (1 + (1 + c)⁻¹) * ∫ e, (F (wPlus e) - F xStar) ∂centEpochMeasure μ p +
        ((2 + c) / (4 * (t₀ : ℝ) * η)) * ∫ e, ‖wPlus e - xStar‖ ^ 2 ∂centEpochMeasure μ p ≤
        (1 + c)⁻¹ * (F w0 - F xStar) + (2 * (t₀ : ℝ) * η)⁻¹ * ‖w0 - xStar‖ ^ 2 := by
  intro p F σ c wPlus
  have := isProbabilityMeasure_centEpochMeasure μ p
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀; have hc_pos : 0 < c := by positivity
  have hu0 := lem_SVRG μ hf_smooth hf_strong hψ_strong hψ_cont hσf hσψ hσ hQ ht₀ hη hηL hηQ
    gradEst hunbiased hvar w0 w0
  have hl := lem_SVRG μ hf_smooth hf_strong hψ_strong hψ_cont hσf hσψ hσ hQ ht₀ hη hηL hηQ
    gradEst hunbiased hvar w0 xStar
  dsimp only [p, F, wPlus] at hu0 hl ⊢
  set Ig := ∫ e, (F (wPlus e) - F xStar) ∂centEpochMeasure μ p
  set Idiff := ∫ e, ‖wPlus e - w0‖ ^ 2 ∂centEpochMeasure μ p
  set Istar := ∫ e, ‖wPlus e - xStar‖ ^ 2 ∂centEpochMeasure μ p
  have hu0_bnd : ((4 * (t₀ : ℝ) * η)⁻¹ + σ / 4) * Idiff ≤
      ∫ e, (F w0 - F (wPlus e)) ∂centEpochMeasure μ p := by
    have h2 := hu0.2.2.2.2
    rw [show ∫ e, ⟪w0 - wPlus e, w0 - w0⟫ ∂centEpochMeasure μ p = 0 by simp, mul_zero, add_zero,
      show ∫ e, (F (wPlus e) - F w0) ∂centEpochMeasure μ p = -(∫ e, (F w0 - F (wPlus e))
        ∂centEpochMeasure μ p) by rw [← integral_neg]; congr 1; ext e; ring] at h2
    linarith
  have hpol_int : ∫ e, ⟪w0 - wPlus e, w0 - xStar⟫ ∂centEpochMeasure μ p =
      (Idiff + ‖w0 - xStar‖ ^ 2 - Istar) / 2 := by
    have hpol_pt : ∀ e : CentEpochSample Ω, ⟪w0 - wPlus e, w0 - xStar⟫ =
        (‖wPlus e - w0‖ ^ 2 + ‖w0 - xStar‖ ^ 2 - ‖wPlus e - xStar‖ ^ 2) / 2 := fun e ↦ by
      rw [show wPlus e - xStar = (w0 - xStar) - (w0 - wPlus e) by abel, norm_sub_sq_real
        (w0 - xStar) (w0 - wPlus e), norm_sub_rev w0 (wPlus e), real_inner_comm]; ring
    have hadd : Integrable (fun e ↦ ‖wPlus e - w0‖ ^ 2 + ‖w0 - xStar‖ ^ 2)
        (centEpochMeasure μ p) := hl.2.1.add (integrable_const _)
    rw [integral_congr_ae (ae_of_all (centEpochMeasure μ p) hpol_pt), integral_div, integral_sub
      hadd hl.2.2.1, integral_add hl.2.1 (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have hgap_int : ∫ e, (F w0 - F (wPlus e)) ∂centEpochMeasure μ p = (F w0 - F xStar) - Ig := by
    rw [integral_congr_ae (ae_of_all _ fun e ↦ (by ring :
        F w0 - F (wPlus e) = (F w0 - F xStar) - (F (wPlus e) - F xStar))),
      integral_sub (integrable_const _) hl.1, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hden_pos : 0 < (4 * (t₀ : ℝ) * η)⁻¹ + σ / 4 := by positivity
  have hnorm_diff_bnd : (4 * (t₀ : ℝ) * η)⁻¹ * Idiff ≤ (1 + c)⁻¹ * ((F w0 - F xStar) - Ig) := by
    have hmul := mul_le_mul_of_nonneg_left hu0_bnd (inv_nonneg.mpr hden_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul, hgap_int] at hmul
    refine (mul_le_mul_of_nonneg_left hmul (by positivity)).trans_eq ?_
    rw [← mul_assoc, ← div_eq_mul_inv]; congr 1; dsimp only [c]; field_simp [ht₀_pos.ne', hη.ne']
  have hhl := hl.2.2.2.2; rw [hpol_int] at hhl
  have hcomb1 : ((t₀ : ℝ) * η)⁻¹ * ((Idiff + ‖w0 - xStar‖ ^ 2 - Istar) / 2) -
        (4 * (t₀ : ℝ) * η)⁻¹ * Idiff = (4 * (t₀ : ℝ) * η)⁻¹ * Idiff +
      (2 * (t₀ : ℝ) * η)⁻¹ * ‖w0 - xStar‖ ^ 2 - (2 * (t₀ : ℝ) * η)⁻¹ * Istar := by
    field_simp [ht₀_pos.ne', hη.ne']; ring
  have hexp1 : (1 + (1 + c)⁻¹) * Ig = Ig + (1 + c)⁻¹ * Ig := by ring
  have hexp2 : ((2 + c) / (4 * (t₀ : ℝ) * η)) * Istar = (2 * (t₀ : ℝ) * η)⁻¹ * Istar +
      (σ / 4) * Istar := by
    rw [← show (2 * (t₀ : ℝ) * η)⁻¹ + σ / 4 = (2 + c) / (4 * (t₀ : ℝ) * η) by
      dsimp only [c]; field_simp [ht₀_pos.ne', hη.ne']; ring]; ring
  have hexp3 : (1 + c)⁻¹ * ((F w0 - F xStar) - Ig) =
      (1 + c)⁻¹ * (F w0 - F xStar) - (1 + c)⁻¹ * Ig := by ring
  refine ⟨hl.1, hl.2.2.1, ?_⟩; linarith

/-- **Centralized SVRG Outer-Loop Convergence Theorem (`appendix.tex:1154`, repaired)**:
Using `F = f + ψ` on both sides and tracking `𝔼[F(y^{k+1}) - F(x*)]` (see errata note in module
docstring), for any `0 < t₀`, `0 < η ≤ (2 L)⁻¹`, `4 Q t₀ η² ≤ 1`, and `σ = σf + σψ > 0`,
`𝔼[F(y^{k+1}) - F(x*)] ≤ (1 + (t₀ η σ)⁻¹) / (1 + t₀ η σ / 2)^{k+1} * (F y0 - F x*)`. -/
theorem centralized_svrg_theorem [CompleteSpace H] {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f ψ : H → ℝ} {g : H → H} {L σf σψ Q η : ℝ} {t₀ : ℕ}
    (hf_smooth : TauCeti.HasLipschitzGrad L f g) (hf_strong : StrongConvexOn univ σf f)
    (hψ_strong : StrongConvexOn univ σψ ψ) (hψ_cont : Continuous ψ)
    (hσf : 0 ≤ σf) (hσψ : 0 ≤ σψ) (hσ : 0 < σf + σψ) (hQ : 0 ≤ Q) (ht₀ : 0 < t₀)
    (hη : 0 < η) (hηL : η ≤ (2 * L)⁻¹) (hηQ : 4 * Q * (t₀ : ℝ) * η ^ 2 ≤ 1)
    (gradEst : H → H → Ω → H) (hunbiased : ∀ w0 w : H, ∫ ω, gradEst w0 w ω ∂μ = g w)
    (hvar : ∀ w0 w : H, ∫ ω, ‖gradEst w0 w ω - g w‖ ^ 2 ∂μ ≤ Q * ‖w0 - w‖ ^ 2) (y0 : H) (k : ℕ) :
    let p : unitInterval := ⟨(t₀ : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg t₀),
      inv_le_one_of_one_le₀ (by exact_mod_cast ht₀)⟩
    let F : H → ℝ := fun x ↦ f x + ψ x
    let σ : ℝ := σf + σψ
    let y : (j : ℕ) → (Fin j → CentEpochSample Ω) → H := centSvrgTrace ψ η hη.le gradEst y0
    ∃ xStar : H, IsMinOn F univ xStar ∧
      Integrable (fun ξ ↦ F (y (k + 1) ξ) - F xStar) (centOuterMeasure (k + 1) μ p) ∧
      ∫ ξ, (F (y (k + 1) ξ) - F xStar) ∂centOuterMeasure (k + 1) μ p ≤
        ((1 + ((t₀ : ℝ) * η * σ)⁻¹) / (1 + (t₀ : ℝ) * η * σ / 2) ^ (k + 1)) * (F y0 - F xStar) := by
  intro p F σ y
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_minimizer_of_strongConvex hf_smooth hf_strong
    hψ_strong hψ_cont hσf hσψ hσ
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  have hc_pos : 0 < (t₀ : ℝ) * η * σ := by positivity
  have hc2_pos : 0 < 1 + (t₀ : ℝ) * η * σ / 2 := by positivity
  set c : ℝ := (t₀ : ℝ) * η * σ
  set Δ : ℕ → ℝ := fun j ↦ ∫ ξ, (F (y j ξ) - F xStar) ∂centOuterMeasure j μ p
  set D : ℕ → ℝ := fun j ↦ ∫ ξ, ‖y j ξ - xStar‖ ^ 2 ∂centOuterMeasure j μ p
  have hF_strong : StrongConvexOn univ σ F :=
    ⟨convex_univ, fun x hx y' hy' a b ha hb hab ↦ by
      have h1 := hf_strong.2 hx hy' ha hb hab; have h2 := hψ_strong.2 hx hy' ha hb hab
      simp only [smul_eq_mul] at h1 h2 ⊢; linarith⟩
  have hstep_one : ∀ j : ℕ, Integrable (fun ξ ↦ F (y j ξ) - F xStar) (centOuterMeasure j μ p) →
      Integrable (fun ξ ↦ ‖y j ξ - xStar‖ ^ 2) (centOuterMeasure j μ p) →
      Integrable (fun ξ ↦ F (y (j + 1) ξ) - F xStar) (centOuterMeasure (j + 1) μ p) ∧
        Integrable (fun ξ ↦ ‖y (j + 1) ξ - xStar‖ ^ 2) (centOuterMeasure (j + 1) μ p) ∧
        Δ (j + 1) + ((1 + c) / (4 * (t₀ : ℝ) * η)) * D (j + 1) ≤
          (1 + c / 2)⁻¹ * ((1 / 2 : ℝ) * Δ j + ((1 + c) / (4 * (t₀ : ℝ) * η)) * D j) := by
    intro j ihF ihD
    have := isProbabilityMeasure_centOuterMeasure j μ p
    have := isProbabilityMeasure_centOuterMeasure (j + 1) μ p
    have := isProbabilityMeasure_centEpochMeasure μ p
    have := measurableSingletonClass_centEpochSample Ω
    have hlem_x : ∀ ξ₀ : Fin j → CentEpochSample Ω,
        Integrable (fun e ↦ F (y (j + 1) (Fin.snoc ξ₀ e)) - F xStar) (centEpochMeasure μ p) ∧
          Integrable (fun e ↦ ‖y (j + 1) (Fin.snoc ξ₀ e) - xStar‖ ^ 2) (centEpochMeasure μ p) ∧
          (1 + (1 + c)⁻¹) * ∫ e, (F (y (j + 1) (Fin.snoc ξ₀ e)) - F xStar)
              ∂centEpochMeasure μ p + ((2 + c) / (4 * (t₀ : ℝ) * η)) *
              ∫ e, ‖y (j + 1) (Fin.snoc ξ₀ e) - xStar‖ ^ 2 ∂centEpochMeasure μ p ≤
            (1 + c)⁻¹ * (F (y j ξ₀) - F xStar) + (2 * (t₀ : ℝ) * η)⁻¹ * ‖y j ξ₀ - xStar‖ ^ 2 := by
      intro ξ₀
      simpa only [y, centSvrgTrace_snoc] using centSvrg_outer_step μ hf_smooth hf_strong hψ_strong
        hψ_cont hσf hσψ hσ hQ ht₀ hη hηL hηQ gradEst hunbiased hvar xStar (y j ξ₀)
    have hint_F_succ : Integrable (fun ξ ↦ F (y (j + 1) ξ) - F xStar)
        (centOuterMeasure (j + 1) μ p) := by
      refine integrable_centOuterMeasure_snoc μ p (fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _)))
        (fun ξ₀ ↦ (hlem_x ξ₀).1) (((ihF.const_mul (1 + c)⁻¹).add
          (ihD.const_mul (2 * (t₀ : ℝ) * η)⁻¹)).mono'
          (aesm_of_countable _ _) (ae_of_all _ fun ξ₀ ↦ ?_))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _)))]
      simp only [Pi.add_apply]
      have h0 : 0 ≤ (1 + c)⁻¹ * ∫ e, (F (y (j + 1) (Fin.snoc ξ₀ e)) - F xStar)
          ∂centEpochMeasure μ p :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _)))
      have h1 : 0 ≤ ((2 + c) / (4 * (t₀ : ℝ) * η)) *
          ∫ e, ‖y (j + 1) (Fin.snoc ξ₀ e) - xStar‖ ^ 2 ∂centEpochMeasure μ p :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith [(hlem_x ξ₀).2.2, h0, h1]
    have hint_D_succ : Integrable (fun ξ ↦ ‖y (j + 1) ξ - xStar‖ ^ 2)
        (centOuterMeasure (j + 1) μ p) := by
      have hcoeff_pos : 0 < (2 + c) / (4 * (t₀ : ℝ) * η) := by positivity
      refine integrable_centOuterMeasure_snoc μ p (fun _ ↦ sq_nonneg _)
        (fun ξ₀ ↦ (hlem_x ξ₀).2.1) ((((ihF.const_mul (1 + c)⁻¹).add
          (ihD.const_mul (2 * (t₀ : ℝ) * η)⁻¹)).const_mul
            ((2 + c) / (4 * (t₀ : ℝ) * η))⁻¹).mono'
          (aesm_of_countable _ _) (ae_of_all _ fun ξ₀ ↦ ?_))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      simp only [Pi.add_apply]
      have h0 : 0 ≤ (1 + (1 + c)⁻¹) * ∫ e, (F (y (j + 1) (Fin.snoc ξ₀ e)) - F xStar)
          ∂centEpochMeasure μ p := mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _)))
      exact (le_inv_mul_iff₀ hcoeff_pos).mpr (by linarith [(hlem_x ξ₀).2.2, h0])
    have hsucc_F := integral_centOuterMeasure_succ μ p hint_F_succ
    have hsucc_D := integral_centOuterMeasure_succ μ p hint_D_succ
    have houter := integral_mono
      ((hsucc_F.1.const_mul (1 + (1 + c)⁻¹)).add
        (hsucc_D.1.const_mul ((2 + c) / (4 * (t₀ : ℝ) * η))))
      ((ihF.const_mul (1 + c)⁻¹).add (ihD.const_mul (2 * (t₀ : ℝ) * η)⁻¹))
      (fun ξ₀ ↦ (hlem_x ξ₀).2.2)
    simp only [Pi.add_apply] at houter
    rw [integral_add (hsucc_F.1.const_mul _) (hsucc_D.1.const_mul _), integral_const_mul,
      integral_const_mul, ← hsucc_F.2, ← hsucc_D.2,
      integral_add (ihF.const_mul _) (ihD.const_mul _), integral_const_mul,
      integral_const_mul] at houter
    change (1 + (1 + c)⁻¹) * Δ (j + 1) + ((2 + c) / (4 * (t₀ : ℝ) * η)) * D (j + 1) ≤
      (1 + c)⁻¹ * Δ j + (2 * (t₀ : ℝ) * η)⁻¹ * D j at houter
    have hmul := mul_le_mul_of_nonneg_left houter (by positivity : 0 ≤ (1 + c) / (2 + c))
    have h1c : 1 + c ≠ 0 := by positivity
    have h2c : 2 + c ≠ 0 := by positivity
    have hnorm_mul : ∀ a b c1 c2 d1 : ℝ,
        a * (b * c1 + c2 * d1) = (a * b) * c1 + (a * c2) * d1 := fun _ _ _ _ _ ↦ by ring
    rw [hnorm_mul, hnorm_mul,
      show (1 + c) / (2 + c) * (1 + (1 + c)⁻¹) = 1 by field_simp [h1c, h2c]; ring,
      show (1 + c) / (2 + c) * ((2 + c) / (4 * (t₀ : ℝ) * η)) = (1 + c) / (4 * (t₀ : ℝ) * η) by
        field_simp [h2c, ht₀_pos.ne', hη.ne'],
      show (1 + c) / (2 + c) * (1 + c)⁻¹ = (1 + c / 2)⁻¹ * (1 / 2 : ℝ) by field_simp [h1c, h2c],
      show (1 + c) / (2 + c) * (2 * (t₀ : ℝ) * η)⁻¹ =
          (1 + c / 2)⁻¹ * ((1 + c) / (4 * (t₀ : ℝ) * η)) by
        field_simp [h2c, ht₀_pos.ne', hη.ne']; ring, one_mul] at hmul
    refine ⟨hint_F_succ, hint_D_succ, ?_⟩
    linarith [hmul, show (1 + c / 2)⁻¹ * ((1 / 2 : ℝ) * Δ j) +
      (1 + c / 2)⁻¹ * (((1 + c) / (4 * (t₀ : ℝ) * η)) * D j) =
      (1 + c / 2)⁻¹ * ((1 / 2 : ℝ) * Δ j + ((1 + c) / (4 * (t₀ : ℝ) * η)) * D j) by ring]
  have hstep_ind : ∀ j : ℕ, Integrable (fun ξ ↦ F (y j ξ) - F xStar) (centOuterMeasure j μ p) ∧
      Integrable (fun ξ ↦ ‖y j ξ - xStar‖ ^ 2) (centOuterMeasure j μ p) ∧
      (1 / 2 : ℝ) * Δ j + ((1 + c) / (4 * (t₀ : ℝ) * η)) * D j ≤
        (1 + c / 2)⁻¹ ^ j * ((1 / 2 : ℝ) * (F y0 - F xStar) +
          ((1 + c) / (4 * (t₀ : ℝ) * η)) * ‖y0 - xStar‖ ^ 2) := fun j ↦ by
    induction j with
    | zero =>
      have := isProbabilityMeasure_centOuterMeasure 0 μ p
      simp only [Δ, D, y, centSvrgTrace_zero]
      refine ⟨integrable_const _, integrable_const _, ?_⟩; simp [integral_const, probReal_univ]
    | succ j ih =>
      obtain ⟨hF, hD, hle⟩ := hstep_one j ih.1 ih.2.1
      have hIF_nn : 0 ≤ Δ (j + 1) := integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _))
      refine ⟨hF, hD, (le_trans (by linarith) (mul_le_mul_of_nonneg_left ih.2.2
        (inv_nonneg.mpr hc2_pos.le))).trans_eq (by rw [pow_succ']; ring)⟩
  obtain ⟨hFk1, _, hlek1⟩ := hstep_one k (hstep_ind k).1 (hstep_ind k).2.1
  have hΦ : Δ (k + 1) + ((1 + c) / (4 * (t₀ : ℝ) * η)) * D (k + 1) ≤
      (1 + c / 2)⁻¹ ^ (k + 1) * ((1 / 2 : ℝ) * (F y0 - F xStar) +
        ((1 + c) / (4 * (t₀ : ℝ) * η)) * ‖y0 - xStar‖ ^ 2) :=
    (hlek1.trans (mul_le_mul_of_nonneg_left (hstep_ind k).2.2
      (inv_nonneg.mpr hc2_pos.le))).trans_eq (by rw [pow_succ']; ring)
  have hD0_le : ‖y0 - xStar‖ ^ 2 ≤ (2 / σ) * (F y0 - F xStar) := by
    have hm := mul_le_mul_of_nonneg_left (hF_strong.half_mul_norm_sub_sq_le_of_isMin hxStar y0)
      (by positivity : 0 ≤ 2 / σ)
    rwa [← mul_assoc, div_mul_div_comm, mul_comm 2 σ, div_self (by positivity), one_mul] at hm
  have h0_bnd : (1 / 2 : ℝ) * (F y0 - F xStar) + ((1 + c) / (4 * (t₀ : ℝ) * η)) *
      ‖y0 - xStar‖ ^ 2 ≤ (1 + c⁻¹) * (F y0 - F xStar) := by
    have hmul := mul_le_mul_of_nonneg_left hD0_le (by positivity : 0 ≤ (1 + c) / (4 * (t₀ : ℝ) * η))
    rw [← mul_assoc, show ((1 + c) / (4 * (t₀ : ℝ) * η)) * (2 / σ) = 1 / 2 + (2 * c)⁻¹ by
      dsimp only [c, σ]; field_simp [ht₀_pos.ne', hη.ne', hσ.ne']; ring] at hmul
    have hc_le : (2 * c)⁻¹ ≤ c⁻¹ := (inv_le_inv₀ (by positivity) hc_pos).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_right hc_le (sub_nonneg.mpr (hxStar (mem_univ y0)))]
  have hD_nn : 0 ≤ ((1 + c) / (4 * (t₀ : ℝ) * η)) * D (k + 1) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have h1 : (1 + c / 2)⁻¹ ^ (k + 1) * ((1 / 2 : ℝ) * (F y0 - F xStar) +
      ((1 + c) / (4 * (t₀ : ℝ) * η)) * ‖y0 - xStar‖ ^ 2) ≤
      (1 + c / 2)⁻¹ ^ (k + 1) * ((1 + c⁻¹) * (F y0 - F xStar)) :=
    mul_le_mul_of_nonneg_left h0_bnd (pow_nonneg (inv_nonneg.mpr hc2_pos.le) (k + 1))
  have hΔ : Δ (k + 1) ≤ (1 + c / 2)⁻¹ ^ (k + 1) * ((1 + c⁻¹) * (F y0 - F xStar)) := by
    linarith [hΦ, h1, hD_nn]
  exact ⟨xStar, hxStar, hFk1, hΔ.trans_eq (by rw [inv_pow, div_eq_mul_inv]; ring)⟩

end CentSVRGConvergence

section CentMinibatchSVRG

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniform product measure on minibatch draws `Fin b → Fin m × Fin n` with replacement. -/
def unifCentBatchMeasure (m n b : ℕ) : Measure (Fin b → Fin m × Fin n) :=
  ((Fintype.card (Fin b → Fin m × Fin n) : ℝ≥0∞))⁻¹ • Measure.count

theorem unifCentBatchMeasure_def (m n b : ℕ) : unifCentBatchMeasure m n b =
    ((Fintype.card (Fin b → Fin m × Fin n) : ℝ≥0∞))⁻¹ • Measure.count := by rfl

theorem isProbabilityMeasure_unifCentBatchMeasure {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : ℕ) :
    IsProbabilityMeasure (unifCentBatchMeasure m n b) := by
  have hcard : 0 < Fintype.card (Fin b → Fin m × Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]; positivity
  refine ⟨?_⟩
  rw [unifCentBatchMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.natCast_ne_top _)

private theorem integral_unifCentBatchMeasure_eq_avg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (m n b : ℕ) (φ : (Fin b → Fin m × Fin n) → E) :
    ∫ ω, φ ω ∂unifCentBatchMeasure m n b =
      ((Fintype.card (Fin b → Fin m × Fin n) : ℝ))⁻¹ • ∑ ω : Fin b → Fin m × Fin n, φ ω := by
  rw [unifCentBatchMeasure_def, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private def centBatchSplitEquiv {m n b : ℕ} (r : Fin b) :
    (Fin b → Fin m × Fin n) ≃ (Fin m × Fin n) × ({ s : Fin b // s ≠ r } → Fin m × Fin n) where
  toFun ω := (ω r, fun s ↦ ω s.1)
  invFun x s := if h : s = r then x.1 else x.2 ⟨s, h⟩
  left_inv ω := funext fun s ↦ by by_cases h : s = r <;> simp [h]
  right_inv x := Prod.ext (by simp) (funext fun s ↦ by simp [s.2])

private lemma card_centBatch_rest {m n b : ℕ} (hm : 0 < m) (hn : 0 < n) (r : Fin b) :
    (Fintype.card (Fin b → Fin m × Fin n) : ℝ) =
      ((m : ℝ) * n) * Fintype.card ({ s : Fin b // s ≠ r } → Fin m × Fin n) ∧
    (0 : ℝ) < Fintype.card ({ s : Fin b // s ≠ r } → Fin m × Fin n) := by
  have hce := Fintype.card_congr (centBatchSplitEquiv (m := m) (n := n) r)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hce
  refine ⟨by exact_mod_cast hce, ?_⟩
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; positivity

private lemma integral_unifCentBatch_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m n b : ℕ} (hm : 0 < m) (hn : 0 < n) (r : Fin b) (φ : Fin m × Fin n → E) :
    ∫ ω, φ (ω r) ∂unifCentBatchMeasure m n b = ((m : ℝ) * n)⁻¹ • ∑ q : Fin m × Fin n, φ q := by
  rw [integral_unifCentBatchMeasure_eq_avg]
  let e := centBatchSplitEquiv (m := m) (n := n) r
  have hsum : ∑ ω : Fin b → Fin m × Fin n, φ (ω r) =
      (Fintype.card ({ s : Fin b // s ≠ r } → Fin m × Fin n) : ℝ) • ∑ q : Fin m × Fin n, φ q := by
    rw [Fintype.sum_equiv e (fun ω ↦ φ (ω r)) (fun x ↦ φ x.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum]
  obtain ⟨hcard, hrest_pos⟩ := card_centBatch_rest hm hn r
  rw [hsum, smul_smul, hcard, mul_inv, mul_assoc, inv_mul_cancel₀ hrest_pos.ne', mul_one]

private lemma globalGrad_sub {m n : ℕ} (P : ProblemSpec H m n) (w w0 : H) :
    ((m : ℝ) * n)⁻¹ • ∑ q : Fin m × Fin n, (P.gComp q.1 q.2 w - P.gComp q.1 q.2 w0) =
      globalGrad P w - globalGrad P w0 := by
  rw [Fintype.sum_prod_type]
  simp only [globalGrad_def, Finset.sum_sub_distrib, Finset.smul_sum, smul_sub, smul_smul, mul_inv]

/-- Centralized finite-sum SVRG minibatch gradient estimator on `ProblemSpec`:
`∇f(w0) + b⁻¹ ∑ r, (∇f_{ω r}(w) - ∇f_{ω r}(w0))`. -/
def centSvrgMinibatchGradEst {m n : ℕ} (P : ProblemSpec H m n) (b : ℕ)
    (w0 w : H) (ω : Fin b → Fin m × Fin n) : H :=
  globalGrad P w0 +
    (b : ℝ)⁻¹ • ∑ r : Fin b, (P.gComp (ω r).1 (ω r).2 w - P.gComp (ω r).1 (ω r).2 w0)

theorem centSvrgMinibatchGradEst_unbiased [CompleteSpace H] {m n b : ℕ} (P : ProblemSpec H m n)
    (hb : 0 < b) (w0 w : H) :
    ∫ ω, centSvrgMinibatchGradEst P b w0 w ω ∂unifCentBatchMeasure m n b = globalGrad P w := by
  have := isProbabilityMeasure_unifCentBatchMeasure P.hm P.hn b
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcoord : ∀ r : Fin b, ∫ ω, (P.gComp (ω r).1 (ω r).2 w - P.gComp (ω r).1 (ω r).2 w0)
      ∂unifCentBatchMeasure m n b = globalGrad P w - globalGrad P w0 := fun r ↦
    (integral_unifCentBatch_coord P.hm P.hn r
      (fun q ↦ P.gComp q.1 q.2 w - P.gComp q.1 q.2 w0)).trans (globalGrad_sub P w w0)
  simp only [centSvrgMinibatchGradEst]
  rw [integral_add .of_finite .of_finite, integral_const, probReal_univ, one_smul, integral_smul,
    integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite)]
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hb_pos.ne', one_smul]; abel

theorem centSvrgMinibatchGradEst_variance_le {m n b : ℕ} (P : ProblemSpec H m n) (hb : 0 < b)
    (w0 w : H) :
    ∫ ω, ‖centSvrgMinibatchGradEst P b w0 w ω - globalGrad P w‖ ^ 2
        ∂unifCentBatchMeasure m n b ≤ (P.ℓ₁ * P.ℓ₂ / b) * ‖w0 - w‖ ^ 2 := by
  have := isProbabilityMeasure_unifCentBatchMeasure P.hm P.hn b
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  let gDiff : H := globalGrad P w - globalGrad P w0
  let d : Fin m × Fin n → H := fun q ↦ (P.gComp q.1 q.2 w - P.gComp q.1 q.2 w0) - gDiff
  have hsum_gDiff : ∑ q : Fin m × Fin n, (P.gComp q.1 q.2 w - P.gComp q.1 q.2 w0) =
      ((m : ℝ) * n) • gDiff := by
    have hs := congrArg (((m : ℝ) * n) • ·) (globalGrad_sub P w w0)
    rwa [smul_smul, mul_inv_cancel₀ (mul_ne_zero hm_pos.ne' hn_pos.ne'), one_smul] at hs
  have hd_sum : ∑ q : Fin m × Fin n, d q = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_mul, hsum_gDiff, sub_self]
  have herr_eq : ∀ ω : Fin b → Fin m × Fin n,
      centSvrgMinibatchGradEst P b w0 w ω - globalGrad P w = (b : ℝ)⁻¹ • ∑ r : Fin b, d (ω r) :=
    fun ω ↦ by
      have h1 : (b : ℝ)⁻¹ • ∑ _r : Fin b, gDiff = gDiff := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
      rw [show centSvrgMinibatchGradEst P b w0 w ω - globalGrad P w =
          (b : ℝ)⁻¹ • ∑ r : Fin b, (P.gComp (ω r).1 (ω r).2 w - P.gComp (ω r).1 (ω r).2 w0) -
            (b : ℝ)⁻¹ • ∑ _r : Fin b, gDiff by
          rw [h1]; dsimp only [centSvrgMinibatchGradEst, gDiff]; abel,
        ← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm_sq : ∀ ω : Fin b → Fin m × Fin n,
      ‖centSvrgMinibatchGradEst P b w0 w ω - globalGrad P w‖ ^ 2 =
        (b : ℝ)⁻¹ ^ 2 * ∑ r₁ : Fin b, ∑ r₂ : Fin b, ⟪d (ω r₁), d (ω r₂)⟫ := fun ω ↦ by
    rw [herr_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]
  simp_rw [hnorm_sq]; rw [integral_const_mul, integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite)]
  have hdiag : ∀ r₁ : Fin b, ∫ ω, ∑ r₂ : Fin b, ⟪d (ω r₁), d (ω r₂)⟫ ∂unifCentBatchMeasure m n b =
      ((m : ℝ) * n)⁻¹ * ∑ q : Fin m × Fin n, ‖d q‖ ^ 2 := fun r₁ ↦ by
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ .of_finite), Finset.sum_eq_single r₁]
    · simp_rw [real_inner_self_eq_norm_sq]
      exact (integral_unifCentBatch_coord P.hm P.hn r₁ (fun q ↦ ‖d q‖ ^ 2)).trans (smul_eq_mul _ _)
    · intro r₂ _ hr
      rw [integral_unifCentBatchMeasure_eq_avg, smul_eq_mul]
      let e := centBatchSplitEquiv (m := m) (n := n) r₁
      have hsum0 : ∑ ω : Fin b → Fin m × Fin n, ⟪d (ω r₁), d (ω r₂)⟫ = 0 := by
        rw [Fintype.sum_equiv e (fun ω ↦ ⟪d (ω r₁), d (ω r₂)⟫) (fun x ↦ ⟪d x.1, d (x.2 ⟨r₂, hr⟩)⟫)
          (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_eq_zero fun _ _ ↦ by dsimp only; rw [← sum_inner, hd_sum, inner_zero_left]
      rw [hsum0, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r₁) hr
  simp_rw [hdiag]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvar_sec : ∑ q : Fin m × Fin n, ‖d q‖ ^ 2 ≤
      ∑ q : Fin m × Fin n, ‖P.gComp q.1 q.2 w - P.gComp q.1 q.2 w0‖ ^ 2 := by
    dsimp only [d]
    simp_rw [fun q : Fin m × Fin n ↦
        norm_sub_sq_real (P.gComp q.1 q.2 w - P.gComp q.1 q.2 w0) gDiff,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, hsum_gDiff,
      real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    nlinarith [mul_nonneg (mul_nonneg hm_pos.le hn_pos.le) (sq_nonneg ‖gDiff‖)]
  have havg2 : ((m : ℝ) * n)⁻¹ * ∑ q : Fin m × Fin n, ‖d q‖ ^ 2 ≤ P.ℓ₁ * P.ℓ₂ * ‖w0 - w‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvar_sec (inv_nonneg.mpr (mul_nonneg hm_pos.le hn_pos.le))
    have h2 : ((m : ℝ) * n)⁻¹ * ∑ q : Fin m × Fin n, ‖P.gComp q.1 q.2 w - P.gComp q.1 q.2 w0‖ ^ 2 =
        (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, ‖P.gComp i j w - P.gComp i j w0‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only; rw [mul_inv, mul_assoc]
    rw [norm_sub_rev w0 w]; linarith [h1, h2, avg_sq_norm_compGrad_sub_le P w w0]
  have hmul := mul_le_mul_of_nonneg_left havg2 (by positivity : 0 ≤ (b : ℝ)⁻¹)
  rw [show (b : ℝ)⁻¹ ^ 2 * ((b : ℝ) * (((m : ℝ) * n)⁻¹ * ∑ q : Fin m × Fin n, ‖d q‖ ^ 2)) =
    (b : ℝ)⁻¹ * (((m : ℝ) * n)⁻¹ * ∑ q : Fin m × Fin n, ‖d q‖ ^ 2) by field_simp [hb_pos.ne']]
  linarith [hmul, show (b : ℝ)⁻¹ * (P.ℓ₁ * P.ℓ₂ * ‖w0 - w‖ ^ 2) =
    (P.ℓ₁ * P.ℓ₂ / b) * ‖w0 - w‖ ^ 2 by ring]

/-- Concrete finite-sum minibatch specialization of `centralized_svrg_theorem` to `ProblemSpec`
(`Q = P.ℓ₁ * P.ℓ₂ / b`). -/
theorem centralized_svrg_minibatch_theorem [CompleteSpace H] {m n b : ℕ} (P : ProblemSpec H m n)
    (hb : 0 < b) {t₀ : ℕ} (ht₀ : 0 < t₀) {η : ℝ} (hη : 0 < η) (hηL : η ≤ (2 * P.L)⁻¹)
    (hηQ : 4 * (P.ℓ₁ * P.ℓ₂ / b) * (t₀ : ℝ) * η ^ 2 ≤ 1) (y0 : H) (k : ℕ) :
    let μ := unifCentBatchMeasure m n b
    let p : unitInterval := ⟨(t₀ : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg t₀),
      inv_le_one_of_one_le₀ (by exact_mod_cast ht₀)⟩
    let y : (j : ℕ) → (Fin j → CentEpochSample (Fin b → Fin m × Fin n)) → H :=
      centSvrgTrace P.ψ η hη.le (centSvrgMinibatchGradEst P b) y0
    ∃ xStar : H, IsMinOn (compObj P) univ xStar ∧
      Integrable (fun ξ ↦ compObj P (y (k + 1) ξ) - compObj P xStar)
        (centOuterMeasure (k + 1) μ p) ∧
      ∫ ξ, (compObj P (y (k + 1) ξ) - compObj P xStar) ∂centOuterMeasure (k + 1) μ p ≤
        ((1 + ((t₀ : ℝ) * η * totalStrong P)⁻¹) /
            (1 + (t₀ : ℝ) * η * totalStrong P / 2) ^ (k + 1)) *
          (compObj P y0 - compObj P xStar) := by
  have := isProbabilityMeasure_unifCentBatchMeasure P.hm P.hn b
  exact centralized_svrg_theorem (unifCentBatchMeasure m n b) P.hf_smooth P.hf_strong
    P.hψ_strong P.hψ_cont P.hσf_nonneg P.hσψ_nonneg P.hσ_pos
    (div_nonneg (mul_nonneg P.hℓ₁_nonneg P.hℓ₂_pos.le) (Nat.cast_nonneg b)) ht₀ hη hηL hηQ
    (centSvrgMinibatchGradEst P b) (fun w0 w ↦ centSvrgMinibatchGradEst_unbiased P hb w0 w)
    (fun w0 w ↦ centSvrgMinibatchGradEst_variance_le P hb w0 w) y0 k

end CentMinibatchSVRG

end Papers.arxiv_2402_02356

end
