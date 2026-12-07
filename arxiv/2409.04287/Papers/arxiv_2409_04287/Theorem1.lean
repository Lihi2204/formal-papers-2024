module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04287.LowerBoundCore
public import Papers.arxiv_2409_04287.LowerBoundCounterexamples

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Theorem 2.1: Sharp Higher-Order $L^2$-Asymptotic Expansion for $\sigma_1 > 0$

This module establishes the full statement of Theorem 2.1 (`Linear_Asym`), combining the uniform
upper decay estimate (`theorem2_1_upper`), the physical-space Plancherel $L^2$ norm bridges
(`eLpNorm_errorFourierA_eq_fourierInv`, `fourier_solPhysical_errorA_ae`), the sharp large-time
lower bound (`theorem2_1_lower`) across all three parameter regimes ($\sigma_2 + \sigma_1 < \sigma$,
$\sigma_2 + \sigma_1 = \sigma$, and $\sigma_2 + \sigma_1 > \sigma$), and joint non-vacuity
witnesses (`theorem2_1_nonvacuous`) under standard Lean axioms.

## Main declarations

* `eLpNorm_errorFourierA_eq_fourierInv`: Plancherel $L^2$ norm preservation between the weighted
  Fourier residual `errorFourierA` and its inverse Fourier transform.
* `fourier_solPhysical_errorA_ae`: almost-everywhere identification of `errorFourierA` in terms of
  the unitary Fourier transform of the physical-space solution `solPhysical`.
* `theorem2_1_lower`: large-time lower bound (`LowerEs2.1`) for `t ≥ T₀` whenever
  $P_1 = \int_{\mathbb{R}^n} u_1(x)\,dx \ne 0$.
* `theorem2_1`: combined sharp upper and lower $L^2$-asymptotic expansion theorem (`Linear_Asym`)
  for $0 < \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$, $1 \le \sigma$, and $n > 4\sigma_1$.
* `theorem2_1_nonvacuous`: intended-domain non-vacuity verification instantiating `theorem2_1`
  across all three regimes of $\sigma_2 + \sigma_1$ versus $\sigma$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v2`), Section 2.1
(Theorem `Linear_Asym`, inequalities `UpperEs2.1` and `LowerEs2.1`) and Section 3.4 (proof of
Theorem 2.1 via $J_1 - J_2 - J_3 - J_4$, Proposition 2.1, and Lemma 2.8), formalized under
standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the `t ≥ T₀` quantification of `LowerEs2.1`
(witnessed at `t = 1` by `lowerEs2_1_t1_counterexample` in `LowerBoundCounterexamples.lean`).
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open Asymptotics BesselPotentialSpace Filter FourierTransform MeasureTheory
open scoped BesselPotentialSpace ENNReal

/-! ### Physical-Space Plancherel Bridge for `errorFourierA` -/

/-- Plancherel $L^2$ norm identity linking the weighted Fourier-space residual `errorFourierA` to
its physical-space inverse Fourier transform. -/
theorem eLpNorm_errorFourierA_eq_fourierInv {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (k : ℕ)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    (eLpNorm ((𝓕⁻ ((memLp_errorFourierA hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k u₀ u₁ hi₀ hi₁ ht).toLp
        (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t)) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) 2 volume).toReal =
      (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal :=
  eLpNorm_fourierInv_toLp_eq (memLp_errorFourierA hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k u₀ u₁ hi₀ hi₁ ht)

/-- Almost-everywhere representation of `errorFourierA` in terms of the $L^2$ Fourier transform of
the physical-space solution `solPhysical`. -/
theorem fourier_solPhysical_errorA_ae {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (k : ℕ)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) *
          (((𝓕 ((memLp_solPhysical hσ hσ₁.le hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht).toLp
            (solPhysical hσ hσ₁.le hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) -
            (asympProfileA0 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
              ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) -
            (asympProfileA1 σ σ₁ σ₂ k t ‖ξ‖ : ℂ) *
              ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)) := by
  filter_upwards [fourier_solPhysical_ae hσ hσ₁.le hσ₁' hσ₂ hσ₂' hn hs u₀ u₁ hi₁ ht] with ξ hξ
  rw [errorFourierA_def, hξ]

/-! ### Auxiliary Norm, Radial Concentration, and Kernel-11 Decomposition Helpers -/

private lemma ae_ne_zero_t1 {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ξ : EuclideanSpace ℝ (Fin n) ∂volume, ξ ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at h0⟩
  rw [ae_iff]
  have hbot : {a : EuclideanSpace ℝ (Fin n) | ¬a ≠ 0} =
      ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set _) := by
    ext x; simp
  rw [hbot]
  exact Measure.addHaar_submodule volume ⊥ bot_ne_top

private lemma eLpNorm_toReal_add_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f + g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le one_le_two)
  rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at hto

private lemma eLpNorm_toReal_sub_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f - g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_sub_le one_le_two)
  rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at hto

private lemma isLittleO_radialPolyExp_sub_integral {n : ℕ} (hn : 1 ≤ n)
    {c β s α γ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hs : 0 ≤ s)
    (hα : -(n : ℝ) / 2 < s + α) (hγ : -(n : ℝ) / (2 * β) - (s + α) / β = -γ)
    (M : ℕ) (coeff : ℕ → ℝ)
    {h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hh₁ : Integrable (h : EuclideanSpace ℝ (Fin n) → ℂ) volume) :
    (∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        radialPolyExp c β (s + α) M coeff t ξ *
          (((𝓕 h : Lp ℂ 2 volume) ξ) - ∫ y, (h : EuclideanSpace ℝ (Fin n) → ℂ) y)) 2 volume) ∧
    (fun t : ℝ ↦ (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      radialPolyExp c β (s + α) M coeff t ξ *
        (((𝓕 h : Lp ℂ 2 volume) ξ) - ∫ y, (h : EuclideanSpace ℝ (Fin n) → ℂ) y)) 2 volume).toReal)
      =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let P : ℂ := ∫ y, (h : E → ℂ) y
  let L₁ : ℝ := ∫ y, ‖(h : E → ℂ) y‖
  have hL₁_nn : 0 ≤ L₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let C₀ : ℝ := (eLpNorm (radialPolyExp (n := n) c β (s + α) M coeff 1) 2 volume).toReal
  let C₁ : ℝ := (eLpNorm (radialPolyExp (n := n) c β (s + 1 + α) M coeff 1) 2 volume).toReal
  let N : ℝ → E → ℂ := fun t ξ ↦ radialPolyExp c β α M coeff t ξ
  have hM₀ : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * N t ξ) 2 volume ∧
        (eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * N t ξ) 2 volume).toReal ≤ C₀ * t ^ (-γ) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hae : (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * N t ξ) =ᵐ[volume]
        radialPolyExp (n := n) c β (s + α) M coeff t := by
      filter_upwards [ae_ne_zero_t1 hn] with ξ hξ
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      simp only [N, radialPolyExp_apply, ← Complex.ofReal_mul]
      congr 1
      rw [← (Real.rpow_add hr s α).symm]
      ring
    have hm := (memLp_radial_poly_exp (n := n) hn hc hβ hα M coeff ht_pos).ae_eq hae.symm
    refine ⟨hm, ?_⟩
    rw [eLpNorm_congr_ae hae, eLpNorm_radial_poly_exp_scaling hβ M coeff ht_pos, hγ]
  have hM₁ : ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ : E ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * N t ξ) 2 volume ∧
        (eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * N t ξ) 2 volume).toReal ≤
          C₁ * t ^ (-γ - 1 / β) := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hα1 : -(n : ℝ) / 2 < s + 1 + α := by linarith
    have hae : (fun ξ : E ↦ ((‖ξ‖ ^ (s + 1) : ℝ) : ℂ) * N t ξ) =ᵐ[volume]
        radialPolyExp (n := n) c β (s + 1 + α) M coeff t := by
      filter_upwards [ae_ne_zero_t1 hn] with ξ hξ
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      simp only [N, radialPolyExp_apply, ← Complex.ofReal_mul]
      congr 1
      rw [← (Real.rpow_add hr (s + 1) α).symm]
      ring
    have hm := (memLp_radial_poly_exp (n := n) hn hc hβ hα1 M coeff ht_pos).ae_eq hae.symm
    refine ⟨hm, ?_⟩
    have hexp1 : -(n : ℝ) / (2 * β) - (s + 1 + α) / β = -γ - 1 / β := by
      calc -(n : ℝ) / (2 * β) - (s + 1 + α) / β
          = (-(n : ℝ) / (2 * β) - (s + α) / β) - 1 / β := by ring
        _ = -γ - 1 / β := by rw [hγ]
    rw [eLpNorm_congr_ae hae, eLpNorm_radial_poly_exp_scaling hβ M coeff ht_pos, hexp1]
  have hae_sub : ∀ t : ℝ, (fun ξ : E ↦
        radialPolyExp c β (s + α) M coeff t ξ * (((𝓕 h : Lp ℂ 2 volume) ξ) - P)) =ᵐ[volume]
      (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * N t ξ *
        (𝓕 (h : E → ℂ) ξ - ∫ y, (h : E → ℂ) y)) := by
    intro t
    filter_upwards [ae_ne_zero_t1 hn, fourier_lp_eq_fourierIntegral_ae hh₁] with ξ hξ hfour
    have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hmul : ((‖ξ‖ ^ s : ℝ) : ℂ) * N t ξ = radialPolyExp c β (s + α) M coeff t ξ := by
      simp only [N, radialPolyExp_apply, ← Complex.ofReal_mul]
      congr 1
      rw [← (Real.rpow_add hr s α).symm]
      ring
    rw [hmul, hfour]
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hm_rad := memLp_radial_poly_exp (n := n) hn hc hβ hα M coeff ht_pos
    have haes : AEStronglyMeasurable (fun ξ : E ↦
        radialPolyExp c β (s + α) M coeff t ξ * (((𝓕 h : Lp ℂ 2 volume) ξ) - P)) volume :=
      hm_rad.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 h)).sub aestronglyMeasurable_const)
    refine (hm_rad.const_smul ((L₁ + ‖P‖ : ℝ) : ℂ)).mono haes ?_
    filter_upwards [norm_fourier_lp_ae_le_integral_norm hh₁] with ξ hξ
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    have hsub_le : ‖(𝓕 h : Lp ℂ 2 volume) ξ - P‖ ≤ L₁ + ‖P‖ :=
      (norm_sub_le _ _).trans (add_le_add hξ le_rfl)
    exact mul_le_mul_of_nonneg_right hsub_le (norm_nonneg _)
  · have ho := lemma2_8_fourier_isLittleO hs (one_div_pos.mpr hβ) hh₁ hM₀ hM₁
    refine ho.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hae_sub t).symm)

private lemma isLittleO_finset_sum_kernelHat11 {n : ℕ} (hn : 1 ≤ n)
    {σ σ₁ σ₂ s γ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (_hn4 : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (S : Finset (ℕ × ℕ))
    (hγ : ∀ p ∈ S, -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
      (s + (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) /
        (2 * (σ - σ₁)) < -γ)
    {h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hh₁ : Integrable (h : EuclideanSpace ℝ (Fin n) → ℂ) volume) :
    (∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ S, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 h : Lp ℂ 2 volume) ξ)) 2 volume) ∧
    (fun t : ℝ ↦ (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ S, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 h : Lp ℂ 2 volume) ξ)) 2 volume).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let α : ℕ × ℕ → ℝ := fun p ↦
    -2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁)
  choose C_star hC_star using fun j m ↦ prop2_1_kernelHat11_zero hσ₁ hσ₁' hσ₂ hσ₂' j m
  let term : ℕ × ℕ → ℝ → E → ℂ := fun p t ↦
    ((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) : ℝ) : ℂ) •
      (fun ξ ↦ radialPolyExp 1 (2 * (σ - σ₁)) (s + α p) (p.1 + p.2) (C_star p.1 p.2) t ξ *
        ((𝓕 h : Lp ℂ 2 volume) ξ))
  have hα : ∀ p : ℕ × ℕ, -(n : ℝ) / 2 < s + α p := fun p ↦ by
    have h1 : 0 ≤ 2 * (p.1 : ℝ) * (σ₂ - σ₁) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := mul_nonneg (by positivity) (by linarith)
    dsimp [α]; linarith
  have hm_term : ∀ p ∈ S, ∀ t : ℝ, 1 ≤ t → MemLp (term p t) 2 volume := fun p _ t ht ↦
    (memLp_radialPolyExp_mul_fourier hn one_pos (by linarith) (hα p) (p.1 + p.2) (C_star p.1 p.2)
      hh₁ (zero_lt_one.trans_le ht)).1.const_smul _
  have hae_eq : ∀ t : ℝ, (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ S, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 h : Lp ℂ 2 volume) ξ)) =ᵐ[volume] ∑ p ∈ S, term p t := by
    intro t
    filter_upwards [ae_ne_zero_t1 hn] with ξ hξ
    have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [term, Pi.smul_apply, smul_eq_mul]
    rw [hC_star p.1 p.2 hr t, radialPolyExp_apply]
    have hpow : ‖ξ‖ ^ s * ‖ξ‖ ^ (α p) = ‖ξ‖ ^ (s + α p) := (Real.rpow_add hr _ _).symm
    have hexp_neg : -‖ξ‖ ^ (2 * (σ - σ₁)) * t = -1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t := by ring
    have hreal : ‖ξ‖ ^ s * ((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        (Real.exp (-‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
          ‖ξ‖ ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁)) *
          ∑ i ∈ Finset.range (p.1 + p.2 + 1),
            C_star p.1 p.2 i * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ i)) =
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          (Real.exp (-1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) * ‖ξ‖ ^ (s + α p) *
            ∑ i ∈ Finset.range (p.1 + p.2 + 1),
              C_star p.1 p.2 i * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ i) := by
      dsimp only [α] at hpow
      rw [hexp_neg]
      calc ‖ξ‖ ^ s * ((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            (Real.exp (-1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
              ‖ξ‖ ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁)) *
              ∑ i ∈ Finset.range (p.1 + p.2 + 1),
                C_star p.1 p.2 i * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ i))
          = (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              (Real.exp (-1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
                (‖ξ‖ ^ s * ‖ξ‖ ^ (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) +
                  2 * (p.2 : ℝ) * (σ - 2 * σ₁))) *
                ∑ i ∈ Finset.range (p.1 + p.2 + 1),
                  C_star p.1 p.2 i * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ i) := by ring
        _ = (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              (Real.exp (-1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) * ‖ξ‖ ^ (s + α p) *
                ∑ i ∈ Finset.range (p.1 + p.2 + 1),
                  C_star p.1 p.2 i * (‖ξ‖ ^ (2 * (σ - σ₁)) * t) ^ i) := by rw [hpow]
    rw [← Complex.ofReal_mul, hreal, Complex.ofReal_mul]
    ring
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hsum_m : MemLp (∑ p ∈ S, term p t) 2 volume := by
      rw [show (∑ p ∈ S, term p t) = fun ξ ↦ ∑ p ∈ S, term p t ξ
        from funext fun _ ↦ Finset.sum_apply _ _ _]
      exact memLp_finsetSum S fun p hp ↦ hm_term p hp t ht
    exact hsum_m.ae_eq (hae_eq t).symm
  · have ho_each : ∀ p ∈ S,
        (fun t : ℝ ↦ (eLpNorm (term p t) 2 volume).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
      intro p hp
      have ho_p := isLittleO_radialPolyExp_mul_fourier hn one_pos (by linarith) (hα p) (hγ p hp)
        (p.1 + p.2) (C_star p.1 p.2) hh₁
      have hsm : (fun t : ℝ ↦ (eLpNorm (term p t) 2 volume).toReal) =
          fun t : ℝ ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            (eLpNorm (fun ξ : E ↦ radialPolyExp 1 (2 * (σ - σ₁)) (s + α p) (p.1 + p.2)
              (C_star p.1 p.2) t ξ * ((𝓕 h : Lp ℂ 2 volume) ξ)) 2 volume).toReal := by
        funext t
        have hw_nn : 0 ≤ 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) := by positivity
        dsimp only [term]
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hw_nn,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hw_nn]
      rw [hsm]
      exact ho_p.const_mul_left _
    have ho_sum : (fun t : ℝ ↦ ∑ p ∈ S, (eLpNorm (term p t) 2 volume).toReal) =o[atTop]
        (fun t : ℝ ↦ t ^ (-γ)) :=
      (Asymptotics.IsLittleO.sum ho_each).congr'
        (Filter.Eventually.of_forall fun _ ↦ Finset.sum_apply _ _ _)
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    refine IsBigO.trans_isLittleO ?_ ho_sum
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [one_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg),
      eLpNorm_congr_ae (hae_eq t)]
    have htri : eLpNorm (∑ p ∈ S, term p t) 2 volume ≤ ∑ p ∈ S, eLpNorm (term p t) 2 volume :=
      eLpNorm_sum_le one_le_two
    have hfin : ∑ p ∈ S, eLpNorm (term p t) 2 volume ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun p hp ↦ (hm_term p hp t ht).eLpNorm_lt_top).ne
    have hto := ENNReal.toReal_mono hfin htri
    rwa [ENNReal.toReal_sum fun p hp ↦ (hm_term p hp t ht).eLpNorm_lt_top.ne] at hto

private lemma isLittleO_add_eLpNorm {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : ℝ → α → ℂ} {γ : ℝ}
    (hf_mem : ∀ t : ℝ, 1 ≤ t → MemLp (f t) 2 μ)
    (hg_mem : ∀ t : ℝ, 1 ≤ t → MemLp (g t) 2 μ)
    (hf_o : (fun t : ℝ ↦ (eLpNorm (f t) 2 μ).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)))
    (hg_o : (fun t : ℝ ↦ (eLpNorm (g t) 2 μ).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ))) :
    (fun t : ℝ ↦ (eLpNorm (fun x ↦ f t x + g t x) 2 μ).toReal) =o[atTop]
      (fun t : ℝ ↦ t ^ (-γ)) := by
  have hbig : (fun t : ℝ ↦ (eLpNorm (fun x ↦ f t x + g t x) 2 μ).toReal) ≤ᶠ[atTop]
      fun t : ℝ ↦ (eLpNorm (f t) 2 μ).toReal + (eLpNorm (g t) 2 μ).toReal :=
    eventually_ge_atTop (1 : ℝ) |>.mono fun t ht ↦
      eLpNorm_toReal_add_le (hf_mem t ht) (hg_mem t ht)
  have ho_sum := hf_o.add hg_o
  rw [Asymptotics.isLittleO_iff] at ho_sum ⊢
  intro c hc
  filter_upwards [ho_sum hc, hbig, eventually_ge_atTop (1 : ℝ)] with t hst hle _
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hnn : 0 ≤ (eLpNorm (f t) 2 μ).toReal + (eLpNorm (g t) 2 μ).toReal :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hnn] at hst
  exact hle.trans hst

private lemma deltaExp_antidiagonal_le {σ σ₁ σ₂ : ℝ} {k : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ Finset.antidiagonal k) :
    (k : ℝ) * deltaExp σ σ₁ σ₂ ≤
      (p.1 : ℝ) * (σ₂ - σ₁) + (p.2 : ℝ) * (σ - 2 * σ₁) := by
  have hsumr : (p.1 : ℝ) + (p.2 : ℝ) = k := by exact_mod_cast Finset.mem_antidiagonal.mp hp
  have h1 : (p.1 : ℝ) * deltaExp σ σ₁ σ₂ ≤ (p.1 : ℝ) * (σ₂ - σ₁) :=
    mul_le_mul_of_nonneg_left (deltaExp_def σ σ₁ σ₂ ▸ min_le_left _ _) (Nat.cast_nonneg _)
  have h2 : (p.2 : ℝ) * deltaExp σ σ₁ σ₂ ≤ (p.2 : ℝ) * (σ - 2 * σ₁) :=
    mul_le_mul_of_nonneg_left (deltaExp_def σ σ₁ σ₂ ▸ min_le_right _ _) (Nat.cast_nonneg _)
  rw [← hsumr, add_mul]
  linarith

private lemma kernelHat11_lead_decomposition {n : ℕ} (hn : 1 ≤ n)
    {σ σ₁ σ₂ s γ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn4 : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (k : ℕ)
    (hγ : -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
      (s + (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) / (2 * (σ - σ₁)) = -γ)
    {h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hh₁ : Integrable (h : EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hP : (∫ y, (h : EuclideanSpace ℝ (Fin n) → ℂ) y) ≠ 0) :
    ∃ (M : ℕ) (coeff : ℕ → ℝ) (Rem : ℝ → EuclideanSpace ℝ (Fin n) → ℂ),
      coeff 0 ≠ 0 ∧
      (∀ t : ℝ, 1 ≤ t → MemLp (Rem t) 2 volume) ∧
      (fun t : ℝ ↦ (eLpNorm (Rem t) 2 volume).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) ∧
      (∀ t : ℝ, 1 ≤ t →
        (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((∑ p ∈ Finset.antidiagonal k,
            (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) *
          ((𝓕 h : Lp ℂ 2 volume) ξ)) =ᵐ[volume]
          fun ξ ↦ (∫ y, (h : EuclideanSpace ℝ (Fin n) → ℂ) y) *
            radialPolyExp 1 (2 * (σ - σ₁))
              (s + (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) M coeff t ξ + Rem t ξ) ∧
      (∃ c_lead > 0, ∀ t : ℝ, 1 ≤ t → c_lead * t ^ (-γ) ≤
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (∫ y, (h : EuclideanSpace ℝ (Fin n) → ℂ) y) *
            radialPolyExp 1 (2 * (σ - σ₁))
              (s + (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) M coeff t ξ) 2 volume).toReal) := by
  let E := EuclideanSpace ℝ (Fin n)
  let δ := deltaExp σ σ₁ σ₂
  let P : ℂ := ∫ y, (h : E → ℂ) y
  let α₀ : ℝ := -2 * σ₁ + 2 * (k : ℝ) * δ
  have hα₀ : -(n : ℝ) / 2 < s + α₀ := by
    have hkδ : 0 ≤ 2 * (k : ℝ) * δ :=
      mul_nonneg (by positivity) (deltaExp_pos hσ₁' hσ₂).le
    dsimp [α₀]; linarith
  rcases lt_trichotomy (σ₂ + σ₁) σ with hlt | heq | hgt
  · have hδ : δ = σ₂ - σ₁ := deltaExp_eq_of_lt hlt
    obtain ⟨C_star, hC0, hC_eq⟩ := prop2_1_kernelHat11_zero_k0 hσ₁ hσ₁' hσ₂ hσ₂' k
    let w : ℝ := 1 / (k.factorial : ℝ)
    have hw_ne : w ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    let coeff : ℕ → ℝ := fun i ↦ w * C_star i
    have hcoeff0 : coeff 0 ≠ 0 := mul_ne_zero hw_ne hC0
    have hsub := isLittleO_radialPolyExp_sub_integral hn one_pos (by linarith : 0 < 2 * (σ - σ₁))
      hs hα₀ hγ k coeff hh₁
    let rest : ℝ → E → ℂ := fun t ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
      ((∑ p ∈ (Finset.antidiagonal k).erase (k, 0),
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) *
      ((𝓕 h : Lp ℂ 2 volume) ξ)
    have hrest_exp : ∀ p ∈ (Finset.antidiagonal k).erase (k, 0),
        -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
          (s + (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) /
            (2 * (σ - σ₁)) < -γ := by
      intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hmem
      have hp2 : 1 ≤ p.2 := by
        by_contra hp20
        have hp2z : p.2 = 0 := by omega
        have hp1k : p.1 = k := by omega
        exact hne (Prod.ext hp1k hp2z)
      have hdiff_pos : 0 < 2 * (p.2 : ℝ) * (σ - (σ₂ + σ₁)) := by
        have hp2r : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp2
        exact mul_pos (by positivity) (by linarith)
      have halg : -2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁) =
          α₀ + 2 * (p.2 : ℝ) * (σ - (σ₂ + σ₁)) := by
        have hsumr : (p.1 : ℝ) + (p.2 : ℝ) = k := by exact_mod_cast hsum
        dsimp [α₀]; rw [hδ]; linear_combination 2 * (σ₂ - σ₁) * hsumr
      rw [halg, ← hγ]
      have hdiv_pos : 0 < (2 * (p.2 : ℝ) * (σ - (σ₂ + σ₁))) / (2 * (σ - σ₁)) :=
        div_pos hdiff_pos (by linarith)
      have hsplit : -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
          (s + (α₀ + 2 * (p.2 : ℝ) * (σ - (σ₂ + σ₁)))) / (2 * (σ - σ₁)) =
          -(n : ℝ) / (2 * (2 * (σ - σ₁))) - (s + α₀) / (2 * (σ - σ₁)) -
            (2 * (p.2 : ℝ) * (σ - (σ₂ + σ₁))) / (2 * (σ - σ₁)) := by ring
      linarith
    have hrest := isLittleO_finset_sum_kernelHat11 hn hσ₁ hσ₁' hσ₂ hσ₂' hn4 hs
      ((Finset.antidiagonal k).erase (k, 0)) hrest_exp hh₁
    let subTerm : ℝ → E → ℂ := fun t ξ ↦
      radialPolyExp 1 (2 * (σ - σ₁)) (s + α₀) k coeff t ξ * (((𝓕 h : Lp ℂ 2 volume) ξ) - P)
    let Rem : ℝ → E → ℂ := fun t ξ ↦ subTerm t ξ + rest t ξ
    refine ⟨k, coeff, Rem, hcoeff0, fun t ht ↦ (hsub.1 t ht).add (hrest.1 t ht),
      isLittleO_add_eLpNorm hsub.1 hrest.1 hsub.2 hrest.2, ?_, ?_⟩
    · intro t _
      filter_upwards [ae_ne_zero_t1 hn] with ξ hξ
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hsplit := Finset.add_sum_erase (Finset.antidiagonal k)
        (fun p ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0)
        ((Finset.mem_antidiagonal (n := k) (a := (k, 0))).mpr (Nat.add_zero k))
      have hlead : ((‖ξ‖ ^ s : ℝ) : ℂ) *
          (((1 / ((k.factorial : ℝ) * ((0 : ℕ).factorial : ℝ))) *
            mixedPartialAB k 0 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) =
          radialPolyExp 1 (2 * (σ - σ₁)) (s + α₀) k coeff t ξ := by
        rw [Nat.factorial_zero, Nat.cast_one, mul_one, hC_eq hr t, radialPolyExp_apply]
        have hpow : ‖ξ‖ ^ s * ‖ξ‖ ^ (-2 * σ₁ + 2 * (k : ℝ) * (σ₂ - σ₁)) =
            ‖ξ‖ ^ (s + α₀) := by
          rw [← Real.rpow_add hr]; congr 1; dsimp [α₀]; rw [hδ]
        rw [← Complex.ofReal_mul]
        congr 1
        simp only [coeff, w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show -‖ξ‖ ^ (2 * (σ - σ₁)) * t = -1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t by ring, ← hpow]
        ring
      dsimp only [Rem, subTerm, rest]
      rw [← hsplit, Complex.ofReal_add, mul_add, add_mul, hlead]
      ring
    · obtain ⟨c_l, hc_l, hl_bd⟩ := eLpNorm_complex_mul_radialPolyExp_lower hn one_pos
        (by linarith : 0 < 2 * (σ - σ₁)) hα₀ k coeff hcoeff0 hP
      refine ⟨c_l, hc_l, fun t ht ↦ ?_⟩
      simpa only [α₀, δ, hγ] using hl_bd t ht
  · have hδ : δ = σ - 2 * σ₁ := deltaExp_eq_of_ge heq.ge
    let coeff : ℕ → ℝ := fun _ ↦ 1
    have hcoeff0 : coeff 0 ≠ 0 := one_ne_zero
    have hsub := isLittleO_radialPolyExp_sub_integral hn one_pos (by linarith : 0 < 2 * (σ - σ₁))
      hs hα₀ hγ 0 coeff hh₁
    let Rem : ℝ → E → ℂ := fun t ξ ↦
      radialPolyExp 1 (2 * (σ - σ₁)) (s + α₀) 0 coeff t ξ * (((𝓕 h : Lp ℂ 2 volume) ξ) - P)
    refine ⟨0, coeff, Rem, hcoeff0, hsub.1, hsub.2, ?_, ?_⟩
    · intro t _
      filter_upwards [ae_ne_zero_t1 hn] with ξ hξ
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hdiag := prop2_1_kernelHat11_zero_diag hσ₁' heq k hr t
      have hlead : ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((∑ p ∈ Finset.antidiagonal k,
            (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) =
          radialPolyExp 1 (2 * (σ - σ₁)) (s + α₀) 0 coeff t ξ := by
        rw [hdiag, radialPolyExp_apply, ← Complex.ofReal_mul]
        congr 1
        simp only [coeff, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
          one_mul]
        have hpow : ‖ξ‖ ^ s * ‖ξ‖ ^ (-2 * σ₁ + 2 * (k : ℝ) * δ) = ‖ξ‖ ^ (s + α₀) :=
          (Real.rpow_add hr _ _).symm
        calc ‖ξ‖ ^ s * (Real.exp (-‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
              ‖ξ‖ ^ (-2 * σ₁ + 2 * (k : ℝ) * δ))
            = Real.exp (-1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) *
                (‖ξ‖ ^ s * ‖ξ‖ ^ (-2 * σ₁ + 2 * (k : ℝ) * δ)) := by
              rw [show -1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t = -‖ξ‖ ^ (2 * (σ - σ₁)) * t by ring]
              ring
          _ = Real.exp (-1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t) * ‖ξ‖ ^ (s + α₀) := by rw [hpow]
      dsimp only [Rem]
      rw [hlead]
      ring
    · obtain ⟨c_l, hc_l, hl_bd⟩ := eLpNorm_complex_mul_radialPolyExp_lower hn one_pos
        (by linarith : 0 < 2 * (σ - σ₁)) hα₀ 0 coeff hcoeff0 hP
      refine ⟨c_l, hc_l, fun t ht ↦ ?_⟩
      simpa only [α₀, δ, hγ] using hl_bd t ht
  · have hδ : δ = σ - 2 * σ₁ := deltaExp_eq_of_ge hgt.le
    obtain ⟨C_star, hC0, hC_eq⟩ := prop2_1_kernelHat11_zero_0k hσ₁ hσ₁' hσ₂ hσ₂' k
    let w : ℝ := 1 / (k.factorial : ℝ)
    have hw_ne : w ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    let coeff : ℕ → ℝ := fun i ↦ w * C_star i
    have hcoeff0 : coeff 0 ≠ 0 := mul_ne_zero hw_ne hC0
    have hsub := isLittleO_radialPolyExp_sub_integral hn one_pos (by linarith : 0 < 2 * (σ - σ₁))
      hs hα₀ hγ k coeff hh₁
    let rest : ℝ → E → ℂ := fun t ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
      ((∑ p ∈ (Finset.antidiagonal k).erase (0, k),
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) *
      ((𝓕 h : Lp ℂ 2 volume) ξ)
    have hrest_exp : ∀ p ∈ (Finset.antidiagonal k).erase (0, k),
        -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
          (s + (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) /
            (2 * (σ - σ₁)) < -γ := by
      intro p hp
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
      have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hmem
      have hp1 : 1 ≤ p.1 := by
        by_contra hp10
        have hp1z : p.1 = 0 := by omega
        have hp2k : p.2 = k := by omega
        exact hne (Prod.ext hp1z hp2k)
      have hdiff_pos : 0 < 2 * (p.1 : ℝ) * (σ₂ + σ₁ - σ) := by
        have hp1r : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp1
        exact mul_pos (by positivity) (by linarith)
      have halg : -2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁) =
          α₀ + 2 * (p.1 : ℝ) * (σ₂ + σ₁ - σ) := by
        have hsumr : (p.1 : ℝ) + (p.2 : ℝ) = k := by exact_mod_cast hsum
        dsimp [α₀]; rw [hδ]; linear_combination 2 * (σ - 2 * σ₁) * hsumr
      rw [halg, ← hγ]
      have hdiv_pos : 0 < (2 * (p.1 : ℝ) * (σ₂ + σ₁ - σ)) / (2 * (σ - σ₁)) :=
        div_pos hdiff_pos (by linarith)
      have hsplit : -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
          (s + (α₀ + 2 * (p.1 : ℝ) * (σ₂ + σ₁ - σ))) / (2 * (σ - σ₁)) =
          -(n : ℝ) / (2 * (2 * (σ - σ₁))) - (s + α₀) / (2 * (σ - σ₁)) -
            (2 * (p.1 : ℝ) * (σ₂ + σ₁ - σ)) / (2 * (σ - σ₁)) := by ring
      linarith
    have hrest := isLittleO_finset_sum_kernelHat11 hn hσ₁ hσ₁' hσ₂ hσ₂' hn4 hs
      ((Finset.antidiagonal k).erase (0, k)) hrest_exp hh₁
    let subTerm : ℝ → E → ℂ := fun t ξ ↦
      radialPolyExp 1 (2 * (σ - σ₁)) (s + α₀) k coeff t ξ * (((𝓕 h : Lp ℂ 2 volume) ξ) - P)
    let Rem : ℝ → E → ℂ := fun t ξ ↦ subTerm t ξ + rest t ξ
    refine ⟨k, coeff, Rem, hcoeff0, fun t ht ↦ (hsub.1 t ht).add (hrest.1 t ht),
      isLittleO_add_eLpNorm hsub.1 hrest.1 hsub.2 hrest.2, ?_, ?_⟩
    · intro t _
      filter_upwards [ae_ne_zero_t1 hn] with ξ hξ
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hsplit := Finset.add_sum_erase (Finset.antidiagonal k)
        (fun p ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0)
        ((Finset.mem_antidiagonal (n := k) (a := (0, k))).mpr (Nat.zero_add k))
      have hlead : ((‖ξ‖ ^ s : ℝ) : ℂ) *
          (((1 / (((0 : ℕ).factorial : ℝ) * (k.factorial : ℝ))) *
            mixedPartialAB 0 k (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) =
          radialPolyExp 1 (2 * (σ - σ₁)) (s + α₀) k coeff t ξ := by
        rw [Nat.factorial_zero, Nat.cast_one, one_mul, hC_eq hr t, radialPolyExp_apply]
        have hpow : ‖ξ‖ ^ s * ‖ξ‖ ^ (-2 * σ₁ + 2 * (k : ℝ) * (σ - 2 * σ₁)) =
            ‖ξ‖ ^ (s + α₀) := by
          rw [← Real.rpow_add hr]; congr 1; dsimp [α₀]; rw [hδ]
        rw [← Complex.ofReal_mul]
        congr 1
        simp only [coeff, w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show -‖ξ‖ ^ (2 * (σ - σ₁)) * t = -1 * ‖ξ‖ ^ (2 * (σ - σ₁)) * t by ring, ← hpow]
        ring
      dsimp only [Rem, subTerm, rest]
      rw [← hsplit, Complex.ofReal_add, mul_add, add_mul, hlead]
      ring
    · obtain ⟨c_l, hc_l, hl_bd⟩ := eLpNorm_complex_mul_radialPolyExp_lower hn one_pos
        (by linarith : 0 < 2 * (σ - σ₁)) hα₀ k coeff hcoeff0 hP
      refine ⟨c_l, hc_l, fun t ht ↦ ?_⟩
      simpa only [α₀, δ, hγ] using hl_bd t ht

/-! ### Theorem 2.1 Lower Estimate (`LowerEs2.1`), Combined Theorem 2.1, and Non-Vacuity -/

/-- Large-time sharp lower bound (`LowerEs2.1`) for $\sigma_1 > 0$: under $1 \le \sigma$,
$0 < \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$, $n > 4\sigma_1$, $s \ge 0$, and
$L^1 \cap H^s$ initial data with $P_1 = \int_{\mathbb{R}^n} u_1(x)\,dx \ne 0$, there exist
$T_0 \ge 1$ and $C_1 > 0$ such that for all $t \ge T_0$,
$\|\mathrm{errorFourierA}(t)\|_{L^2} \ge C_1 (1 + t)^{-n/(4(\sigma - \sigma_1)) -
s/(2(\sigma - \sigma_1)) + \sigma_1/(\sigma - \sigma_1) - k\delta/(\sigma - \sigma_1)}$. -/
theorem theorem2_1_lower {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (k : ℕ)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hm : initialMomentum1 u₁ ≠ 0) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
      C₁ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
        (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) ≤
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal := by
  have hn1 : 1 ≤ n := by
    by_contra hlt; push Not at hlt
    have hn0 : n = 0 := by omega
    subst hn0; norm_num at hn; linarith
  let E := EuclideanSpace ℝ (Fin n)
  let δ := deltaExp σ σ₁ σ₂
  have hδ_pos : 0 < δ := deltaExp_pos hσ₁' hσ₂
  let γ : ℝ := (n : ℝ) / (4 * (σ - σ₁)) + s / (2 * (σ - σ₁)) - σ₁ / (σ - σ₁) +
    (k : ℝ) * (δ / (σ - σ₁))
  have hσ_sub : 0 < σ - σ₁ := by linarith
  have hγ_neg : -γ = -(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
      (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁)) := by
    dsimp [γ, δ]; ring
  have hγ_nn : 0 ≤ γ := by
    have hkδ : 0 ≤ (k : ℝ) * (δ / (σ - σ₁)) :=
      mul_nonneg (Nat.cast_nonneg k) (div_nonneg hδ_pos.le hσ_sub.le)
    have hnum : 0 ≤ (n : ℝ) / 4 - σ₁ + s / 2 := by linarith
    have hq : 0 ≤ ((n : ℝ) / 4 - σ₁ + s / 2) / (σ - σ₁) := div_nonneg hnum hσ_sub.le
    have hrew : γ = ((n : ℝ) / 4 - σ₁ + s / 2) / (σ - σ₁) + (k : ℝ) * (δ / (σ - σ₁)) := by
      dsimp [γ]; field_simp [hσ_sub.ne']; ring
    linarith
  have hinv_lt : (σ - σ₁)⁻¹ < σ₁⁻¹ := inv_strictAnti₀ hσ₁ (by linarith)
  have hkδ_nn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
  have hmain_num : 0 < (n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ := by linarith
  let fu₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp
  let fu₁ : Lp ℂ 2 (volume : Measure E) :=
    𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp
  have hm' : (∫ y, ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      E → ℂ) y) ≠ 0 := by
    rwa [← initialMomentum1_def]
  have hγ_11 : -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
      (s + (-2 * σ₁ + 2 * (k : ℝ) * δ)) / (2 * (σ - σ₁)) = -γ := by
    dsimp [γ]; field_simp [hσ_sub.ne']; ring
  obtain ⟨M, coeff, Rem, _, hRem_mem, hRem_o, hS11_ae, c_lead, hc_lead, hLead_bd⟩ :=
    kernelHat11_lead_decomposition hn1 hσ₁.le hσ₁' hσ₂ hσ₂' hn hs k hγ_11 hi₁ hm'
  choose C01 hC01 using fun j m ↦ prop2_1_kernelHat01_zero hσ₁.le hσ₁' hσ₂ hσ₂' j m
  choose C02 hC02 using fun j m ↦ prop2_1_kernelHat02_zero hσ₁.le hσ₁' hσ₂ hσ₂' j m
  choose C12 hC12 using fun j m ↦ prop2_1_kernelHat12_zero hσ₁.le hσ₁' hσ₂ hσ₂' j m
  have hT01 := isLittleO_sum_mixedPartial_mul_fourier hn1 (kernelHat01 σ σ₁ σ₂) 1 (2 * σ₁) s γ
    one_pos (by linarith)
    (fun j m ↦ 2 * (σ - 2 * σ₁) + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))
    (fun j m ↦ j + m) C01 k
    (fun p _ {r} hr t ↦ by simpa only [neg_mul, one_mul] using hC01 p.1 p.2 hr t)
    (fun p _ ↦ by
      have h1 : 0 ≤ 2 * (σ - 2 * σ₁) := by linarith
      have h2 : 0 ≤ 2 * (p.1 : ℝ) * (σ₂ - σ₁) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := mul_nonneg (by positivity) (by linarith)
      linarith)
    (fun p hp ↦ by
      have hk_le : (k : ℝ) * δ ≤ (p.1 : ℝ) * (σ₂ - σ₁) + (p.2 : ℝ) * (σ - 2 * σ₁) :=
        deltaExp_antidiagonal_le hp
      have hm1 : ((n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ) * (σ - σ₁)⁻¹ <
          ((n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ) * σ₁⁻¹ :=
        mul_lt_mul_of_pos_left hinv_lt hmain_num
      have hlhs : -(n : ℝ) / (2 * (2 * σ₁)) -
          (s + (2 * (σ - 2 * σ₁) + 2 * (p.1 : ℝ) * (σ₂ - σ₁) +
            2 * (p.2 : ℝ) * (σ - 2 * σ₁))) / (2 * σ₁) ≤
          -((n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ) * σ₁⁻¹ := by
        have hdiv : (k : ℝ) * δ * σ₁⁻¹ ≤
            ((p.1 : ℝ) * (σ₂ - σ₁) + (p.2 : ℝ) * (σ - 2 * σ₁)) * σ₁⁻¹ :=
          mul_le_mul_of_nonneg_right hk_le (inv_nonneg.mpr hσ₁.le)
        have hσ_pos : 0 < (σ - 2 * σ₁) / σ₁ := div_pos (by linarith) hσ₁
        field_simp [hσ₁.ne'] at hdiv ⊢
        linarith
      have hrhs : -γ = -((n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ) * (σ - σ₁)⁻¹ := by
        dsimp [γ]; field_simp [hσ_sub.ne']; ring
      linarith)
    hi₀
  have hT02 := isLittleO_sum_mixedPartial_mul_fourier hn1 (kernelHat02 σ σ₁ σ₂) 1
    (2 * (σ - σ₁)) s γ one_pos (by linarith)
    (fun j m ↦ 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))
    (fun j m ↦ j + m) C02 k
    (fun p _ {r} hr t ↦ by simpa only [neg_mul, one_mul] using hC02 p.1 p.2 hr t)
    (fun p _ ↦ by
      have h1 : 0 ≤ 2 * (p.1 : ℝ) * (σ₂ - σ₁) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := mul_nonneg (by positivity) (by linarith)
      linarith)
    (fun p hp ↦ by
      have hk_le : (k : ℝ) * δ ≤ (p.1 : ℝ) * (σ₂ - σ₁) + (p.2 : ℝ) * (σ - 2 * σ₁) :=
        deltaExp_antidiagonal_le hp
      have hpos : 0 < σ₁ / (σ - σ₁) := div_pos hσ₁ hσ_sub
      have hrew : -γ = -(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) -
          (k : ℝ) * δ / (σ - σ₁) + σ₁ / (σ - σ₁) := by
        dsimp [γ]; ring
      have hle : -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
          (s + (2 * (p.1 : ℝ) * (σ₂ - σ₁) + 2 * (p.2 : ℝ) * (σ - 2 * σ₁))) /
            (2 * (σ - σ₁)) ≤
          -(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) - (k : ℝ) * δ / (σ - σ₁) := by
        have hdiv : (k : ℝ) * δ / (σ - σ₁) ≤
            ((p.1 : ℝ) * (σ₂ - σ₁) + (p.2 : ℝ) * (σ - 2 * σ₁)) / (σ - σ₁) :=
          div_le_div_of_nonneg_right hk_le hσ_sub.le
        field_simp [hσ_sub.ne'] at hdiv ⊢
        linarith
      linarith)
    hi₀
  have hT12 := isLittleO_sum_mixedPartial_mul_fourier hn1 (kernelHat12 σ σ₁ σ₂) 1 (2 * σ₁) s γ
    one_pos (by linarith)
    (fun j m ↦ -2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))
    (fun j m ↦ j + m) C12 k
    (fun p _ {r} hr t ↦ by simpa only [neg_mul, one_mul] using hC12 p.1 p.2 hr t)
    (fun p _ ↦ by
      have h1 : 0 ≤ 2 * (p.1 : ℝ) * (σ₂ - σ₁) := mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ 2 * (p.2 : ℝ) * (σ - 2 * σ₁) := mul_nonneg (by positivity) (by linarith)
      linarith)
    (fun p hp ↦ by
      have hk_le : (k : ℝ) * δ ≤ (p.1 : ℝ) * (σ₂ - σ₁) + (p.2 : ℝ) * (σ - 2 * σ₁) :=
        deltaExp_antidiagonal_le hp
      have hm1 : ((n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ) * (σ - σ₁)⁻¹ <
          ((n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ) * σ₁⁻¹ :=
        mul_lt_mul_of_pos_left hinv_lt hmain_num
      have hlhs : -(n : ℝ) / (2 * (2 * σ₁)) -
          (s + (-2 * σ₁ + 2 * (p.1 : ℝ) * (σ₂ - σ₁) +
            2 * (p.2 : ℝ) * (σ - 2 * σ₁))) / (2 * σ₁) ≤
          -((n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ) * σ₁⁻¹ := by
        have hdiv : (k : ℝ) * δ * σ₁⁻¹ ≤
            ((p.1 : ℝ) * (σ₂ - σ₁) + (p.2 : ℝ) * (σ - 2 * σ₁)) * σ₁⁻¹ :=
          mul_le_mul_of_nonneg_right hk_le (inv_nonneg.mpr hσ₁.le)
        field_simp [hσ₁.ne'] at hdiv ⊢
        linarith
      have hrhs : -γ = -((n : ℝ) / 4 - σ₁ + s / 2 + (k : ℝ) * δ) * (σ - σ₁)⁻¹ := by
        dsimp [γ]; field_simp [hσ_sub.ne']; ring
      linarith)
    hi₁
  obtain ⟨C₄, hC₄, hJ4_bd⟩ := theorem2_1_upper hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs (k + 1)
  have hJ4_o : (fun t : ℝ ↦ (eLpNorm (errorFourierA σ σ₁ σ₂ (k + 1) hs u₀ u₁ t) 2 volume).toReal)
      =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
    have hlt : γ < γ + δ / (σ - σ₁) := by linarith [div_pos hδ_pos hσ_sub]
    have ho_pow := (isLittleO_one_add_rpow_of_lt hlt).const_mul_left (C₄ * dataNorm σ₂ hs u₀ u₁)
    refine IsBigO.trans_isLittleO ?_ ho_pow
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hexp_eq : -(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
        ((k + 1 : ℕ) : ℝ) * (δ / (σ - σ₁)) = -(γ + δ / (σ - σ₁)) := by
      push_cast; dsimp [γ]; ring
    have hbd := hJ4_bd u₀ u₁ hi₀ hi₁ t ht
    rw [hexp_eq] at hbd
    have hrhs_nn : 0 ≤ C₄ * dataNorm σ₂ hs u₀ u₁ * (1 + t) ^ (-(γ + δ / (σ - σ₁))) :=
      mul_nonneg (mul_nonneg hC₄.le (dataNorm_nonneg σ₂ hs u₀ u₁))
        (Real.rpow_nonneg (by linarith) _)
    rw [one_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrhs_nn]
    linarith
  let T₀₁ : ℝ → E → ℂ := fun t ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
    ((∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₀ ξ
  let T₀₂ : ℝ → E → ℂ := fun t ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
    ((∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₀ ξ
  let T₁₂ : ℝ → E → ℂ := fun t ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
    ((∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₁ ξ
  let Lead : ℝ → E → ℂ := fun t ξ ↦
    (∫ y, ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        E → ℂ) y) *
      radialPolyExp 1 (2 * (σ - σ₁))
        (s + (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) M coeff t ξ
  let Err : ℝ → ℝ := fun t ↦
    (eLpNorm (errorFourierA σ σ₁ σ₂ (k + 1) hs u₀ u₁ t) 2 volume).toReal +
    (eLpNorm (T₀₁ t) 2 volume).toReal + (eLpNorm (T₀₂ t) 2 volume).toReal +
    (eLpNorm (T₁₂ t) 2 volume).toReal + (eLpNorm (Rem t) 2 volume).toReal
  have hbound : ∀ t : ℝ, 1 ≤ t → c_lead * t ^ (-γ) ≤
      (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal + Err t := by
    intro t ht
    have hm_Ek := memLp_errorFourierA hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k u₀ u₁ hi₀ hi₁ ht
    have hm_Ek1 := memLp_errorFourierA hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs (k + 1) u₀ u₁ hi₀ hi₁ ht
    have hm_01 := hT01.1 t ht
    have hm_02 := hT02.1 t ht
    have hm_12 := hT12.1 t ht
    have hm_R := hRem_mem t ht
    have hae_lead : Lead t =ᵐ[volume]
        errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t - errorFourierA σ σ₁ σ₂ (k + 1) hs u₀ u₁ t -
          T₀₁ t + T₀₂ t + T₁₂ t - Rem t := by
      filter_upwards [hS11_ae t ht] with ξ hξ
      dsimp only [Pi.sub_apply, Pi.add_apply] at hξ ⊢
      have hEk : errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t ξ -
          errorFourierA σ σ₁ σ₂ (k + 1) hs u₀ u₁ t ξ =
          (T₀₁ t ξ - T₀₂ t ξ) +
          (((‖ξ‖ ^ s : ℝ) : ℂ) *
            ((∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₁ ξ -
            T₁₂ t ξ) := by
        have hdiff0 : (∑ p ∈ Finset.antidiagonal k,
            (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              (mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t ‖ξ‖) 0 0 -
                mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t ‖ξ‖) 0 0)) =
            (∑ p ∈ Finset.antidiagonal k,
              (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
                mixedPartialAB p.1 p.2 (kernelHat01 σ σ₁ σ₂ t ‖ξ‖) 0 0) -
            (∑ p ∈ Finset.antidiagonal k,
              (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
                mixedPartialAB p.1 p.2 (kernelHat02 σ σ₁ σ₂ t ‖ξ‖) 0 0) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        have hdiff1 : (∑ p ∈ Finset.antidiagonal k,
            (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              (mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 -
                mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t ‖ξ‖) 0 0)) =
            (∑ p ∈ Finset.antidiagonal k,
              (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
                mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0) -
            (∑ p ∈ Finset.antidiagonal k,
              (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
                mixedPartialAB p.1 p.2 (kernelHat12 σ σ₁ σ₂ t ‖ξ‖) 0 0) := by
          simp only [mul_sub, Finset.sum_sub_distrib]
        rw [errorFourierA_def, errorFourierA_def, asympProfileA0_succ, asympProfileA1_succ,
          hdiff0, hdiff1, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_sub,
          Complex.ofReal_sub]
        dsimp only [T₀₁, T₀₂, T₁₂, fu₀, fu₁]
        ring
      have hLead_eq : Lead t ξ = ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₁ ξ -
          Rem t ξ := by
        dsimp only [Lead]
        rw [show ((‖ξ‖ ^ s : ℝ) : ℂ) *
            ((∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₁ ξ =
            (∫ y, ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
              E → ℂ) y) * radialPolyExp 1 (2 * (σ - σ₁))
                (s + (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂)) M coeff t ξ + Rem t ξ from hξ]
        ring
      rw [hLead_eq]
      linear_combination -hEk
    have htri : (eLpNorm (Lead t) 2 volume).toReal ≤
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal + Err t := by
      rw [eLpNorm_congr_ae hae_lead]
      have h1 := eLpNorm_toReal_sub_le ((((hm_Ek.sub hm_Ek1).sub hm_01).add hm_02).add hm_12) hm_R
      have h2 := eLpNorm_toReal_add_le (((hm_Ek.sub hm_Ek1).sub hm_01).add hm_02) hm_12
      have h3 := eLpNorm_toReal_add_le ((hm_Ek.sub hm_Ek1).sub hm_01) hm_02
      have h4 := eLpNorm_toReal_sub_le (hm_Ek.sub hm_Ek1) hm_01
      have h5 := eLpNorm_toReal_sub_le hm_Ek hm_Ek1
      dsimp only [Err]
      linarith
    exact (hLead_bd t ht).trans htri
  have herr_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ Err t := fun _ _ ↦ by dsimp only [Err]; positivity
  have herr_o : Err =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) :=
    (((hJ4_o.add hT01.2).add hT02.2).add hT12.2).add hRem_o
  obtain ⟨T₀, hT₀, C₁, hC₁, hres⟩ :=
    eventually_lower_of_sub_isLittleO hγ_nn hc_lead hbound herr_nn herr_o
  refine ⟨T₀, hT₀, C₁, hC₁, fun t ht ↦ ?_⟩
  rw [← hγ_neg]
  exact hres t ht

/-- Sharp higher-order $L^2$-asymptotic expansion (`Linear_Asym`) of the solution to
$u_{tt} + (-\Delta)^\sigma u + (-\Delta)^{\sigma_1} u_t + (-\Delta)^{\sigma_2} u_t = 0$
for $1 \le \sigma$, $0 < \sigma_1 < \sigma / 2 < \sigma_2 \le \sigma$, $n > 4\sigma_1$, $s \ge 0$,
and $k \in \mathbb{N}$ under standard Lean axioms. Combines:
1. the uniform upper bound (`UpperEs2.1`) for all $t \ge 1$ and $L^1 \cap H^s$ data;
2. the large-time lower bound (`LowerEs2.1`) for $t \ge T_0$ when $P_1 \ne 0$; and
3. Plancherel $L^2$ norm preservation to the physical-space inverse Fourier residual of
   `solPhysical`. -/
theorem theorem2_1 {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (k : ℕ) :
    (∃ C₂ > (0 : ℝ), ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C₂ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
            (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) * dataNorm σ₂ hs u₀ u₁) ∧
    (∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      initialMomentum1 u₁ ≠ 0 →
      ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
          (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) ≤
          (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal) ∧
    (∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
      (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume)
      (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume)
      {t : ℝ} (ht : 1 ≤ t),
      (eLpNorm ((𝓕⁻ ((memLp_errorFourierA hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k u₀ u₁ hi₀ hi₁ ht).toLp
          (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
          EuclideanSpace ℝ (Fin n) → ℂ) 2 volume).toReal =
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal) :=
  ⟨theorem2_1_upper hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k,
   fun u₀ u₁ hi₀ hi₁ hm ↦ theorem2_1_lower hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k u₀ u₁ hi₀ hi₁ hm,
   fun u₀ u₁ hi₀ hi₁ {_} ht ↦
    eLpNorm_errorFourierA_eq_fourierInv hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k u₀ u₁ hi₀ hi₁ ht⟩

/-- Intended-domain joint non-vacuity of `theorem2_1`: for every $s \ge 0$ and $k \in \mathbb{N}$,
non-degenerate initial data $(u_0, u_1)$ with $u_0 \ne 0$, $u_1 \ne 0$, $P_1 \ne 0$, and
$\|(u_0, u_1)\|_{\mathcal{D}_s} > 0$ jointly satisfy all hypotheses and asymptotic bounds
across all three decay-gain regimes ($\sigma_2 + \sigma_1 < \sigma$, $\sigma_2 + \sigma_1 = \sigma$,
and $\sigma_2 + \sigma_1 > \sigma$). -/
theorem theorem2_1_nonvacuous {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (∃ (n : ℕ) (σ σ₁ σ₂ : ℝ)
        (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ σ ∧ 0 < σ₁ ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      4 * σ₁ < (n : ℝ) ∧ σ₂ + σ₁ < σ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ 0 < dataNorm σ₂ hs u₀ u₁ ∧
      ∃ C₂ > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
          (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) ≤
          (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ∧
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C₂ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
            (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) * dataNorm σ₂ hs u₀ u₁) ∧
    (∃ (n : ℕ) (σ σ₁ σ₂ : ℝ)
        (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ σ ∧ 0 < σ₁ ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      4 * σ₁ < (n : ℝ) ∧ σ₂ + σ₁ = σ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ 0 < dataNorm σ₂ hs u₀ u₁ ∧
      ∃ C₂ > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
          (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) ≤
          (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ∧
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C₂ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
            (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) * dataNorm σ₂ hs u₀ u₁) ∧
    (∃ (n : ℕ) (σ σ₁ σ₂ : ℝ)
        (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ σ ∧ 0 < σ₁ ∧ σ₁ < σ / 2 ∧ σ / 2 < σ₂ ∧ σ₂ ≤ σ ∧
      4 * σ₁ < (n : ℝ) ∧ σ < σ₂ + σ₁ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ 0 < dataNorm σ₂ hs u₀ u₁ ∧
      ∃ C₂ > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
          (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) ≤
          (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ∧
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C₂ * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
            (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) * dataNorm σ₂ hs u₀ u₁) := by
  obtain ⟨⟨n₁, σa, σ₁a, σ₂a, u₀a, u₁a, hσa, hσ₁a, hσ₁a', hσ₂a, hσ₂a', hna, hlta, hu₀a, hu₁a,
      hi₀a, hi₁a, hma, hda⟩,
    ⟨n₂, σb, σ₁b, σ₂b, u₀b, u₁b, hσb, hσ₁b, hσ₁b', hσ₂b, hσ₂b', hnb, heqb, hu₀b, hu₁b,
      hi₀b, hi₁b, hmb, hdb⟩,
    ⟨n₃, σc, σ₁c, σ₂c, u₀c, u₁c, hσc, hσ₁c, hσ₁c', hσ₂c, hσ₂c', hnc, hgtc, hu₀c, hu₁c,
      hi₀c, hi₁c, hmc, hdc⟩⟩ := exists_nondegenerate_sigma1_pos_regimes hs
  obtain ⟨C₂a, hC₂a, hUpa⟩ := theorem2_1_upper hσa hσ₁a hσ₁a' hσ₂a hσ₂a' hna hs k
  obtain ⟨T₀a, hT₀a, C₁a, hC₁a, hLoa⟩ :=
    theorem2_1_lower hσa hσ₁a hσ₁a' hσ₂a hσ₂a' hna hs k u₀a u₁a hi₀a hi₁a hma
  obtain ⟨C₂b, hC₂b, hUpb⟩ := theorem2_1_upper hσb hσ₁b hσ₁b' hσ₂b hσ₂b' hnb hs k
  obtain ⟨T₀b, hT₀b, C₁b, hC₁b, hLob⟩ :=
    theorem2_1_lower hσb hσ₁b hσ₁b' hσ₂b hσ₂b' hnb hs k u₀b u₁b hi₀b hi₁b hmb
  obtain ⟨C₂c, hC₂c, hUpc⟩ := theorem2_1_upper hσc hσ₁c hσ₁c' hσ₂c hσ₂c' hnc hs k
  obtain ⟨T₀c, hT₀c, C₁c, hC₁c, hLoc⟩ :=
    theorem2_1_lower hσc hσ₁c hσ₁c' hσ₂c hσ₂c' hnc hs k u₀c u₁c hi₀c hi₁c hmc
  exact ⟨⟨n₁, σa, σ₁a, σ₂a, u₀a, u₁a, hσa, hσ₁a, hσ₁a', hσ₂a, hσ₂a', hna, hlta, hu₀a, hu₁a,
      hi₀a, hi₁a, hma, hda, C₂a, hC₂a, T₀a, hT₀a, C₁a, hC₁a, fun t ht ↦
        ⟨hLoa t ht, hUpa u₀a u₁a hi₀a hi₁a t (hT₀a.trans ht)⟩⟩,
    ⟨n₂, σb, σ₁b, σ₂b, u₀b, u₁b, hσb, hσ₁b, hσ₁b', hσ₂b, hσ₂b', hnb, heqb, hu₀b, hu₁b,
      hi₀b, hi₁b, hmb, hdb, C₂b, hC₂b, T₀b, hT₀b, C₁b, hC₁b, fun t ht ↦
        ⟨hLob t ht, hUpb u₀b u₁b hi₀b hi₁b t (hT₀b.trans ht)⟩⟩,
    ⟨n₃, σc, σ₁c, σ₂c, u₀c, u₁c, hσc, hσ₁c, hσ₁c', hσ₂c, hσ₂c', hnc, hgtc, hu₀c, hu₁c,
      hi₀c, hi₁c, hmc, hdc, C₂c, hC₂c, T₀c, hT₀c, C₁c, hC₁c, fun t ht ↦
        ⟨hLoc t ht, hUpc u₀c u₁c hi₀c hi₁c t (hT₀c.trans ht)⟩⟩⟩

end

end

end Papers.arxiv_2409_04287
