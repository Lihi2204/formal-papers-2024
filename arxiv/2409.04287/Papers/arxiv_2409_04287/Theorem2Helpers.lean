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
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-!
# Theorem 2.2 Helpers: Initial Momentum $P_0$, Plancherel Bridge, and $\sigma_1 = 0$ Kernels

This module provides reusable building blocks for Theorem 2.2 (`Linear_Asym_1`) in the
frictional damping case $\sigma_1 = 0$:

* `initialMomentum0`: initial momentum $P_0 = \int_{\mathbb{R}^n} u_0(x)\,dx$.
* `eLpNorm_errorFourierB_eq_fourierInv`: Plancherel $L^2$ norm preservation between `errorFourierB`
  and its inverse Fourier transform.
* `fourier_solPhysical_errorB_ae`: almost-everywhere identification of `errorFourierB` in terms of
  the unitary Fourier transform of `solPhysical`.
* `lowerEs2_2_sigma2_eq_sigma_counterexample`: all-$t$ counterexample proving that $P_1 \ne 0$
  alone fails when $\sigma_2 = \sigma$ and $P_0 + P_1 = 0$ (exponential decay $O(e^{-t})$).
* `lowerEs2_2_k0_lt_counterexample`: all-$t$ counterexample proving that $P_1 \ne 0$ alone fails
  when $k = 0$, $\sigma / 2 < \sigma_2 < \sigma$, and $P_0 + P_1 = 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v1`), Sections 2.1
and 3.4, formalized under standard Lean axioms.

## Formalization Notes

Documents the all-$t$ necessity of $P_0 + P_1 \ne 0$ when $k = 0$ or $\sigma_2 = \sigma$
(`README.md#formalization-notes`).
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open Asymptotics BesselPotentialSpace Complex Filter FourierTransform MeasureTheory Metric
  SchwartzMap Set
open scoped BesselPotentialSpace ContDiff ENNReal Topology

/-! ### Initial Momentum $P_0$ and Physical-Space Plancherel Bridge for `errorFourierB` -/

/-- Zeroth initial momentum $P_0 = \int_{\mathbb{R}^n} u_0(x)\,dx$ of
$u_0 \in H^s(\mathbb{R}^n) \cap L^1(\mathbb{R}^n)$. -/
def initialMomentum0 {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n))) : ℂ :=
  ∫ x, ((BesselPotentialSpace.inclusion hs u₀).toLp : EuclideanSpace ℝ (Fin n) → ℂ) x

/-- Explicit unfolding lemma for `initialMomentum0`. -/
theorem initialMomentum0_def {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n))) :
    initialMomentum0 hs u₀ =
      ∫ x, ((BesselPotentialSpace.inclusion hs u₀).toLp : EuclideanSpace ℝ (Fin n) → ℂ) x := by rfl

/-- Plancherel $L^2$ norm identity linking the weighted Fourier-space residual `errorFourierB` to
its physical-space inverse Fourier transform. -/
theorem eLpNorm_errorFourierB_eq_fourierInv {n : ℕ} (hn : 1 ≤ n) {σ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (hs : 0 ≤ s) (k : ℕ)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    (eLpNorm ((𝓕⁻ ((memLp_errorFourierB hn hσ hσ₂ hσ₂' hs k u₀ u₁ hi₀ hi₁ ht).toLp
        (errorFourierB σ 0 σ₂ k hs u₀ u₁ t)) :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) 2 volume).toReal =
      (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal :=
  eLpNorm_fourierInv_toLp_eq (memLp_errorFourierB hn hσ hσ₂ hσ₂' hs k u₀ u₁ hi₀ hi₁ ht)

/-- Almost-everywhere representation of `errorFourierB` in terms of the $L^2$ Fourier transform of
the physical-space solution `solPhysical`. -/
theorem fourier_solPhysical_errorB_ae {n : ℕ} (hn : 1 ≤ n) {σ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (hs : 0 ≤ s) (k : ℕ)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    errorFourierB σ 0 σ₂ k hs u₀ u₁ t =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) *
          (((𝓕 ((memLp_solPhysical hσ le_rfl (by linarith) hσ₂ hσ₂'
            (by norm_num; exact_mod_cast hn) hs u₀ u₁ hi₁ ht).toLp
              (solPhysical hσ le_rfl (by linarith) hσ₂ hσ₂'
                (by norm_num; exact_mod_cast hn) hs u₀ u₁ hi₁ ht)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) -
            (asympProfileB0 σ 0 σ₂ k t ‖ξ‖ : ℂ) *
              ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ) -
            (asympProfileB1 σ 0 σ₂ k t ‖ξ‖ : ℂ) *
              ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)) := by
  have hn4 : 4 * (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  filter_upwards [fourier_solPhysical_ae hσ le_rfl (by linarith) hσ₂ hσ₂' hn4 hs u₀ u₁ hi₁ ht]
    with ξ hξ
  rw [errorFourierB_def, hξ]

/-! ### Auxiliary Norm, Radial Concentration, and $\sigma_1 = 0$ Kernel Identities -/

private lemma ae_ne_zero_t2 {n : ℕ} (hn : 1 ≤ n) :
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

/-- Radial polynomial-exponential $L^1$-concentration decay for $\widehat{h}(\xi) - \int h$ with
power weight $s + \alpha$, showing both uniform $L^2(\mathbb{R}^n)$ membership for $t \ge 1$ and
$o(t^{-\gamma})$ decay as $t \to \infty$. -/
theorem isLittleO_radialPolyExp_sub_integral_t2 {n : ℕ} (hn : 1 ≤ n)
    {c β s α γ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hs : 0 ≤ s) (hα : -(n : ℝ) / 2 < s + α)
    (hγ : -(n : ℝ) / (2 * β) - (s + α) / β = -γ) (M : ℕ) (coeff : ℕ → ℝ)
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
      filter_upwards [ae_ne_zero_t2 hn] with ξ hξ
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
      filter_upwards [ae_ne_zero_t2 hn] with ξ hξ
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
    filter_upwards [ae_ne_zero_t2 hn, fourier_lp_eq_fourierIntegral_ae hh₁] with ξ hξ hfour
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

/-- Uniform large-time $L^2$ lower bound $c_{\mathrm{lead}} t^{-n/(2\beta) - \alpha/\beta}$ for a
complex linear combination of two radial polynomial-exponential terms with non-vanishing leading
coefficient $P_0 c_0(0) + P_1 c_1(0) \ne 0$. -/
theorem eLpNorm_complex_lincomb_radialPolyExp_lower {n : ℕ} (hn : 1 ≤ n)
    {c β α : ℝ} (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < α)
    (M : ℕ) (coeff₀ coeff₁ : ℕ → ℝ) {P₀ P₁ : ℂ}
    (hlead_ne : P₀ * (coeff₀ 0 : ℂ) + P₁ * (coeff₁ 0 : ℂ) ≠ 0) :
    ∃ c_lead > 0, ∀ t : ℝ, 1 ≤ t →
      c_lead * t ^ (-(n : ℝ) / (2 * β) - α / β) ≤
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          P₀ * radialPolyExp c β α M coeff₀ t ξ +
            P₁ * radialPolyExp c β α M coeff₁ t ξ) 2 volume).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  let Z : ℂ := P₀ * (coeff₀ 0 : ℂ) + P₁ * (coeff₁ 0 : ℂ)
  have hre_or_im : Z.re ≠ 0 ∨ Z.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hlead_ne (Complex.ext h.1 h.2)
  rcases hre_or_im with hre | him
  · let coeffR : ℕ → ℝ := fun i ↦ P₀.re * coeff₀ i + P₁.re * coeff₁ i
    have hcoeff0 : coeffR 0 ≠ 0 := by
      have hZre : Z.re = coeffR 0 := by
        simp [Z, coeffR, Complex.add_re, Complex.mul_re]
      rwa [← hZre]
    have hpos := eLpNorm_radial_poly_exp_pos (n := n) hn hc hβ hα M coeffR hcoeff0
    refine ⟨(eLpNorm (radialPolyExp (n := n) c β α M coeffR 1) 2 volume).toReal, hpos,
      fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hsc := eLpNorm_radial_poly_exp_scaling (n := n) hβ M coeffR ht_pos (c := c) (α := α)
    have hmem₀ := (memLp_radial_poly_exp (n := n) hn hc hβ hα M coeff₀ ht_pos).const_mul P₀
    have hmem₁ := (memLp_radial_poly_exp (n := n) hn hc hβ hα M coeff₁ ht_pos).const_mul P₁
    have hmR := memLp_radial_poly_exp (n := n) hn hc hβ hα M coeffR ht_pos
    have hle : eLpNorm (radialPolyExp (n := n) c β α M coeffR t) 2 volume ≤
        eLpNorm (fun ξ : E ↦ P₀ * radialPolyExp c β α M coeff₀ t ξ +
          P₁ * radialPolyExp c β α M coeff₁ t ξ) 2 volume := by
      refine eLpNorm_mono (hmR.aestronglyMeasurable) fun ξ ↦ ?_
      have hre_eq : (P₀ * radialPolyExp c β α M coeff₀ t ξ +
            P₁ * radialPolyExp c β α M coeff₁ t ξ).re =
          Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
            ∑ i ∈ Finset.range (M + 1), coeffR i * (‖ξ‖ ^ β * t) ^ i := by
        simp only [radialPolyExp_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero, coeffR, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      calc ‖radialPolyExp (n := n) c β α M coeffR t ξ‖
          = |(P₀ * radialPolyExp c β α M coeff₀ t ξ +
              P₁ * radialPolyExp c β α M coeff₁ t ξ).re| := by
            rw [radialPolyExp_apply, Complex.norm_real, Real.norm_eq_abs, hre_eq]
        _ ≤ ‖P₀ * radialPolyExp c β α M coeff₀ t ξ +
              P₁ * radialPolyExp c β α M coeff₁ t ξ‖ := Complex.abs_re_le_norm _
    have hsum_eq : (fun x ↦ P₀ * radialPolyExp c β α M coeff₀ t x) +
          (fun x ↦ P₁ * radialPolyExp c β α M coeff₁ t x) =
        fun ξ : E ↦ P₀ * radialPolyExp c β α M coeff₀ t ξ +
          P₁ * radialPolyExp c β α M coeff₁ t ξ := rfl
    have hfin : eLpNorm (fun ξ : E ↦ P₀ * radialPolyExp c β α M coeff₀ t ξ +
          P₁ * radialPolyExp c β α M coeff₁ t ξ) 2 volume ≠ ⊤ := by
      rw [← hsum_eq]
      exact (hmem₀.add hmem₁).eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin hle
    rw [hsc] at hto
    simpa only [mul_comm (t ^ (-(n : ℝ) / (2 * β) - α / β))] using hto
  · let coeffI : ℕ → ℝ := fun i ↦ P₀.im * coeff₀ i + P₁.im * coeff₁ i
    have hcoeff0 : coeffI 0 ≠ 0 := by
      have hZim : Z.im = coeffI 0 := by
        simp [Z, coeffI, Complex.add_im, Complex.mul_im]
      rwa [← hZim]
    have hpos := eLpNorm_radial_poly_exp_pos (n := n) hn hc hβ hα M coeffI hcoeff0
    refine ⟨(eLpNorm (radialPolyExp (n := n) c β α M coeffI 1) 2 volume).toReal, hpos,
      fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hsc := eLpNorm_radial_poly_exp_scaling (n := n) hβ M coeffI ht_pos (c := c) (α := α)
    have hmem₀ := (memLp_radial_poly_exp (n := n) hn hc hβ hα M coeff₀ ht_pos).const_mul P₀
    have hmem₁ := (memLp_radial_poly_exp (n := n) hn hc hβ hα M coeff₁ ht_pos).const_mul P₁
    have hmI := memLp_radial_poly_exp (n := n) hn hc hβ hα M coeffI ht_pos
    have hle : eLpNorm (radialPolyExp (n := n) c β α M coeffI t) 2 volume ≤
        eLpNorm (fun ξ : E ↦ P₀ * radialPolyExp c β α M coeff₀ t ξ +
          P₁ * radialPolyExp c β α M coeff₁ t ξ) 2 volume := by
      refine eLpNorm_mono (hmI.aestronglyMeasurable) fun ξ ↦ ?_
      have him_eq : (P₀ * radialPolyExp c β α M coeff₀ t ξ +
            P₁ * radialPolyExp c β α M coeff₁ t ξ).im =
          Real.exp (-c * ‖ξ‖ ^ β * t) * ‖ξ‖ ^ α *
            ∑ i ∈ Finset.range (M + 1), coeffI i * (‖ξ‖ ^ β * t) ^ i := by
        simp only [radialPolyExp_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, zero_add, coeffI, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      calc ‖radialPolyExp (n := n) c β α M coeffI t ξ‖
          = |(P₀ * radialPolyExp c β α M coeff₀ t ξ +
              P₁ * radialPolyExp c β α M coeff₁ t ξ).im| := by
            rw [radialPolyExp_apply, Complex.norm_real, Real.norm_eq_abs, him_eq]
        _ ≤ ‖P₀ * radialPolyExp c β α M coeff₀ t ξ +
              P₁ * radialPolyExp c β α M coeff₁ t ξ‖ := Complex.abs_im_le_norm _
    have hsum_eq : (fun x ↦ P₀ * radialPolyExp c β α M coeff₀ t x) +
          (fun x ↦ P₁ * radialPolyExp c β α M coeff₁ t x) =
        fun ξ : E ↦ P₀ * radialPolyExp c β α M coeff₀ t ξ +
          P₁ * radialPolyExp c β α M coeff₁ t ξ := rfl
    have hfin : eLpNorm (fun ξ : E ↦ P₀ * radialPolyExp c β α M coeff₀ t ξ +
          P₁ * radialPolyExp c β α M coeff₁ t ξ) 2 volume ≠ ⊤ := by
      rw [← hsum_eq]
      exact (hmem₀.add hmem₁).eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin hle
    rw [hsc] at hto
    simpa only [mul_comm (t ^ (-(n : ℝ) / (2 * β) - α / β))] using hto

/-- Any finite sum over $p \in S$ of origin derivatives
$\partial_a^{p_1}\partial_b^{p_2} K(t, |\xi|, 0, 0) \widehat{h}(\xi)$ with decay strictly faster
than $t^{-\gamma}$ belongs to $L^2(\mathbb{R}^n)$ for $t \ge 1$ and is $o(t^{-\gamma})$ as
$t \to \infty$. -/
theorem isLittleO_finset_sum_kernelHat_sigma1_zero {n : ℕ} (hn : 1 ≤ n)
    {σ σ₂ s γ : ℝ} (hσ₂ : σ / 2 < σ₂) (_hσ₂' : σ₂ ≤ σ) (hs : 0 ≤ s)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (sign : ℝ)
    (hK : ∀ j m : ℕ, ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (K t r) 0 0 =
        Real.exp (-r ^ (2 * σ) * t) * r ^ (2 * (j : ℝ) * σ₂ + 2 * (m : ℝ) * σ) *
          ∑ i ∈ Finset.range (j + m + 1), C_star i * (r ^ (2 * σ) * t) ^ i)
    (S : Finset (ℕ × ℕ))
    (hγ : ∀ p ∈ S, -(n : ℝ) / (2 * (2 * σ)) -
      (s + (2 * (p.1 : ℝ) * σ₂ + 2 * (p.2 : ℝ) * σ)) / (2 * σ) < -γ)
    {h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hh₁ : Integrable (h : EuclideanSpace ℝ (Fin n) → ℂ) volume) :
    (∀ t : ℝ, 1 ≤ t →
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ S, sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 h : Lp ℂ 2 volume) ξ)) 2 volume) ∧
    (fun t : ℝ ↦ (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ S, sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 h : Lp ℂ 2 volume) ξ)) 2 volume).toReal) =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hσ_pos : 0 < 2 * σ := by
    have : 0 < σ := by linarith
    linarith
  let α : ℕ × ℕ → ℝ := fun p ↦ 2 * (p.1 : ℝ) * σ₂ + 2 * (p.2 : ℝ) * σ
  choose C_star hC_star using hK
  let term : ℕ × ℕ → ℝ → E → ℂ := fun p t ↦
    ((sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) : ℝ) : ℂ) •
      (fun ξ ↦ radialPolyExp 1 (2 * σ) (s + α p) (p.1 + p.2) (C_star p.1 p.2) t ξ *
        ((𝓕 h : Lp ℂ 2 volume) ξ))
  have hα : ∀ p : ℕ × ℕ, -(n : ℝ) / 2 < s + α p := fun p ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : 0 ≤ 2 * (p.1 : ℝ) * σ₂ := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ 2 * (p.2 : ℝ) * σ := mul_nonneg (by positivity) (by linarith)
    dsimp [α]; linarith
  have hm_term : ∀ p ∈ S, ∀ t : ℝ, 1 ≤ t → MemLp (term p t) 2 volume := fun p _ t ht ↦
    (memLp_radialPolyExp_mul_fourier hn one_pos hσ_pos (hα p) (p.1 + p.2) (C_star p.1 p.2)
      hh₁ (zero_lt_one.trans_le ht)).1.const_smul _
  have hae_eq : ∀ t : ℝ, (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((∑ p ∈ S, sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (K t ‖ξ‖) 0 0 : ℝ) : ℂ) *
        ((𝓕 h : Lp ℂ 2 volume) ξ)) =ᵐ[volume] ∑ p ∈ S, term p t := by
    intro t
    filter_upwards [ae_ne_zero_t2 hn] with ξ hξ
    have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [term, Pi.smul_apply, smul_eq_mul]
    rw [hC_star p.1 p.2 hr t, radialPolyExp_apply]
    have hpow : ‖ξ‖ ^ s * ‖ξ‖ ^ (α p) = ‖ξ‖ ^ (s + α p) := (Real.rpow_add hr _ _).symm
    have hexp_neg : -‖ξ‖ ^ (2 * σ) * t = -1 * ‖ξ‖ ^ (2 * σ) * t := by ring
    have hreal : ‖ξ‖ ^ s * (sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        (Real.exp (-‖ξ‖ ^ (2 * σ) * t) * ‖ξ‖ ^ (2 * (p.1 : ℝ) * σ₂ + 2 * (p.2 : ℝ) * σ) *
          ∑ i ∈ Finset.range (p.1 + p.2 + 1), C_star p.1 p.2 i * (‖ξ‖ ^ (2 * σ) * t) ^ i)) =
        sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          (Real.exp (-1 * ‖ξ‖ ^ (2 * σ) * t) * ‖ξ‖ ^ (s + α p) *
            ∑ i ∈ Finset.range (p.1 + p.2 + 1),
              C_star p.1 p.2 i * (‖ξ‖ ^ (2 * σ) * t) ^ i) := by
      dsimp only [α] at hpow
      rw [hexp_neg]
      calc ‖ξ‖ ^ s * (sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            (Real.exp (-1 * ‖ξ‖ ^ (2 * σ) * t) *
              ‖ξ‖ ^ (2 * (p.1 : ℝ) * σ₂ + 2 * (p.2 : ℝ) * σ) *
              ∑ i ∈ Finset.range (p.1 + p.2 + 1), C_star p.1 p.2 i * (‖ξ‖ ^ (2 * σ) * t) ^ i))
          = sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              (Real.exp (-1 * ‖ξ‖ ^ (2 * σ) * t) *
                (‖ξ‖ ^ s * ‖ξ‖ ^ (2 * (p.1 : ℝ) * σ₂ + 2 * (p.2 : ℝ) * σ)) *
                ∑ i ∈ Finset.range (p.1 + p.2 + 1),
                  C_star p.1 p.2 i * (‖ξ‖ ^ (2 * σ) * t) ^ i) := by ring
        _ = sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              (Real.exp (-1 * ‖ξ‖ ^ (2 * σ) * t) * ‖ξ‖ ^ (s + α p) *
                ∑ i ∈ Finset.range (p.1 + p.2 + 1),
                  C_star p.1 p.2 i * (‖ξ‖ ^ (2 * σ) * t) ^ i) := by rw [hpow]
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
      have ho_p := isLittleO_radialPolyExp_mul_fourier hn one_pos hσ_pos (hα p) (hγ p hp)
        (p.1 + p.2) (C_star p.1 p.2) hh₁
      have hsm : (fun t : ℝ ↦ (eLpNorm (term p t) 2 volume).toReal) =
          fun t : ℝ ↦ |sign * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)))| *
            (eLpNorm (fun ξ : E ↦ radialPolyExp 1 (2 * σ) (s + α p) (p.1 + p.2)
              (C_star p.1 p.2) t ξ * ((𝓕 h : Lp ℂ 2 volume) ξ)) 2 volume).toReal := by
        funext t
        dsimp only [term]
        rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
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

/-- At $\sigma_1 = 0$ and $b = 0$, $-\widehat{K_0^2}(t, r, a, 0) = e^{\lambda_1^0(r, a, 0) t}$ near
$a = 0$; consequently for $k \ge 1$ the $(k, 0)$ derivative has vanishing constant term
($C_0^*(0) = 0$). -/
theorem prop2_1_neg_kernelHat02_zero_k0 {σ σ₂ : ℝ}
    (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C_star : ℕ → ℝ, C_star 0 = 0 ∧ ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      -mixedPartialAB k 0 (kernelHat02 σ 0 σ₂ t r) 0 0 =
        Real.exp (-r ^ (2 * σ) * t) * r ^ (2 * (k : ℝ) * σ₂) *
          ∑ i ∈ Finset.range (k + 1), C_star i * (r ^ (2 * σ) * t) ^ i := by
  have hσ_pos : 0 < σ := by linarith
  obtain ⟨C_raw, hC_raw⟩ :=
    lemma2_3_exp_charRoot1_zero_pos (σ := σ) (σ₁ := 0) (σ₂ := σ₂) le_rfl (by linarith) hσ₂ hσ₂'
      (j := k) (m := 0) (by omega)
  let C_star : ℕ → ℝ := fun i ↦ if i = 0 then 0 else C_raw i
  refine ⟨C_star, by simp [C_star], fun {r} hr t ↦ ?_⟩
  have hrad_pos : 0 < r ^ (2 * σ₂) := Real.rpow_pos_of_pos hr _
  have hneg_eq : (fun a' : ℝ ↦ -kernelHat02 σ 0 σ₂ t r a' 0) =ᶠ[nhds (0 : ℝ)]
      (fun a' : ℝ ↦ Real.exp (charRoot1 σ 0 σ₂ r a' 0 * t)) := by
    let δr : ℝ := (2 * r ^ (2 * σ₂))⁻¹
    have hδr : 0 < δr := inv_pos.mpr (by positivity)
    filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.mpr hδr, hδr⟩ : (0 : ℝ) ∈ Set.Ioo (-δr) δr)]
      with a ha
    have h1pa_pos : 0 < 1 + a * r ^ (2 * σ₂) := by
      have ha_lo : -δr < a := ha.1
      have hmul : -δr * r ^ (2 * σ₂) < a * r ^ (2 * σ₂) := mul_lt_mul_of_pos_right ha_lo hrad_pos
      have hval : -δr * r ^ (2 * σ₂) = -(1 / 2 : ℝ) := by
        dsimp [δr]; field_simp [hrad_pos.ne']
      linarith
    have hg2 : gamma2 σ 0 σ₂ r a 0 = 1 := by
      simp [gamma2_def]
    have hdisc : discSqrt σ 0 σ₂ r a 0 = 1 + a * r ^ (2 * σ₂) := by
      rw [discSqrt_def, hg2]; simp
    have hcr2 : charRoot2 σ 0 σ₂ r a 0 = -(1 + a * r ^ (2 * σ₂)) := by
      rw [charRoot2_def, hg2]; simp; ring
    rw [kernelHat02_def, hdisc, hcr2]
    have hcancel : (1 + a * r ^ (2 * σ₂))⁻¹ * -(1 + a * r ^ (2 * σ₂)) = -1 := by
      field_simp [h1pa_pos.ne']
    rw [hcancel]
    ring
  have hmp_eq : -mixedPartialAB k 0 (kernelHat02 σ 0 σ₂ t r) 0 0 =
      mixedPartialAB k 0 (fun a' b' ↦ Real.exp (charRoot1 σ 0 σ₂ r a' b' * t)) 0 0 := by
    rw [mixedPartialAB_zero_right, mixedPartialAB_zero_right, ← iteratedDeriv_neg]
    exact hneg_eq.iteratedDeriv_eq k
  rw [hmp_eq, hC_raw hr t]
  have hsum : (∑ h ∈ Finset.Icc 1 (k + 0), C_raw h * (r ^ (2 * (σ - 0)) * t) ^ h) =
      ∑ i ∈ Finset.range (k + 1), C_star i * (r ^ (2 * σ) * t) ^ i := by
    rw [Nat.add_zero, sub_zero, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
    simp only [C_star, ↓reduceIte, zero_mul, zero_add]
    have hIcc : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := rfl
    rw [hIcc]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by
      have := (Finset.mem_Ico.mp hi).1
      omega
    simp [hi0]
  rw [hsum]
  simp only [sub_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]

/-- At $\sigma_1 = 0$ and $\sigma_2 = \sigma$, $-\widehat{K_0^2}$ and $\widehat{K_1^1}$ agree
along the diagonal $a = b$ near $0$, so the homogeneous order-$k$ sum of $-\widehat{K_0^2}$ equals
$e^{-r^{2\sigma} t} r^{2 k \sigma}$. -/
theorem prop2_1_neg_kernelHat02_zero_diag {σ : ℝ} (hσ : 0 < σ) (k : ℕ)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ t r) 0 0) =
      Real.exp (-r ^ (2 * σ) * t) * r ^ (2 * (k : ℝ) * σ) := by
  have hσ0' : (0 : ℝ) < σ / 2 := by linarith
  have hσ₂ : σ / 2 < σ := by linarith
  have hδ : deltaExp σ 0 σ = σ := by
    rw [deltaExp_eq_of_ge (by linarith)]; ring
  let r₀ := epsStar σ 0 σ / 2
  have hr₀_pos : 0 < r₀ := half_pos (epsStar_pos σ 0 σ)
  have hr₀_le : r₀ ≤ epsStar σ 0 σ := half_le_self (epsStar_pos σ 0 σ).le
  have hr₀_mem : r₀ ∈ Set.Ioc 0 (epsStar σ 0 σ) := ⟨hr₀_pos, hr₀_le⟩
  have hr₀_le_one : r₀ ≤ 1 := hr₀_le.trans (epsStar_le_one σ 0 σ)
  have hsm02 (t' : ℝ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat02 σ 0 σ t' r₀))
        (Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) ×ˢ Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8)) :=
    contDiffOn_kernelHat02 le_rfl hσ0' hσ₂ le_rfl t' hr₀_mem
  have hsm11 (t' : ℝ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat11 σ 0 σ t' r₀))
        (Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) ×ˢ Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8)) :=
    contDiffOn_kernelHat11 le_rfl hσ0' hσ₂ le_rfl t' hr₀_mem
  have hsm02_neg (t' : ℝ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (fun a b ↦ -kernelHat02 σ 0 σ t' r₀ a b))
        (Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) := by
    have hneg : (-(1 / 8 : ℝ)) = -1 / 8 := by ring
    rw [hneg]
    exact (hsm02 t').neg
  have hsm11' (t' : ℝ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat11 σ 0 σ t' r₀))
        (Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) := by
    have hneg : (-(1 / 8 : ℝ)) = -1 / 8 := by ring
    rw [hneg]
    exact hsm11 t'
  have hr₀_eq (t' : ℝ) :
      (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ t' r₀) 0 0) =
        ∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ 0 σ t' r₀) 0 0 := by
    obtain ⟨F₀, hF₀_sm, hF₀_eq, hF₀_part⟩ :=
      exists_contDiff_eq_on_box (by norm_num : (0 : ℝ) < 1 / 8) (hsm02_neg t')
    obtain ⟨F₁, hF₁_sm, hF₁_eq, hF₁_part⟩ :=
      exists_contDiff_eq_on_box (by norm_num : (0 : ℝ) < 1 / 8) (hsm11' t')
    have hlhs : (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ t' r₀) 0 0) =
        ∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 F₀ 0 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← hF₀_part 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ p.1 p.2]
      have hneg_mp : mixedPartialAB p.1 p.2 (fun a b ↦ -kernelHat02 σ 0 σ t' r₀ a b) 0 0 =
          -mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ t' r₀) 0 0 := by
        simpa only [neg_one_mul] using
          mixedPartialAB_const_mul p.1 p.2 (-1 : ℝ) (kernelHat02 σ 0 σ t' r₀) 0 0
      rw [hneg_mp]
      ring
    have hrhs : (∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ 0 σ t' r₀) 0 0) =
        ∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 F₁ 0 0 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← hF₁_part 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ p.1 p.2]
    rw [hlhs, hrhs]
    have hline₀ := iteratedDeriv_affine_line_div_factorial k hF₀_sm 0 0 1 1 0
    have hline₁ := iteratedDeriv_affine_line_div_factorial k hF₁_sm 0 0 1 1 0
    simp only [zero_add, one_pow, mul_one, mul_zero] at hline₀ hline₁
    rw [← hline₀, ← hline₁]
    congr 1
    have hev : (fun s : ℝ ↦ F₀ (1 * s) (1 * s)) =ᶠ[nhds (0 : ℝ)]
        fun s : ℝ ↦ F₁ (1 * s) (1 * s) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ :
          (0 : ℝ) ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16))] with s hs
      have hsI : s ∈ Set.Ioo (-(1 / 8) / 2 : ℝ) (1 + 1 / 8 / 2) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      simp only [one_mul]
      rw [hF₀_eq s hsI s hsI, hF₁_eq s hsI s hsI]
      set u := r₀ ^ (2 * σ)
      have hu_nn : 0 ≤ u := Real.rpow_nonneg hr₀_pos.le _
      have hu_le : u ≤ 1 := Real.rpow_le_one hr₀_pos.le hr₀_le_one (by linarith)
      have h1pu : 0 < 1 + s * u := by nlinarith [hs.1, hu_nn, hu_le]
      have hg2 : gamma2 σ 0 σ r₀ s s = (1 - s * u) / (1 + s * u) := by
        rw [gamma2_def, gamma1_def]
        have hsq : 1 - 4 * s * r₀ ^ (2 * (σ - 2 * 0)) * ((1 + s * r₀ ^ (2 * (σ - 0)))⁻¹) ^ 2 =
            ((1 - s * u) / (1 + s * u)) ^ 2 := by
          simp only [mul_zero, sub_zero]
          change 1 - 4 * s * u * ((1 + s * u)⁻¹) ^ 2 = ((1 - s * u) / (1 + s * u)) ^ 2
          field_simp [h1pu.ne']
          ring
        rw [hsq, Real.sqrt_sq (div_nonneg (by nlinarith [hs.2, hu_nn, hu_le]) h1pu.le)]
      have hcr2 : charRoot2 σ 0 σ r₀ s s = -1 := by
        rw [charRoot2_def, hg2]
        simp only [mul_zero, Real.rpow_zero, sub_zero]
        change -(1 / 2) * (1 + s * u) * (1 + (1 - s * u) / (1 + s * u)) = -1
        field_simp [h1pu.ne']
        ring
      rw [kernelHat02_def, kernelHat11_def, hcr2]
      ring
    exact hev.iteratedDeriv_eq k
  have hr₀_res (t' : ℝ) :
      (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ t' r₀) 0 0) =
        Real.exp (-r₀ ^ (2 * σ) * t') * r₀ ^ (2 * (k : ℝ) * σ) := by
    rw [hr₀_eq t', prop2_1_kernelHat11_zero_diag hσ0' (by linarith) k hr₀_pos t', hδ]
    simp only [sub_zero, mul_zero, zero_add]
  choose C_star hC_star using fun j m ↦
    prop2_1_kernelHat02_zero (σ := σ) (σ₁ := 0) (σ₂ := σ) le_rfl hσ0' hσ₂ le_rfl j m
  have hpoly : ∀ {r' : ℝ}, 0 < r' → ∀ t' : ℝ,
      (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ t' r') 0 0) =
        Real.exp (-r' ^ (2 * σ) * t') * r' ^ (2 * (k : ℝ) * σ) *
          (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
            ∑ i ∈ Finset.range (p.1 + p.2 + 1), C_star p.1 p.2 i * (r' ^ (2 * σ) * t') ^ i) := by
    intro r' hr' t'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hC_star p.1 p.2 hr' t']
    have hsum : (p.1 : ℝ) + (p.2 : ℝ) = k := by exact_mod_cast Finset.mem_antidiagonal.mp hp
    have hexp : 2 * (p.1 : ℝ) * (σ - 0) + 2 * (p.2 : ℝ) * (σ - 2 * 0) = 2 * (k : ℝ) * σ := by
      linear_combination 2 * σ * hsum
    rw [hexp]
    simp only [sub_zero]
    ring
  set t' : ℝ := (r / r₀) ^ (2 * σ) * t
  have htau : r₀ ^ (2 * σ) * t' = r ^ (2 * σ) * t := by
    dsimp [t']
    rw [Real.div_rpow hr.le hr₀_pos.le]
    field_simp [(Real.rpow_pos_of_pos hr₀_pos (2 * σ)).ne']
  have hsum_val : (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      ∑ i ∈ Finset.range (p.1 + p.2 + 1), C_star p.1 p.2 i * (r ^ (2 * σ) * t) ^ i) = 1 := by
    have h0 := hr₀_res t'
    rw [hpoly hr₀_pos t', htau] at h0
    have hfac_pos : 0 < Real.exp (-r ^ (2 * σ) * t) * r₀ ^ (2 * (k : ℝ) * σ) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr₀_pos _)
    have hneg_tau : -r₀ ^ (2 * σ) * t' = -r ^ (2 * σ) * t := by linear_combination -htau
    have h0' : Real.exp (-r ^ (2 * σ) * t) * r₀ ^ (2 * (k : ℝ) * σ) *
        (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          ∑ i ∈ Finset.range (p.1 + p.2 + 1), C_star p.1 p.2 i * (r ^ (2 * σ) * t) ^ i) =
        Real.exp (-r ^ (2 * σ) * t) * r₀ ^ (2 * (k : ℝ) * σ) * 1 := by
      simpa only [hneg_tau, mul_one] using h0
    exact mul_left_cancel₀ hfac_pos.ne' h0'
  rw [hpoly hr t, hsum_val, mul_one]

/-- Zeroth-order origin identity for $-\widehat{K_0^2}$ when $\sigma_1 = 0$: equals
$e^{-r^{2\sigma} t}$. -/
theorem kernelHat02_zero_zero_sigma1_zero (σ σ₂ t r : ℝ) :
    -mixedPartialAB 0 0 (kernelHat02 σ 0 σ₂ t r) 0 0 = Real.exp (-r ^ (2 * σ) * t) := by
  rw [mixedPartialAB_zero_zero, kernelHat02_def, discSqrt_def, charRoot2_def, charRoot1_def,
    gamma1_def, gamma2_def]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, Real.rpow_zero, Real.sqrt_one, inv_one,
    mul_one, one_mul]
  ring_nf

/-- Zeroth-order origin identity for $\widehat{K_1^1}$ when $\sigma_1 = 0$: equals
$e^{-r^{2\sigma} t}$. -/
theorem kernelHat11_zero_zero_sigma1_zero (σ σ₂ t r : ℝ) :
    mixedPartialAB 0 0 (kernelHat11 σ 0 σ₂ t r) 0 0 = Real.exp (-r ^ (2 * σ) * t) := by
  rw [mixedPartialAB_zero_zero, kernelHat11_def, discSqrt_def, charRoot1_def,
    gamma1_def, gamma2_def]
  simp only [mul_zero, zero_mul, sub_zero, add_zero, Real.rpow_zero, Real.sqrt_one, inv_one,
    mul_one, one_mul]
  ring_nf

/-! ### All-$t$ Counterexamples: Necessity of $P_0 + P_1 \ne 0$ when $k = 0$ or
$\sigma_2 = \sigma$ -/

private def liftInvFourierT2 {n : ℕ} (r : ℝ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : H^{r}(EuclideanSpace ℝ (Fin n)) :=
  SchwartzMap.toBesselPotentialSpaceCLM r 2 (𝓕⁻ ψ)

private lemma inclusion_toLp_liftInvFourierT2 {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (BesselPotentialSpace.inclusion hr (liftInvFourierT2 r ψ)).toLp = (𝓕⁻ ψ).toLp 2 := by
  dsimp [liftInvFourierT2]
  rw [BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hr (𝓕⁻ ψ),
    SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]

private lemma integrable_liftInvFourierT2 {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable ((BesselPotentialSpace.inclusion hr (liftInvFourierT2 r ψ)).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume := by
  rw [inclusion_toLp_liftInvFourierT2 hr ψ]
  exact (𝓕⁻ ψ).integrable.congr ((𝓕⁻ ψ).coeFn_toLp 2 volume).symm

private lemma fourier_toLp_liftInvFourierT2_ae {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ((𝓕 (BesselPotentialSpace.inclusion hr (liftInvFourierT2 r ψ)).toLp :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] ψ := by
  rw [inclusion_toLp_liftInvFourierT2 hr ψ, SchwartzMap.toLp_fourier_eq,
    FourierInvPair.fourier_fourierInv_eq]
  exact ψ.coeFn_toLp 2 volume

private lemma integral_liftInvFourierT2 {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, ((BesselPotentialSpace.inclusion hr (liftInvFourierT2 r ψ)).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x) = ψ 0 := by
  let φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := 𝓕⁻ ψ
  rw [inclusion_toLp_liftInvFourierT2 hr ψ]
  have hint : (∫ x, ((φ.toLp 2 : Lp ℂ 2 _) : EuclideanSpace ℝ (Fin n) → ℂ) x) =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℂ) x :=
    integral_congr_ae (φ.coeFn_toLp 2 volume)
  have hf0 : 𝓕 (φ : EuclideanSpace ℝ (Fin n) → ℂ) 0 =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℂ) x := by
    rw [Real.fourier_eq']; simp
  have hinv : (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) 0 = ψ 0 := by
    dsimp [φ]; rw [FourierInvPair.fourier_fourierInv_eq]
  rw [hint, ← hf0, ← SchwartzMap.fourier_coe φ, hinv]

private lemma integrable_unitHalfBumpSchwartz (n : ℕ) :
    ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ψ 0 = 1 ∧ ∀ ξ, ‖ξ‖ ≥ 1 / 2 → ψ ξ = 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hcs : HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((b ξ : ℝ) : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ
    rw [mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hz : b ξ = 0 := b.zero_of_le_dist (by simpa [b, dist_zero_right] using hlt.le)
    rw [hz, ofReal_zero] at hξ
    exact hξ rfl
  have hcd : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ((b ξ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hcs.toSchwartzMap hcd, ?_, fun ξ hξ ↦ ?_⟩
  · change ((b 0 : ℝ) : ℂ) = 1
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), ofReal_one]
  · change ((b ξ : ℝ) : ℂ) = 0
    rw [b.zero_of_le_dist (by simpa [b, dist_zero_right] using hξ), ofReal_zero]

/-- Constructs non-degenerate initial data $(u_0, u_1)$ in `BesselPotentialSpace` on
$\mathbb{R}^n$ satisfying $u_0 \ne 0$, $u_1 \ne 0$, $L^1$ integrability, unit momenta
$P_0 = P_1 = 1$, and strictly positive data norm $\|(u_0, u_1)\|_{\mathcal{D}_s} > 0$. -/
theorem exists_unitMomentum_initialData {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (σ₂ : ℝ) :
    ∃ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum0 hs u₀ = 1 ∧
      initialMomentum1 u₁ = 1 ∧
      0 < dataNorm σ₂ hs u₀ u₁ := by
  obtain ⟨ψ, hψ0, _⟩ := integrable_unitHalfBumpSchwartz n
  let u₀ := liftInvFourierT2 s ψ
  let u₁ := liftInvFourierT2 (max (s - 2 * σ₂) 0) ψ
  have hi₀ := integrable_liftInvFourierT2 hs ψ
  have hi₁ := integrable_liftInvFourierT2 (le_max_right (s - 2 * σ₂) 0) ψ
  have hP₀ : initialMomentum0 hs u₀ = 1 := by
    rw [initialMomentum0_def, integral_liftInvFourierT2, hψ0]
  have hP₁ : initialMomentum1 u₁ = 1 := by
    rw [initialMomentum1_def, integral_liftInvFourierT2, hψ0]
  have hu₀ : u₀ ≠ 0 := fun h ↦ by
    have h0 : initialMomentum0 hs u₀ = 0 := by
      rw [initialMomentum0_def, h, map_zero,
        show ((0 : H^{(0 : ℝ)}(EuclideanSpace ℝ (Fin n))).toLp : Lp ℂ 2 volume) = 0 from rfl,
        integral_congr_ae (Lp.coeFn_zero ℂ 2 volume)]
      simp
    exact one_ne_zero (hP₀.symm.trans h0)
  have hu₁ : u₁ ≠ 0 := fun h ↦ by
    have h0 : initialMomentum1 u₁ = 0 := by
      rw [initialMomentum1_def, h, map_zero,
        show ((0 : H^{(0 : ℝ)}(EuclideanSpace ℝ (Fin n))).toLp : Lp ℂ 2 volume) = 0 from rfl,
        integral_congr_ae (Lp.coeFn_zero ℂ 2 volume)]
      simp
    exact one_ne_zero (hP₁.symm.trans h0)
  refine ⟨u₀, u₁, hu₀, hu₁, hi₀, hi₁, hP₀, hP₁, ?_⟩
  rw [dataNorm_def]
  have hnorm₀ : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have hnorm₁ : 0 ≤ ‖u₁‖ := norm_nonneg u₁
  have hint₀ : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hint₁ : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  linarith

/-- All-time ($t \ge T_0$) counterexample for `LowerEs2.2` when $\sigma_1 = 0$ and
$\sigma_2 = \sigma$: for every $n \ge 1$, $\sigma \ge 1$, $s \ge 0$, and $k \in \mathbb{N}$,
choosing $u_0 = -u_1$ with $P_1 = 1 \ne 0$ (so $P_0 + P_1 = 0$) makes
$\mathcal{B}_0^k = \mathcal{B}_1^k$ and $\widehat{K_1} - \widehat{K_0} = -e^{-t}$ on
$\|\xi\| < 1$, whence $\|\mathrm{errorFourierB}(t)\|_{L^2} \le C e^{-t}$, disproving any
algebraic lower bound $C_1 (1 + t)^{-\gamma}$ for all sufficiently large $t \ge T_0$. -/
theorem lowerEs2_2_sigma2_eq_sigma_counterexample {n : ℕ} (hn : 1 ≤ n) {σ s : ℝ}
    (hσ : 1 ≤ σ) (hs : 0 ≤ s) (k : ℕ) :
    ∃ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ = 1 ∧
      initialMomentum1 u₁ ≠ 0 ∧
      initialMomentum0 hs u₀ + initialMomentum1 u₁ = 0 ∧
      ¬ ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ / σ)) ≤
          (eLpNorm (errorFourierB σ 0 σ k hs u₀ u₁ t) 2 volume).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨ψ, hψ0, hψ_supp⟩ := integrable_unitHalfBumpSchwartz n
  let u₀ := liftInvFourierT2 s (-ψ)
  let u₁ := liftInvFourierT2 (max (s - 2 * σ) 0) ψ
  have hi₀ := integrable_liftInvFourierT2 hs (-ψ)
  have hi₁ := integrable_liftInvFourierT2 (le_max_right (s - 2 * σ) 0) ψ
  have hP₁ : initialMomentum1 u₁ = 1 := by
    rw [initialMomentum1_def, integral_liftInvFourierT2, hψ0]
  have hP₀ : initialMomentum0 hs u₀ = -1 := by
    rw [initialMomentum0_def, integral_liftInvFourierT2]
    simp [hψ0]
  refine ⟨u₀, u₁, hi₀, hi₁, hP₁, by rw [hP₁]; exact one_ne_zero, by rw [hP₀, hP₁]; ring, ?_⟩
  rintro ⟨T₀, hT₀, C₁, hC₁, hlo⟩
  have hσ_pos : 0 < σ := by linarith
  have hσ0' : (0 : ℝ) < σ / 2 := by linarith
  have hB_eq : ∀ (t r : ℝ), 0 < r → asympProfileB0 σ 0 σ k t r = asympProfileB1 σ 0 σ k t r := by
    intro t r hr
    rw [asympProfileB0_def, asympProfileB1_def]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [prop2_1_neg_kernelHat02_zero_diag hσ_pos d hr t,
      prop2_1_kernelHat11_zero_diag hσ0' (by linarith : σ + 0 = σ) d hr t]
    have hδ : deltaExp σ 0 σ = σ := by rw [deltaExp_eq_of_ge (by linarith)]; ring
    simp only [sub_zero, mul_zero, zero_add, hδ]
  have hK_diff : ∀ {r : ℝ}, 0 ≤ r → r < 1 → ∀ t : ℝ,
      targetKernelHat1 σ 0 σ t r - targetKernelHat0 σ 0 σ t r = -Real.exp (-t) := by
    intro r hr0 hr1 t
    have hrp_lt : r ^ (2 * σ) < 1 := Real.rpow_lt_one hr0 hr1 (by linarith)
    have hdamp : dampSum 0 σ r = 1 + r ^ (2 * σ) := by
      rw [dampSum_def, mul_zero, Real.rpow_zero]
    have hdisc : charDisc σ 0 σ r = (1 - r ^ (2 * σ)) ^ 2 := by
      rw [charDisc_def, hdamp]; ring
    have hdisc_pos : 0 < charDisc σ 0 σ r := by
      rw [hdisc]; exact sq_pos_of_pos (by linarith)
    have hsqrt : Real.sqrt (charDisc σ 0 σ r) = 1 - r ^ (2 * σ) := by
      rw [hdisc, Real.sqrt_sq (by linarith)]
    have hl1 : (-dampSum 0 σ r + (1 - r ^ (2 * σ))) / 2 = -r ^ (2 * σ) := by
      rw [hdamp]; ring
    have hl2 : (-dampSum 0 σ r - (1 - r ^ (2 * σ))) / 2 = -1 := by
      rw [hdamp]; ring
    rw [targetKernelHat1_def, targetKernelHat0_def]
    simp only [hdisc_pos, ↓reduceIte, hsqrt]
    rw [hl1, hl2]
    have hne : 1 - r ^ (2 * σ) ≠ 0 := by linarith
    field_simp [hne]
    ring
  let g : E → ℂ := fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * ψ ξ
  have hg_mem : MemLp g 2 volume := by
    have hψ_mem : MemLp (ψ : E → ℂ) 2 volume := ψ.memLp 2 volume
    have haes : AEStronglyMeasurable g volume :=
      (Complex.continuous_ofReal.comp (continuous_norm.rpow_const fun _ ↦ Or.inr hs)).measurable
        |>.aestronglyMeasurable.mul hψ_mem.aestronglyMeasurable
    refine hψ_mem.mono haes ?_
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    dsimp only [g]
    by_cases hlt : ‖ξ‖ < 1 / 2
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hle1 : ‖ξ‖ ^ s ≤ 1 := Real.rpow_le_one (norm_nonneg _) (by linarith) hs
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
    · push Not at hlt
      simp [hψ_supp ξ hlt]
  have herr_le : ∀ t : ℝ, 1 ≤ t →
      (eLpNorm (errorFourierB σ 0 σ k hs u₀ u₁ t) 2 volume).toReal ≤
        Real.exp (-t) * (eLpNorm g 2 volume).toReal := by
    intro t _
    have hae : errorFourierB σ 0 σ k hs u₀ u₁ t =ᵐ[volume]
        ((-(Real.exp (-t)) : ℝ) : ℂ) • g := by
      filter_upwards [ae_ne_zero_t2 hn, fourier_toLp_liftInvFourierT2_ae hs (-ψ),
        fourier_toLp_liftInvFourierT2_ae (le_max_right (s - 2 * σ) 0) ψ] with ξ hξ hfu₀ hfu₁
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      rw [errorFourierB_def, solFourier_def, hfu₀, hfu₁, hB_eq t ‖ξ‖ hr]
      simp only [neg_apply, Pi.smul_apply, smul_eq_mul, g]
      by_cases hlt : ‖ξ‖ < 1 / 2
      · have hkd := hK_diff (norm_nonneg ξ) (by linarith : ‖ξ‖ < 1) t
        have hkd' : ((targetKernelHat1 σ 0 σ t ‖ξ‖ : ℂ) - (targetKernelHat0 σ 0 σ t ‖ξ‖ : ℂ)) =
            ((-Real.exp (-t) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sub, hkd]
        linear_combination ((‖ξ‖ ^ s : ℝ) : ℂ) * ψ ξ * hkd'
      · push Not at hlt
        simp [hψ_supp ξ hlt]
    rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  let γ : ℝ := (n : ℝ) / (4 * σ) + s / (2 * σ) + (k : ℝ) * (σ / σ)
  have hγ_eq : -(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ / σ) = -γ := by
    dsimp [γ]; ring
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  obtain ⟨C_exp, hC_exp_pos, hExp_bd⟩ := exp_neg_le_rpow_neg one_pos (γ + 1)
  let M_g : ℝ := (eLpNorm g 2 volume).toReal
  let t₂ : ℝ := max T₀ (max 1 ((2 : ℝ) ^ γ * C_exp * M_g / C₁ + 1))
  have ht₂_ge_T0 : T₀ ≤ t₂ := le_max_left _ _
  have ht₂_ge_1 : 1 ≤ t₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht₂_big : (2 : ℝ) ^ γ * C_exp * M_g / C₁ + 1 ≤ t₂ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have ht₂_pos : 0 < t₂ := by linarith
  have h1' := hlo t₂ ht₂_ge_T0
  rw [hγ_eq] at h1'
  have h2' := herr_le t₂ ht₂_ge_1
  have h3' := hExp_bd t₂ ht₂_ge_1
  have h3'' : Real.exp (-t₂) ≤ C_exp * (1 + t₂) ^ (-(γ + 1)) := by
    simpa only [neg_one_mul] using h3'
  have h1pt_le' : (1 + t₂) ^ (-(γ + 1)) ≤ t₂ ^ (-(γ + 1)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg ht₂_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht₂_pos _)
      (Real.rpow_le_rpow ht₂_pos.le (by linarith) (by linarith))
  have hpow_le' : (1 + t₂) ^ (-(γ + 1)) ≤ (2 * t₂) ^ (-γ) * ((2 : ℝ) ^ γ * t₂⁻¹) := by
    have hsplit : (1 + t₂) ^ (-(γ + 1)) ≤ t₂ ^ (-(γ + 1)) := h1pt_le'
    have hrew : t₂ ^ (-(γ + 1)) = (2 * t₂) ^ (-γ) * ((2 : ℝ) ^ γ * t₂⁻¹) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht₂_pos.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(γ + 1) = -γ + (-1) by ring, Real.rpow_add ht₂_pos, Real.rpow_neg_one]
      have h2pos : (2 : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) γ).ne'
      field_simp [h2pos]
    exact hsplit.trans_eq hrew
  have h2t_le' : (2 * t₂) ^ (-γ) ≤ (1 + t₂) ^ (-γ) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) (by linarith) hγ_nn)
  have hratio' : C₁ ≤ (2 : ℝ) ^ γ * C_exp * M_g * t₂⁻¹ := by
    have hcomb' : C₁ * (1 + t₂) ^ (-γ) ≤ C_exp * (1 + t₂) ^ (-(γ + 1)) * M_g :=
      (h1'.trans h2').trans (mul_le_mul_of_nonneg_right h3'' ENNReal.toReal_nonneg)
    have hbound' : C₁ * (1 + t₂) ^ (-γ) ≤
        ((2 : ℝ) ^ γ * C_exp * M_g * t₂⁻¹) * (1 + t₂) ^ (-γ) := by
      calc C₁ * (1 + t₂) ^ (-γ)
          ≤ C_exp * (1 + t₂) ^ (-(γ + 1)) * M_g := hcomb'
        _ ≤ C_exp * ((2 * t₂) ^ (-γ) * ((2 : ℝ) ^ γ * t₂⁻¹)) * M_g :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le' hC_exp_pos.le) ENNReal.toReal_nonneg
        _ = (2 : ℝ) ^ γ * C_exp * M_g * t₂⁻¹ * (2 * t₂) ^ (-γ) := by ring
        _ ≤ (2 : ℝ) ^ γ * C_exp * M_g * t₂⁻¹ * (1 + t₂) ^ (-γ) :=
            mul_le_mul_of_nonneg_left h2t_le' (by positivity)
    exact le_of_mul_le_mul_right hbound' (Real.rpow_pos_of_pos (by linarith) _)
  have hmul_t₂ : C₁ * t₂ ≤ (2 : ℝ) ^ γ * C_exp * M_g := by
    have := mul_le_mul_of_nonneg_right hratio' ht₂_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ ht₂_pos.ne', mul_one] at this
  have hlt_t₂ : (2 : ℝ) ^ γ * C_exp * M_g < C₁ * t₂ := by
    have hlt_div : (2 : ℝ) ^ γ * C_exp * M_g / C₁ < t₂ := by linarith
    have := mul_lt_mul_of_pos_left hlt_div hC₁
    rwa [mul_div_cancel₀ _ hC₁.ne'] at this
  linarith

/-- All-time ($t \ge T_0$) counterexample for `LowerEs2.2` when $\sigma_1 = 0$, $k = 0$, and
$\sigma / 2 < \sigma_2 < \sigma$: at $(n, \sigma, \sigma_1, \sigma_2, s, k) = (1, 2, 0, 3/2, 0, 0)$,
choosing $u_0 = -u_1$ with $P_1 = 1 \ne 0$ (so $P_0 + P_1 = 0$) causes the zeroth-order leading
modes to cancel, yielding $\|\mathrm{errorFourierB}(t)\|_{L^2} = O(t^{-1/8 - 3/4}) = o(t^{-1/8})$
and disproving any $C_1 (1 + t)^{-1/8}$ lower bound for $t \ge T_0$. -/
theorem lowerEs2_2_k0_lt_counterexample :
    ∃ (u₀ : H^{(0 : ℝ)}(EuclideanSpace ℝ (Fin 1)))
      (u₁ : H^{max ((0 : ℝ) - 2 * (3 / 2 : ℝ)) 0}(EuclideanSpace ℝ (Fin 1))),
      Integrable ((BesselPotentialSpace.inclusion (le_rfl : (0 : ℝ) ≤ 0) u₀).toLp :
        EuclideanSpace ℝ (Fin 1) → ℂ) volume ∧
      Integrable
        ((BesselPotentialSpace.inclusion (le_max_right ((0 : ℝ) - 2 * (3 / 2 : ℝ)) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin 1) → ℂ) volume ∧
      initialMomentum1 u₁ = 1 ∧
      initialMomentum1 u₁ ≠ 0 ∧
      initialMomentum0 (le_rfl : (0 : ℝ) ≤ 0) u₀ + initialMomentum1 u₁ = 0 ∧
      ¬ ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-(1 : ℝ) / (4 * 2) - 0 / (2 * 2) - (0 : ℕ) * ((3 / 2 : ℝ) / 2)) ≤
          (eLpNorm (errorFourierB 2 0 (3 / 2) 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ t)
            2 volume).toReal := by
  obtain ⟨ψ, hψ0, _⟩ := integrable_unitHalfBumpSchwartz 1
  let u₀ := liftInvFourierT2 (0 : ℝ) (-ψ)
  let u₁ := liftInvFourierT2 (max ((0 : ℝ) - 2 * (3 / 2 : ℝ)) 0) ψ
  have hi₀ := integrable_liftInvFourierT2 (le_rfl : (0 : ℝ) ≤ 0) (-ψ)
  have hi₁ := integrable_liftInvFourierT2 (le_max_right ((0 : ℝ) - 2 * (3 / 2 : ℝ)) 0) ψ
  have hP₁ : initialMomentum1 u₁ = 1 := by
    rw [initialMomentum1_def, integral_liftInvFourierT2, hψ0]
  have hP₀ : initialMomentum0 (le_rfl : (0 : ℝ) ≤ 0) u₀ = -1 := by
    rw [initialMomentum0_def, integral_liftInvFourierT2]
    simp [hψ0]
  refine ⟨u₀, u₁, hi₀, hi₁, hP₁, by rw [hP₁]; exact one_ne_zero, by rw [hP₀, hP₁]; ring, ?_⟩
  rintro ⟨T₀, hT₀, C₁, hC₁, hlo⟩
  have hae_eq : ∀ t : ℝ,
      errorFourierB 2 0 (3 / 2) 0 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ t =ᵐ[volume]
        errorFourierB 2 0 (3 / 2) 1 (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁ t := by
    intro t
    filter_upwards [fourier_toLp_liftInvFourierT2_ae (le_rfl : (0 : ℝ) ≤ 0) (-ψ),
      fourier_toLp_liftInvFourierT2_ae (le_max_right ((0 : ℝ) - 2 * (3 / 2 : ℝ)) 0) ψ]
      with ξ hfu₀ hfu₁
    rw [errorFourierB_def, errorFourierB_def, asympProfileB0_zero, asympProfileB1_zero,
      asympProfileB0_succ, asympProfileB1_succ, asympProfileB0_zero, asympProfileB1_zero,
      hfu₀, hfu₁]
    have hsum0 : (∑ p ∈ Finset.antidiagonal 0,
        -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 2 0 (3 / 2) t ‖ξ‖) 0 0) =
        -mixedPartialAB 0 0 (kernelHat02 2 0 (3 / 2) t ‖ξ‖) 0 0 := by
      simp
    have hsum1 : (∑ p ∈ Finset.antidiagonal 0,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 2 0 (3 / 2) t ‖ξ‖) 0 0) =
        mixedPartialAB 0 0 (kernelHat11 2 0 (3 / 2) t ‖ξ‖) 0 0 := by
      simp
    rw [hsum0, hsum1, kernelHat02_zero_zero_sigma1_zero, kernelHat11_zero_zero_sigma1_zero]
    simp only [zero_add, neg_apply]
    ring
  obtain ⟨C₂, hC₂, hUp1⟩ := theorem2_2_upper (n := 1) le_rfl (σ := 2) (σ₂ := 3 / 2) (s := 0)
    (by norm_num) (by norm_num) (by norm_num) le_rfl 1
  let M : ℝ := C₂ * dataNorm (3 / 2) (le_rfl : (0 : ℝ) ≤ 0) u₀ u₁
  have hM_nn : 0 ≤ M := mul_nonneg hC₂.le (dataNorm_nonneg _ _ _ _)
  let t₁ : ℝ := max T₀ (max 1 ((M / C₁ + 1) ^ (4 / 3 : ℝ)))
  have ht₁_ge_T0 : T₀ ≤ t₁ := le_max_left _ _
  have ht₁_ge_1 : 1 ≤ t₁ := le_trans (le_max_left _ _) (le_max_right _ _)
  have ht₁_big : (M / C₁ + 1) ^ (4 / 3 : ℝ) ≤ t₁ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hlo1 := hlo t₁ ht₁_ge_T0
  have hup1 := hUp1 u₀ u₁ hi₀ hi₁ t₁ ht₁_ge_1
  rw [eLpNorm_congr_ae (hae_eq t₁)] at hlo1
  have hcomb : C₁ * (1 + t₁) ^ (-(1 / 8 : ℝ)) ≤ M * (1 + t₁) ^ (-(7 / 8 : ℝ)) := by
    norm_num at hlo1 hup1
    exact hlo1.trans (by dsimp [M]; linarith)
  have h1pt_pos : 0 < 1 + t₁ := by linarith
  have hsplit : (1 + t₁) ^ (-(7 / 8 : ℝ)) =
      (1 + t₁) ^ (-(3 / 4 : ℝ)) * (1 + t₁) ^ (-(1 / 8 : ℝ)) := by
    rw [← Real.rpow_add h1pt_pos]; congr 1; norm_num
  rw [hsplit, ← mul_assoc] at hcomb
  have hcancel : C₁ ≤ M * (1 + t₁) ^ (-(3 / 4 : ℝ)) :=
    le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos h1pt_pos _)
  have hpow_gt : M / C₁ + 1 < (1 + t₁) ^ (3 / 4 : ℝ) := by
    have hbase_nn : 0 ≤ M / C₁ + 1 := by positivity
    have hlt_1pt : (M / C₁ + 1) ^ (4 / 3 : ℝ) < 1 + t₁ := by linarith
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase_nn _) hlt_1pt
      (by norm_num : (0 : ℝ) < 3 / 4)
    rw [← Real.rpow_mul hbase_nn, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, Real.rpow_one]
      at hpow
    exact hpow
  have hmul_pos : 0 < (1 + t₁) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h1pt_pos _
  have hmul := mul_le_mul_of_nonneg_right hcancel hmul_pos.le
  rw [mul_assoc, ← Real.rpow_add h1pt_pos, show -(3 / 4 : ℝ) + 3 / 4 = 0 by norm_num,
    Real.rpow_zero, mul_one] at hmul
  have hgt : M < C₁ * (1 + t₁) ^ (3 / 4 : ℝ) := by
    have hgt' : M / C₁ < (1 + t₁) ^ (3 / 4 : ℝ) := by linarith
    have := mul_lt_mul_of_pos_left hgt' hC₁
    rwa [mul_div_cancel₀ _ hC₁.ne'] at this
  linarith

end

end

end Papers.arxiv_2409_04287
