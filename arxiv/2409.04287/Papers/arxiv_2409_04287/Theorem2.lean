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

public import Papers.arxiv_2409_04287.Theorem2Helpers

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Theorem 2.2: Sharp Higher-Order $L^2$-Asymptotic Expansion for $\sigma_1 = 0$

This module establishes the full statement of Theorem 2.2 (`Linear_Asym_1`) in the frictional
damping case $\sigma_1 = 0$, combining the uniform upper estimate (`theorem2_2_upper`), the
sharp large-time lower bounds across all regimes of $(k, \sigma_2)$
(`theorem2_2_lower_of_pos_lt`, `theorem2_2_lower_of_sum_ne_zero`), the physical-space Plancherel
$L^2$ norm bridges, and intended-domain joint non-vacuity witnesses (`theorem2_2_nonvacuous`) under
standard Lean axioms.

## Main declarations

* `theorem2_2_lower_of_pos_lt`: sharp large-time lower bound (`LowerEs2.2`) for $k \ge 1$ and
  $\sigma / 2 < \sigma_2 < \sigma$ assuming only $P_1 \ne 0$.
* `theorem2_2_lower_of_sum_ne_zero`: sharp large-time lower bound (`LowerEs2.2`) when $k = 0$ or
  $\sigma_2 = \sigma$ under the sharp non-cancellation condition $P_0 + P_1 \ne 0$.
* `theorem2_2`: combined sharp upper and lower $L^2$-asymptotic expansion theorem (`Linear_Asym_1`)
  for $\sigma_1 = 0$, $n \ge 1$, $1 \le \sigma$, $\sigma / 2 < \sigma_2 \le \sigma$, $s \ge 0$.
* `theorem2_2_nonvacuous`: intended-domain non-vacuity verification instantiating `theorem2_2`
  in both the $\sigma_2 < \sigma$ and $\sigma_2 = \sigma$ regimes.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v1`), Section 2.1
(Theorem `Linear_Asym_1`, inequalities `UpperEs2.2` and `LowerEs2.2`) and Section 3.4 (proof of
Theorem 2.2), formalized under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` and `Theorem2Helpers.lean` /
`LowerBoundCounterexamples.lean` for the $t \ge T_0$ quantification and the necessity of
$P_0 + P_1 \ne 0$ when $k = 0$ or $\sigma_2 = \sigma$.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open Asymptotics BesselPotentialSpace Complex Filter FourierTransform MeasureTheory
  SchwartzMap
open scoped BesselPotentialSpace ENNReal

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

private lemma eLpNorm_toReal_sub_le_t2 {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f - g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_sub_le one_le_two)
  rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at hto

/-- Large-time sharp lower bound (`LowerEs2.2`, Case 1: $k \ge 1$ and $\sigma / 2 < \sigma_2 <
\sigma$): for $\sigma_1 = 0$, $n \ge 1$, $1 \le \sigma$, $s \ge 0$, and $L^1 \cap H^s$ data with
$P_1 = \int_{\mathbb{R}^n} u_1(x)\,dx \ne 0$, there exist $T_0 \ge 1$ and $C_1 > 0$ such that
for all $t \ge T_0$, $\|\mathrm{errorFourierB}(t)\|_{L^2} \ge C_1 (1 + t)^{-\gamma}$ with
$\gamma = n/(4\sigma) + s/(2\sigma) + k\sigma_2/\sigma$.
-/
theorem theorem2_2_lower_of_pos_lt {n : ℕ} (hn : 1 ≤ n) {σ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) (hσ₂_lt : σ₂ < σ) (hs : 0 ≤ s) {k : ℕ} (hk : 1 ≤ k)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hm₁ : initialMomentum1 u₁ ≠ 0) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
      C₁ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) ≤
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  have hσ_pos : 0 < σ := by linarith
  have hσ0' : (0 : ℝ) < σ / 2 := by linarith
  have hσ₂_pos : 0 < σ₂ := by linarith
  let γ : ℝ := (n : ℝ) / (4 * σ) + s / (2 * σ) + (k : ℝ) * (σ₂ / σ)
  have hγ_neg : -γ = -(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ) := by
    dsimp [γ]; ring
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ_eq : -(n : ℝ) / (2 * (2 * σ)) - (s + 2 * (k : ℝ) * σ₂) / (2 * σ) = -γ := by
    dsimp [γ]; field_simp [hσ_pos.ne']; ring
  have hα₀ : -(n : ℝ) / 2 < s + 2 * (k : ℝ) * σ₂ := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hk_nn : 0 ≤ 2 * (k : ℝ) * σ₂ := by positivity
    linarith
  let fu₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp
  let fu₁ : Lp ℂ 2 (volume : Measure E) :=
    𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp
  let P₀ : ℂ := ∫ y, ((BesselPotentialSpace.inclusion hs u₀).toLp : E → ℂ) y
  let P₁ : ℂ :=
    ∫ y, ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp : E → ℂ) y
  have hm₁' : P₁ ≠ 0 := by dsimp only [P₁]; rwa [← initialMomentum1_def]
  obtain ⟨C₀, hC₀_zero, hC₀_eq⟩ := prop2_1_neg_kernelHat02_zero_k0 hσ₂ hσ₂_lt.le hk
  obtain ⟨C₁, hC₁_ne, hC₁_eq⟩ := prop2_1_kernelHat11_zero_k0 le_rfl hσ0' hσ₂ hσ₂_lt.le k
  let w : ℝ := 1 / (k.factorial : ℝ)
  have hw_ne : w ≠ 0 := div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  let coeff₀ : ℕ → ℝ := fun i ↦ w * C₀ i
  let coeff₁ : ℕ → ℝ := fun i ↦ w * C₁ i
  have hlead_ne : P₀ * (coeff₀ 0 : ℂ) + P₁ * (coeff₁ 0 : ℂ) ≠ 0 := by
    have h0 : coeff₀ 0 = 0 := by simp [coeff₀, hC₀_zero]
    have h1 : coeff₁ 0 ≠ 0 := mul_ne_zero hw_ne hC₁_ne
    rw [h0, Complex.ofReal_zero, mul_zero, zero_add]
    exact mul_ne_zero hm₁' (Complex.ofReal_ne_zero.mpr h1)
  obtain ⟨c_lead, hc_lead, hLead_bd⟩ := eLpNorm_complex_lincomb_radialPolyExp_lower hn one_pos
    (by linarith : 0 < 2 * σ) hα₀ k coeff₀ coeff₁ hlead_ne
  have hsub₀ := isLittleO_radialPolyExp_sub_integral_t2 hn one_pos (by linarith : 0 < 2 * σ)
    hs hα₀ hγ_eq k coeff₀ hi₀
  have hsub₁ := isLittleO_radialPolyExp_sub_integral_t2 hn one_pos (by linarith : 0 < 2 * σ)
    hs hα₀ hγ_eq k coeff₁ hi₁
  have hrest_exp : ∀ p ∈ (Finset.antidiagonal k).erase (k, 0),
      -(n : ℝ) / (2 * (2 * σ)) - (s + (2 * (p.1 : ℝ) * σ₂ + 2 * (p.2 : ℝ) * σ)) / (2 * σ) <
        -γ := by
    intro p hp
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hmem
    have hp2 : 1 ≤ p.2 := by
      by_contra hlt
      have hp2z : p.2 = 0 := by omega
      have hp1k : p.1 = k := by omega
      exact hne (Prod.ext hp1k hp2z)
    have hp2r : (1 : ℝ) ≤ p.2 := by exact_mod_cast hp2
    have hsumr : (p.1 : ℝ) + (p.2 : ℝ) = k := by exact_mod_cast hsum
    have hdiff : 2 * (p.1 : ℝ) * σ₂ + 2 * (p.2 : ℝ) * σ =
        2 * (k : ℝ) * σ₂ + 2 * (p.2 : ℝ) * (σ - σ₂) := by
      linear_combination 2 * σ₂ * hsumr
    rw [hdiff, ← hγ_eq]
    have hdiv_pos : 0 < (2 * (p.2 : ℝ) * (σ - σ₂)) / (2 * σ) :=
      div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    have hsplit : -(n : ℝ) / (2 * (2 * σ)) -
        (s + (2 * (k : ℝ) * σ₂ + 2 * (p.2 : ℝ) * (σ - σ₂))) / (2 * σ) =
        -(n : ℝ) / (2 * (2 * σ)) - (s + 2 * (k : ℝ) * σ₂) / (2 * σ) -
          (2 * (p.2 : ℝ) * (σ - σ₂)) / (2 * σ) := by ring
    linarith
  have hrest₀ := isLittleO_finset_sum_kernelHat_sigma1_zero hn hσ₂ hσ₂_lt.le hs
    (kernelHat02 σ 0 σ₂) (-1)
    (fun j m ↦ by
      obtain ⟨C, hC⟩ := prop2_1_kernelHat02_zero (σ := σ) (σ₁ := 0) (σ₂ := σ₂)
        le_rfl hσ0' hσ₂ hσ₂_lt.le j m
      exact ⟨C, fun {r} hr t ↦ by simpa only [sub_zero, mul_zero] using hC hr t⟩)
    ((Finset.antidiagonal k).erase (k, 0)) hrest_exp hi₀
  have hrest₁ := isLittleO_finset_sum_kernelHat_sigma1_zero hn hσ₂ hσ₂_lt.le hs
    (kernelHat11 σ 0 σ₂) 1
    (fun j m ↦ by
      obtain ⟨C, hC⟩ := prop2_1_kernelHat11_zero (σ := σ) (σ₁ := 0) (σ₂ := σ₂)
        le_rfl hσ0' hσ₂ hσ₂_lt.le j m
      exact ⟨C, fun {r} hr t ↦ by
        simpa only [sub_zero, mul_zero, neg_zero, zero_add] using hC hr t⟩)
    ((Finset.antidiagonal k).erase (k, 0)) hrest_exp hi₁
  obtain ⟨C₄, hC₄, hJ4_bd⟩ := theorem2_2_upper hn hσ hσ₂ hσ₂_lt.le hs (k + 1)
  have hJ4_o : (fun t : ℝ ↦ (eLpNorm (errorFourierB σ 0 σ₂ (k + 1) hs u₀ u₁ t) 2 volume).toReal)
      =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
    have hlt : γ < γ + σ₂ / σ := by linarith [div_pos (by linarith : 0 < σ₂) hσ_pos]
    have ho_pow := (isLittleO_one_add_rpow_of_lt hlt).const_mul_left (C₄ * dataNorm σ₂ hs u₀ u₁)
    refine IsBigO.trans_isLittleO ?_ ho_pow
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hexp_eq : -(n : ℝ) / (4 * σ) - s / (2 * σ) - ((k + 1 : ℕ) : ℝ) * (σ₂ / σ) =
        -(γ + σ₂ / σ) := by
      push_cast; dsimp [γ]; ring
    have hbd := hJ4_bd u₀ u₁ hi₀ hi₁ t ht
    rw [hexp_eq] at hbd
    have hrhs_nn : 0 ≤ C₄ * dataNorm σ₂ hs u₀ u₁ * (1 + t) ^ (-(γ + σ₂ / σ)) :=
      mul_nonneg (mul_nonneg hC₄.le (dataNorm_nonneg σ₂ hs u₀ u₁))
        (Real.rpow_nonneg (by linarith) _)
    rw [one_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrhs_nn]
    linarith
  let Lead : ℝ → E → ℂ := fun t ξ ↦
    P₀ * radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) k coeff₀ t ξ +
      P₁ * radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) k coeff₁ t ξ
  let Sub₀ : ℝ → E → ℂ := fun t ξ ↦
    radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) k coeff₀ t ξ * (fu₀ ξ - P₀)
  let Sub₁ : ℝ → E → ℂ := fun t ξ ↦
    radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) k coeff₁ t ξ * (fu₁ ξ - P₁)
  let Rest₀ : ℝ → E → ℂ := fun t ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
    ((∑ p ∈ (Finset.antidiagonal k).erase (k, 0),
      (-1 : ℝ) * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₀ ξ
  let Rest₁ : ℝ → E → ℂ := fun t ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
    ((∑ p ∈ (Finset.antidiagonal k).erase (k, 0),
      (1 : ℝ) * (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat11 σ 0 σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₁ ξ
  let Err : ℝ → ℝ := fun t ↦
    (eLpNorm (errorFourierB σ 0 σ₂ (k + 1) hs u₀ u₁ t) 2 volume).toReal +
    (eLpNorm (Sub₀ t) 2 volume).toReal + (eLpNorm (Sub₁ t) 2 volume).toReal +
    (eLpNorm (Rest₀ t) 2 volume).toReal + (eLpNorm (Rest₁ t) 2 volume).toReal
  have hbound : ∀ t : ℝ, 1 ≤ t → c_lead * t ^ (-γ) ≤
      (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal + Err t := by
    intro t ht
    have hm_Ek := memLp_errorFourierB hn hσ hσ₂ hσ₂_lt.le hs k u₀ u₁ hi₀ hi₁ ht
    have hm_Ek1 := memLp_errorFourierB hn hσ hσ₂ hσ₂_lt.le hs (k + 1) u₀ u₁ hi₀ hi₁ ht
    have hm_S0 : MemLp (Sub₀ t) 2 volume := hsub₀.1 t ht
    have hm_S1 : MemLp (Sub₁ t) 2 volume := hsub₁.1 t ht
    have hm_R0 : MemLp (Rest₀ t) 2 volume := hrest₀.1 t ht
    have hm_R1 : MemLp (Rest₁ t) 2 volume := hrest₁.1 t ht
    have hae_lead : Lead t =ᵐ[volume]
        errorFourierB σ 0 σ₂ k hs u₀ u₁ t - errorFourierB σ 0 σ₂ (k + 1) hs u₀ u₁ t -
          Sub₀ t - Sub₁ t - Rest₀ t - Rest₁ t := by
      filter_upwards [ae_ne_zero_t2 hn] with ξ hξ
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      dsimp only [Pi.sub_apply]
      have hsplit₀ := Finset.add_sum_erase (Finset.antidiagonal k)
        (fun p ↦ -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ₂ t ‖ξ‖) 0 0)
        ((Finset.mem_antidiagonal (n := k) (a := (k, 0))).mpr (Nat.add_zero k))
      have hsplit₁ := Finset.add_sum_erase (Finset.antidiagonal k)
        (fun p ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ 0 σ₂ t ‖ξ‖) 0 0)
        ((Finset.mem_antidiagonal (n := k) (a := (k, 0))).mpr (Nat.add_zero k))
      have hlead₀ : ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((-(1 / ((k.factorial : ℝ) * ((0 : ℕ).factorial : ℝ))) *
            mixedPartialAB k 0 (kernelHat02 σ 0 σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) =
          radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) k coeff₀ t ξ := by
        rw [Nat.factorial_zero, Nat.cast_one, mul_one,
          show -(1 / (k.factorial : ℝ)) * mixedPartialAB k 0 (kernelHat02 σ 0 σ₂ t ‖ξ‖) 0 0 =
            (1 / (k.factorial : ℝ)) * (-mixedPartialAB k 0 (kernelHat02 σ 0 σ₂ t ‖ξ‖) 0 0) by ring,
          hC₀_eq hr t, radialPolyExp_apply, ← Complex.ofReal_mul]
        congr 1
        have hpow : ‖ξ‖ ^ s * ‖ξ‖ ^ (2 * (k : ℝ) * σ₂) = ‖ξ‖ ^ (s + 2 * (k : ℝ) * σ₂) :=
          (Real.rpow_add hr _ _).symm
        simp only [coeff₀, w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show -‖ξ‖ ^ (2 * σ) * t = -1 * ‖ξ‖ ^ (2 * σ) * t by ring, ← hpow]
        ring
      have hlead₁ : ((‖ξ‖ ^ s : ℝ) : ℂ) *
          (((1 / ((k.factorial : ℝ) * ((0 : ℕ).factorial : ℝ))) *
            mixedPartialAB k 0 (kernelHat11 σ 0 σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) =
          radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) k coeff₁ t ξ := by
        rw [Nat.factorial_zero, Nat.cast_one, mul_one, hC₁_eq hr t, radialPolyExp_apply,
          ← Complex.ofReal_mul]
        congr 1
        have hpow : ‖ξ‖ ^ s * ‖ξ‖ ^ (2 * (k : ℝ) * σ₂) = ‖ξ‖ ^ (s + 2 * (k : ℝ) * σ₂) :=
          (Real.rpow_add hr _ _).symm
        simp only [sub_zero, mul_zero, zero_add, coeff₁, w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show -‖ξ‖ ^ (2 * σ) * t = -1 * ‖ξ‖ ^ (2 * σ) * t by ring, ← hpow]
        ring
      have hR0_eq : Rest₀ t ξ = ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((∑ p ∈ (Finset.antidiagonal k).erase (k, 0),
            -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₀ ξ := by
        dsimp only [Rest₀]; congr 2; congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      have hR1_eq : Rest₁ t ξ = ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((∑ p ∈ (Finset.antidiagonal k).erase (k, 0),
            (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
              mixedPartialAB p.1 p.2 (kernelHat11 σ 0 σ₂ t ‖ξ‖) 0 0 : ℝ) : ℂ) * fu₁ ξ := by
        dsimp only [Rest₁]; congr 2; congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [errorFourierB_def, errorFourierB_def, asympProfileB0_succ, asympProfileB1_succ,
        ← hsplit₀, ← hsplit₁, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add,
        Complex.ofReal_add, hR0_eq, hR1_eq]
      dsimp only [Lead, Sub₀, Sub₁, fu₀, fu₁]
      linear_combination -(fu₀ ξ) * hlead₀ - (fu₁ ξ) * hlead₁
    have htri : (eLpNorm (Lead t) 2 volume).toReal ≤
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal + Err t := by
      rw [eLpNorm_congr_ae hae_lead]
      have h1 := eLpNorm_toReal_sub_le_t2
        ((((hm_Ek.sub hm_Ek1).sub hm_S0).sub hm_S1).sub hm_R0) hm_R1
      have h2 := eLpNorm_toReal_sub_le_t2 (((hm_Ek.sub hm_Ek1).sub hm_S0).sub hm_S1) hm_R0
      have h3 := eLpNorm_toReal_sub_le_t2 ((hm_Ek.sub hm_Ek1).sub hm_S0) hm_S1
      have h4 := eLpNorm_toReal_sub_le_t2 (hm_Ek.sub hm_Ek1) hm_S0
      have h5 := eLpNorm_toReal_sub_le_t2 hm_Ek hm_Ek1
      dsimp only [Err]
      linarith
    have hl := hLead_bd t ht
    rw [hγ_eq] at hl
    exact hl.trans htri
  have herr_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ Err t := fun _ _ ↦ by dsimp only [Err]; positivity
  have herr_o : Err =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
    change (fun t ↦ (eLpNorm (errorFourierB σ 0 σ₂ (k + 1) hs u₀ u₁ t) 2 volume).toReal +
      (eLpNorm (Sub₀ t) 2 volume).toReal + (eLpNorm (Sub₁ t) 2 volume).toReal +
      (eLpNorm (Rest₀ t) 2 volume).toReal + (eLpNorm (Rest₁ t) 2 volume).toReal) =o[atTop]
      (fun t : ℝ ↦ t ^ (-γ))
    exact (((hJ4_o.add hsub₀.2).add hsub₁.2).add hrest₀.2).add hrest₁.2
  obtain ⟨T₀, hT₀, C₁_c, hC₁_c, hres⟩ :=
    eventually_lower_of_sub_isLittleO hγ_nn hc_lead hbound herr_nn herr_o
  refine ⟨T₀, hT₀, C₁_c, hC₁_c, fun t ht ↦ ?_⟩
  rw [← hγ_neg]
  exact hres t ht

/-- Large-time sharp lower bound (`LowerEs2.2`, Case 2: $k = 0$ or $\sigma_2 = \sigma$): for
$\sigma_1 = 0$, $n \ge 1$, $1 \le \sigma$, $\sigma / 2 < \sigma_2 \le \sigma$, $s \ge 0$, and
$L^1 \cap H^s$ data satisfying the sharp non-cancellation condition
$P_0 + P_1 = \int_{\mathbb{R}^n} (u_0 + u_1)(x)\,dx \ne 0$, there exist $T_0 \ge 1$ and $C_1 > 0$
such that for all $t \ge T_0$, $\|\mathrm{errorFourierB}(t)\|_{L^2} \ge C_1 (1 + t)^{-\gamma}$
with $\gamma = n/(4\sigma) + s/(2\sigma) + k\sigma_2/\sigma$. -/
theorem theorem2_2_lower_of_sum_ne_zero {n : ℕ} (hn : 1 ≤ n) {σ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (hs : 0 ≤ s) (k : ℕ)
    (hcase : k = 0 ∨ σ₂ = σ)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hsum : initialMomentum0 hs u₀ + initialMomentum1 u₁ ≠ 0) :
    ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
      C₁ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) ≤
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  have hσ_pos : 0 < σ := by linarith
  have hσ0' : (0 : ℝ) < σ / 2 := by linarith
  have hσ₂_pos : 0 < σ₂ := by linarith
  let γ : ℝ := (n : ℝ) / (4 * σ) + s / (2 * σ) + (k : ℝ) * (σ₂ / σ)
  have hγ_neg : -γ = -(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ) := by
    dsimp [γ]; ring
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ_eq : -(n : ℝ) / (2 * (2 * σ)) - (s + 2 * (k : ℝ) * σ₂) / (2 * σ) = -γ := by
    dsimp [γ]; field_simp [hσ_pos.ne']; ring
  have hα₀ : -(n : ℝ) / 2 < s + 2 * (k : ℝ) * σ₂ := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hk_nn : 0 ≤ 2 * (k : ℝ) * σ₂ := by positivity
    linarith
  let fu₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp
  let fu₁ : Lp ℂ 2 (volume : Measure E) :=
    𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp
  let P₀ : ℂ := ∫ y, ((BesselPotentialSpace.inclusion hs u₀).toLp : E → ℂ) y
  let P₁ : ℂ :=
    ∫ y, ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp : E → ℂ) y
  have hsum' : P₀ + P₁ ≠ 0 := by
    dsimp only [P₀, P₁]
    rwa [← initialMomentum0_def, ← initialMomentum1_def]
  let coeff : ℕ → ℝ := fun _ ↦ 1
  have hcoeff0 : coeff 0 ≠ 0 := one_ne_zero
  obtain ⟨c_lead, hc_lead, hLead_bd⟩ := eLpNorm_complex_mul_radialPolyExp_lower hn one_pos
    (by linarith : 0 < 2 * σ) hα₀ 0 coeff hcoeff0 hsum'
  have hsub₀ := isLittleO_radialPolyExp_sub_integral_t2 hn one_pos (by linarith : 0 < 2 * σ)
    hs hα₀ hγ_eq 0 coeff hi₀
  have hsub₁ := isLittleO_radialPolyExp_sub_integral_t2 hn one_pos (by linarith : 0 < 2 * σ)
    hs hα₀ hγ_eq 0 coeff hi₁
  obtain ⟨C₄, hC₄, hJ4_bd⟩ := theorem2_2_upper hn hσ hσ₂ hσ₂' hs (k + 1)
  have hJ4_o : (fun t : ℝ ↦ (eLpNorm (errorFourierB σ 0 σ₂ (k + 1) hs u₀ u₁ t) 2 volume).toReal)
      =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
    have hlt : γ < γ + σ₂ / σ := by linarith [div_pos (by linarith : 0 < σ₂) hσ_pos]
    have ho_pow := (isLittleO_one_add_rpow_of_lt hlt).const_mul_left (C₄ * dataNorm σ₂ hs u₀ u₁)
    refine IsBigO.trans_isLittleO ?_ ho_pow
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hexp_eq : -(n : ℝ) / (4 * σ) - s / (2 * σ) - ((k + 1 : ℕ) : ℝ) * (σ₂ / σ) =
        -(γ + σ₂ / σ) := by
      push_cast; dsimp [γ]; ring
    have hbd := hJ4_bd u₀ u₁ hi₀ hi₁ t ht
    rw [hexp_eq] at hbd
    have hrhs_nn : 0 ≤ C₄ * dataNorm σ₂ hs u₀ u₁ * (1 + t) ^ (-(γ + σ₂ / σ)) :=
      mul_nonneg (mul_nonneg hC₄.le (dataNorm_nonneg σ₂ hs u₀ u₁))
        (Real.rpow_nonneg (by linarith) _)
    rw [one_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hrhs_nn]
    linarith
  have hsum_id : ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      (∑ p ∈ Finset.antidiagonal k, -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ₂ t r) 0 0) =
        Real.exp (-r ^ (2 * σ) * t) * r ^ (2 * (k : ℝ) * σ₂) ∧
      (∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          mixedPartialAB p.1 p.2 (kernelHat11 σ 0 σ₂ t r) 0 0) =
        Real.exp (-r ^ (2 * σ) * t) * r ^ (2 * (k : ℝ) * σ₂) := by
    intro r hr t
    rcases hcase with rfl | hσ₂_eq
    · constructor
      · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, mul_one]
        calc (∑ p ∈ Finset.antidiagonal 0,
              -(1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
                mixedPartialAB p.1 p.2 (kernelHat02 σ 0 σ₂ t r) 0 0)
            = -mixedPartialAB 0 0 (kernelHat02 σ 0 σ₂ t r) 0 0 := by simp
          _ = Real.exp (-r ^ (2 * σ) * t) := kernelHat02_zero_zero_sigma1_zero σ σ₂ t r
      · simp only [Nat.cast_zero, mul_zero, zero_mul, Real.rpow_zero, mul_one]
        calc (∑ p ∈ Finset.antidiagonal 0,
              (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
                mixedPartialAB p.1 p.2 (kernelHat11 σ 0 σ₂ t r) 0 0)
            = mixedPartialAB 0 0 (kernelHat11 σ 0 σ₂ t r) 0 0 := by simp
          _ = Real.exp (-r ^ (2 * σ) * t) := kernelHat11_zero_zero_sigma1_zero σ σ₂ t r
    · subst hσ₂_eq
      refine ⟨prop2_1_neg_kernelHat02_zero_diag hσ_pos k hr t, ?_⟩
      have h11 := prop2_1_kernelHat11_zero_diag hσ0' (by linarith : σ₂ + 0 = σ₂) k hr t
      have hδ : deltaExp σ₂ 0 σ₂ = σ₂ := by rw [deltaExp_eq_of_ge (by linarith)]; ring
      simpa only [sub_zero, mul_zero, zero_add, hδ] using h11
  let Lead : ℝ → E → ℂ := fun t ξ ↦
    (P₀ + P₁) * radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) 0 coeff t ξ
  let Sub₀ : ℝ → E → ℂ := fun t ξ ↦
    radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) 0 coeff t ξ * (fu₀ ξ - P₀)
  let Sub₁ : ℝ → E → ℂ := fun t ξ ↦
    radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) 0 coeff t ξ * (fu₁ ξ - P₁)
  let Err : ℝ → ℝ := fun t ↦
    (eLpNorm (errorFourierB σ 0 σ₂ (k + 1) hs u₀ u₁ t) 2 volume).toReal +
    (eLpNorm (Sub₀ t) 2 volume).toReal + (eLpNorm (Sub₁ t) 2 volume).toReal
  have hbound : ∀ t : ℝ, 1 ≤ t → c_lead * t ^ (-γ) ≤
      (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal + Err t := by
    intro t ht
    have hm_Ek := memLp_errorFourierB hn hσ hσ₂ hσ₂' hs k u₀ u₁ hi₀ hi₁ ht
    have hm_Ek1 := memLp_errorFourierB hn hσ hσ₂ hσ₂' hs (k + 1) u₀ u₁ hi₀ hi₁ ht
    have hm_S0 : MemLp (Sub₀ t) 2 volume := hsub₀.1 t ht
    have hm_S1 : MemLp (Sub₁ t) 2 volume := hsub₁.1 t ht
    have hae_lead : Lead t =ᵐ[volume]
        errorFourierB σ 0 σ₂ k hs u₀ u₁ t - errorFourierB σ 0 σ₂ (k + 1) hs u₀ u₁ t -
          Sub₀ t - Sub₁ t := by
      filter_upwards [ae_ne_zero_t2 hn] with ξ hξ
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      dsimp only [Pi.sub_apply]
      obtain ⟨h0, h1⟩ := hsum_id hr t
      have hrad : ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((Real.exp (-‖ξ‖ ^ (2 * σ) * t) * ‖ξ‖ ^ (2 * (k : ℝ) * σ₂) : ℝ) : ℂ) =
          radialPolyExp 1 (2 * σ) (s + 2 * (k : ℝ) * σ₂) 0 coeff t ξ := by
        rw [radialPolyExp_apply, ← Complex.ofReal_mul]
        congr 1
        simp only [coeff, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
          one_mul]
        rw [show -1 * ‖ξ‖ ^ (2 * σ) * t = -‖ξ‖ ^ (2 * σ) * t by ring,
          show ‖ξ‖ ^ s * (Real.exp (-‖ξ‖ ^ (2 * σ) * t) * ‖ξ‖ ^ (2 * (k : ℝ) * σ₂)) =
            Real.exp (-‖ξ‖ ^ (2 * σ) * t) * (‖ξ‖ ^ s * ‖ξ‖ ^ (2 * (k : ℝ) * σ₂)) by ring,
          ← Real.rpow_add hr]
      rw [errorFourierB_def, errorFourierB_def, asympProfileB0_succ, asympProfileB1_succ,
        h0, h1, Complex.ofReal_add, Complex.ofReal_add]
      dsimp only [Lead, Sub₀, Sub₁, fu₀, fu₁]
      linear_combination -(fu₀ ξ + fu₁ ξ) * hrad
    have htri : (eLpNorm (Lead t) 2 volume).toReal ≤
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal + Err t := by
      rw [eLpNorm_congr_ae hae_lead]
      have h1 := eLpNorm_toReal_sub_le_t2 ((hm_Ek.sub hm_Ek1).sub hm_S0) hm_S1
      have h2 := eLpNorm_toReal_sub_le_t2 (hm_Ek.sub hm_Ek1) hm_S0
      have h3 := eLpNorm_toReal_sub_le_t2 hm_Ek hm_Ek1
      dsimp only [Err]
      linarith
    have hl := hLead_bd t ht
    rw [hγ_eq] at hl
    exact hl.trans htri
  have herr_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ Err t := fun _ _ ↦ by dsimp only [Err]; positivity
  have herr_o : Err =o[atTop] (fun t : ℝ ↦ t ^ (-γ)) := by
    change (fun t ↦ (eLpNorm (errorFourierB σ 0 σ₂ (k + 1) hs u₀ u₁ t) 2 volume).toReal +
      (eLpNorm (Sub₀ t) 2 volume).toReal + (eLpNorm (Sub₁ t) 2 volume).toReal) =o[atTop]
      (fun t : ℝ ↦ t ^ (-γ))
    exact (hJ4_o.add hsub₀.2).add hsub₁.2
  obtain ⟨T₀, hT₀, C₁_c, hC₁_c, hres⟩ :=
    eventually_lower_of_sub_isLittleO hγ_nn hc_lead hbound herr_nn herr_o
  refine ⟨T₀, hT₀, C₁_c, hC₁_c, fun t ht ↦ ?_⟩
  rw [← hγ_neg]
  exact hres t ht

/-! ### Combined Asymptotic Expansion (`Linear_Asym_1`) and Intended-Domain Joint Non-Vacuity -/

/-- Sharp higher-order $L^2$-asymptotic expansion (`Linear_Asym_1`) of the solution to
$u_{tt} + (-\Delta)^\sigma u + u_t + (-\Delta)^{\sigma_2} u_t = 0$ ($\sigma_1 = 0$) for
$n \ge 1$, $1 \le \sigma$, $\sigma / 2 < \sigma_2 \le \sigma$, $s \ge 0$, and $k \in \mathbb{N}$
under standard Lean axioms. Combines:
1. the uniform upper bound (`UpperEs2.2`) for all $t \ge 1$ and $L^1 \cap H^s$ data;
2. the large-time lower bound (`LowerEs2.2`) for $t \ge T_0$ when $k \ge 1, \sigma_2 < \sigma$
   and $P_1 \ne 0$;
3. the large-time lower bound (`LowerEs2.2`) for $t \ge T_0$ when $k = 0$ or $\sigma_2 = \sigma$
   under $P_0 + P_1 \ne 0$; and
4. Plancherel $L^2$ norm preservation to the physical-space inverse Fourier residual of
   `solPhysical`. -/
theorem theorem2_2 {n : ℕ} (hn : 1 ≤ n) {σ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (hs : 0 ≤ s) (k : ℕ) :
    (∃ C₂ > (0 : ℝ), ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C₂ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) *
            dataNorm σ₂ hs u₀ u₁) ∧
    (1 ≤ k → σ₂ < σ →
      ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
        Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
          EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin n) → ℂ) volume →
        initialMomentum1 u₁ ≠ 0 →
        ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
          C₁ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) ≤
            (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal) ∧
    ((k = 0 ∨ σ₂ = σ) →
      ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
        Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
          EuclideanSpace ℝ (Fin n) → ℂ) volume →
        Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
          EuclideanSpace ℝ (Fin n) → ℂ) volume →
        initialMomentum0 hs u₀ + initialMomentum1 u₁ ≠ 0 →
        ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
          C₁ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) ≤
            (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal) ∧
    (∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
      (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume)
      (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume)
      {t : ℝ} (ht : 1 ≤ t),
      (eLpNorm ((𝓕⁻ ((memLp_errorFourierB hn hσ hσ₂ hσ₂' hs k u₀ u₁ hi₀ hi₁ ht).toLp
          (errorFourierB σ 0 σ₂ k hs u₀ u₁ t)) :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
          EuclideanSpace ℝ (Fin n) → ℂ) 2 volume).toReal =
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal) :=
  ⟨theorem2_2_upper hn hσ hσ₂ hσ₂' hs k,
   fun hk hlt u₀ u₁ hi₀ hi₁ hm₁ ↦
     theorem2_2_lower_of_pos_lt hn hσ hσ₂ hlt hs hk u₀ u₁ hi₀ hi₁ hm₁,
   fun hcase u₀ u₁ hi₀ hi₁ hsum ↦
     theorem2_2_lower_of_sum_ne_zero hn hσ hσ₂ hσ₂' hs k hcase u₀ u₁ hi₀ hi₁ hsum,
   fun u₀ u₁ hi₀ hi₁ {_} ht ↦
     eLpNorm_errorFourierB_eq_fourierInv hn hσ hσ₂ hσ₂' hs k u₀ u₁ hi₀ hi₁ ht⟩

/-- Intended-domain joint non-vacuity of `theorem2_2`: for every $s \ge 0$ and $k \in \mathbb{N}$,
non-degenerate initial data $(u_0, u_1) \in \mathcal{D}_s$ with $u_0 \ne 0$, $u_1 \ne 0$,
$P_0 = 1$, $P_1 = 1$, $P_0 + P_1 = 2 \ne 0$, and $\|(u_0, u_1)\|_{\mathcal{D}_s} > 0$ jointly
satisfy all hypotheses and two-sided upper/lower asymptotic bounds in both the strictly
sub-critical regime $\sigma / 2 < \sigma_2 < \sigma$ and the diagonal regime $\sigma_2 = \sigma$.
-/
theorem theorem2_2_nonvacuous {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (∃ (n : ℕ) (σ σ₂ : ℝ)
        (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ n ∧ 1 ≤ σ ∧ σ / 2 < σ₂ ∧ σ₂ < σ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ initialMomentum0 hs u₀ + initialMomentum1 u₁ ≠ 0 ∧
      0 < dataNorm σ₂ hs u₀ u₁ ∧
      ∃ C₂ > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) ≤
          (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal ∧
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C₂ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) *
            dataNorm σ₂ hs u₀ u₁) ∧
    (∃ (n : ℕ) (σ σ₂ : ℝ)
        (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
        (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      1 ≤ n ∧ 1 ≤ σ ∧ σ / 2 < σ₂ ∧ σ₂ = σ ∧ u₀ ≠ 0 ∧ u₁ ≠ 0 ∧
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume ∧
      initialMomentum1 u₁ ≠ 0 ∧ initialMomentum0 hs u₀ + initialMomentum1 u₁ ≠ 0 ∧
      0 < dataNorm σ₂ hs u₀ u₁ ∧
      ∃ C₂ > (0 : ℝ), ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) ≤
          (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal ∧
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C₂ * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) *
            dataNorm σ₂ hs u₀ u₁) := by
  constructor
  · obtain ⟨u₀, u₁, hu₀, hu₁, hi₀, hi₁, hP₀, hP₁, hd⟩ :=
      exists_unitMomentum_initialData (n := 1) hs (3 / 2)
    have hm₁ : initialMomentum1 u₁ ≠ 0 := by rw [hP₁]; exact one_ne_zero
    have hsum : initialMomentum0 hs u₀ + initialMomentum1 u₁ ≠ 0 := by
      rw [hP₀, hP₁]; norm_num
    obtain ⟨C₂, hC₂, hUp⟩ := theorem2_2_upper (n := 1) le_rfl (σ := 2) (σ₂ := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) hs k
    have hLo_ex : ∃ T₀ ≥ (1 : ℝ), ∃ C₁ > (0 : ℝ), ∀ t : ℝ, T₀ ≤ t →
        C₁ * (1 + t) ^ (-((1 : ℕ) : ℝ) / (4 * 2) - s / (2 * 2) - (k : ℝ) * ((3 / 2 : ℝ) / 2)) ≤
          (eLpNorm (errorFourierB 2 0 (3 / 2) k hs u₀ u₁ t) 2 volume).toReal := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact theorem2_2_lower_of_sum_ne_zero (n := 1) le_rfl (σ := 2) (σ₂ := 3 / 2)
          (by norm_num) (by norm_num) (by norm_num) hs 0 (Or.inl rfl) u₀ u₁ hi₀ hi₁ hsum
      · exact theorem2_2_lower_of_pos_lt (n := 1) le_rfl (σ := 2) (σ₂ := 3 / 2)
          (by norm_num) (by norm_num) (by norm_num) hs hk_pos u₀ u₁ hi₀ hi₁ hm₁
    obtain ⟨T₀, hT₀, C₁, hC₁, hLo⟩ := hLo_ex
    exact ⟨1, 2, 3 / 2, u₀, u₁, le_rfl, by norm_num, by norm_num, by norm_num, hu₀, hu₁,
      hi₀, hi₁, hm₁, hsum, hd, C₂, hC₂, T₀, hT₀, C₁, hC₁, fun t ht ↦
        ⟨by simpa only [Nat.cast_one] using hLo t ht,
         by simpa only [Nat.cast_one] using hUp u₀ u₁ hi₀ hi₁ t (hT₀.trans ht)⟩⟩
  · obtain ⟨u₀, u₁, hu₀, hu₁, hi₀, hi₁, hP₀, hP₁, hd⟩ :=
      exists_unitMomentum_initialData (n := 1) hs 1
    have hm₁ : initialMomentum1 u₁ ≠ 0 := by rw [hP₁]; exact one_ne_zero
    have hsum : initialMomentum0 hs u₀ + initialMomentum1 u₁ ≠ 0 := by
      rw [hP₀, hP₁]; norm_num
    obtain ⟨C₂, hC₂, hUp⟩ := theorem2_2_upper (n := 1) le_rfl (σ := 1) (σ₂ := 1)
      le_rfl (by norm_num) le_rfl hs k
    obtain ⟨T₀, hT₀, C₁, hC₁, hLo⟩ := theorem2_2_lower_of_sum_ne_zero (n := 1) le_rfl
      (σ := 1) (σ₂ := 1) le_rfl (by norm_num) le_rfl hs k (Or.inr rfl) u₀ u₁ hi₀ hi₁ hsum
    exact ⟨1, 1, 1, u₀, u₁, le_rfl, le_rfl, by norm_num, rfl, hu₀, hu₁,
      hi₀, hi₁, hm₁, hsum, hd, C₂, hC₂, T₀, hT₀, C₁, hC₁, fun t ht ↦
        ⟨by simpa only [Nat.cast_one] using hLo t ht,
         by simpa only [Nat.cast_one] using hUp u₀ u₁ hi₀ hi₁ t (hT₀.trans ht)⟩⟩

end

end

end Papers.arxiv_2409_04287
