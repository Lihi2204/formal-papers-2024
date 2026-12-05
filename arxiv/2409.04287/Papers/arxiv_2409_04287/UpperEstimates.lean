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

public import Papers.arxiv_2409_04287.LowFreqRemainder
public import Papers.arxiv_2409_04287.ProfileHighFreq
public import Papers.arxiv_2409_04287.RadialAndL1

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Upper $L^2$-Asymptotic Expansion Estimates for Theorems 2.1 and 2.2

This module assembles the low-frequency Taylor remainder bounds (`LowFreqRemainder`), Lemma 2.7
(`RadialAndL1`), Lemmas 2.5 and 2.6 (`HighFreqAndLp`, `ProfileHighFreq`), and the $L^1 \cap L^2$
Fourier norm bridge to prove the upper decay estimates (`UpperEs2.1` and `UpperEs2.2`) for the
higher-order asymptotic expansion residuals `errorFourierA` and `errorFourierB` on Bessel potential
spaces `H^{s}(EuclideanSpace ℝ (Fin n))` under standard Lean axioms.

## Main declarations

* `measurable_targetKernelHat0`, `measurable_targetKernelHat1`: measurability of the fundamental
  solution Fourier multipliers across all frequency regimes.
* `exp_neg_le_rpow_neg`: domination of decaying exponentials $e^{-ct}$ by $(1 + t)^{-\gamma}$ for
  any $\gamma \in \mathbb{R}$ and $t \ge 1$.
* `aestronglyMeasurable_errorFourierA`, `aestronglyMeasurable_errorFourierB`,
  `memLp_errorFourierA`, `memLp_errorFourierB`: measurability and $L^2$ membership of the
  weighted Fourier-space expansion residuals.
* `theorem2_1_upper`: the upper $L^2$ error estimate `UpperEs2.1` when $\sigma_1 > 0$ and
  $n > 4\sigma_1$.
* `theorem2_2_upper`: the upper $L^2$ error estimate `UpperEs2.2` when $\sigma_1 = 0$ and
  $n \ge 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v1`), Section 3.4:
the proof of `UpperEs2.1` in Theorem `Linear_Asym` and the proof of `UpperEs2.2` in Theorem
`Linear_Asym_1`, formalized under standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open BesselPotentialSpace FourierTransform MeasureTheory

/-! ### Measurability of Fundamental Multipliers and Exponential-to-Polynomial Domination -/

private lemma measurable_dampSum_u (σ₁ σ₂ : ℝ) : Measurable (dampSum σ₁ σ₂) := by
  rw [funext (dampSum_def σ₁ σ₂)]
  exact (measurable_id.pow_const (2 * σ₁)).add (measurable_id.pow_const (2 * σ₂))

private lemma measurable_charDisc_u (σ σ₁ σ₂ : ℝ) : Measurable (charDisc σ σ₁ σ₂) := by
  rw [funext (charDisc_def σ σ₁ σ₂)]
  exact ((measurable_dampSum_u σ₁ σ₂).pow_const 2).sub
    (measurable_const.mul (measurable_id.pow_const (2 * σ)))

/-- Measurability of the target fundamental solution multiplier `targetKernelHat0 σ σ₁ σ₂ t`. -/
theorem measurable_targetKernelHat0 (σ σ₁ σ₂ t : ℝ) :
    Measurable (targetKernelHat0 σ σ₁ σ₂ t) := by
  rw [funext (targetKernelHat0_def σ σ₁ σ₂ t)]
  have hA := measurable_dampSum_u σ₁ σ₂
  have hD := measurable_charDisc_u σ σ₁ σ₂
  have hg : Measurable (fun r ↦ Real.sqrt (charDisc σ σ₁ σ₂ r)) :=
    Real.continuous_sqrt.measurable.comp hD
  have hl1 : Measurable (fun r ↦ (-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2) :=
    (hA.neg.add hg).div_const 2
  have hl2 : Measurable (fun r ↦ (-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2) :=
    (hA.neg.sub hg).div_const 2
  have hb1 : Measurable (fun r ↦
      ((-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 *
        Real.exp ((-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 * t) -
        (-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 *
        Real.exp ((-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 * t)) /
        Real.sqrt (charDisc σ σ₁ σ₂ r)) :=
    ((hl1.mul (Real.measurable_exp.comp (hl2.mul_const t))).sub
      (hl2.mul (Real.measurable_exp.comp (hl1.mul_const t)))).div hg
  have hω : Measurable (fun r ↦ Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) :=
    (Real.continuous_sqrt.measurable.comp hD.neg).div_const 2
  have hγ : Measurable (fun r ↦ dampSum σ₁ σ₂ r / 2) := hA.div_const 2
  have hb2 : Measurable (fun r ↦
      Real.exp (-(dampSum σ₁ σ₂ r / 2) * t) *
        (Real.cos (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2 * t) +
          (dampSum σ₁ σ₂ r / 2) / (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) *
            Real.sin (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2 * t))) :=
    (Real.measurable_exp.comp (hγ.neg.mul_const t)).mul
      ((Real.measurable_cos.comp (hω.mul_const t)).add
        ((hγ.div hω).mul (Real.measurable_sin.comp (hω.mul_const t))))
  have hb3 : Measurable (fun r ↦
      Real.exp (-(dampSum σ₁ σ₂ r / 2) * t) * (1 + dampSum σ₁ σ₂ r / 2 * t)) :=
    (Real.measurable_exp.comp (hγ.neg.mul_const t)).mul
      (measurable_const.add (hγ.mul_const t))
  exact Measurable.ite (measurableSet_lt measurable_const hD) hb1
    (Measurable.ite (measurableSet_lt hD measurable_const) hb2 hb3)

/-- Measurability of the target fundamental solution multiplier `targetKernelHat1 σ σ₁ σ₂ t`. -/
theorem measurable_targetKernelHat1 (σ σ₁ σ₂ t : ℝ) :
    Measurable (targetKernelHat1 σ σ₁ σ₂ t) := by
  rw [funext (targetKernelHat1_def σ σ₁ σ₂ t)]
  have hA := measurable_dampSum_u σ₁ σ₂
  have hD := measurable_charDisc_u σ σ₁ σ₂
  have hg : Measurable (fun r ↦ Real.sqrt (charDisc σ σ₁ σ₂ r)) :=
    Real.continuous_sqrt.measurable.comp hD
  have hl1 : Measurable (fun r ↦ (-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2) :=
    (hA.neg.add hg).div_const 2
  have hl2 : Measurable (fun r ↦ (-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2) :=
    (hA.neg.sub hg).div_const 2
  have hb1 : Measurable (fun r ↦
      (Real.exp ((-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 * t) -
        Real.exp ((-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 * t)) /
        Real.sqrt (charDisc σ σ₁ σ₂ r)) :=
    ((Real.measurable_exp.comp (hl1.mul_const t)).sub
      (Real.measurable_exp.comp (hl2.mul_const t))).div hg
  have hω : Measurable (fun r ↦ Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2) :=
    (Real.continuous_sqrt.measurable.comp hD.neg).div_const 2
  have hγ : Measurable (fun r ↦ dampSum σ₁ σ₂ r / 2) := hA.div_const 2
  have hb2 : Measurable (fun r ↦
      Real.exp (-(dampSum σ₁ σ₂ r / 2) * t) *
        (Real.sin (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2 * t) /
          (Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2))) :=
    (Real.measurable_exp.comp (hγ.neg.mul_const t)).mul
      ((Real.measurable_sin.comp (hω.mul_const t)).div hω)
  have hb3 : Measurable (fun r ↦ t * Real.exp (-(dampSum σ₁ σ₂ r / 2) * t)) :=
    measurable_const.mul (Real.measurable_exp.comp (hγ.neg.mul_const t))
  exact Measurable.ite (measurableSet_lt measurable_const hD) hb1
    (Measurable.ite (measurableSet_lt hD measurable_const) hb2 hb3)

private lemma measurable_kernelHat_parts (σ σ₁ σ₂ : ℝ) :
    Measurable (fun r ↦ (discSqrt σ σ₁ σ₂ r 1 1)⁻¹) ∧
    Measurable (fun r ↦ charRoot1 σ σ₁ σ₂ r 1 1) ∧
    Measurable (fun r ↦ charRoot2 σ σ₁ σ₂ r 1 1) := by
  have hg1 : Measurable (fun r ↦ gamma1 σ₁ σ₂ r 1) := by
    simp_rw [gamma1_def]
    exact (measurable_const.add (measurable_const.mul (measurable_id.pow_const _))).inv
  have hg2 : Measurable (fun r ↦ gamma2 σ σ₁ σ₂ r 1 1) := by
    simp_rw [gamma2_def]
    exact Real.continuous_sqrt.measurable.comp (measurable_const.sub
      ((measurable_const.mul (measurable_id.pow_const _)).mul (hg1.pow_const 2)))
  have hdisc : Measurable (fun r ↦ (discSqrt σ σ₁ σ₂ r 1 1)⁻¹) := by
    simp_rw [discSqrt_def]
    exact (((measurable_id.pow_const _).mul (measurable_const.add
      (measurable_const.mul (measurable_id.pow_const _)))).mul hg2).inv
  have hr1 : Measurable (fun r ↦ charRoot1 σ σ₁ σ₂ r 1 1) := by
    simp_rw [charRoot1_def]
    exact ((measurable_const.mul (measurable_id.pow_const _)).mul hg1).mul
      (measurable_const.add hg2).inv
  have hr2 : Measurable (fun r ↦ charRoot2 σ σ₁ σ₂ r 1 1) := by
    simp_rw [charRoot2_def]
    exact (((measurable_id.pow_const _).div_const 2).neg.mul (measurable_const.add
      (measurable_const.mul (measurable_id.pow_const _)))).mul (measurable_const.add hg2)
  exact ⟨hdisc, hr1, hr2⟩

/-- Any decaying exponential $e^{-ct}$ ($c > 0$) is dominated by $C (1 + t)^{-\gamma}$ for
arbitrary $\gamma \in \mathbb{R}$ and all $t \ge 1$. -/
theorem exp_neg_le_rpow_neg {c : ℝ} (hc : 0 < c) (γ : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 1 ≤ t → Real.exp (-c * t) ≤ C * (1 + t) ^ (-γ) := by
  by_cases hγ : γ ≤ 0
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    have hexp : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hpow : 1 ≤ (1 + t) ^ (-γ) := Real.one_le_rpow (by linarith) (by linarith)
    linarith
  · push Not at hγ
    obtain ⟨m : ℕ, hm⟩ := exists_nat_ge γ
    let C : ℝ := (2 : ℝ) ^ m * ((m.factorial : ℝ) / c ^ m)
    have hC : 0 < C := by positivity
    refine ⟨C, hC, fun t ht ↦ ?_⟩
    have h1t : 1 ≤ 1 + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hfact : (c * t) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * t) :=
      Real.pow_div_factorial_le_exp (c * t) (by positivity) m
    have htm : t ^ m ≤ ((m.factorial : ℝ) / c ^ m) * Real.exp (c * t) := by
      have h1 : (c * t) ^ m ≤ Real.exp (c * t) * (m.factorial : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hfact
      rw [mul_pow, mul_comm (Real.exp _)] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc m)]
      linarith [mul_comm (c ^ m) (t ^ m)]
    have hpow_le : (1 + t) ^ γ ≤ C * Real.exp (c * t) := by
      calc (1 + t) ^ γ ≤ (1 + t) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h1t hm
        _ = (1 + t) ^ m := Real.rpow_natCast _ m
        _ ≤ (2 * t) ^ m := pow_le_pow_left₀ h1t_pos.le (by linarith) m
        _ = 2 ^ m * t ^ m := mul_pow _ _ _
        _ ≤ 2 ^ m * (((m.factorial : ℝ) / c ^ m) * Real.exp (c * t)) :=
            mul_le_mul_of_nonneg_left htm (by positivity)
        _ = C * Real.exp (c * t) := by dsimp [C]; ring
    have hmul := mul_le_mul hpow_le (le_refl (Real.exp (-c * t) * (1 + t) ^ (-γ)))
      (by positivity) (by positivity)
    have hexp_cancel : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
      rw [← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero]
    have hpow_cancel : (1 + t) ^ γ * (1 + t) ^ (-γ) = 1 := by
      rw [← Real.rpow_add h1t_pos, add_neg_cancel, Real.rpow_zero]
    calc Real.exp (-c * t)
        = (1 + t) ^ γ * (1 + t) ^ (-γ) * Real.exp (-c * t) := by rw [hpow_cancel, one_mul]
      _ = (1 + t) ^ γ * (Real.exp (-c * t) * (1 + t) ^ (-γ)) := by ring
      _ ≤ (C * Real.exp (c * t)) * (Real.exp (-c * t) * (1 + t) ^ (-γ)) := hmul
      _ = C * ((Real.exp (c * t) * Real.exp (-c * t)) * (1 + t) ^ (-γ)) := by ring
      _ = C * (1 + t) ^ (-γ) := by rw [hexp_cancel, one_mul]

private lemma rpow_neg_le_rpow_neg {a b t : ℝ} (ht : 0 ≤ t) (hab : a ≤ b) :
    (1 + t) ^ (-b) ≤ (1 + t) ^ (-a) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-! ### Frequency Cutoff Splitting, Measurability, and Low-Frequency Integral Bounds -/

private lemma ae_ne_zero_u {n : ℕ} (hn : 1 ≤ n) :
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

private lemma aestronglyMeasurable_solFourier {n : ℕ} (σ σ₁ σ₂ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    AEStronglyMeasurable (solFourier σ σ₁ σ₂ hs u₀ u₁ t) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hk0 : Measurable (fun ξ : E ↦ (targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_targetKernelHat0 σ σ₁ σ₂ t).comp continuous_norm.measurable)
  have hk1 : Measurable (fun ξ : E ↦ (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_targetKernelHat1 σ σ₁ σ₂ t).comp continuous_norm.measurable)
  rw [funext (solFourier_def σ σ₁ σ₂ hs u₀ u₁ t)]
  exact (hk0.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).add
    (hk1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))

/-- Almost-everywhere strong measurability of `errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t`. -/
theorem aestronglyMeasurable_errorFourierA {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    AEStronglyMeasurable (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hrpow : Measurable (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const s)
  have hA0 := aestronglyMeasurable_asympProfileA0 (n := n) hn hσ₁ hσ₁' hσ₂ hσ₂' k t
  have hA1 := aestronglyMeasurable_asympProfileA1 (n := n) hn hσ₁ hσ₁' hσ₂ hσ₂' k t
  rw [funext (errorFourierA_def σ σ₁ σ₂ k hs u₀ u₁ t)]
  exact hrpow.aestronglyMeasurable.mul
    (((aestronglyMeasurable_solFourier σ σ₁ σ₂ hs u₀ u₁ t).sub
      (hA0.mul (Lp.aestronglyMeasurable _))).sub (hA1.mul (Lp.aestronglyMeasurable _)))

/-- Almost-everywhere strong measurability of `errorFourierB σ σ₁ σ₂ k hs u₀ u₁ t`. -/
theorem aestronglyMeasurable_errorFourierB {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (k : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    AEStronglyMeasurable (errorFourierB σ σ₁ σ₂ k hs u₀ u₁ t) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hrpow : Measurable (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const s)
  have hB0 := aestronglyMeasurable_asympProfileB0 (n := n) hn hσ₁ hσ₁' hσ₂ hσ₂' k t
  have hB1 := aestronglyMeasurable_asympProfileB1 (n := n) hn hσ₁ hσ₁' hσ₂ hσ₂' k t
  rw [funext (errorFourierB_def σ σ₁ σ₂ k hs u₀ u₁ t)]
  exact hrpow.aestronglyMeasurable.mul
    (((aestronglyMeasurable_solFourier σ σ₁ σ₂ hs u₀ u₁ t).sub
      (hB0.mul (Lp.aestronglyMeasurable _))).sub (hB1.mul (Lp.aestronglyMeasurable _)))

private lemma cutoff_split_memLp_and_eLpNorm_le {n : ℕ} (σ σ₁ σ₂ : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf_low : MemLp (fun ξ ↦ f ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume)
    (hf_high : MemLp (fun ξ ↦ f ξ * (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume) :
    MemLp f 2 volume ∧
      (eLpNorm f 2 volume).toReal ≤
        (eLpNorm (fun ξ ↦ f ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal +
        (eLpNorm (fun ξ ↦ f ξ * (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal := by
  let fl := fun ξ ↦ f ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)
  let fh := fun ξ ↦ f ξ * (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)
  have hsum : f = fl + fh := by
    funext ξ
    simp only [fl, fh, Pi.add_apply, cutoffHigh_def, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  refine ⟨hsum ▸ hf_low.add hf_high, ?_⟩
  have htri : eLpNorm f 2 volume ≤ eLpNorm fl 2 volume + eLpNorm fh 2 volume := by
    calc eLpNorm f 2 volume = eLpNorm (fl + fh) 2 volume := by rw [← hsum]
      _ ≤ eLpNorm fl 2 volume + eLpNorm fh 2 volume := eLpNorm_add_le one_le_two
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf_low.eLpNorm_lt_top.ne, hf_high.eLpNorm_lt_top.ne⟩) htri
  rwa [ENNReal.toReal_add hf_low.eLpNorm_lt_top.ne hf_high.eLpNorm_lt_top.ne] at hto

private lemma eLpNorm_add_toReal_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f + g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le one_le_two)
  rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at hto

private lemma eLpNorm_sub_toReal_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f - g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  have hto := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_sub_le one_le_two)
  rwa [ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne] at hto

private lemma dataNorm_components_le {n : ℕ} {σ₂ s : ℝ} {hs : 0 ≤ s}
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) :
    ‖u₀‖ ≤ dataNorm σ₂ hs u₀ u₁ ∧
    ‖u₁‖ ≤ dataNorm σ₂ hs u₀ u₁ ∧
    (∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖) ≤ dataNorm σ₂ hs u₀ u₁ ∧
    (∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖) ≤ dataNorm σ₂ hs u₀ u₁ := by
  rw [dataNorm_def]
  have h0 : 0 ≤ ‖u₀‖ := norm_nonneg u₀
  have h1 : 0 ≤ ‖u₁‖ := norm_nonneg u₁
  have hi0 : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hi1 : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma eLpNorm_lowFreq_two_rpow_exp_mul_fourier {n : ℕ} (hn : 1 ≤ n) (σ σ₁ σ₂ s : ℝ)
    {c : ℝ} (β₁ α₁ β₂ α₂ : ℝ) {C₀ : ℝ} (hc : 0 < c) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hα₁ : -(n : ℝ) / 2 < s + α₁) (hα₂ : -(n : ℝ) / 2 < s + α₂) (hC₀ : 0 < C₀)
    (M : ℝ → ℝ → ℝ)
    (hM_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (M t ‖ξ‖ : ℂ)) volume)
    (hM_bd : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      |M t r| ≤ C₀ * (Real.exp (-c * r ^ β₁ * t) * r ^ α₁ +
        Real.exp (-c * r ^ β₂ * t) * r ^ α₂)) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * ((𝓕 f : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * ((𝓕 f : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
          C * ((1 + t) ^ (-(n : ℝ) / (2 * β₁) - (s + α₁) / β₁) +
            (1 + t) ^ (-(n : ℝ) / (2 * β₂) - (s + α₂) / β₂)) *
            (∫ x, ‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C₁, hC₁, hl₁⟩ := lemma2_7 hn σ σ₁ σ₂ hc hβ₁ hα₁
  obtain ⟨C₂, hC₂, hl₂⟩ := lemma2_7 hn σ σ₁ σ₂ hc hβ₂ hα₂
  let C : ℝ := C₀ * max C₁ C₂
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun f hf₁ t ht ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  let L₁ : ℝ := ∫ x, ‖(f : E → ℂ) x‖
  have hL₁ : 0 ≤ L₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let g₁ : E → ℂ := fun ξ ↦
    (((‖ξ‖ ^ (s + α₁) * Real.exp (-c * ‖ξ‖ ^ β₁ * t) * cutoffLow σ σ₁ σ₂ ‖ξ‖) : ℝ) : ℂ)
  let g₂ : E → ℂ := fun ξ ↦
    (((‖ξ‖ ^ (s + α₂) * Real.exp (-c * ‖ξ‖ ^ β₂ * t) * cutoffLow σ σ₁ σ₂ ‖ξ‖) : ℝ) : ℂ)
  have hm₁ : MemLp g₁ 2 volume := memLp_lemma2_7 hn σ σ₁ σ₂ hc hβ₁ hα₁ ht_pos
  have hm₂ : MemLp g₂ 2 volume := memLp_lemma2_7 hn σ σ₁ σ₂ hc hβ₂ hα₂ ht_pos
  let maj : E → ℝ := (C₀ * L₁) • (fun ξ ↦ ‖g₁ ξ‖) + (C₀ * L₁) • (fun ξ ↦ ‖g₂ ξ‖)
  have hmaj_mem : MemLp maj 2 volume :=
    (hm₁.norm.const_smul (C₀ * L₁)).add (hm₂.norm.const_smul (C₀ * L₁))
  have haes : AEStronglyMeasurable (fun ξ : E ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * ((𝓕 f : Lp ℂ 2 volume) ξ) *
        (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) volume := by
    have hm_rpow : Measurable (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const s)
    have hm_chi : Measurable (fun ξ : E ↦ (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_cutoffLow_norm σ σ₁ σ₂)
    exact ((hm_rpow.aestronglyMeasurable.mul (hM_meas t)).mul (Lp.aestronglyMeasurable _)).mul
      hm_chi.aestronglyMeasurable
  have hae_le : ∀ᵐ ξ : E ∂volume,
      ‖((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * ((𝓕 f : Lp ℂ 2 volume) ξ) *
        (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)‖ ≤ ‖maj ξ‖ := by
    filter_upwards [ae_ne_zero_u hn, norm_fourier_lp_ae_le_integral_norm hf₁] with ξ hξ₀ hf_bd
    have hmaj_nonneg : 0 ≤ maj ξ := by
      dsimp only [maj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      positivity
    rw [Real.norm_of_nonneg hmaj_nonneg]
    by_cases hhi : epsStar σ σ₁ σ₂ ≤ ‖ξ‖
    · rw [cutoffLow_eq_zero_of_ge σ σ₁ σ₂ hhi, Complex.ofReal_zero, mul_zero, norm_zero]
      exact hmaj_nonneg
    · push Not at hhi
      have hnr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ₀
      have hM_le := hM_bd ‖ξ‖ ⟨hnr_pos, hhi.le⟩ t (zero_le_one.trans ht)
      have hchi_nonneg : 0 ≤ cutoffLow σ σ₁ σ₂ ‖ξ‖ := cutoffLow_nonneg σ σ₁ σ₂ ‖ξ‖
      have hs1 : ‖ξ‖ ^ s * ‖ξ‖ ^ α₁ = ‖ξ‖ ^ (s + α₁) := (Real.rpow_add hnr_pos _ _).symm
      have hs2 : ‖ξ‖ ^ s * ‖ξ‖ ^ α₂ = ‖ξ‖ ^ (s + α₂) := (Real.rpow_add hnr_pos _ _).symm
      have hM_mul : ‖ξ‖ ^ s * |M t ‖ξ‖| ≤
          C₀ * (‖ξ‖ ^ (s + α₁) * Real.exp (-c * ‖ξ‖ ^ β₁ * t) +
            ‖ξ‖ ^ (s + α₂) * Real.exp (-c * ‖ξ‖ ^ β₂ * t)) := by
        calc ‖ξ‖ ^ s * |M t ‖ξ‖|
            ≤ ‖ξ‖ ^ s * (C₀ * (Real.exp (-c * ‖ξ‖ ^ β₁ * t) * ‖ξ‖ ^ α₁ +
                Real.exp (-c * ‖ξ‖ ^ β₂ * t) * ‖ξ‖ ^ α₂)) :=
              mul_le_mul_of_nonneg_left hM_le (Real.rpow_nonneg hnr_pos.le s)
          _ = C₀ * (‖ξ‖ ^ (s + α₁) * Real.exp (-c * ‖ξ‖ ^ β₁ * t) +
                ‖ξ‖ ^ (s + α₂) * Real.exp (-c * ‖ξ‖ ^ β₂ * t)) := by
              rw [← hs1, ← hs2]; ring
      have hg1_eq : ‖g₁ ξ‖ =
          ‖ξ‖ ^ (s + α₁) * Real.exp (-c * ‖ξ‖ ^ β₁ * t) * cutoffLow σ σ₁ σ₂ ‖ξ‖ := by
        dsimp only [g₁]
        rw [Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hnr_pos.le _) (Real.exp_nonneg _))
            hchi_nonneg)]
      have hg2_eq : ‖g₂ ξ‖ =
          ‖ξ‖ ^ (s + α₂) * Real.exp (-c * ‖ξ‖ ^ β₂ * t) * cutoffLow σ σ₁ σ₂ ‖ξ‖ := by
        dsimp only [g₂]
        rw [Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hnr_pos.le _) (Real.exp_nonneg _))
            hchi_nonneg)]
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hnr_pos.le s), abs_of_nonneg hchi_nonneg]
      calc ‖ξ‖ ^ s * |M t ‖ξ‖| * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ * cutoffLow σ σ₁ σ₂ ‖ξ‖
          ≤ (C₀ * (‖ξ‖ ^ (s + α₁) * Real.exp (-c * ‖ξ‖ ^ β₁ * t) +
              ‖ξ‖ ^ (s + α₂) * Real.exp (-c * ‖ξ‖ ^ β₂ * t))) *
              L₁ * cutoffLow σ σ₁ σ₂ ‖ξ‖ := by gcongr; exact hf_bd
        _ = maj ξ := by dsimp [maj]; rw [hg1_eq, hg2_eq]; ring
  refine ⟨hmaj_mem.mono haes hae_le, ?_⟩
  have hCL₁ : 0 ≤ C₀ * L₁ := mul_nonneg hC₀.le hL₁
  have heLp_le : eLpNorm (fun ξ : E ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * ((𝓕 f : Lp ℂ 2 volume) ξ) *
        (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ≤
      ENNReal.ofReal (C₀ * L₁) * eLpNorm g₁ 2 volume +
        ENNReal.ofReal (C₀ * L₁) * eLpNorm g₂ 2 volume := by
    calc eLpNorm _ 2 volume ≤ eLpNorm maj 2 volume := eLpNorm_mono_ae haes hae_le
      _ ≤ eLpNorm ((C₀ * L₁) • fun ξ ↦ ‖g₁ ξ‖) 2 volume +
            eLpNorm ((C₀ * L₁) • fun ξ ↦ ‖g₂ ξ‖) 2 volume := eLpNorm_add_le one_le_two
      _ = ENNReal.ofReal (C₀ * L₁) * eLpNorm g₁ 2 volume +
            ENNReal.ofReal (C₀ * L₁) * eLpNorm g₂ 2 volume := by
          rw [eLpNorm_const_smul, eLpNorm_const_smul,
            eLpNorm_norm g₁ hm₁.aestronglyMeasurable,
            eLpNorm_norm g₂ hm₂.aestronglyMeasurable, Real.eNorm_eq_ofReal hCL₁]
  have hfin : ENNReal.ofReal (C₀ * L₁) * eLpNorm g₁ 2 volume +
      ENNReal.ofReal (C₀ * L₁) * eLpNorm g₂ 2 volume ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₁.eLpNorm_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₂.eLpNorm_lt_top⟩).ne
  have hto := ENNReal.toReal_mono hfin heLp_le
  rw [ENNReal.toReal_add
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₁.eLpNorm_lt_top).ne
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm₂.eLpNorm_lt_top).ne,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCL₁] at hto
  have hb₁ := hl₁ t ht_pos
  have hb₂ := hl₂ t ht_pos
  have hpow1_nn : 0 ≤ (1 + t) ^ (-(n : ℝ) / (2 * β₁) - (s + α₁) / β₁) :=
    Real.rpow_nonneg (by linarith) _
  have hpow2_nn : 0 ≤ (1 + t) ^ (-(n : ℝ) / (2 * β₂) - (s + α₂) / β₂) :=
    Real.rpow_nonneg (by linarith) _
  calc (eLpNorm _ 2 volume).toReal
      ≤ C₀ * L₁ * (eLpNorm g₁ 2 volume).toReal + C₀ * L₁ * (eLpNorm g₂ 2 volume).toReal := hto
    _ ≤ C₀ * L₁ * (C₁ * (1 + t) ^ (-(n : ℝ) / (2 * β₁) - (s + α₁) / β₁)) +
          C₀ * L₁ * (C₂ * (1 + t) ^ (-(n : ℝ) / (2 * β₂) - (s + α₂) / β₂)) := by gcongr
    _ ≤ C₀ * L₁ * (max C₁ C₂ * (1 + t) ^ (-(n : ℝ) / (2 * β₁) - (s + α₁) / β₁)) +
          C₀ * L₁ * (max C₁ C₂ * (1 + t) ^ (-(n : ℝ) / (2 * β₂) - (s + α₂) / β₂)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = C * ((1 + t) ^ (-(n : ℝ) / (2 * β₁) - (s + α₁) / β₁) +
          (1 + t) ^ (-(n : ℝ) / (2 * β₂) - (s + α₂) / β₂)) * L₁ := by dsimp [C]; ring

private lemma eLpNorm_lowFreq_one_rpow_exp_mul_fourier {n : ℕ} (hn : 1 ≤ n) (σ σ₁ σ₂ s : ℝ)
    {c : ℝ} (β α : ℝ) {C₀ : ℝ} (hc : 0 < c) (hβ : 0 < β) (hα : -(n : ℝ) / 2 < s + α)
    (hC₀ : 0 < C₀) (M : ℝ → ℝ → ℝ)
    (hM_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (M t ‖ξ‖ : ℂ)) volume)
    (hM_bd : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      |M t r| ≤ C₀ * Real.exp (-c * r ^ β * t) * r ^ α) :
    ∃ C > 0, ∀ (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))),
      Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * ((𝓕 f : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * ((𝓕 f : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
          C * (1 + t) ^ (-(n : ℝ) / (2 * β) - (s + α) / β) *
            (∫ x, ‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖) := by
  obtain ⟨C, hC, hbd⟩ := eLpNorm_lowFreq_two_rpow_exp_mul_fourier hn σ σ₁ σ₂ s β α β α
    hc hβ hβ hα hα hC₀ M hM_meas fun r hr t ht ↦ (hM_bd r hr t ht).trans (by
      have hrp : 0 ≤ Real.exp (-c * r ^ β * t) * r ^ α :=
        mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hr.1.le _)
      nlinarith)
  refine ⟨2 * C, by positivity, fun f hf₁ t ht ↦ ?_⟩
  obtain ⟨hm, hle⟩ := hbd f hf₁ t ht
  refine ⟨hm, hle.trans_eq (by ring)⟩

private lemma eLpNorm_lowFreq_exp_uniform_le {n : ℕ} (σ σ₁ σ₂ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    {c C₀ : ℝ} (hC₀ : 0 < C₀) (M : ℝ → ℝ → ℝ)
    (hM_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (M t ‖ξ‖ : ℂ)) volume)
    (hM_bd : ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, 0 ≤ r → r ≤ epsStar σ σ₁ σ₂ →
      |M t r| ≤ C₀ * Real.exp (-c * t)) :
    ∀ {s' : ℝ} (hs' : 0 ≤ s') (u : H^{s'}(EuclideanSpace ℝ (Fin n))) (t : ℝ), 1 ≤ t →
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion hs' u).toLp : Lp ℂ 2 volume) ξ) *
          (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion hs' u).toLp : Lp ℂ 2 volume) ξ) *
          (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
        C₀ * Real.exp (-c * t) * ‖u‖ := by
  intro s' hs' u t ht
  let E := EuclideanSpace ℝ (Fin n)
  let u₀ : H^{0}(E) := BesselPotentialSpace.inclusion hs' u
  let fu : Lp ℂ 2 (volume : Measure E) := 𝓕 u₀.toLp
  have hm_rpow : Measurable (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const s)
  have hm_chi : Measurable (fun ξ : E ↦ (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_cutoffLow_norm σ σ₁ σ₂)
  have haes : AEStronglyMeasurable (fun ξ : E ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * fu ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) volume :=
    ((hm_rpow.aestronglyMeasurable.mul (hM_meas t)).mul (Lp.aestronglyMeasurable fu)).mul
      hm_chi.aestronglyMeasurable
  have hpw : ∀ ξ : E, ‖((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * fu ξ *
      (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)‖ ≤ C₀ * Real.exp (-c * t) * ‖fu ξ‖ := by
    intro ξ
    by_cases hhi : epsStar σ σ₁ σ₂ ≤ ‖ξ‖
    · rw [cutoffLow_eq_zero_of_ge σ σ₁ σ₂ hhi, Complex.ofReal_zero, mul_zero, norm_zero]
      positivity
    · push Not at hhi
      have hrpow_le : ‖ξ‖ ^ s ≤ 1 :=
        Real.rpow_le_one (norm_nonneg ξ) (hhi.le.trans (epsStar_le_one σ σ₁ σ₂)) hs
      have hchi_le : |cutoffLow σ σ₁ σ₂ ‖ξ‖| ≤ 1 := by
        rw [abs_of_nonneg (cutoffLow_nonneg σ σ₁ σ₂ ‖ξ‖)]
        exact cutoffLow_le_one σ σ₁ σ₂ ‖ξ‖
      have hM_le := hM_bd t ht ‖ξ‖ (norm_nonneg ξ) hhi.le
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s)]
      calc ‖ξ‖ ^ s * |M t ‖ξ‖| * ‖fu ξ‖ * |cutoffLow σ σ₁ σ₂ ‖ξ‖|
          ≤ 1 * (C₀ * Real.exp (-c * t)) * ‖fu ξ‖ * 1 := by gcongr
        _ = C₀ * Real.exp (-c * t) * ‖fu ξ‖ := by ring
  have hdom : MemLp ((C₀ * Real.exp (-c * t)) • fun ξ : E ↦ ‖fu ξ‖) 2 volume :=
    (Lp.memLp fu).norm.const_smul (C₀ * Real.exp (-c * t))
  refine ⟨hdom.mono' haes (Filter.Eventually.of_forall fun ξ ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul] using hpw ξ), ?_⟩
  have hK : 0 ≤ C₀ * Real.exp (-c * t) := by positivity
  have heLp_le : eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) * fu ξ *
      (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ≤ ENNReal.ofReal (C₀ * Real.exp (-c * t) * ‖u‖) := by
    calc eLpNorm _ 2 volume
        ≤ eLpNorm ((C₀ * Real.exp (-c * t)) • fun ξ ↦ ‖fu ξ‖) 2 volume :=
          eLpNorm_mono_real haes fun ξ ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hpw ξ
      _ = ENNReal.ofReal (C₀ * Real.exp (-c * t)) * eLpNorm fu 2 volume := by
          rw [eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable fu),
            Real.eNorm_eq_ofReal hK]
      _ = ENNReal.ofReal (C₀ * Real.exp (-c * t)) * ENNReal.ofReal ‖u₀‖ := by
          rw [← Lp.eNorm_def, ← ofReal_norm, BesselPotentialSpace.norm_fourier_toLp_eq]
      _ ≤ ENNReal.ofReal (C₀ * Real.exp (-c * t)) * ENNReal.ofReal ‖u‖ := by
          gcongr; exact BesselPotentialSpace.norm_inclusion_apply_le hs' u
      _ = ENNReal.ofReal (C₀ * Real.exp (-c * t) * ‖u‖) := (ENNReal.ofReal_mul hK).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hK (norm_nonneg u)))

private lemma eLpNorm_highFreq_residual_le {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hs : 0 ≤ s) (γ : ℝ) {P₀ P₁ : ℝ → ℝ → ℝ}
    (hP₀_meas : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (P₀ t ‖ξ‖ : ℂ)) volume)
    (hP₀_bd : ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |P₀ t r| ≤ C * Real.exp (-c * t))
    (hP₁_meas : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (P₁ t ‖ξ‖ : ℂ)) volume)
    (hP₁_bd : ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |P₁ t r| ≤ C * Real.exp (-c * t)) :
    ∃ C > 0, ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) (t : ℝ), 1 ≤ t →
      MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
          (P₀ t ‖ξ‖ : ℂ) * ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
            Lp ℂ 2 volume) ξ) -
          (P₁ t ‖ξ‖ : ℂ) * ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0)
            u₁).toLp : Lp ℂ 2 volume) ξ)) * (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
          (P₀ t ‖ξ‖ : ℂ) * ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
            Lp ℂ 2 volume) ξ) -
          (P₁ t ‖ξ‖ : ℂ) * ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0)
            u₁).toLp : Lp ℂ 2 volume) ξ)) * (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
        C * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨c_H, hc_H, C_H, hC_H, hbd_H⟩ := lemma2_5 hn hσ hσ₁ hσ₁' hσ₂ hσ₂' hs
  obtain ⟨c₀, hc₀, C₀, hC₀, hbd₀⟩ := eLpNorm_highFreq_profile_le (n := n) hP₀_meas hP₀_bd
  obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := eLpNorm_highFreq_profile_le (n := n) hP₁_meas hP₁_bd
  obtain ⟨E_H, hEH, hE_H⟩ := exp_neg_le_rpow_neg hc_H γ
  obtain ⟨E₀, hE0, hE₀⟩ := exp_neg_le_rpow_neg hc₀ γ
  obtain ⟨E₁, hE1, hE₁⟩ := exp_neg_le_rpow_neg hc₁ γ
  let C : ℝ := 2 * (C_H * E_H) + C₀ * E₀ + C₁ * E₁
  refine ⟨C, by positivity, fun u₀ u₁ t ht ↦ ?_⟩
  let fu₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp
  let fu₁ : Lp ℂ 2 (volume : Measure E) :=
    𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp
  let f := fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ *
    (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)
  let g := fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * (P₀ t ‖ξ‖ : ℂ) * fu₀ ξ *
    (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)
  let h := fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * (P₁ t ‖ξ‖ : ℂ) * fu₁ ξ *
    (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)
  have hf := memLp_highFreq_solFourier hσ hσ₁ hσ₁' hσ₂ hσ₂' hs u₀ u₁ ht
  obtain ⟨hg, hbg⟩ := hbd₀ hs u₀ t ht
  obtain ⟨hh, hbh⟩ := hbd₁ (le_max_right (s - 2 * σ₂) 0) u₁ t ht
  have heq : (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) * (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
      (P₀ t ‖ξ‖ : ℂ) * fu₀ ξ - (P₁ t ‖ξ‖ : ℂ) * fu₁ ξ) *
      (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) = f - g - h := by
    funext ξ; simp only [f, g, h, Pi.sub_apply]; ring
  rw [heq]
  refine ⟨(hf.sub hg).sub hh, ?_⟩
  have htri : (eLpNorm (f - g - h) 2 volume).toReal ≤
      (eLpNorm f 2 volume).toReal + (eLpNorm g 2 volume).toReal +
        (eLpNorm h 2 volume).toReal :=
    (eLpNorm_sub_toReal_le (hf.sub hg) hh).trans
      (add_le_add (eLpNorm_sub_toReal_le hf hg) le_rfl)
  obtain ⟨hu0_le, hu1_le, _, _⟩ := dataNorm_components_le u₀ u₁
  have hbf : (eLpNorm f 2 volume).toReal ≤
      (2 * (C_H * E_H)) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by
    calc (eLpNorm f 2 volume).toReal ≤ C_H * Real.exp (-c_H * t) * (‖u₀‖ + ‖u₁‖) :=
          hbd_H u₀ u₁ t ht
      _ ≤ C_H * (E_H * (1 + t) ^ (-γ)) * (dataNorm σ₂ hs u₀ u₁ + dataNorm σ₂ hs u₀ u₁) := by
          gcongr
          exact hE_H t ht
      _ = (2 * (C_H * E_H)) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by ring
  have hbg' : (eLpNorm g 2 volume).toReal ≤
      (C₀ * E₀) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by
    calc (eLpNorm g 2 volume).toReal ≤ C₀ * Real.exp (-c₀ * t) * ‖u₀‖ := hbg
      _ ≤ C₀ * (E₀ * (1 + t) ^ (-γ)) * dataNorm σ₂ hs u₀ u₁ := by gcongr; exact hE₀ t ht
      _ = (C₀ * E₀) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by ring
  have hbh' : (eLpNorm h 2 volume).toReal ≤
      (C₁ * E₁) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by
    calc (eLpNorm h 2 volume).toReal ≤ C₁ * Real.exp (-c₁ * t) * ‖u₁‖ := hbh
      _ ≤ C₁ * (E₁ * (1 + t) ^ (-γ)) * dataNorm σ₂ hs u₀ u₁ := by gcongr; exact hE₁ t ht
      _ = (C₁ * E₁) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by ring
  calc (eLpNorm (f - g - h) 2 volume).toReal
      ≤ (2 * (C_H * E_H)) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ +
          (C₀ * E₀) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ +
          (C₁ * E₁) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ :=
        htri.trans (add_le_add (add_le_add hbf hbg') hbh')
    _ = C * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by dsimp [C]; ring

/-! ### Residual Assembly and Theorems 2.1 & 2.2 Upper Estimates (`UpperEs2.1`, `UpperEs2.2`) -/

private lemma measurable_kernelHat_all (σ σ₁ σ₂ t : ℝ) :
    Measurable (fun r ↦ kernelHat01 σ σ₁ σ₂ t r 1 1) ∧
    Measurable (fun r ↦ kernelHat02 σ σ₁ σ₂ t r 1 1) ∧
    Measurable (fun r ↦ kernelHat11 σ σ₁ σ₂ t r 1 1) ∧
    Measurable (fun r ↦ kernelHat12 σ σ₁ σ₂ t r 1 1) := by
  obtain ⟨hd, hr1, hr2⟩ := measurable_kernelHat_parts σ σ₁ σ₂
  have he1 : Measurable (fun r ↦ Real.exp (charRoot1 σ σ₁ σ₂ r 1 1 * t)) :=
    Real.measurable_exp.comp (hr1.mul_const t)
  have he2 : Measurable (fun r ↦ Real.exp (charRoot2 σ σ₁ σ₂ r 1 1 * t)) :=
    Real.measurable_exp.comp (hr2.mul_const t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [kernelHat01_def]; exact (hd.mul hr1).mul he2
  · simp_rw [kernelHat02_def]; exact (hd.mul hr2).mul he1
  · simp_rw [kernelHat11_def]; exact hd.mul he1
  · simp_rw [kernelHat12_def]; exact hd.mul he2

private lemma measurable_real_comp_norm {n : ℕ} {f : ℝ → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (f ‖ξ‖ : ℂ)) volume :=
  (Complex.continuous_ofReal.measurable.comp
    (hf.comp continuous_norm.measurable)).aestronglyMeasurable

private lemma aestronglyMeasurable_sub_ofReal {n : ℕ} {f : ℝ → ℝ} (hf : Measurable f)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : AEStronglyMeasurable g volume)
    (G : ℝ → ℝ) (hG : ∀ r : ℝ, (G r : ℂ) = (f r : ℂ)) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((G ‖ξ‖ : ℝ) : ℂ) - g ξ) volume := by
  have hm : AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (G ‖ξ‖ : ℂ)) volume :=
    (measurable_real_comp_norm hf).congr (Filter.Eventually.of_forall fun ξ ↦ (hG ‖ξ‖).symm)
  exact (hm.sub hg).congr (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma lowFreq_two_rpow_combine {n : ℕ} (hn : 1 ≤ n) (σ σ₁ σ₂ s s' : ℝ) (hs' : 0 ≤ s')
    {c : ℝ} (β₁ α₁ β₂ α₂ : ℝ) {C₀ : ℝ} (hc : 0 < c) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hα₁ : -(n : ℝ) / 2 < s + α₁) (hα₂ : -(n : ℝ) / 2 < s + α₂) (hC₀ : 0 < C₀)
    (M : ℝ → ℝ → ℝ)
    (hM_meas : ∀ t : ℝ, AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (M t ‖ξ‖ : ℂ)) volume)
    (hM_bd : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      |M t r| ≤ C₀ * (Real.exp (-c * r ^ β₁ * t) * r ^ α₁ +
        Real.exp (-c * r ^ β₂ * t) * r ^ α₂))
    (γ : ℝ)
    (he₁ : -(n : ℝ) / (2 * β₁) - (s + α₁) / β₁ ≤ -γ)
    (he₂ : -(n : ℝ) / (2 * β₂) - (s + α₂) / β₂ ≤ -γ) :
    ∃ C > 0, ∀ (u : H^{s'}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs' u).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion hs' u).toLp : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (M t ‖ξ‖ : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion hs' u).toLp : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
          C * (1 + t) ^ (-γ) * (‖u‖ + ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp :
            EuclideanSpace ℝ (Fin n) → ℂ) x‖) := by
  obtain ⟨B, hB, hbd⟩ := eLpNorm_lowFreq_two_rpow_exp_mul_fourier hn σ σ₁ σ₂ s
    β₁ α₁ β₂ α₂ hc hβ₁ hβ₂ hα₁ hα₂ hC₀ M hM_meas hM_bd
  refine ⟨2 * B, by positivity, fun u hi t ht ↦ ?_⟩
  obtain ⟨hm, hle⟩ := hbd (BesselPotentialSpace.inclusion hs' u).toLp hi t ht
  have hp1 : (1 + t) ^ (-(n : ℝ) / (2 * β₁) - (s + α₁) / β₁) ≤ (1 + t) ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) he₁
  have hp2 : (1 + t) ^ (-(n : ℝ) / (2 * β₂) - (s + α₂) / β₂) ≤ (1 + t) ^ (-γ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) he₂
  have hsum_pow : (1 + t) ^ (-(n : ℝ) / (2 * β₁) - (s + α₁) / β₁) +
      (1 + t) ^ (-(n : ℝ) / (2 * β₂) - (s + α₂) / β₂) ≤ 2 * (1 + t) ^ (-γ) := by linarith
  have hint_le : ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖ ≤
      ‖u‖ + ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) x‖ := by linarith [norm_nonneg u]
  have hint_nn : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hp_nn : 0 ≤ (1 + t) ^ (-γ) := Real.rpow_nonneg (by linarith) _
  refine ⟨hm, hle.trans ?_⟩
  calc B * ((1 + t) ^ (-(n : ℝ) / (2 * β₁) - (s + α₁) / β₁) +
          (1 + t) ^ (-(n : ℝ) / (2 * β₂) - (s + α₂) / β₂)) *
          ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp :
            EuclideanSpace ℝ (Fin n) → ℂ) x‖
      ≤ B * (2 * (1 + t) ^ (-γ)) * (‖u‖ +
          ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp :
            EuclideanSpace ℝ (Fin n) → ℂ) x‖) := by gcongr
    _ = 2 * B * (1 + t) ^ (-γ) * (‖u‖ +
          ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp :
            EuclideanSpace ℝ (Fin n) → ℂ) x‖) := by ring

private lemma residual_memLp_and_bound {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hs : 0 ≤ s) (γ : ℝ) {P₀ P₁ : ℝ → ℝ → ℝ}
    (hP₀_meas : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (P₀ t ‖ξ‖ : ℂ)) volume)
    (hP₀_hi : ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |P₀ t r| ≤ C * Real.exp (-c * t))
    (hP₁_meas : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      (P₁ t ‖ξ‖ : ℂ)) volume)
    (hP₁_hi : ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ s * |P₁ t r| ≤ C * Real.exp (-c * t))
    (hlow₀ : ∃ C > 0, ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * ((targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ - P₀ t ‖ξ‖ : ℝ) : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * ((targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ - P₀ t ‖ξ‖ : ℝ) : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
          C * (1 + t) ^ (-γ) * (‖u₀‖ + ∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
            EuclideanSpace ℝ (Fin n) → ℂ) x‖))
    (hlow₁ : ∃ C > 0, ∀ (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * ((targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ - P₁ t ‖ξ‖ : ℝ) : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
              Lp ℂ 2 volume) ξ) * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * ((targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ - P₁ t ‖ξ‖ : ℝ) : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
              Lp ℂ 2 volume) ξ) * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
          C * (1 + t) ^ (-γ) * (‖u₁‖ +
            ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
              EuclideanSpace ℝ (Fin n) → ℂ) x‖)) :
    ∃ C > 0, ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
            (P₀ t ‖ξ‖ : ℂ) * ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
              Lp ℂ 2 volume) ξ) -
            (P₁ t ‖ξ‖ : ℂ) * ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0)
              u₁).toLp : Lp ℂ 2 volume) ξ))) 2 volume ∧
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
            (P₀ t ‖ξ‖ : ℂ) * ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
              Lp ℂ 2 volume) ξ) -
            (P₁ t ‖ξ‖ : ℂ) * ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0)
              u₁).toLp : Lp ℂ 2 volume) ξ))) 2 volume).toReal ≤
          C * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨C₀, hC₀, hl₀⟩ := hlow₀
  obtain ⟨C₁, hC₁, hl₁⟩ := hlow₁
  obtain ⟨CH, hCH, hhi⟩ :=
    eLpNorm_highFreq_residual_le hn hσ hσ₁ hσ₁' hσ₂ hσ₂' hs γ hP₀_meas hP₀_hi hP₁_meas hP₁_hi
  refine ⟨C₀ + C₁ + CH, by positivity, fun u₀ u₁ hi₀ hi₁ t ht ↦ ?_⟩
  let fu₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp
  let fu₁ : Lp ℂ 2 (volume : Measure E) :=
    𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp
  let res : E → ℂ := fun ξ ↦
    ((‖ξ‖ ^ s : ℝ) : ℂ) * (solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ -
      (P₀ t ‖ξ‖ : ℂ) * fu₀ ξ - (P₁ t ‖ξ‖ : ℂ) * fu₁ ξ)
  let t0 : E → ℂ := fun ξ ↦
    ((‖ξ‖ ^ s : ℝ) : ℂ) * ((targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ - P₀ t ‖ξ‖ : ℝ) : ℂ) *
      fu₀ ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)
  let t1 : E → ℂ := fun ξ ↦
    ((‖ξ‖ ^ s : ℝ) : ℂ) * ((targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ - P₁ t ‖ξ‖ : ℝ) : ℂ) *
      fu₁ ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)
  obtain ⟨hm0, hb0⟩ := hl₀ u₀ hi₀ t ht
  obtain ⟨hm1, hb1⟩ := hl₁ u₁ hi₁ t ht
  obtain ⟨hmH, hbH⟩ := hhi u₀ u₁ t ht
  have hlow_eq : (fun ξ : E ↦ res ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) = t0 + t1 := by
    funext ξ
    simp only [res, t0, t1, Pi.add_apply, solFourier_def, Complex.ofReal_sub]
    ring
  have hm_low : MemLp (fun ξ : E ↦ res ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume := by
    rw [hlow_eq]
    exact hm0.add hm1
  obtain ⟨hm_tot, htot_le⟩ := cutoff_split_memLp_and_eLpNorm_le σ σ₁ σ₂ hm_low hmH
  refine ⟨hm_tot, ?_⟩
  have h0_le : ‖u₀‖ + ∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp : E → ℂ) x‖ ≤
      dataNorm σ₂ hs u₀ u₁ := by
    rw [dataNorm_def]
    have h1 : 0 ≤ ‖u₁‖ := norm_nonneg u₁
    have h2 : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        E → ℂ) x‖ := integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  have h1_le : ‖u₁‖ + ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0)
      u₁).toLp : E → ℂ) x‖ ≤ dataNorm σ₂ hs u₀ u₁ := by
    rw [dataNorm_def]
    have h0 : 0 ≤ ‖u₀‖ := norm_nonneg u₀
    have h2 : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp : E → ℂ) x‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    linarith
  have hpow_nn : 0 ≤ (1 + t) ^ (-γ) := Real.rpow_nonneg (by linarith) _
  have h_low_le : (eLpNorm (fun ξ : E ↦ res ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
      (C₀ + C₁) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by
    rw [hlow_eq]
    calc (eLpNorm (t0 + t1) 2 volume).toReal
        ≤ (eLpNorm t0 2 volume).toReal + (eLpNorm t1 2 volume).toReal :=
          eLpNorm_add_toReal_le hm0 hm1
      _ ≤ C₀ * (1 + t) ^ (-γ) * (‖u₀‖ + ∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
            E → ℂ) x‖) +
          C₁ * (1 + t) ^ (-γ) * (‖u₁‖ +
            ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
              E → ℂ) x‖) := add_le_add hb0 hb1
      _ ≤ C₀ * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ +
          C₁ * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by gcongr
      _ = (C₀ + C₁) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by ring
  calc (eLpNorm res 2 volume).toReal
      ≤ (eLpNorm (fun ξ : E ↦ res ξ * (cutoffLow σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal +
          (eLpNorm (fun ξ : E ↦ res ξ * (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal :=
        htot_le
    _ ≤ (C₀ + C₁) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ +
          CH * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := add_le_add h_low_le hbH
    _ = (C₀ + C₁ + CH) * (1 + t) ^ (-γ) * dataNorm σ₂ hs u₀ u₁ := by ring

private lemma errorFourierA_memLp_and_bound {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (k : ℕ) :
    ∃ C > 0, ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume ∧
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
            (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) * dataNorm σ₂ hs u₀ u₁ := by
  have hn1 : 1 ≤ n := by
    by_contra hlt; push Not at hlt
    have hn0 : n = 0 := by omega
    subst hn0; norm_num at hn; linarith
  let E := EuclideanSpace ℝ (Fin n)
  let δ := deltaExp σ σ₁ σ₂
  have hδ : 0 < δ := deltaExp_pos hσ₁' hσ₂
  let γ : ℝ := (n : ℝ) / (4 * (σ - σ₁)) + s / (2 * (σ - σ₁)) - σ₁ / (σ - σ₁) +
    (k : ℝ) * (δ / (σ - σ₁))
  have hγ_neg : -γ = -(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
      (k : ℝ) * (δ / (σ - σ₁)) := by dsimp [γ]; ring
  have hkδ_nn : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
  have hnum_pos : 0 < (n : ℝ) / 4 + s / 2 - σ₁ + (k : ℝ) * δ := by linarith
  have hσ_sub_pos : 0 < σ - σ₁ := by linarith
  have h2σ_sub_ne : 2 * (σ - σ₁) ≠ 0 := by linarith
  have hinv_le : (σ - σ₁)⁻¹ ≤ σ₁⁻¹ := inv_anti₀ hσ₁ (by linarith)
  obtain ⟨c₀, hc₀, C₀, hC₀, hk0_low⟩ :=
    targetKernelHat0_sub_profileA0_low hσ₁.le hσ₁' hσ₂ hσ₂' k
  obtain ⟨c₁, hc₁, C₁, hC₁, hk1_low⟩ :=
    targetKernelHat1_sub_profileA1_low hσ₁.le hσ₁' hσ₂ hσ₂' k
  have hm_A0 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      (asympProfileA0 σ σ₁ σ₂ k t ‖ξ‖ : ℂ)) volume :=
    fun t ↦ aestronglyMeasurable_asympProfileA0 hn1 hσ₁.le hσ₁' hσ₂ hσ₂' k t
  have hm_A1 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      (asympProfileA1 σ σ₁ σ₂ k t ‖ξ‖ : ℂ)) volume :=
    fun t ↦ aestronglyMeasurable_asympProfileA1 hn1 hσ₁.le hσ₁' hσ₂ hσ₂' k t
  have hm_M0 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      ((targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ - asympProfileA0 σ σ₁ σ₂ k t ‖ξ‖ : ℝ) : ℂ)) volume :=
    fun t ↦ (aestronglyMeasurable_sub_ofReal (measurable_targetKernelHat0 σ σ₁ σ₂ t) (hm_A0 t)
      _ (fun _ ↦ rfl)).congr (Filter.Eventually.of_forall fun _ ↦ (Complex.ofReal_sub _ _).symm)
  have hm_M1 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      ((targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ - asympProfileA1 σ σ₁ σ₂ k t ‖ξ‖ : ℝ) : ℂ)) volume :=
    fun t ↦ (aestronglyMeasurable_sub_ofReal (measurable_targetKernelHat1 σ σ₁ σ₂ t) (hm_A1 t)
      _ (fun _ ↦ rfl)).congr (Filter.Eventually.of_forall fun _ ↦ (Complex.ofReal_sub _ _).symm)
  have h0_e1 : -(n : ℝ) / (2 * (2 * σ₁)) -
      (s + (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * δ)) / (2 * σ₁) ≤ -γ := by
    have hm1 : ((n : ℝ) / 4 + s / 2 + (k : ℝ) * δ) * (σ - σ₁)⁻¹ ≤
        ((n : ℝ) / 4 + s / 2 + (k : ℝ) * δ) * σ₁⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_le (by linarith)
    have hsub_nn : 0 ≤ (σ - 2 * σ₁) / σ₁ := div_nonneg (by linarith) hσ₁.le
    have hpos_nn : 0 ≤ σ₁ / (σ - σ₁) := div_nonneg hσ₁.le hσ_sub_pos.le
    have hlhs : -(n : ℝ) / (2 * (2 * σ₁)) -
        (s + (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * δ)) / (2 * σ₁) =
        -((n : ℝ) / 4 + s / 2 + (k : ℝ) * δ) * σ₁⁻¹ - (σ - 2 * σ₁) / σ₁ := by
      field_simp [hσ₁.ne']; ring
    have hrhs : -γ = -((n : ℝ) / 4 + s / 2 + (k : ℝ) * δ) * (σ - σ₁)⁻¹ + σ₁ / (σ - σ₁) := by
      dsimp [γ]; field_simp [hσ_sub_pos.ne']; ring
    linarith
  have h0_e2 : -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
      (s + 2 * (k : ℝ) * δ) / (2 * (σ - σ₁)) ≤ -γ := by
    have hpos_nn : 0 ≤ σ₁ / (σ - σ₁) := div_nonneg hσ₁.le hσ_sub_pos.le
    have hdiff : -γ - (-(n : ℝ) / (2 * (2 * (σ - σ₁))) -
        (s + 2 * (k : ℝ) * δ) / (2 * (σ - σ₁))) = σ₁ / (σ - σ₁) := by
      dsimp [γ]; field_simp [h2σ_sub_ne, hσ_sub_pos.ne']; ring
    linarith
  have h1_e1 : -(n : ℝ) / (2 * (2 * (σ - σ₁))) -
      (s + (-2 * σ₁ + 2 * (k : ℝ) * δ)) / (2 * (σ - σ₁)) ≤ -γ := by
    dsimp [γ]; field_simp [h2σ_sub_ne, hσ_sub_pos.ne']; ring_nf; rfl
  have h1_e2 : -(n : ℝ) / (2 * (2 * σ₁)) -
      (s + (-2 * σ₁ + 2 * (k : ℝ) * δ)) / (2 * σ₁) ≤ -γ := by
    have hm1 : ((n : ℝ) / 4 + s / 2 - σ₁ + (k : ℝ) * δ) * (σ - σ₁)⁻¹ ≤
        ((n : ℝ) / 4 + s / 2 - σ₁ + (k : ℝ) * δ) * σ₁⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_le hnum_pos.le
    have hlhs : -(n : ℝ) / (2 * (2 * σ₁)) -
        (s + (-2 * σ₁ + 2 * (k : ℝ) * δ)) / (2 * σ₁) =
        -((n : ℝ) / 4 + s / 2 - σ₁ + (k : ℝ) * δ) * σ₁⁻¹ := by
      field_simp [hσ₁.ne']; ring
    have hrhs : -γ = -((n : ℝ) / 4 + s / 2 - σ₁ + (k : ℝ) * δ) * (σ - σ₁)⁻¹ := by
      dsimp [γ]; field_simp [hσ_sub_pos.ne']
    linarith
  have hlow0 := lowFreq_two_rpow_combine hn1 σ σ₁ σ₂ s s hs
    (2 * σ₁) (2 * (σ - 2 * σ₁) + 2 * (k : ℝ) * δ) (2 * (σ - σ₁)) (2 * (k : ℝ) * δ)
    hc₀ (by linarith) (by linarith) (by linarith) (by linarith) hC₀
    (fun t r ↦ targetKernelHat0 σ σ₁ σ₂ t r - asympProfileA0 σ σ₁ σ₂ k t r)
    hm_M0 hk0_low γ h0_e1 h0_e2
  have hlow1 := lowFreq_two_rpow_combine hn1 σ σ₁ σ₂ s (max (s - 2 * σ₂) 0)
    (le_max_right (s - 2 * σ₂) 0)
    (2 * (σ - σ₁)) (-2 * σ₁ + 2 * (k : ℝ) * δ) (2 * σ₁) (-2 * σ₁ + 2 * (k : ℝ) * δ)
    hc₁ (by linarith) (by linarith) (by linarith) (by linarith) hC₁
    (fun t r ↦ targetKernelHat1 σ σ₁ σ₂ t r - asympProfileA1 σ σ₁ σ₂ k t r)
    hm_M1 hk1_low γ h1_e1 h1_e2
  obtain ⟨C, hC, hbd⟩ := residual_memLp_and_bound hn1 hσ hσ₁.le hσ₁' hσ₂ hσ₂' hs γ
    hm_A0 (lemma2_6_A0 hσ₁ hσ₁' hσ₂ hσ₂' s k)
    hm_A1 (lemma2_6_A1 hσ₁ hσ₁' hσ₂ hσ₂' s k) hlow0 hlow1
  refine ⟨C, hC, fun u₀ u₁ hi₀ hi₁ t ht ↦ ?_⟩
  simpa only [funext (errorFourierA_def σ σ₁ σ₂ k hs u₀ u₁ t), hγ_neg] using
    hbd u₀ u₁ hi₀ hi₁ t ht

/-- Square-integrability ($L^2$ membership) of the weighted Fourier-space asymptotic residual
`errorFourierA` for $\sigma_1 > 0$, $n > 4\sigma_1$, and $t \ge 1$. -/
theorem memLp_errorFourierA {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (k : ℕ)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    MemLp (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume :=
  let ⟨_, _, h⟩ := errorFourierA_memLp_and_bound hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k
  (h u₀ u₁ hi₀ hi₁ t ht).1

/-- Upper $L^2$-asymptotic expansion estimate (`UpperEs2.1`) for $\sigma_1 > 0$ and $n > 4\sigma_1$:
there exists a uniform constant $C > 0$ independent of $u_0, u_1, t$ such that the weighted residual
$L^2$ norm of `errorFourierA` is bounded by
$C (1 + t)^{-n/(4(\sigma - \sigma_1)) - s/(2(\sigma - \sigma_1)) + \sigma_1/(\sigma - \sigma_1) -
k\delta/(\sigma - \sigma_1)} \|(u_0, u_1)\|_{\mathcal{D}_s}$ for all $t \ge 1$. -/
theorem theorem2_1_upper {n : ℕ} {σ σ₁ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 < σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hn : 4 * σ₁ < (n : ℝ)) (hs : 0 ≤ s) (k : ℕ) :
    ∃ C > 0, ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        (eLpNorm (errorFourierA σ σ₁ σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C * (1 + t) ^ (-(n : ℝ) / (4 * (σ - σ₁)) - s / (2 * (σ - σ₁)) + σ₁ / (σ - σ₁) -
            (k : ℝ) * (deltaExp σ σ₁ σ₂ / (σ - σ₁))) * dataNorm σ₂ hs u₀ u₁ := by
  obtain ⟨C, hC, h⟩ := errorFourierA_memLp_and_bound hσ hσ₁ hσ₁' hσ₂ hσ₂' hn hs k
  exact ⟨C, hC, fun u₀ u₁ hi₀ hi₁ t ht ↦ (h u₀ u₁ hi₀ hi₁ t ht).2⟩

/-! ### Theorem 2.2 Upper Estimate (`UpperEs2.2`, $\sigma_1 = 0$) -/

private lemma lowFreq_sigma1_zero_split_le {n : ℕ} (hn : 1 ≤ n)
    {σ σ₂ s s' : ℝ} (hσ : 1 ≤ σ) (hσ₂ : 0 ≤ σ₂) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (k : ℕ) {c_e C₀_e c_p C₀_p : ℝ} (hc_e : 0 < c_e) (hC₀_e : 0 < C₀_e)
    (hc_p : 0 < c_p) (hC₀_p : 0 < C₀_p)
    (K_tot K_exp K_poly : ℝ → ℝ → ℝ)
    (h_meas_exp : ∀ t : ℝ, AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (K_exp t ‖ξ‖ : ℂ)) volume)
    (h_meas_poly : ∀ t : ℝ, AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (K_poly t ‖ξ‖ : ℂ)) volume)
    (h_eq : ∀ t r : ℝ, 0 < r → r ≤ epsStar σ 0 σ₂ → K_tot t r = K_exp t r + K_poly t r)
    (h_bd_exp : ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, 0 ≤ r → r ≤ epsStar σ 0 σ₂ →
      |K_exp t r| ≤ C₀_e * Real.exp (-c_e * t))
    (h_bd_poly : ∀ r ∈ Set.Ioc 0 (epsStar σ 0 σ₂), ∀ t : ℝ, 0 ≤ t →
      |K_poly t r| ≤ C₀_p * Real.exp (-c_p * r ^ (2 * σ) * t) * r ^ (2 * (k : ℝ) * σ₂)) :
    ∃ C > 0, ∀ (u : H^{s'}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs' u).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (K_tot t ‖ξ‖ : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion hs' u).toLp : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
        (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
          ((‖ξ‖ ^ s : ℝ) : ℂ) * (K_tot t ‖ξ‖ : ℂ) *
            ((𝓕 (BesselPotentialSpace.inclusion hs' u).toLp : Lp ℂ 2 volume) ξ) *
            (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
          C * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) *
            (‖u‖ + ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp :
              EuclideanSpace ℝ (Fin n) → ℂ) x‖) := by
  let E := EuclideanSpace ℝ (Fin n)
  let γ : ℝ := (n : ℝ) / (4 * σ) + s / (2 * σ) + (k : ℝ) * (σ₂ / σ)
  have hγ_neg : -γ = -(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ) := by
    dsimp [γ]; ring
  have hkσ₂_nn : 0 ≤ 2 * (k : ℝ) * σ₂ := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  have hα_neg : -(n : ℝ) / 2 < s + 2 * (k : ℝ) * σ₂ := by linarith
  obtain ⟨E_e, hEe, hEe_le⟩ := exp_neg_le_rpow_neg hc_e γ
  obtain ⟨C_p, hCp, hbd_p⟩ := eLpNorm_lowFreq_one_rpow_exp_mul_fourier hn σ 0 σ₂ s
    (β := 2 * σ) (α := 2 * (k : ℝ) * σ₂) hc_p (by linarith) hα_neg hC₀_p
    K_poly h_meas_poly h_bd_poly
  have hexp_eq : -(n : ℝ) / (2 * (2 * σ)) - (s + 2 * (k : ℝ) * σ₂) / (2 * σ) = -γ := by
    dsimp [γ]; ring
  refine ⟨C₀_e * E_e + C_p, by positivity, fun u hi t ht ↦ ?_⟩
  let fu : Lp ℂ 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hs' u).toLp
  let f_e : E → ℂ := fun ξ ↦
    ((‖ξ‖ ^ s : ℝ) : ℂ) * (K_exp t ‖ξ‖ : ℂ) * fu ξ * (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)
  let f_p : E → ℂ := fun ξ ↦
    ((‖ξ‖ ^ s : ℝ) : ℂ) * (K_poly t ‖ξ‖ : ℂ) * fu ξ * (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)
  let f_t : E → ℂ := fun ξ ↦
    ((‖ξ‖ ^ s : ℝ) : ℂ) * (K_tot t ‖ξ‖ : ℂ) * fu ξ * (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)
  obtain ⟨hm_e, hle_e⟩ :=
    eLpNorm_lowFreq_exp_uniform_le σ 0 σ₂ hs hC₀_e K_exp h_meas_exp h_bd_exp hs' u t ht
  obtain ⟨hm_p, hle_p⟩ := hbd_p (BesselPotentialSpace.inclusion hs' u).toLp hi t ht
  have hae : f_t =ᵐ[volume] f_e + f_p := by
    filter_upwards [ae_ne_zero_u hn] with ξ hξ₀
    dsimp only [f_t, f_e, f_p, Pi.add_apply]
    by_cases hhi : epsStar σ 0 σ₂ ≤ ‖ξ‖
    · simp only [cutoffLow_eq_zero_of_ge σ 0 σ₂ hhi, Complex.ofReal_zero, mul_zero, add_zero]
    · push Not at hhi
      rw [h_eq t ‖ξ‖ (norm_pos_iff.mpr hξ₀) hhi.le, Complex.ofReal_add]
      ring
  refine ⟨(hm_e.add hm_p).ae_eq hae.symm, ?_⟩
  rw [eLpNorm_congr_ae hae, ← hγ_neg]
  have hp_nn : 0 ≤ (1 + t) ^ (-γ) := Real.rpow_nonneg (by linarith) _
  have hu_nn : 0 ≤ ‖u‖ := norm_nonneg u
  have hi_nn : 0 ≤ ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp : E → ℂ) x‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have h1 : (eLpNorm f_e 2 volume).toReal ≤
      (C₀_e * E_e) * (1 + t) ^ (-γ) * (‖u‖ +
        ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp : E → ℂ) x‖) := by
    calc (eLpNorm f_e 2 volume).toReal ≤ C₀_e * Real.exp (-c_e * t) * ‖u‖ := hle_e
      _ ≤ C₀_e * (E_e * (1 + t) ^ (-γ)) * (‖u‖ +
            ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp : E → ℂ) x‖) := by
          gcongr
          · exact hEe_le t ht
          · linarith
      _ = (C₀_e * E_e) * (1 + t) ^ (-γ) * (‖u‖ +
            ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp : E → ℂ) x‖) := by ring
  have h2 : (eLpNorm f_p 2 volume).toReal ≤
      C_p * (1 + t) ^ (-γ) * (‖u‖ +
        ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp : E → ℂ) x‖) := by
    rw [hexp_eq] at hle_p
    calc (eLpNorm f_p 2 volume).toReal
        ≤ C_p * (1 + t) ^ (-γ) *
            ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp : E → ℂ) x‖ := hle_p
      _ ≤ C_p * (1 + t) ^ (-γ) * (‖u‖ +
            ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp : E → ℂ) x‖) := by
          gcongr; linarith
  calc (eLpNorm (f_e + f_p) 2 volume).toReal
      ≤ (eLpNorm f_e 2 volume).toReal + (eLpNorm f_p 2 volume).toReal :=
        eLpNorm_add_toReal_le hm_e hm_p
    _ ≤ (C₀_e * E_e + C_p) * (1 + t) ^ (-γ) * (‖u‖ +
          ∫ x, ‖((BesselPotentialSpace.inclusion hs' u).toLp : E → ℂ) x‖) := by linarith

private lemma errorFourierB_memLp_and_bound {n : ℕ} (hn : 1 ≤ n) {σ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (hs : 0 ≤ s) (k : ℕ) :
    ∃ C > 0, ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume ∧
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) *
            dataNorm σ₂ hs u₀ u₁ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hσ₀' : (0 : ℝ) < σ / 2 := by linarith
  have hσ₂_nn : 0 ≤ σ₂ := by linarith
  have hδ : deltaExp σ 0 σ₂ = σ₂ := by rw [deltaExp_def]; simp [hσ₂']
  let γ : ℝ := (n : ℝ) / (4 * σ) + s / (2 * σ) + (k : ℝ) * (σ₂ / σ)
  have hγ_neg : -γ = -(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ) := by
    dsimp [γ]; ring
  obtain ⟨c01, hc01, C01, hC01, hk01⟩ := kernelHat01_sigma1_zero_low_bound hσ hσ₂
  obtain ⟨c12, hc12, C12, hC12, hk12⟩ := kernelHat12_sigma1_zero_low_bound hσ hσ₂
  obtain ⟨c02, hc02, C02, hC02, hk02⟩ :=
    kernelHat02_neg_sub_profileB0_low (le_refl 0) hσ₀' hσ₂ hσ₂' k
  obtain ⟨c11, hc11, C11, hC11, hk11⟩ :=
    kernelHat11_sub_profileB1_low (le_refl 0) hσ₀' hσ₂ hσ₂' k
  have hk02' : ∀ r ∈ Set.Ioc 0 (epsStar σ 0 σ₂), ∀ t : ℝ, 0 ≤ t →
      |-kernelHat02 σ 0 σ₂ t r 1 1 - asympProfileB0 σ 0 σ₂ k t r| ≤
        C02 * Real.exp (-c02 * r ^ (2 * σ) * t) * r ^ (2 * (k : ℝ) * σ₂) := by
    simpa only [sub_zero, hδ] using hk02
  have hk11' : ∀ r ∈ Set.Ioc 0 (epsStar σ 0 σ₂), ∀ t : ℝ, 0 ≤ t →
      |kernelHat11 σ 0 σ₂ t r 1 1 - asympProfileB1 σ 0 σ₂ k t r| ≤
        C11 * Real.exp (-c11 * r ^ (2 * σ) * t) * r ^ (2 * (k : ℝ) * σ₂) := by
    simpa only [sub_zero, mul_zero, neg_zero, zero_add, hδ] using hk11
  have hm_B0 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      (asympProfileB0 σ 0 σ₂ k t ‖ξ‖ : ℂ)) volume :=
    fun t ↦ aestronglyMeasurable_asympProfileB0 hn le_rfl hσ₀' hσ₂ hσ₂' k t
  have hm_B1 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      (asympProfileB1 σ 0 σ₂ k t ‖ξ‖ : ℂ)) volume :=
    fun t ↦ aestronglyMeasurable_asympProfileB1 hn le_rfl hσ₀' hσ₂ hσ₂' k t
  have hm_neg_k02_B0 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      ((-kernelHat02 σ 0 σ₂ t ‖ξ‖ 1 1 - asympProfileB0 σ 0 σ₂ k t ‖ξ‖ : ℝ) : ℂ)) volume :=
    fun t ↦ (aestronglyMeasurable_sub_ofReal
      (measurable_neg.comp (measurable_kernelHat_all σ 0 σ₂ t).2.1) (hm_B0 t)
      _ (fun _ ↦ rfl)).congr
      (Filter.Eventually.of_forall fun _ ↦ (Complex.ofReal_sub _ _).symm)
  have hm_neg_k12 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      ((-kernelHat12 σ 0 σ₂ t ‖ξ‖ 1 1 : ℝ) : ℂ)) volume :=
    fun t ↦ (measurable_real_comp_norm (measurable_kernelHat_all σ 0 σ₂ t).2.2.2).neg.congr
      (Filter.Eventually.of_forall fun _ ↦ (Complex.ofReal_neg _).symm)
  have hm_k11_B1 : ∀ t : ℝ, AEStronglyMeasurable (fun ξ : E ↦
      ((kernelHat11 σ 0 σ₂ t ‖ξ‖ 1 1 - asympProfileB1 σ 0 σ₂ k t ‖ξ‖ : ℝ) : ℂ)) volume :=
    fun t ↦ (aestronglyMeasurable_sub_ofReal (measurable_kernelHat_all σ 0 σ₂ t).2.2.1 (hm_B1 t)
      _ (fun _ ↦ rfl)).congr (Filter.Eventually.of_forall fun _ ↦ (Complex.ofReal_sub _ _).symm)
  have hlow0 := lowFreq_sigma1_zero_split_le hn hσ hσ₂_nn hs hs k hc01 hC01 hc02 hC02
    (fun t r ↦ targetKernelHat0 σ 0 σ₂ t r - asympProfileB0 σ 0 σ₂ k t r)
    (fun t r ↦ kernelHat01 σ 0 σ₂ t r 1 1)
    (fun t r ↦ -kernelHat02 σ 0 σ₂ t r 1 1 - asympProfileB0 σ 0 σ₂ k t r)
    (fun t ↦ measurable_real_comp_norm (measurable_kernelHat_all σ 0 σ₂ t).1)
    hm_neg_k02_B0
    (fun t r hr0 hr ↦ by
      rw [targetKernelHat0_eq_sub_of_charDisc_pos hr0 (charDisc_pos_on_low hσ₀' hr0 hr)]
      ring)
    hk01 hk02'
  have hlow1 := lowFreq_sigma1_zero_split_le hn hσ hσ₂_nn hs (le_max_right (s - 2 * σ₂) 0) k
    hc12 hC12 hc11 hC11
    (fun t r ↦ targetKernelHat1 σ 0 σ₂ t r - asympProfileB1 σ 0 σ₂ k t r)
    (fun t r ↦ -kernelHat12 σ 0 σ₂ t r 1 1)
    (fun t r ↦ kernelHat11 σ 0 σ₂ t r 1 1 - asympProfileB1 σ 0 σ₂ k t r)
    hm_neg_k12 hm_k11_B1
    (fun t r hr0 hr ↦ by
      rw [targetKernelHat1_eq_sub_of_charDisc_pos hr0 (charDisc_pos_on_low hσ₀' hr0 hr)]
      ring)
    (fun t ht r hr0 hr ↦ by simpa only [abs_neg] using hk12 t ht r hr0 hr) hk11'
  have hlow0' : ∃ C > 0, ∀ (u₀ : H^{s}(E)),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp : E → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((targetKernelHat0 σ 0 σ₂ t ‖ξ‖ - asympProfileB0 σ 0 σ₂ k t ‖ξ‖ : ℝ) : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp : Lp ℂ 2 volume) ξ) *
          (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
        (eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((targetKernelHat0 σ 0 σ₂ t ‖ξ‖ - asympProfileB0 σ 0 σ₂ k t ‖ξ‖ : ℝ) : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp : Lp ℂ 2 volume) ξ) *
          (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
          C * (1 + t) ^ (-γ) * (‖u₀‖ + ∫ x, ‖((BesselPotentialSpace.inclusion hs u₀).toLp :
            E → ℂ) x‖) := by
    simpa only [hγ_neg] using hlow0
  have hlow1' : ∃ C > 0, ∀ (u₁ : H^{max (s - 2 * σ₂) 0}(E)),
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        E → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        MemLp (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((targetKernelHat1 σ 0 σ₂ t ‖ξ‖ - asympProfileB1 σ 0 σ₂ k t ‖ξ‖ : ℝ) : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
            Lp ℂ 2 volume) ξ) * (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)) 2 volume ∧
        (eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((targetKernelHat1 σ 0 σ₂ t ‖ξ‖ - asympProfileB1 σ 0 σ₂ k t ‖ξ‖ : ℝ) : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
            Lp ℂ 2 volume) ξ) * (cutoffLow σ 0 σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
          C * (1 + t) ^ (-γ) * (‖u₁‖ +
            ∫ x, ‖((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
              E → ℂ) x‖) := by
    simpa only [hγ_neg] using hlow1
  obtain ⟨C, hC, hbd⟩ := residual_memLp_and_bound hn hσ le_rfl hσ₀' hσ₂ hσ₂' hs γ
    hm_B0 (lemma2_6_B0 le_rfl hσ₀' hσ₂ hσ₂' s k)
    hm_B1 (lemma2_6_B1 le_rfl hσ₀' hσ₂ hσ₂' s k) hlow0' hlow1'
  refine ⟨C, hC, fun u₀ u₁ hi₀ hi₁ t ht ↦ ?_⟩
  simpa only [funext (errorFourierB_def σ 0 σ₂ k hs u₀ u₁ t), hγ_neg] using
    hbd u₀ u₁ hi₀ hi₁ t ht

/-- Square-integrability ($L^2$ membership) of the weighted Fourier-space asymptotic residual
`errorFourierB` for $\sigma_1 = 0$, $n \ge 1$, and $t \ge 1$. -/
theorem memLp_errorFourierB {n : ℕ} (hn : 1 ≤ n) {σ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (hs : 0 ≤ s) (k : ℕ)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    (hi₀ : Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    (hi₁ : Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      EuclideanSpace ℝ (Fin n) → ℂ) volume)
    {t : ℝ} (ht : 1 ≤ t) :
    MemLp (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume :=
  let ⟨_, _, h⟩ := errorFourierB_memLp_and_bound hn hσ hσ₂ hσ₂' hs k
  (h u₀ u₁ hi₀ hi₁ t ht).1

/-- Upper $L^2$-asymptotic expansion estimate (`UpperEs2.2`) for $\sigma_1 = 0$ and $n \ge 1$:
there exists a uniform constant $C > 0$ independent of $u_0, u_1, t$ such that the weighted residual
$L^2$ norm of `errorFourierB` is bounded by
$C (1 + t)^{-n/(4\sigma) - s/(2\sigma) - k \sigma_2 / \sigma} \|(u_0, u_1)\|_{\mathcal{D}_s}$
for all $t \ge 1$. -/
theorem theorem2_2_upper {n : ℕ} (hn : 1 ≤ n) {σ σ₂ s : ℝ}
    (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (hs : 0 ≤ s) (k : ℕ) :
    ∃ C > 0, ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))),
      Integrable ((BesselPotentialSpace.inclusion hs u₀).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      Integrable ((BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        EuclideanSpace ℝ (Fin n) → ℂ) volume →
      ∀ t : ℝ, 1 ≤ t →
        (eLpNorm (errorFourierB σ 0 σ₂ k hs u₀ u₁ t) 2 volume).toReal ≤
          C * (1 + t) ^ (-(n : ℝ) / (4 * σ) - s / (2 * σ) - (k : ℝ) * (σ₂ / σ)) *
            dataNorm σ₂ hs u₀ u₁ := by
  obtain ⟨C, hC, h⟩ := errorFourierB_memLp_and_bound hn hσ hσ₂ hσ₂' hs k
  exact ⟨C, hC, fun u₀ u₁ hi₀ hi₁ t ht ↦ (h u₀ u₁ hi₀ hi₁ t ht).2⟩

end

end

end Papers.arxiv_2409_04287
