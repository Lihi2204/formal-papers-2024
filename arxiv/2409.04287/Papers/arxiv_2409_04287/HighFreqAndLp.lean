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

public import PaperLib.Analysis.Fourier.HausdorffYoungLp
public import Papers.arxiv_2409_04287.Defs

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Fourier–Bessel Bridges and High-Frequency Exponential Decay Estimates

This module establishes the Fourier-analytic norm bridges on Bessel potential spaces and the
exponential decay bounds for the fundamental solution multipliers of the doubly damped
$\sigma$-evolution Cauchy problem:

* `fourier_lp_eq_fourierIntegral_ae`, `norm_fourier_lp_ae_le_integral_norm`: identification of the
  unitary $L^2$ Fourier transform with the classical Fourier integral on $L^1(\mathbb{R}^n) \cap
  L^2(\mathbb{R}^n)$ and the almost-everywhere bound $\|\widehat{f}\|_{L^\infty} \le \|f\|_{L^1}$.
* `besselPotential_eLpNorm_one_add_norm_sq_rpow`, `memLp_rpow_mul_fourier`,
  `eLpNorm_rpow_mul_fourier_le_besselNorm`, `rpow_le_mul_rpow_besselWeight_max`: Plancherel weight
  identities and homogeneous-to-inhomogeneous frequency weight comparisons relating
  $\|\langle\xi\rangle^s \widehat{u}\|_{L^2}$ and $\||\xi|^s \widehat{u}\|_{L^2}$ to $\|u\|_{H^s}$.
* `targetKernelHat0_high_bound`, `rpow_mul_targetKernelHat1_high_bound`: uniform exponential decay
  of $\widehat{K_0}(t, r)$ and $r^{2\sigma_2} \widehat{K_1}(t, r)$ for $r \ge \varepsilon^* / 2$
  and $t \ge 1$ across overdamped, underdamped, critically damped, and large-frequency regimes.
* `kernelHat01_sigma1_zero_low_bound`, `kernelHat12_sigma1_zero_low_bound`: uniform exponential
  decay of $\widehat{K_0^1}(t, r, 1, 1)$ and $\widehat{K_1^2}(t, r, 1, 1)$ on $[0, \varepsilon^*]$
  when $\sigma_1 = 0$.
* `memLp_highFreq_solFourier`, `lemma2_5`: exponential $L^2$ decay of the weighted high-frequency
  solution $\||\xi|^s \widehat{u}(t, \xi) \chi_{\mathrm{H}}(|\xi|)\|_{L^2}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v1`), Section 3.3
(`lemma2.5`) and Section 3.4 (low-frequency exponential bounds when $\sigma_1 = 0$ in the proof
of `Linear_Asym_1`), formalized under standard Lean axioms.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open BesselPotentialSpace FourierTransform MeasureTheory TemperedDistribution
open scoped BesselPotentialSpace ENNReal NNReal SchwartzMap

/-! ### `L¹ ∩ L²` Fourier Bridge and Bessel Potential Norm Bridges -/

/-- On $L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$, the unitary $L^2$ Fourier transform agrees
almost everywhere with the classical Fourier integral. -/
theorem fourier_lp_eq_fourierIntegral_ae {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf₁ : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ)) :
    ((𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
  have hfp : MemLp (f : EuclideanSpace ℝ (Fin n) → ℂ) 2 volume := Lp.memLp f
  have h1 := fourierTransformLp_two_eq f
  have h2 := fourierTransformLp_eq_fourier_ae (p := 2) le_rfl hf₁ hfp
  rw [Lp.toLp_coeFn] at h2
  exact h1.symm.trans h2

/-- If $f \in L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$, then $\|\widehat{f}(\xi)\| \le \|f\|_{L^1}$
for almost every $\xi \in \mathbb{R}^n$. -/
theorem norm_fourier_lp_ae_le_integral_norm {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))}
    (hf₁ : Integrable (f : EuclideanSpace ℝ (Fin n) → ℂ)) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖((𝓕 f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
        EuclideanSpace ℝ (Fin n) → ℂ) ξ‖ ≤
        ∫ x, ‖(f : EuclideanSpace ℝ (Fin n) → ℂ) x‖ := by
  filter_upwards [fourier_lp_eq_fourierIntegral_ae hf₁] with ξ hξ
  rw [hξ]
  exact Real.norm_fourier_le_integral_norm (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ

/-- For $s \ge 0$ and $u \in H^s(\mathbb{R}^n)$, the weighted Fourier transform
$(1 + \|\xi\|^2)^{s/2} \widehat{u}(\xi)$ belongs to $L^2(\mathbb{R}^n)$ with $L^2$ norm equal to
$\|u\|_{H^s}$. -/
theorem besselPotential_eLpNorm_one_add_norm_sq_rpow {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      ((𝓕 (BesselPotentialSpace.inclusion hs u).toLp :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)) 2 volume ∧
    eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      ((𝓕 (BesselPotentialSpace.inclusion hs u).toLp :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)) 2 volume =
      ENNReal.ofReal ‖u‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let u₀ : H^{0}(E) := BesselPotentialSpace.inclusion hs u
  let w : E → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
  have hwg : w.HasTemperateGrowth := by fun_prop
  have hwc : Continuous w := by
    refine Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦ ?_)
    exact Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2))
  have hu₀_fourier :
      ((𝓕 u₀.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) = 𝓕 u.toDistr := by
    have h0 : smulLeftCLM ℂ (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((0 : ℝ) / 2) : ℝ) : ℂ))
        (𝓕 u₀.toDistr) = ((𝓕 u₀.toLp : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
      rw [← Lp.fourier_toTemperedDistribution_eq u₀.toLp, ← u₀.bessel_toDistr_eq_toLp,
        fourier_besselPotential_eq_smulLeftCLM_fourier_apply]
    have h1 : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((0 : ℝ) / 2) : ℝ) : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext x; simp
    rw [h1, smulLeftCLM_const, one_smul, BesselPotentialSpace.toDistr_inclusion] at h0
    exact h0.symm
  have hae : ((𝓕 u.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ w ξ * ((𝓕 u₀.toLp : Lp ℂ 2 (volume : Measure E)) ξ) := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq (𝓕 u.toLp) ?_ fun φ ↦ ?_
    · refine locallyIntegrable_iff.2 fun K hK ↦ ?_
      have hint_u₀ :
          IntegrableOn ((𝓕 u₀.toLp : Lp ℂ 2 (volume : Measure E)) : E → ℂ) K volume :=
        ((Lp.memLp (𝓕 u₀.toLp)).locallyIntegrable one_le_two).integrableOn_isCompact hK
      simpa only [smul_eq_mul] using hint_u₀.continuousOn_smul hwc.continuousOn hK
    · rw [← Lp.fourier_toTemperedDistribution_eq u.toLp, ← u.bessel_toDistr_eq_toLp,
        fourier_besselPotential_eq_smulLeftCLM_fourier_apply, ← hu₀_fourier,
        Lp.smulLeftCLM_toTemperedDistribution_apply hwg]
      simp only [w, smul_eq_mul]
  refine ⟨(Lp.memLp (𝓕 u.toLp)).ae_eq hae, ?_⟩
  rw [eLpNorm_congr_ae hae.symm, ← Lp.eNorm_def, ← ofReal_norm,
    BesselPotentialSpace.norm_fourier_toLp_eq]

private lemma rpow_le_one_add_sq_rpow_div_two {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r ^ s ≤ (1 + r ^ 2) ^ (s / 2) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [Real.zero_rpow (ne_of_gt hs_pos)]
      positivity
    · have h1 : r ^ s = (r ^ 2) ^ (s / 2) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (le_of_lt hr_pos)]
        congr 1; ring
      rw [h1]
      exact Real.rpow_le_rpow (sq_nonneg r) (by linarith) (by positivity)

/-- For $s \ge 0$ and $u \in H^s(\mathbb{R}^n)$, the homogeneous frequency-weighted Fourier
transform $\|\xi\|^s \widehat{u}(\xi)$ belongs to $L^2(\mathbb{R}^n)$. -/
theorem memLp_rpow_mul_fourier {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    MemLp (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
      ((𝓕 (BesselPotentialSpace.inclusion hs u).toLp :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let f₀ : Lp ℂ 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hs u).toLp
  have hmeas : Measurable (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const s)
  refine (besselPotential_eLpNorm_one_add_norm_sq_rpow hs u).1.of_le
    (hmeas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f₀))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) (s / 2))]
  exact mul_le_mul_of_nonneg_right (rpow_le_one_add_sq_rpow_div_two (norm_nonneg ξ) hs)
    (norm_nonneg _)

/-- For $s \ge 0$ and $u \in H^s(\mathbb{R}^n)$, the $L^2$ norm of $\|\xi\|^s \widehat{u}(\xi)$
is at most $\|u\|_{H^s}$. -/
theorem eLpNorm_rpow_mul_fourier_le_besselNorm {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : H^{s}(EuclideanSpace ℝ (Fin n))) :
    eLpNorm (fun ξ ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) *
      ((𝓕 (BesselPotentialSpace.inclusion hs u).toLp :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ξ)) 2 volume ≤
      ENNReal.ofReal ‖u‖ := by
  rw [← (besselPotential_eLpNorm_one_add_norm_sq_rpow hs u).2]
  refine eLpNorm_mono (memLp_rpow_mul_fourier hs u).aestronglyMeasurable fun ξ ↦ ?_
  simp only [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) (s / 2))]
  exact mul_le_mul_of_nonneg_right (rpow_le_one_add_sq_rpow_div_two (norm_nonneg ξ) hs)
    (norm_nonneg _)

/-- High-frequency comparison between $r^s$ and $r^{2\sigma_2} (1 + r^2)^{[s - 2\sigma_2]^+ / 2}$
on $[r_0, \infty)$ for any $r_0 > 0$. -/
theorem rpow_le_mul_rpow_besselWeight_max {r₀ s σ₂ : ℝ} (hr₀ : 0 < r₀) {r : ℝ} (hr : r₀ ≤ r) :
    r ^ s ≤ max 1 (r₀ ^ (s - 2 * σ₂)) * r ^ (2 * σ₂) *
      (1 + r ^ 2) ^ (max (s - 2 * σ₂) 0 / 2) := by
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr
  have hsplit : r ^ s = r ^ (s - 2 * σ₂) * r ^ (2 * σ₂) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  by_cases hdiff : 0 ≤ s - 2 * σ₂
  · rw [max_eq_left hdiff, hsplit]
    have h1 : r ^ (s - 2 * σ₂) ≤ (1 + r ^ 2) ^ ((s - 2 * σ₂) / 2) :=
      rpow_le_one_add_sq_rpow_div_two (le_of_lt hr_pos) hdiff
    have hC : 1 ≤ max 1 (r₀ ^ (s - 2 * σ₂)) := le_max_left _ _
    calc r ^ (s - 2 * σ₂) * r ^ (2 * σ₂)
        ≤ 1 * r ^ (2 * σ₂) * (1 + r ^ 2) ^ ((s - 2 * σ₂) / 2) := by
          nlinarith [Real.rpow_pos_of_pos hr_pos (2 * σ₂)]
      _ ≤ max 1 (r₀ ^ (s - 2 * σ₂)) * r ^ (2 * σ₂) * (1 + r ^ 2) ^ ((s - 2 * σ₂) / 2) := by
          gcongr
  · push Not at hdiff
    rw [max_eq_right (le_of_lt hdiff), zero_div, Real.rpow_zero, mul_one, hsplit]
    have h1 : r ^ (s - 2 * σ₂) ≤ r₀ ^ (s - 2 * σ₂) :=
      Real.rpow_le_rpow_of_nonpos hr₀ hr (le_of_lt hdiff)
    have h2 : r₀ ^ (s - 2 * σ₂) ≤ max 1 (r₀ ^ (s - 2 * σ₂)) := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (le_of_lt hr_pos) _)

/-! ### High-Frequency and $\sigma_1 = 0$ Low-Frequency Multiplier Bounds -/

private lemma exp_sub_exp_div_le {l₁ l₂ g t : ℝ} (hg : 0 < g) (hl : l₁ - l₂ = g) (ht : 0 ≤ t) :
    |(Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g| ≤ t * Real.exp (l₁ * t) := by
  have hl_le : l₂ ≤ l₁ := by linarith
  have hnonneg : 0 ≤ Real.exp (l₁ * t) - Real.exp (l₂ * t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl_le ht))
  have hexp_le : 1 - Real.exp ((l₂ - l₁) * t) ≤ g * t := by
    have h := Real.add_one_le_exp ((l₂ - l₁) * t)
    linarith [show (l₂ - l₁) * t = -(g * t) by rw [← hl]; ring]
  have hprod : Real.exp (l₁ * t) - Real.exp (l₂ * t) ≤ g * t * Real.exp (l₁ * t) := by
    have heq : Real.exp (l₁ * t) * (1 - Real.exp ((l₂ - l₁) * t)) =
        Real.exp (l₁ * t) - Real.exp (l₂ * t) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    nlinarith [Real.exp_pos (l₁ * t)]
  rw [abs_div, abs_of_nonneg hnonneg, abs_of_pos hg, div_le_iff₀ hg]
  linarith

private lemma mul_exp_neg_le_div_mul_exp_half {c t : ℝ} (hc : 0 < c) :
    t * Real.exp (-c * t) ≤ (2 / c) * Real.exp (-(c / 2) * t) := by
  have h1 : (c / 2) * t ≤ Real.exp ((c / 2) * t) := by
    linarith [Real.add_one_le_exp ((c / 2) * t)]
  have h2 : ((c / 2) * t) * Real.exp (-c * t) ≤ Real.exp (-(c / 2) * t) := by
    calc ((c / 2) * t) * Real.exp (-c * t)
        ≤ Real.exp ((c / 2) * t) * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(c / 2) * t) := by
          rw [← Real.exp_add]; congr 1; ring
  have hc2 : 0 < 2 / c := by positivity
  calc t * Real.exp (-c * t)
      = (2 / c) * (((c / 2) * t) * Real.exp (-c * t)) := by field_simp [ne_of_gt hc]
    _ ≤ (2 / c) * Real.exp (-(c / 2) * t) := mul_le_mul_of_nonneg_left h2 (le_of_lt hc2)

private lemma highFreq_large_regime {σ σ₁ σ₂ r : ℝ}
    (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (hr : 1 / epsStar σ σ₁ σ₂ ≤ r) :
    0 < charDisc σ σ₁ σ₂ r ∧
      dampSum σ₁ σ₂ r / 2 ≤ Real.sqrt (charDisc σ σ₁ σ₂ r) ∧
      Real.sqrt (charDisc σ σ₁ σ₂ r) < dampSum σ₁ σ₂ r ∧
      (-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 ≤ -1 / 2 ∧
      (-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2 ≤ -1 / 2 := by
  set ε := epsStar σ σ₁ σ₂
  have hε_pos : 0 < ε := epsStar_pos σ σ₁ σ₂
  have hε_le : ε ≤ 1 := epsStar_le_one σ σ₁ σ₂
  have hr_ge_one : 1 ≤ r := by
    have : 1 ≤ 1 / ε := one_le_one_div hε_pos hε_le
    exact this.trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge_one
  have hr_inv_le : r⁻¹ ≤ ε := by
    rw [inv_le_comm₀ hr_pos hε_pos]
    simpa only [one_div] using hr
  have hexp_pos : 0 < 2 * (2 * σ₂ - σ) := by linarith
  have hsmall : 4 * r ^ (2 * σ) ≤ (1 / 2) * (r ^ (2 * σ₂)) ^ 2 := by
    have hpow1 : (r⁻¹) ^ (2 * (2 * σ₂ - σ)) ≤ ε ^ (2 * (2 * σ₂ - σ)) :=
      Real.rpow_le_rpow (inv_nonneg.mpr (le_of_lt hr_pos)) hr_inv_le (le_of_lt hexp_pos)
    have hpow2 : 4 * (r⁻¹) ^ (2 * (2 * σ₂ - σ)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hpow1 (by norm_num)).trans (four_mul_epsStar_rpow_high_le hσ₂)
    have hrew : (r⁻¹) ^ (2 * (2 * σ₂ - σ)) * (r ^ (2 * σ₂)) ^ 2 = r ^ (2 * σ) := by
      rw [Real.inv_rpow (le_of_lt hr_pos), ← Real.rpow_natCast (r ^ (2 * σ₂)) 2,
        ← Real.rpow_mul (le_of_lt hr_pos), inv_mul_eq_div,
        ← Real.rpow_sub hr_pos]
      congr 1; push_cast; ring
    nlinarith [sq_nonneg (r ^ (2 * σ₂))]
  set A := dampSum σ₁ σ₂ r
  have hA_def : A = r ^ (2 * σ₁) + r ^ (2 * σ₂) := dampSum_def σ₁ σ₂ r
  have hr1_pos : 0 < r ^ (2 * σ₁) := Real.rpow_pos_of_pos hr_pos _
  have hr2_pos : 0 < r ^ (2 * σ₂) := Real.rpow_pos_of_pos hr_pos _
  have hA_gt : r ^ (2 * σ₂) < A := by linarith
  have hA_pos : 0 < A := by linarith
  have hD_def : charDisc σ σ₁ σ₂ r = A ^ 2 - 4 * r ^ (2 * σ) := charDisc_def σ σ₁ σ₂ r
  have hD_ge : (1 / 2) * A ^ 2 ≤ charDisc σ σ₁ σ₂ r := by
    have hsq : (r ^ (2 * σ₂)) ^ 2 < A ^ 2 := sq_lt_sq' (by linarith) hA_gt
    linarith
  have hD_pos : 0 < charDisc σ σ₁ σ₂ r := by nlinarith
  set g := Real.sqrt (charDisc σ σ₁ σ₂ r)
  have hg_ge : A / 2 ≤ g := by
    rw [Real.le_sqrt (by positivity) (le_of_lt hD_pos)]
    nlinarith
  have hg_lt : g < A := by
    have hlt : charDisc σ σ₁ σ₂ r < A ^ 2 := by
      rw [hD_def]; linarith [Real.rpow_pos_of_pos hr_pos (2 * σ)]
    calc g < Real.sqrt (A ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hD_pos) hlt
      _ = A := Real.sqrt_sq (le_of_lt hA_pos)
  have hA_le_two : A ≤ 2 * r ^ (2 * σ₂) := by
    have h12 : r ^ (2 * σ₁) ≤ r ^ (2 * σ₂) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge_one (by linarith)
    linarith
  have hl1_le : (-A + g) / 2 ≤ -1 / 2 := by
    have hgsq : g ^ 2 = A ^ 2 - 4 * r ^ (2 * σ) := (Real.sq_sqrt (le_of_lt hD_pos)).trans hD_def
    have hprod : (A + g) * ((A - g) / 2) = 2 * r ^ (2 * σ) := by nlinarith
    have hAg_le : A + g ≤ 4 * r ^ (2 * σ₂) := by linarith
    have hr_diff : r ^ (2 * σ₂) ≤ r ^ (2 * σ) :=
      Real.rpow_le_rpow_of_exponent_le hr_ge_one (by linarith)
    have hbound : 2 * r ^ (2 * σ₂) ≤ (A + g) * ((A - g) / 2) := by linarith
    have hAg_pos : 0 < A + g := by linarith
    have hhalf : 1 / 2 ≤ (A - g) / 2 := by nlinarith
    linarith
  have hl2_le : (-A - g) / 2 ≤ -1 / 2 := by
    have hg_pos : 0 < g := Real.sqrt_pos.mpr hD_pos
    linarith
  exact ⟨hD_pos, hg_ge, hg_lt, hl1_le, hl2_le⟩

private lemma kernelHat_mid_bounds {σ σ₁ σ₂ : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₂ : σ / 2 < σ₂) :
    ∃ c > 0, ∃ C₀ > 0, ∃ C₁ > 0, ∀ t : ℝ, 0 ≤ t →
      ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r → r ≤ 1 / epsStar σ σ₁ σ₂ →
        |targetKernelHat0 σ σ₁ σ₂ t r| ≤ C₀ * Real.exp (-c * t) ∧
          |targetKernelHat1 σ σ₁ σ₂ t r| ≤ C₁ * Real.exp (-c * t) := by
  set ε := epsStar σ σ₁ σ₂
  have hε_pos : 0 < ε := epsStar_pos σ σ₁ σ₂
  set A_min := (ε / 2) ^ (2 * σ₂)
  set A_max := (1 / ε) ^ (2 * σ₁) + (1 / ε) ^ (2 * σ₂)
  set B_min := (ε / 2) ^ (2 * σ)
  have hAmin_pos : 0 < A_min := Real.rpow_pos_of_pos (half_pos hε_pos) _
  have hAmax_pos : 0 < A_max := by positivity
  have hBmin_pos : 0 < B_min := Real.rpow_pos_of_pos (half_pos hε_pos) _
  set c₀ := min (B_min / A_max) (A_min / 2)
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
  refine ⟨c₀ / 2, half_pos hc₀_pos, 1 + A_max * (2 / c₀), by positivity,
    2 / c₀, by positivity, fun t ht r hr_lo hr_hi ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hε_pos) hr_lo
  set A := dampSum σ₁ σ₂ r
  have hA_def : A = r ^ (2 * σ₁) + r ^ (2 * σ₂) := dampSum_def σ₁ σ₂ r
  have hA_ge : A_min ≤ A := by
    have h1 : A_min ≤ r ^ (2 * σ₂) :=
      Real.rpow_le_rpow (le_of_lt (half_pos hε_pos)) hr_lo (by linarith)
    linarith [Real.rpow_pos_of_pos hr_pos (2 * σ₁)]
  have hA_le : A ≤ A_max := by
    have h1 : r ^ (2 * σ₁) ≤ (1 / ε) ^ (2 * σ₁) :=
      Real.rpow_le_rpow (le_of_lt hr_pos) hr_hi (by linarith)
    have h2 : r ^ (2 * σ₂) ≤ (1 / ε) ^ (2 * σ₂) :=
      Real.rpow_le_rpow (le_of_lt hr_pos) hr_hi (by linarith)
    linarith
  have hB_ge : B_min ≤ r ^ (2 * σ) :=
    Real.rpow_le_rpow (le_of_lt (half_pos hε_pos)) hr_lo (by linarith)
  suffices hstep : |targetKernelHat0 σ σ₁ σ₂ t r| ≤ (1 + A_max * t) * Real.exp (-c₀ * t) ∧
      |targetKernelHat1 σ σ₁ σ₂ t r| ≤ t * Real.exp (-c₀ * t) by
    have hte := mul_exp_neg_le_div_mul_exp_half hc₀_pos (t := t)
    have hexp_mono : Real.exp (-c₀ * t) ≤ Real.exp (-(c₀ / 2) * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine ⟨hstep.1.trans ?_, hstep.2.trans hte⟩
    calc (1 + A_max * t) * Real.exp (-c₀ * t)
        = Real.exp (-c₀ * t) + A_max * (t * Real.exp (-c₀ * t)) := by ring
      _ ≤ Real.exp (-(c₀ / 2) * t) + A_max * ((2 / c₀) * Real.exp (-(c₀ / 2) * t)) :=
          add_le_add hexp_mono (mul_le_mul_of_nonneg_left hte (le_of_lt hAmax_pos))
      _ = (1 + A_max * (2 / c₀)) * Real.exp (-(c₀ / 2) * t) := by ring
  rw [targetKernelHat0_def, targetKernelHat1_def]
  split_ifs with hpos hneg
  · set g := Real.sqrt (charDisc σ σ₁ σ₂ r)
    have hg_pos : 0 < g := Real.sqrt_pos.mpr hpos
    have hD_def : charDisc σ σ₁ σ₂ r = A ^ 2 - 4 * r ^ (2 * σ) := charDisc_def σ σ₁ σ₂ r
    have hgsq : g ^ 2 = A ^ 2 - 4 * r ^ (2 * σ) := (Real.sq_sqrt (le_of_lt hpos)).trans hD_def
    have hg_lt_A : g < A := by
      calc g < Real.sqrt (A ^ 2) :=
            Real.sqrt_lt_sqrt (le_of_lt hpos) (by linarith [Real.rpow_pos_of_pos hr_pos (2 * σ)])
        _ = A := Real.sqrt_sq (by linarith)
    set l₁ := (-A + g) / 2
    set l₂ := (-A - g) / 2
    have hl_diff : l₁ - l₂ = g := by dsimp [l₁, l₂]; ring
    have hl1_neg : l₁ < 0 := by dsimp [l₁]; linarith
    have hl1_abs : |l₁| ≤ A_max := by
      rw [abs_of_neg hl1_neg]; dsimp [l₁]; linarith
    have hl1_le : l₁ ≤ -c₀ := by
      have hprod : (A + g) * (-l₁) = 2 * r ^ (2 * σ) := by dsimp [l₁]; nlinarith
      have hAg_le : A + g ≤ 2 * A_max := by linarith
      have hc₀_le : c₀ ≤ B_min / A_max := min_le_left _ _
      have hdiv : B_min / A_max ≤ -l₁ := by
        rw [div_le_iff₀ hAmax_pos]
        nlinarith [show 0 ≤ -l₁ by linarith]
      linarith
    have hexp_l1 : Real.exp (l₁ * t) ≤ Real.exp (-c₀ * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl1_le ht)
    have hk1 : |(Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g| ≤ t * Real.exp (l₁ * t) :=
      exp_sub_exp_div_le hg_pos hl_diff ht
    have hk0_id : (l₁ * Real.exp (l₂ * t) - l₂ * Real.exp (l₁ * t)) / g =
        Real.exp (l₁ * t) - l₁ * ((Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g) := by
      field_simp [ne_of_gt hg_pos]
      linear_combination (Real.exp (l₁ * t)) * hl_diff
    refine ⟨?_, (hk1.trans (mul_le_mul_of_nonneg_left hexp_l1 ht))⟩
    rw [hk0_id]
    calc |Real.exp (l₁ * t) - l₁ * ((Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g)|
        ≤ |Real.exp (l₁ * t)| + |l₁ * ((Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g)| :=
          abs_sub _ _
      _ = Real.exp (l₁ * t) + |l₁| * |(Real.exp (l₁ * t) - Real.exp (l₂ * t)) / g| := by
          rw [abs_of_pos (Real.exp_pos _), abs_mul]
      _ ≤ Real.exp (l₁ * t) + A_max * (t * Real.exp (l₁ * t)) :=
          add_le_add le_rfl (mul_le_mul hl1_abs hk1 (abs_nonneg _) (le_of_lt hAmax_pos))
      _ = (1 + A_max * t) * Real.exp (l₁ * t) := by ring
      _ ≤ (1 + A_max * t) * Real.exp (-c₀ * t) :=
          mul_le_mul_of_nonneg_left hexp_l1 (by positivity)
  · set γ := A / 2
    set ω := Real.sqrt (-charDisc σ σ₁ σ₂ r) / 2
    have hω_pos : 0 < ω := by
      have : 0 < Real.sqrt (-charDisc σ σ₁ σ₂ r) := Real.sqrt_pos.mpr (by linarith)
      dsimp [ω]; positivity
    have hγ_ge : c₀ ≤ γ := (min_le_right _ _).trans (by dsimp [γ]; linarith)
    have hγ_nonneg : 0 ≤ γ := le_trans (le_of_lt hc₀_pos) hγ_ge
    have hγ_le : γ ≤ A_max := by dsimp [γ]; linarith
    have hexp_γ : Real.exp (-γ * t) ≤ Real.exp (-c₀ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsin_div : |Real.sin (ω * t) / ω| ≤ t := by
      rw [abs_div, abs_of_pos hω_pos, div_le_iff₀ hω_pos]
      calc |Real.sin (ω * t)| ≤ |ω * t| := Real.abs_sin_le_abs
        _ = ω * t := abs_of_nonneg (mul_nonneg (le_of_lt hω_pos) ht)
        _ = t * ω := mul_comm _ _
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcos_sin : |Real.cos (ω * t) + γ / ω * Real.sin (ω * t)| ≤ 1 + A_max * t := by
        have hrew : γ / ω * Real.sin (ω * t) = γ * (Real.sin (ω * t) / ω) := by ring
        rw [hrew]
        calc |Real.cos (ω * t) + γ * (Real.sin (ω * t) / ω)|
            ≤ |Real.cos (ω * t)| + |γ * (Real.sin (ω * t) / ω)| := abs_add_le _ _
          _ ≤ 1 + γ * t := by
              rw [abs_mul, abs_of_nonneg hγ_nonneg]
              exact add_le_add (Real.abs_cos_le_one _)
                (mul_le_mul_of_nonneg_left hsin_div hγ_nonneg)
          _ ≤ 1 + A_max * t := by nlinarith
      calc Real.exp (-γ * t) * |Real.cos (ω * t) + γ / ω * Real.sin (ω * t)|
          ≤ Real.exp (-c₀ * t) * (1 + A_max * t) :=
            mul_le_mul hexp_γ hcos_sin (abs_nonneg _) (le_of_lt (Real.exp_pos _))
        _ = (1 + A_max * t) * Real.exp (-c₀ * t) := mul_comm _ _
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm t]
      exact mul_le_mul hexp_γ hsin_div (abs_nonneg _) (le_of_lt (Real.exp_pos _))
  · set γ := A / 2
    have hγ_ge : c₀ ≤ γ := (min_le_right _ _).trans (by dsimp [γ]; linarith)
    have hγ_pos : 0 ≤ γ := le_trans (le_of_lt hc₀_pos) hγ_ge
    have hγ_le : γ ≤ A_max := by dsimp [γ]; linarith
    have hexp_γ : Real.exp (-γ * t) ≤ Real.exp (-c₀ * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity)]
      calc Real.exp (-γ * t) * (1 + γ * t)
          ≤ Real.exp (-c₀ * t) * (1 + A_max * t) :=
            mul_le_mul hexp_γ (by nlinarith) (by positivity) (le_of_lt (Real.exp_pos _))
        _ = (1 + A_max * t) * Real.exp (-c₀ * t) := mul_comm _ _
    · rw [abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hexp_γ ht

/-- Uniform exponential decay of $\widehat{K_0}(t, r)$ on high frequencies
$r \ge \varepsilon^* / 2$ for $t \ge 1$. -/
theorem targetKernelHat0_high_bound {σ σ₁ σ₂ : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      |targetKernelHat0 σ σ₁ σ₂ t r| ≤ C * Real.exp (-c * t) := by
  obtain ⟨c₁, hc₁, C₀, hC₀, _, _, hmid⟩ := kernelHat_mid_bounds hσ hσ₁ hσ₂
  set c := min c₁ (1 / 2)
  have hc_pos : 0 < c := lt_min hc₁ (by norm_num)
  set C := max C₀ 3
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨c, hc_pos, C, hC_pos, fun t ht r hr ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  by_cases hr_hi : r ≤ 1 / epsStar σ σ₁ σ₂
  · have h1 := (hmid t ht0 r hr hr_hi).1
    have hexp : Real.exp (-c₁ * t) ≤ Real.exp (-c * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ (1 / 2)])
    exact h1.trans (mul_le_mul (le_max_left C₀ 3) hexp (le_of_lt (Real.exp_pos _))
      (le_of_lt hC_pos))
  · push Not at hr_hi
    obtain ⟨hD_pos, hg_ge, hg_lt, hl1_le, hl2_le⟩ :=
      highFreq_large_regime hσ₁' hσ₂ hσ₂' (le_of_lt hr_hi)
    rw [targetKernelHat0_def, ite_eq_left_iff.mpr fun h ↦ absurd hD_pos h]
    set A := dampSum σ₁ σ₂ r
    set g := Real.sqrt (charDisc σ σ₁ σ₂ r)
    set l₁ := (-A + g) / 2
    set l₂ := (-A - g) / 2
    have hg_pos : 0 < g := Real.sqrt_pos.mpr hD_pos
    have hA_pos : 0 < A := by linarith
    have hl1_abs : |l₁| ≤ g := by
      rw [abs_of_neg (by dsimp [l₁]; linarith)]; dsimp [l₁]; linarith
    have hl2_abs : |l₂| ≤ 2 * g := by
      rw [abs_of_neg (by dsimp [l₂]; linarith)]; dsimp [l₂]; linarith
    have hexp1 : Real.exp (l₁ * t) ≤ Real.exp (-c * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ (1 / 2)])
    have hexp2 : Real.exp (l₂ * t) ≤ Real.exp (-c * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ (1 / 2)])
    rw [abs_div, abs_of_pos hg_pos, div_le_iff₀ hg_pos]
    calc |l₁ * Real.exp (l₂ * t) - l₂ * Real.exp (l₁ * t)|
        ≤ |l₁ * Real.exp (l₂ * t)| + |l₂ * Real.exp (l₁ * t)| := abs_sub _ _
      _ = |l₁| * Real.exp (l₂ * t) + |l₂| * Real.exp (l₁ * t) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ g * Real.exp (-c * t) + (2 * g) * Real.exp (-c * t) :=
          add_le_add (mul_le_mul hl1_abs hexp2 (le_of_lt (Real.exp_pos _)) (le_of_lt hg_pos))
            (mul_le_mul hl2_abs hexp1 (le_of_lt (Real.exp_pos _)) (by positivity))
      _ = 3 * Real.exp (-c * t) * g := by ring
      _ ≤ C * Real.exp (-c * t) * g := by
          gcongr; exact le_max_right C₀ 3

/-- Uniform exponential decay of $r^{2\sigma_2} \widehat{K_1}(t, r)$ on high frequencies
$r \ge \varepsilon^* / 2$ for $t \ge 1$. -/
theorem rpow_mul_targetKernelHat1_high_bound {σ σ₁ σ₂ : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, epsStar σ σ₁ σ₂ / 2 ≤ r →
      r ^ (2 * σ₂) * |targetKernelHat1 σ σ₁ σ₂ t r| ≤ C * Real.exp (-c * t) := by
  obtain ⟨c₁, hc₁, _, _, C₁, hC₁, hmid⟩ := kernelHat_mid_bounds hσ hσ₁ hσ₂
  set ε := epsStar σ σ₁ σ₂
  have hε_pos : 0 < ε := epsStar_pos σ σ₁ σ₂
  set R_max := (1 / ε) ^ (2 * σ₂)
  have hRmax_pos : 0 < R_max := by positivity
  set c := min c₁ (1 / 2)
  have hc_pos : 0 < c := lt_min hc₁ (by norm_num)
  set C := max (R_max * C₁) 2
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hRmax_pos hC₁) (le_max_left _ _)
  refine ⟨c, hc_pos, C, hC_pos, fun t ht r hr ↦ ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hε_pos) hr
  by_cases hr_hi : r ≤ 1 / ε
  · have h1 := (hmid t ht0 r hr hr_hi).2
    have hrpow : r ^ (2 * σ₂) ≤ R_max :=
      Real.rpow_le_rpow (le_of_lt hr_pos) hr_hi (by linarith)
    have hexp : Real.exp (-c₁ * t) ≤ Real.exp (-c * t) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left c₁ (1 / 2)])
    calc r ^ (2 * σ₂) * |targetKernelHat1 σ σ₁ σ₂ t r|
        ≤ R_max * (C₁ * Real.exp (-c₁ * t)) :=
          mul_le_mul hrpow h1 (abs_nonneg _) (le_of_lt hRmax_pos)
      _ = (R_max * C₁) * Real.exp (-c₁ * t) := by ring
      _ ≤ C * Real.exp (-c * t) :=
          mul_le_mul (le_max_left _ _) hexp (le_of_lt (Real.exp_pos _)) (le_of_lt hC_pos)
  · push Not at hr_hi
    obtain ⟨hD_pos, hg_ge, _, hl1_le, hl2_le⟩ :=
      highFreq_large_regime hσ₁' hσ₂ hσ₂' (le_of_lt hr_hi)
    rw [targetKernelHat1_def, ite_eq_left_iff.mpr fun h ↦ absurd hD_pos h]
    set A := dampSum σ₁ σ₂ r
    set g := Real.sqrt (charDisc σ σ₁ σ₂ r)
    set l₁ := (-A + g) / 2
    set l₂ := (-A - g) / 2
    have hg_pos : 0 < g := Real.sqrt_pos.mpr hD_pos
    have hA_def : A = r ^ (2 * σ₁) + r ^ (2 * σ₂) := dampSum_def σ₁ σ₂ r
    have hr2_le_2g : r ^ (2 * σ₂) ≤ 2 * g := by
      linarith [Real.rpow_pos_of_pos hr_pos (2 * σ₁)]
    have hl2_le_l1 : l₂ ≤ l₁ := by dsimp [l₁, l₂]; linarith
    have hdiff_nonneg : 0 ≤ Real.exp (l₁ * t) - Real.exp (l₂ * t) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hl2_le_l1 ht0))
    have hdiff_le : Real.exp (l₁ * t) - Real.exp (l₂ * t) ≤ Real.exp (-c * t) := by
      have hexp1 : Real.exp (l₁ * t) ≤ Real.exp (-c * t) :=
        Real.exp_le_exp.mpr (by nlinarith [min_le_right c₁ (1 / 2)])
      linarith [Real.exp_pos (l₂ * t)]
    rw [abs_div, abs_of_nonneg hdiff_nonneg, abs_of_pos hg_pos, mul_div_assoc',
      div_le_iff₀ hg_pos]
    calc r ^ (2 * σ₂) * (Real.exp (l₁ * t) - Real.exp (l₂ * t))
        ≤ (2 * g) * Real.exp (-c * t) :=
          mul_le_mul hr2_le_2g hdiff_le hdiff_nonneg (by positivity)
      _ = 2 * Real.exp (-c * t) * g := by ring
      _ ≤ C * Real.exp (-c * t) * g := by
          gcongr; exact le_max_right _ _

private lemma sigma1_zero_low_aux {σ σ₂ r : ℝ} (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂)
    (hr₀ : 0 ≤ r) (hr : r ≤ epsStar σ 0 σ₂) :
    1 / 2 ≤ discSqrt σ 0 σ₂ r 1 1 ∧
      |charRoot1 σ 0 σ₂ r 1 1| ≤ 2 ∧
      charRoot2 σ 0 σ₂ r 1 1 ≤ -1 / 2 := by
  have hσ_half : (0 : ℝ) < σ / 2 := by linarith
  have hσ₂_pos : 0 < 2 * (σ₂ - 0) := by linarith
  have hσ_pos : 0 < 2 * (σ - 2 * 0) := by linarith
  have hr_le_one : r ≤ 1 := hr.trans (epsStar_le_one σ 0 σ₂)
  have hr2_nonneg : 0 ≤ r ^ (2 * (σ₂ - 0)) := Real.rpow_nonneg hr₀ _
  have hr2_le_one : r ^ (2 * (σ₂ - 0)) ≤ 1 := Real.rpow_le_one hr₀ hr_le_one (le_of_lt hσ₂_pos)
  have hg1_nonneg : 0 ≤ gamma1 0 σ₂ r 1 := by
    rw [gamma1_def]; positivity
  have hg1_le_one : gamma1 0 σ₂ r 1 ≤ 1 := by
    rw [gamma1_def, one_mul]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hg2_ge_half : 1 / 2 ≤ gamma2 σ 0 σ₂ r 1 1 := by
    have hpow : r ^ (2 * (σ - 2 * 0)) ≤ (epsStar σ 0 σ₂) ^ (2 * (σ - 2 * 0)) :=
      Real.rpow_le_rpow hr₀ hr (le_of_lt hσ_pos)
    have hfour := four_mul_epsStar_rpow_low_le (σ := σ) (σ₁ := 0) (σ₂ := σ₂) hσ_half
    have hg1_sq : (gamma1 0 σ₂ r 1) ^ 2 ≤ 1 := by nlinarith
    have hprod : r ^ (2 * (σ - 2 * 0)) * (gamma1 0 σ₂ r 1) ^ 2 ≤
        (epsStar σ 0 σ₂) ^ (2 * (σ - 2 * 0)) :=
      (mul_le_of_le_one_right (Real.rpow_nonneg hr₀ _) hg1_sq).trans hpow
    have h4 : 4 * 1 * r ^ (2 * (σ - 2 * 0)) * (gamma1 0 σ₂ r 1) ^ 2 ≤ 1 / 2 := by
      calc 4 * 1 * r ^ (2 * (σ - 2 * 0)) * (gamma1 0 σ₂ r 1) ^ 2
          = 4 * (r ^ (2 * (σ - 2 * 0)) * (gamma1 0 σ₂ r 1) ^ 2) := by ring
        _ ≤ 4 * (epsStar σ 0 σ₂) ^ (2 * (σ - 2 * 0)) := by linarith
        _ ≤ 1 / 2 := hfour
    rw [gamma2_def]
    refine (Real.le_sqrt (by norm_num) (sub_nonneg.mpr (h4.trans (by norm_num)))).mpr ?_
    exact (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 - 1 / 2).trans (sub_le_sub_left h4 1)
  have hdisc : 1 / 2 ≤ discSqrt σ 0 σ₂ r 1 1 := by
    rw [discSqrt_def, mul_zero, Real.rpow_zero, one_mul, one_mul]
    nlinarith
  have hroot1 : |charRoot1 σ 0 σ₂ r 1 1| ≤ 2 := by
    rw [charRoot1_def, sub_zero]
    have hrσ_nonneg : 0 ≤ r ^ (2 * σ) := Real.rpow_nonneg hr₀ _
    have hrσ_le_one : r ^ (2 * σ) ≤ 1 := Real.rpow_le_one hr₀ hr_le_one (by linarith)
    have hinv_nonneg : 0 ≤ (1 + gamma2 σ 0 σ₂ r 1 1)⁻¹ := by positivity
    have hinv_le_one : (1 + gamma2 σ 0 σ₂ r 1 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    have hprod_le : r ^ (2 * σ) * gamma1 0 σ₂ r 1 * (1 + gamma2 σ 0 σ₂ r 1 1)⁻¹ ≤ 1 := by
      calc r ^ (2 * σ) * gamma1 0 σ₂ r 1 * (1 + gamma2 σ 0 σ₂ r 1 1)⁻¹
          ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hrσ_le_one hg1_le_one hg1_nonneg zero_le_one)
            hinv_le_one hinv_nonneg (by positivity)
        _ = 1 := by ring
    have hprod_nonneg : 0 ≤ r ^ (2 * σ) * gamma1 0 σ₂ r 1 * (1 + gamma2 σ 0 σ₂ r 1 1)⁻¹ :=
      mul_nonneg (mul_nonneg hrσ_nonneg hg1_nonneg) hinv_nonneg
    rw [show -2 * r ^ (2 * σ) * gamma1 0 σ₂ r 1 * (1 + gamma2 σ 0 σ₂ r 1 1)⁻¹ =
      -(2 * (r ^ (2 * σ) * gamma1 0 σ₂ r 1 * (1 + gamma2 σ 0 σ₂ r 1 1)⁻¹)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    linarith
  have hroot2 : charRoot2 σ 0 σ₂ r 1 1 ≤ -1 / 2 := by
    rw [charRoot2_def, mul_zero, Real.rpow_zero, one_mul]
    nlinarith
  exact ⟨hdisc, hroot1, hroot2⟩

/-- Uniform exponential decay of $\widehat{K_0^1}(t, r, 1, 1)$ on $[0, \varepsilon^*]$ when
$\sigma_1 = 0$ and $t \ge 1$. -/
theorem kernelHat01_sigma1_zero_low_bound {σ σ₂ : ℝ} (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, 0 ≤ r → r ≤ epsStar σ 0 σ₂ →
      |kernelHat01 σ 0 σ₂ t r 1 1| ≤ C * Real.exp (-c * t) := by
  refine ⟨1 / 2, by norm_num, 4, by norm_num, fun t ht r hr₀ hr ↦ ?_⟩
  obtain ⟨hdisc, hroot1, hroot2⟩ := sigma1_zero_low_aux hσ hσ₂ hr₀ hr
  rw [kernelHat01_def, abs_mul, abs_mul, abs_inv, abs_of_pos (by linarith),
    abs_of_pos (Real.exp_pos _)]
  have hinv_le : (discSqrt σ 0 σ₂ r 1 1)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hexp_le : Real.exp (charRoot2 σ 0 σ₂ r 1 1 * t) ≤ Real.exp (-(1 / 2) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc (discSqrt σ 0 σ₂ r 1 1)⁻¹ * |charRoot1 σ 0 σ₂ r 1 1| *
          Real.exp (charRoot2 σ 0 σ₂ r 1 1 * t)
      ≤ 2 * 2 * Real.exp (-(1 / 2) * t) :=
        mul_le_mul (mul_le_mul hinv_le hroot1 (abs_nonneg _) (by norm_num))
          hexp_le (le_of_lt (Real.exp_pos _)) (by norm_num)
    _ = 4 * Real.exp (-(1 / 2) * t) := by ring

/-- Uniform exponential decay of $\widehat{K_1^2}(t, r, 1, 1)$ on $[0, \varepsilon^*]$ when
$\sigma_1 = 0$ and $t \ge 1$. -/
theorem kernelHat12_sigma1_zero_low_bound {σ σ₂ : ℝ} (hσ : 1 ≤ σ) (hσ₂ : σ / 2 < σ₂) :
    ∃ c > 0, ∃ C > 0, ∀ t : ℝ, 1 ≤ t → ∀ r : ℝ, 0 ≤ r → r ≤ epsStar σ 0 σ₂ →
      |kernelHat12 σ 0 σ₂ t r 1 1| ≤ C * Real.exp (-c * t) := by
  refine ⟨1 / 2, by norm_num, 2, by norm_num, fun t ht r hr₀ hr ↦ ?_⟩
  obtain ⟨hdisc, _, hroot2⟩ := sigma1_zero_low_aux hσ hσ₂ hr₀ hr
  rw [kernelHat12_def, abs_mul, abs_inv, abs_of_pos (by linarith), abs_of_pos (Real.exp_pos _)]
  have hinv_le : (discSqrt σ 0 σ₂ r 1 1)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hexp_le : Real.exp (charRoot2 σ 0 σ₂ r 1 1 * t) ≤ Real.exp (-(1 / 2) * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hinv_le hexp_le (le_of_lt (Real.exp_pos _)) (by norm_num)

/-! ### High-Frequency Solution $L^2$ Exponential Decay -/

private lemma measurable_dampSum (σ₁ σ₂ : ℝ) : Measurable (dampSum σ₁ σ₂) := by
  rw [funext (dampSum_def σ₁ σ₂)]
  exact (measurable_id.pow_const (2 * σ₁)).add (measurable_id.pow_const (2 * σ₂))

private lemma measurable_charDisc (σ σ₁ σ₂ : ℝ) : Measurable (charDisc σ σ₁ σ₂) := by
  rw [funext (charDisc_def σ σ₁ σ₂)]
  exact ((measurable_dampSum σ₁ σ₂).pow_const 2).sub
    (measurable_const.mul (measurable_id.pow_const (2 * σ)))

private lemma measurable_targetKernelHat0 (σ σ₁ σ₂ t : ℝ) :
    Measurable (targetKernelHat0 σ σ₁ σ₂ t) := by
  rw [funext (targetKernelHat0_def σ σ₁ σ₂ t)]
  have hA := measurable_dampSum σ₁ σ₂
  have hD := measurable_charDisc σ σ₁ σ₂
  have hg : Measurable (fun r ↦ Real.sqrt (charDisc σ σ₁ σ₂ r)) :=
    Real.continuous_sqrt.measurable.comp hD
  have hl1 : Measurable (fun r ↦ (-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2) :=
    ((hA.neg.add hg).div_const 2)
  have hl2 : Measurable (fun r ↦ (-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2) :=
    ((hA.neg.sub hg).div_const 2)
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

private lemma measurable_targetKernelHat1 (σ σ₁ σ₂ t : ℝ) :
    Measurable (targetKernelHat1 σ σ₁ σ₂ t) := by
  rw [funext (targetKernelHat1_def σ σ₁ σ₂ t)]
  have hA := measurable_dampSum σ₁ σ₂
  have hD := measurable_charDisc σ σ₁ σ₂
  have hg : Measurable (fun r ↦ Real.sqrt (charDisc σ σ₁ σ₂ r)) :=
    Real.continuous_sqrt.measurable.comp hD
  have hl1 : Measurable (fun r ↦ (-dampSum σ₁ σ₂ r + Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2) :=
    ((hA.neg.add hg).div_const 2)
  have hl2 : Measurable (fun r ↦ (-dampSum σ₁ σ₂ r - Real.sqrt (charDisc σ σ₁ σ₂ r)) / 2) :=
    ((hA.neg.sub hg).div_const 2)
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

private lemma aestronglyMeasurable_highFreq_solFourier {n : ℕ} (σ σ₁ σ₂ : ℝ)
    {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ *
        (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have hm_rpow : Measurable (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const s)
  have hm_k0 : Measurable (fun ξ : E ↦ (targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_targetKernelHat0 σ σ₁ σ₂ t).comp continuous_norm.measurable)
  have hm_k1 : Measurable (fun ξ : E ↦ (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((measurable_targetKernelHat1 σ σ₁ σ₂ t).comp continuous_norm.measurable)
  have hm_chi : Measurable (fun ξ : E ↦ (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_cutoffHigh σ σ₁ σ₂).comp continuous_norm)).measurable
  have hsol : AEStronglyMeasurable (solFourier σ σ₁ σ₂ hs u₀ u₁ t) volume := by
    rw [funext (solFourier_def σ σ₁ σ₂ hs u₀ u₁ t)]
    exact (hm_k0.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).add
      (hm_k1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
  exact (hm_rpow.aestronglyMeasurable.mul hsol).mul hm_chi.aestronglyMeasurable

/-- Square-integrability of the frequency-weighted high-frequency solution
$\|\xi\|^s \widehat{u}(t, \xi) \chi_{\mathrm{H}}(\|\xi\|)$ for $t \ge 1$. -/
theorem memLp_highFreq_solFourier {n : ℕ} {σ σ₁ σ₂ : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    {s : ℝ} (hs : 0 ≤ s)
    (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
    (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n)))
    {t : ℝ} (ht : 1 ≤ t) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦
      ((‖ξ‖ ^ s : ℝ) : ℂ) * solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ *
        (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨c₀, _, C₀, hC₀, hk0⟩ := targetKernelHat0_high_bound hσ hσ₁ hσ₁' hσ₂ hσ₂'
  obtain ⟨c₁, _, C₁, hC₁, hk1⟩ := rpow_mul_targetKernelHat1_high_bound hσ hσ₁ hσ₁' hσ₂ hσ₂'
  have hr₀_pos : 0 < epsStar σ σ₁ σ₂ / 2 := half_pos (epsStar_pos σ σ₁ σ₂)
  set Cw := max 1 ((epsStar σ σ₁ σ₂ / 2) ^ (s - 2 * σ₂))
  have hCw_pos : 0 < Cw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm0 := (besselPotential_eLpNorm_one_add_norm_sq_rpow hs u₀).1
  have hm1 := (besselPotential_eLpNorm_one_add_norm_sq_rpow (le_max_right (s - 2 * σ₂) 0) u₁).1
  have hdom : MemLp (fun ξ : E ↦
      C₀ * Real.exp (-c₀ * t) *
        ‖(((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp : Lp ℂ 2 (volume : Measure E)) ξ)‖ +
      Cw * C₁ * Real.exp (-c₁ * t) *
        ‖(((1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2) : ℝ) : ℂ) *
          ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
            Lp ℂ 2 (volume : Measure E)) ξ)‖) 2 volume :=
    (hm0.norm.const_mul _).add (hm1.norm.const_mul _)
  refine hdom.mono' (aestronglyMeasurable_highFreq_solFourier σ σ₁ σ₂ hs u₀ u₁ t)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  by_cases hlow : ‖ξ‖ ≤ epsStar σ σ₁ σ₂ / 2
  · rw [cutoffHigh_eq_zero_of_le σ σ₁ σ₂ (norm_nonneg ξ) hlow, Complex.ofReal_zero, mul_zero,
      norm_zero]
    positivity
  · push Not at hlow
    have hhi : epsStar σ σ₁ σ₂ / 2 ≤ ‖ξ‖ := le_of_lt hlow
    rw [solFourier_def]
    have hchi : |cutoffHigh σ σ₁ σ₂ ‖ξ‖| ≤ 1 := by
      rw [abs_of_nonneg (cutoffHigh_nonneg σ σ₁ σ₂ ‖ξ‖)]
      exact cutoffHigh_le_one σ σ₁ σ₂ ‖ξ‖
    let f₀ := ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp : Lp ℂ 2 (volume : Measure E)) ξ)
    let f₁ := ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
      Lp ℂ 2 (volume : Measure E)) ξ)
    have hrew : ((‖ξ‖ ^ s : ℝ) : ℂ) *
        ((targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * f₀ +
          (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * f₁) *
        (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ) =
      ((‖ξ‖ ^ s : ℝ) : ℂ) * (targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * f₀ *
        (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ) +
      ((‖ξ‖ ^ s : ℝ) : ℂ) * (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * f₁ *
        (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ) := by ring
    rw [hrew]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
        abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) (s / 2))]
      have hb0 := hk0 t ht ‖ξ‖ hhi
      have hw0 := rpow_le_one_add_sq_rpow_div_two (norm_nonneg ξ) hs
      calc ‖ξ‖ ^ s * |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖| * ‖f₀‖ * |cutoffHigh σ σ₁ σ₂ ‖ξ‖|
          ≤ ‖ξ‖ ^ s * |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖| * ‖f₀‖ * 1 := by gcongr
        _ = |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖| * (‖ξ‖ ^ s * ‖f₀‖) := by ring
        _ ≤ (C₀ * Real.exp (-c₀ * t)) * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖f₀‖) :=
            mul_le_mul hb0 (mul_le_mul_of_nonneg_right hw0 (norm_nonneg _))
              (by positivity) (by positivity)
        _ = C₀ * Real.exp (-c₀ * t) * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖f₀‖) := by ring
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
        abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)
          (max (s - 2 * σ₂) 0 / 2))]
      have hb1 := hk1 t ht ‖ξ‖ hhi
      have hw1 := rpow_le_mul_rpow_besselWeight_max hr₀_pos hhi (s := s) (σ₂ := σ₂)
      calc ‖ξ‖ ^ s * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| * ‖f₁‖ * |cutoffHigh σ σ₁ σ₂ ‖ξ‖|
          ≤ ‖ξ‖ ^ s * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| * ‖f₁‖ * 1 := by gcongr
        _ ≤ (Cw * ‖ξ‖ ^ (2 * σ₂) * (1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2)) *
              |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| * ‖f₁‖ * 1 := by gcongr
        _ = Cw * (‖ξ‖ ^ (2 * σ₂) * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖|) *
              ((1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2) * ‖f₁‖) := by ring
        _ ≤ Cw * (C₁ * Real.exp (-c₁ * t)) *
              ((1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2) * ‖f₁‖) := by gcongr
        _ = Cw * C₁ * Real.exp (-c₁ * t) *
              ((1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2) * ‖f₁‖) := by ring

/-- High-frequency exponential $L^2$ decay estimate for the weighted Fourier-space solution
$\|\xi\|^s \widehat{u}(t, \xi) \chi_{\mathrm{H}}(\|\xi\|)$ in terms of
$\|u_0\|_{H^s} + \|u_1\|_{H^{[s - 2\sigma_2]^+}}$. -/
theorem lemma2_5 {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ₂ : ℝ}
    (hσ : 1 ≤ σ) (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ c > 0, ∃ C > 0, ∀ (u₀ : H^{s}(EuclideanSpace ℝ (Fin n)))
      (u₁ : H^{max (s - 2 * σ₂) 0}(EuclideanSpace ℝ (Fin n))) (t : ℝ), 1 ≤ t →
      (eLpNorm (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ *
          (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume).toReal ≤
        C * Real.exp (-c * t) * (‖u₀‖ + ‖u₁‖) := by
  cases n with
  | zero => omega
  | succ n =>
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨c₀, hc₀, C₀, hC₀, hk0⟩ := targetKernelHat0_high_bound hσ hσ₁ hσ₁' hσ₂ hσ₂'
  obtain ⟨c₁, hc₁, C₁, hC₁, hk1⟩ := rpow_mul_targetKernelHat1_high_bound hσ hσ₁ hσ₁' hσ₂ hσ₂'
  have hr₀_pos : 0 < epsStar σ σ₁ σ₂ / 2 := half_pos (epsStar_pos σ σ₁ σ₂)
  set Cw := max 1 ((epsStar σ σ₁ σ₂ / 2) ^ (s - 2 * σ₂))
  have hCw_pos : 0 < Cw := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set c := min c₀ c₁
  have hc_pos : 0 < c := lt_min hc₀ hc₁
  set C := max C₀ (Cw * C₁)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨c, hc_pos, C, hC_pos, fun u₀ u₁ t ht ↦ ?_⟩
  let g₀ : E → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
      ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp : Lp ℂ 2 (volume : Measure E)) ξ)
  let g₁ : E → ℂ := fun ξ ↦
    (((1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2) : ℝ) : ℂ) *
      ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        Lp ℂ 2 (volume : Measure E)) ξ)
  have hb₀ := besselPotential_eLpNorm_one_add_norm_sq_rpow hs u₀
  have hb₁ := besselPotential_eLpNorm_one_add_norm_sq_rpow (le_max_right (s - 2 * σ₂) 0) u₁
  let dom : E → ℝ :=
    (C * Real.exp (-c * t)) • (fun ξ ↦ ‖g₀ ξ‖) + (C * Real.exp (-c * t)) • (fun ξ ↦ ‖g₁ ξ‖)
  have hpw : ∀ ξ : E,
      ‖((‖ξ‖ ^ s : ℝ) : ℂ) * solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ *
        (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)‖ ≤ dom ξ := by
    intro ξ
    simp only [dom, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlow : ‖ξ‖ ≤ epsStar σ σ₁ σ₂ / 2
    · rw [cutoffHigh_eq_zero_of_le σ σ₁ σ₂ (norm_nonneg ξ) hlow, Complex.ofReal_zero, mul_zero,
        norm_zero]
      positivity
    · push Not at hlow
      have hhi : epsStar σ σ₁ σ₂ / 2 ≤ ‖ξ‖ := le_of_lt hlow
      rw [solFourier_def]
      have hchi : |cutoffHigh σ σ₁ σ₂ ‖ξ‖| ≤ 1 := by
        rw [abs_of_nonneg (cutoffHigh_nonneg σ σ₁ σ₂ ‖ξ‖)]
        exact cutoffHigh_le_one σ σ₁ σ₂ ‖ξ‖
      let f₀ := ((𝓕 (BesselPotentialSpace.inclusion hs u₀).toLp :
        Lp ℂ 2 (volume : Measure E)) ξ)
      let f₁ := ((𝓕 (BesselPotentialSpace.inclusion (le_max_right (s - 2 * σ₂) 0) u₁).toLp :
        Lp ℂ 2 (volume : Measure E)) ξ)
      have hrew : ((‖ξ‖ ^ s : ℝ) : ℂ) *
          ((targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * f₀ +
            (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * f₁) *
          (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ) =
        ((‖ξ‖ ^ s : ℝ) : ℂ) * (targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * f₀ *
          (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ) +
        ((‖ξ‖ ^ s : ℝ) : ℂ) * (targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖ : ℂ) * f₁ *
          (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ) := by ring
      rw [hrew]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have hexp0 : Real.exp (-c₀ * t) ≤ Real.exp (-c * t) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_left c₀ c₁])
        have hb0 : |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖| ≤ C * Real.exp (-c * t) :=
          (hk0 t ht ‖ξ‖ hhi).trans
            (mul_le_mul (le_max_left _ _) hexp0 (le_of_lt (Real.exp_pos _)) (le_of_lt hC_pos))
        have hw0 := rpow_le_one_add_sq_rpow_div_two (norm_nonneg ξ) hs
        simp only [g₀, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
          abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2) (s / 2))]
        calc ‖ξ‖ ^ s * |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖| * ‖f₀‖ * |cutoffHigh σ σ₁ σ₂ ‖ξ‖|
            ≤ ‖ξ‖ ^ s * |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖| * ‖f₀‖ * 1 := by gcongr
          _ = |targetKernelHat0 σ σ₁ σ₂ t ‖ξ‖| * (‖ξ‖ ^ s * ‖f₀‖) := by ring
          _ ≤ C * Real.exp (-c * t) * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) * ‖f₀‖) :=
              mul_le_mul hb0 (mul_le_mul_of_nonneg_right hw0 (norm_nonneg _))
                (by positivity) (by positivity)
      · have hexp1 : Real.exp (-c₁ * t) ≤ Real.exp (-c * t) :=
          Real.exp_le_exp.mpr (by nlinarith [min_le_right c₀ c₁])
        have hb1 : Cw * (‖ξ‖ ^ (2 * σ₂) * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖|) ≤
            C * Real.exp (-c * t) := by
          calc Cw * (‖ξ‖ ^ (2 * σ₂) * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖|)
              ≤ Cw * (C₁ * Real.exp (-c₁ * t)) :=
                mul_le_mul_of_nonneg_left (hk1 t ht ‖ξ‖ hhi) (le_of_lt hCw_pos)
            _ = (Cw * C₁) * Real.exp (-c₁ * t) := by ring
            _ ≤ C * Real.exp (-c * t) :=
                mul_le_mul (le_max_right _ _) hexp1 (le_of_lt (Real.exp_pos _)) (le_of_lt hC_pos)
        have hw1 := rpow_le_mul_rpow_besselWeight_max hr₀_pos hhi (s := s) (σ₂ := σ₂)
        simp only [g₁, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) s),
          abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)
            (max (s - 2 * σ₂) 0 / 2))]
        calc ‖ξ‖ ^ s * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| * ‖f₁‖ * |cutoffHigh σ σ₁ σ₂ ‖ξ‖|
            ≤ ‖ξ‖ ^ s * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| * ‖f₁‖ * 1 := by gcongr
          _ ≤ (Cw * ‖ξ‖ ^ (2 * σ₂) * (1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2)) *
                |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖| * ‖f₁‖ * 1 := by gcongr
          _ = (Cw * (‖ξ‖ ^ (2 * σ₂) * |targetKernelHat1 σ σ₁ σ₂ t ‖ξ‖|)) *
                ((1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2) * ‖f₁‖) := by ring
          _ ≤ C * Real.exp (-c * t) * ((1 + ‖ξ‖ ^ 2) ^ (max (s - 2 * σ₂) 0 / 2) * ‖f₁‖) :=
              mul_le_mul hb1 le_rfl (by positivity) (by positivity)
  have hK_nonneg : 0 ≤ C * Real.exp (-c * t) := by positivity
  have hle_enn : eLpNorm (fun ξ : E ↦
        ((‖ξ‖ ^ s : ℝ) : ℂ) * solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ *
          (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume ≤
      ENNReal.ofReal (C * Real.exp (-c * t) * (‖u₀‖ + ‖u₁‖)) := by
    calc eLpNorm (fun ξ : E ↦
            ((‖ξ‖ ^ s : ℝ) : ℂ) * solFourier σ σ₁ σ₂ hs u₀ u₁ t ξ *
              (cutoffHigh σ σ₁ σ₂ ‖ξ‖ : ℂ)) 2 volume
        ≤ eLpNorm dom 2 volume :=
          eLpNorm_mono_real (aestronglyMeasurable_highFreq_solFourier σ σ₁ σ₂ hs u₀ u₁ t) hpw
      _ ≤ eLpNorm ((C * Real.exp (-c * t)) • (fun ξ ↦ ‖g₀ ξ‖)) 2 volume +
            eLpNorm ((C * Real.exp (-c * t)) • (fun ξ ↦ ‖g₁ ξ‖)) 2 volume :=
          eLpNorm_add_le one_le_two
      _ = ENNReal.ofReal (C * Real.exp (-c * t)) * eLpNorm g₀ 2 volume +
            ENNReal.ofReal (C * Real.exp (-c * t)) * eLpNorm g₁ 2 volume := by
          rw [eLpNorm_const_smul, eLpNorm_const_smul,
            eLpNorm_norm g₀ hb₀.1.aestronglyMeasurable,
            eLpNorm_norm g₁ hb₁.1.aestronglyMeasurable,
            Real.eNorm_eq_ofReal hK_nonneg]
      _ = ENNReal.ofReal (C * Real.exp (-c * t) * (‖u₀‖ + ‖u₁‖)) := by
          rw [hb₀.2, hb₁.2, ← ENNReal.ofReal_mul hK_nonneg, ← ENNReal.ofReal_mul hK_nonneg,
            ← ENNReal.ofReal_add (mul_nonneg hK_nonneg (norm_nonneg u₀))
              (mul_nonneg hK_nonneg (norm_nonneg u₁)), mul_add]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hK_nonneg (add_nonneg (norm_nonneg u₀) (norm_nonneg u₁))))

end

end

end Papers.arxiv_2409_04287
