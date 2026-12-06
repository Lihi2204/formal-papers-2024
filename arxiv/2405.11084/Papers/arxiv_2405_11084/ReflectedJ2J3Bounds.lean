module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11084.ContourSetup

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import Papers.arxiv_2405_11084.ConreyGhoshGonek
import Papers.arxiv_2405_11084.DirichletCoeffs
import Papers.arxiv_2405_11084.OscillatorySeriesBound

/-!
# Reflected Contour Integrals (`J₂` and `J₃`)

This module formalizes Sections 3.4 and 3.5 of W. D. Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`):

1. **Reflected `log π` integral (`contourJ2_bound`, `\eqref{eq:J2bound}`)**:
   `J₂ ≪ Δ + Tbf * L ^ (-Theta + 1)`.
2. **Reflected digamma integral (`contourJ3_asymptotic`, `\eqref{eq:J3estimate}`)**:
   `J₃ = (p ^ (-i y) / (2π)) * Δ * log Tbf + O(Δ + Tbf * L ^ (-Theta + 2))`.

Both estimates are derived unconditionally from a shared decomposition of the twisted
`χ`-zeta vertical integral `twistedZetaInt` for `j ∈ {0, 1, -1}` using the Dirichlet series
for `ζ(s - i y)`, `conrey_ghosh_gonek_chi_integral`, and `technical_oscillatory_denom_bound`.

## Main declarations

* `Papers.arxiv_2405_11084.contourJ2_bound` (`\eqref{eq:J2bound}`)
* `Papers.arxiv_2405_11084.contourJ3_asymptotic` (`\eqref{eq:J3estimate}`)

## Source correspondence

* `shiftzeta_v2.tex` (`arXiv:2405.11084v2`, Sections 3.4–3.5):
  - `\eqref{eq:J2bound}`: `contourJ2_bound`.
  - `\eqref{eq:J3estimate}`: `contourJ3_asymptotic`.

## Formalization Notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2405_11084

/-! ### Local definitional equations for imported helpers and shared CGG-twisted zeta integrals -/

private lemma cggFactor_zero (s : ℂ) : cggFactor 0 s = 1 := rfl
private lemma cggFactor_one (s : ℂ) : cggFactor 1 s = Complex.digamma (s / 2) := rfl
private lemma cggFactor_neg_one (s : ℂ) : cggFactor (-1) s = Complex.digamma ((1 - s) / 2) := rfl

private lemma cggMainFactor_zero (v : ℝ) : cggMainFactor 0 v = 1 := rfl

private lemma cggMainFactor_one (v : ℝ) :
    cggMainFactor 1 v = Complex.log ((Real.pi * v : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I / 2 := rfl

private lemma cggMainFactor_neg_one (v : ℝ) :
    cggMainFactor (-1) v = Complex.log ((Real.pi * v : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I / 2 :=
  rfl

private lemma deltaSpan_eq (T₁ T₂ : ℝ) : deltaSpan T₁ T₂ = T₂ - T₁ := rfl
private lemma midHeight_eq (T₁ T₂ : ℝ) : midHeight T₁ T₂ = (1 / 2 : ℝ) * (T₁ + T₂) := rfl

private lemma subExpScale_eq (Tbf : ℝ) :
    subExpScale Tbf = Real.exp (Real.log Tbf / Real.log (Real.log Tbf)) := rfl

private lemma primeScaleUpper_eq (y Tbf Theta : ℝ) :
    primeScaleUpper y Tbf Theta = Real.exp (Real.pi / |y|) * (Tbf * (subExpScale Tbf) ^ (-Theta)) :=
  rfl

private lemma contourJ2_eq (y x T₁ T₂ : ℝ) :
    contourJ2 y x T₁ T₂ =
      (-((x : ℂ) * (Real.log Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) *
        ∫ t in T₁..T₂,
          riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
          PaperLib.RiemannZeta.chiFactor
            (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I)) := rfl

private lemma contourJ3_eq (y x T₁ T₂ : ℝ) :
    contourJ3 y x T₁ T₂ =
      ((x : ℂ) / (4 * (Real.pi : ℂ))) *
        ∫ t in T₁..T₂,
          (Complex.digamma (((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) / 2) +
            Complex.digamma ((1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I)) / 2)) *
          riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
          PaperLib.RiemannZeta.chiFactor
            (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I)) := rfl

private noncomputable def twistedZetaIntegrand (j : ℤ) (y x t : ℝ) : ℂ :=
  cggFactor j ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) *
    riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
    PaperLib.RiemannZeta.chiFactor
      (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
    (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I))

private noncomputable def twistedZetaInt (j : ℤ) (y x T₁ T₂ : ℝ) : ℂ :=
  ((x : ℂ) / (2 * (Real.pi : ℂ))) * ∫ t in T₁..T₂, twistedZetaIntegrand j y x t

private lemma continuousOn_cggFactor_mul_chiFactor {y x T₁ T₂ : ℝ} {j : ℤ}
    (hc : 1 < rightAbscissa x) (hT₁ : 10 * (|y| + 1) ≤ T₁)
    (hj : j = 0 ∨ j = 1 ∨ j = -1) :
    ContinuousOn
      (fun t : ℝ ↦
        PaperLib.RiemannZeta.chiFactor
            (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
          cggFactor j ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I))
      (Icc T₁ T₂) := by
  set c := rightAbscissa x
  have hopen_im : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  have hopen_re : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hdig : DifferentiableOn ℂ Complex.digamma {w : ℂ | w.im ≠ 0} := by
    have hG : DifferentiableOn ℂ Complex.Gamma {w : ℂ | w.im ≠ 0} := fun w hw ↦
      (Complex.differentiableAt_Gamma w fun m hm ↦
        hw (by simpa using congrArg Complex.im hm)).differentiableWithinAt
    have hG' : DifferentiableOn ℂ (deriv Complex.Gamma) {w : ℂ | w.im ≠ 0} :=
      hG.deriv hopen_im
    rw [Complex.digamma_def]
    exact (hG'.div hG fun w hw ↦ Complex.Gamma_ne_zero fun m hm ↦
      hw (by simpa using congrArg Complex.im hm)).congr fun w _ ↦ logDeriv_apply _ _
  intro t ht
  have ht_pos : 0 < t := by linarith [ht.1, abs_nonneg y]
  have hχ : ContinuousAt
      (fun u : ℝ ↦
        PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (u : ℂ) * Complex.I) + (y : ℂ) * Complex.I))
      t := by
    have hz_re : (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I).re < 1 := by
      simp only [sub_re, one_re, mul_re, I_re, mul_zero, I_im, mul_one, ofReal_re, ofReal_im,
        sub_self, sub_zero, add_re, add_zero]
      linarith
    have hχ_at : ContinuousAt PaperLib.RiemannZeta.chiFactor
        ((fun u : ℝ ↦ 1 - ((c : ℂ) - (u : ℂ) * Complex.I) + (y : ℂ) * Complex.I) t) :=
      PaperLib.RiemannZeta.differentiableOn_chiFactor.continuousOn.continuousAt
        (hopen_re.mem_nhds hz_re)
    have hw_cont : ContinuousAt
        (fun u : ℝ ↦ 1 - ((c : ℂ) - (u : ℂ) * Complex.I) + (y : ℂ) * Complex.I) t := by
      fun_prop
    exact ContinuousAt.comp (g := PaperLib.RiemannZeta.chiFactor) hχ_at hw_cont
  have hf : ContinuousAt (fun u : ℝ ↦ cggFactor j ((c : ℂ) - (u : ℂ) * Complex.I)) t := by
    rcases hj with rfl | rfl | rfl
    · simp_rw [cggFactor_zero]; exact continuousAt_const
    · simp_rw [cggFactor_one]
      have him : (((c : ℂ) - (t : ℂ) * Complex.I) / 2).im ≠ 0 := by simp; linarith
      exact ContinuousAt.comp
        (hdig.continuousOn.continuousAt (hopen_im.mem_nhds him)) (by fun_prop)
    · simp_rw [cggFactor_neg_one]
      have him : ((1 - ((c : ℂ) - (t : ℂ) * Complex.I)) / 2).im ≠ 0 := by simp; linarith
      exact ContinuousAt.comp
        (hdig.continuousOn.continuousAt (hopen_im.mem_nhds him)) (by fun_prop)
  exact (hχ.mul hf).continuousWithinAt

private lemma continuousOn_twistedZetaIntegrand {y x T₁ T₂ : ℝ} {j : ℤ}
    (hx : 0 < x) (hc : 1 < rightAbscissa x) (hT₁ : 10 * (|y| + 1) ≤ T₁)
    (hj : j = 0 ∨ j = 1 ∨ j = -1) :
    ContinuousOn (twistedZetaIntegrand j y x) (Icc T₁ T₂) := by
  set c := rightAbscissa x
  have hcf := continuousOn_cggFactor_mul_chiFactor (T₂ := T₂) hc hT₁ hj
  have hζ : ContinuousOn
      (fun t : ℝ ↦ riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I))
      (Icc T₁ T₂) := by
    intro t _
    have hne1 : (c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I ≠ 1 := by
      intro h1
      have hre := congrArg Complex.re h1
      simp at hre; linarith
    have hsub : ContinuousAt
        (fun u : ℝ ↦ (c : ℂ) - (u : ℂ) * Complex.I - (y : ℂ) * Complex.I) t := by
      fun_prop
    exact ((differentiableAt_riemannZeta hne1).continuousAt.comp
      (f := fun u : ℝ ↦ (c : ℂ) - (u : ℂ) * Complex.I - (y : ℂ) * Complex.I)
      hsub).continuousWithinAt
  have hpow : ContinuousOn (fun t : ℝ ↦ (x : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)))
      (Icc T₁ T₂) := by
    refine Continuous.continuousOn ?_
    exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have heq : EqOn (twistedZetaIntegrand j y x)
      (fun t : ℝ ↦
        (PaperLib.RiemannZeta.chiFactor
            (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
          cggFactor j ((c : ℂ) - (t : ℂ) * Complex.I)) *
          riemannZeta ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)))
      (Icc T₁ T₂) := fun t _ ↦ by
    dsimp [twistedZetaIntegrand, c]; ring
  exact ((hcf.mul hζ).mul hpow).congr heq

private lemma contourJ2_eq_neg_log_pi_mul_twistedZetaInt (y x T₁ T₂ : ℝ) :
    contourJ2 y x T₁ T₂ = -(Real.log Real.pi : ℂ) * twistedZetaInt 0 y x T₁ T₂ := by
  rw [contourJ2_eq]
  dsimp only [twistedZetaInt, twistedZetaIntegrand]
  have heq : (fun t : ℝ ↦
      riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
        PaperLib.RiemannZeta.chiFactor
          (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I))) =
      fun t : ℝ ↦
        cggFactor 0 ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) *
          riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
          PaperLib.RiemannZeta.chiFactor
            (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I)) := by
    ext t; rw [cggFactor_zero, one_mul]
  rw [heq]
  ring

private lemma contourJ3_eq_half_add_half {y x T₁ T₂ : ℝ} (hx : 0 < x)
    (hc : 1 < rightAbscissa x) (hT₁ : 10 * (|y| + 1) ≤ T₁) (h12 : T₁ < T₂) :
    contourJ3 y x T₁ T₂ =
      (1 / 2 : ℂ) * twistedZetaInt 1 y x T₁ T₂ +
        (1 / 2 : ℂ) * twistedZetaInt (-1) y x T₁ T₂ := by
  have hint1 : IntervalIntegrable (twistedZetaIntegrand 1 y x) volume T₁ T₂ :=
    (continuousOn_twistedZetaIntegrand hx hc hT₁ (Or.inr (Or.inl rfl))).intervalIntegrable_of_Icc
      h12.le
  have hint2 : IntervalIntegrable (twistedZetaIntegrand (-1) y x) volume T₁ T₂ :=
    (continuousOn_twistedZetaIntegrand hx hc hT₁ (Or.inr (Or.inr rfl))).intervalIntegrable_of_Icc
      h12.le
  have heq : (fun t : ℝ ↦
      (Complex.digamma (((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) / 2) +
          Complex.digamma ((1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I)) / 2)) *
        riemannZeta ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) *
        PaperLib.RiemannZeta.chiFactor
          (1 - ((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((rightAbscissa x : ℂ) - (t : ℂ) * Complex.I))) =
      fun t : ℝ ↦ twistedZetaIntegrand 1 y x t + twistedZetaIntegrand (-1) y x t := by
    ext t
    dsimp only [twistedZetaIntegrand]
    rw [cggFactor_one, cggFactor_neg_one]
    ring
  rw [contourJ3_eq]
  dsimp only [twistedZetaInt]
  rw [heq, intervalIntegral.integral_add hint1 hint2]
  ring

/-! ### Parameter bounds and oscillatory error series estimate -/

private lemma prime_range_extra_bounds {y Theta T₁ T₂ : ℝ} {p : ℕ}
    (hTheta : 2 ≤ Theta)
    (hT₀ : Real.exp (40 * Real.pi * Real.exp (Real.pi / |y|) + Real.exp 7) ≤ midHeight T₁ T₂)
    (hT₁ : 10 * (|y| + 1) ≤ T₁) (h12 : T₁ < T₂) (h21 : T₂ < 2 * T₁)
    (hTbf : Real.exp (Real.exp 7) ≤ midHeight T₁ T₂)
    (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log (midHeight T₁ T₂)))
    (hll_y : |y|⁻¹ ≤ Real.log (midHeight T₁ T₂) / Real.log (Real.log (midHeight T₁ T₂)))
    (hp : p.Prime)
    (hx_lo : primeScaleLower (midHeight T₁ T₂) Theta ≤ (p : ℝ))
    (hx_hi : (p : ℝ) ≤ primeScaleUpper y (midHeight T₁ T₂) Theta) :
    let Tbf := midHeight T₁ T₂
    let L := subExpScale Tbf
    let c := rightAbscissa (p : ℝ)
    10 ≤ p ∧
      20 * Real.pi * (p : ℝ) ≤ T₁ + y ∧
      Tbf ^ (-1 / 2 : ℝ) ≤ L ^ (-Theta) ∧
      (T₁ + y) ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf * L ^ (-Theta) ∧
      (T₂ + y) ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf * L ^ (-Theta) ∧
      Real.log (T₁ + y) ≤ 2 * Real.log Tbf ∧
      Real.log (T₂ + y) ≤ 2 * Real.log Tbf ∧
      Real.sqrt (T₁ + y) ≤ 2 * Tbf ^ (1 / 2 : ℝ) ∧
      Real.sqrt (T₂ + y) ≤ 2 * Tbf ^ (1 / 2 : ℝ) := by
  set Tbf := midHeight T₁ T₂
  set L := subExpScale Tbf
  set c := rightAbscissa (p : ℝ)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  obtain ⟨hlog1096, _, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨hL_gt1, hlog_le_L, _, _⟩ := subExpScale_bounds hTbf
  obtain ⟨_, hlogp_lo, _, hc_gt1, hc_le2, _⟩ :=
    log_prime_approx hTheta hTbf hll_Theta hll_y hx_lo hx_hi
  obtain ⟨_, hTbf_c⟩ := rpow_rightAbscissa_bounds hTbf hp_pos hlogp_lo
  obtain ⟨_, _, _, _, hT'1_ge10, hTbf_T'1, hT'2_Tbf⟩ := midHeight_comparability hT₁ h12 h21
  have hT'12 : T₁ + y < T₂ + y := by linarith
  have hp_ge10 : 10 ≤ p := by
    by_contra hlt; push Not at hlt
    have hp_le9 : (p : ℝ) ≤ 9 := by exact_mod_cast (by omega : p ≤ 9)
    have hlog_p9 : Real.log (p : ℝ) ≤ Real.log 9 := Real.log_le_log hp_pos hp_le9
    have hlog9 : Real.log 9 ≤ 8 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
    linarith
  have h40pi : 40 * Real.pi * Real.exp (Real.pi / |y|) ≤ L ^ Theta := by
    have h1 : 40 * Real.pi * Real.exp (Real.pi / |y|) + Real.exp 7 ≤ Real.log Tbf :=
      (Real.le_log_iff_exp_le hTbf_pos).mpr hT₀
    have h2 : 40 * Real.pi * Real.exp (Real.pi / |y|) ≤ L := by
      linarith [Real.exp_pos 7]
    have h3 : L ≤ L ^ Theta := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith : (1 : ℝ) ≤ Theta)
    exact h2.trans h3
  have h20pi_p : 20 * Real.pi * (p : ℝ) ≤ T₁ + y := by
    have hL_cancel : L ^ Theta * L ^ (-Theta) = 1 := by
      rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
    have h40_prime : 40 * Real.pi * primeScaleUpper y Tbf Theta ≤ Tbf := by
      rw [primeScaleUpper_eq]
      calc 40 * Real.pi * (Real.exp (Real.pi / |y|) * (Tbf * L ^ (-Theta)))
          = (40 * Real.pi * Real.exp (Real.pi / |y|)) * Tbf * L ^ (-Theta) := by ring
        _ ≤ L ^ Theta * Tbf * L ^ (-Theta) := by gcongr
        _ = Tbf * (L ^ Theta * L ^ (-Theta)) := by ring
        _ = Tbf := by rw [hL_cancel, mul_one]
    have h40p : 40 * Real.pi * (p : ℝ) ≤ Tbf :=
      (mul_le_mul_of_nonneg_left hx_hi (by positivity)).trans h40_prime
    linarith
  have hTbf_neg_half : Tbf ^ (-1 / 2 : ℝ) ≤ L ^ (-Theta) := by
    have hdiv : Theta / Real.log (Real.log Tbf) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have h2Theta : 2 * Theta ≤ Theta ^ 2 := by nlinarith
      linarith
    have hlog_bd : Theta * (Real.log Tbf / Real.log (Real.log Tbf)) ≤ (1 / 2) * Real.log Tbf := by
      calc Theta * (Real.log Tbf / Real.log (Real.log Tbf))
          = (Theta / Real.log (Real.log Tbf)) * Real.log Tbf := by ring
        _ ≤ (1 / 2) * Real.log Tbf := by gcongr
    have hL_le_half : L ^ Theta ≤ Tbf ^ (1 / 2 : ℝ) := by
      dsimp only [L]; rw [subExpScale_eq]
      rw [← Real.exp_mul, mul_comm _ Theta, Real.rpow_def_of_pos hTbf_pos, mul_comm (Real.log Tbf)]
      exact Real.exp_le_exp.mpr hlog_bd
    calc Tbf ^ (-1 / 2 : ℝ) = (Tbf ^ (1 / 2 : ℝ))⁻¹ := by
          rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hTbf_pos.le]
      _ ≤ (L ^ Theta)⁻¹ := inv_anti₀ (by positivity) hL_le_half
      _ = L ^ (-Theta) := (Real.rpow_neg (by linarith) Theta).symm
  have h3Tbf_pow : (3 * Tbf) ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf * L ^ (-Theta) := by
    have hpow_3 : (3 : ℝ) ^ (c - 1 / 2) ≤ 9 := by
      calc (3 : ℝ) ^ (c - 1 / 2) ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 9 := by norm_num
    have hsplit : Tbf ^ (c - 1 / 2) = Tbf ^ c * Tbf ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hTbf_pos]; congr 1; ring
    calc (3 * Tbf) ^ (c - 1 / 2) = (3 : ℝ) ^ (c - 1 / 2) * Tbf ^ (c - 1 / 2) :=
          Real.mul_rpow (by norm_num) hTbf_pos.le
      _ ≤ 9 * (Tbf ^ c * Tbf ^ (-1 / 2 : ℝ)) := by rw [← hsplit]; gcongr
      _ ≤ 9 * ((Real.exp 2 * Tbf) * L ^ (-Theta)) := by gcongr
      _ = 9 * Real.exp 2 * Tbf * L ^ (-Theta) := by ring
  have hc_sub_nn : 0 ≤ c - 1 / 2 := by linarith
  have hT'1_pow : (T₁ + y) ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf * L ^ (-Theta) :=
    (Real.rpow_le_rpow (by linarith) (by linarith) hc_sub_nn).trans h3Tbf_pow
  have hT'2_pow : (T₂ + y) ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf * L ^ (-Theta) :=
    (Real.rpow_le_rpow (by linarith) hT'2_Tbf hc_sub_nn).trans h3Tbf_pow
  have hlog_T'2 : Real.log (T₂ + y) ≤ 2 * Real.log Tbf := by
    have h1 : Real.log (T₂ + y) ≤ Real.log (3 * Tbf) := Real.log_le_log (by linarith) hT'2_Tbf
    rw [Real.log_mul (by norm_num) hTbf_pos.ne'] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hlog_T'1 : Real.log (T₁ + y) ≤ 2 * Real.log Tbf :=
    (Real.log_le_log (by linarith) hT'12.le).trans hlog_T'2
  have hsqrt_T'2 : Real.sqrt (T₂ + y) ≤ 2 * Tbf ^ (1 / 2 : ℝ) := by
    have h1 : Real.sqrt (T₂ + y) ≤ Real.sqrt (3 * Tbf) := Real.sqrt_le_sqrt hT'2_Tbf
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow Tbf] at h1
    have hsqrt3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith only [h1, hsqrt3, Real.rpow_nonneg hTbf_pos.le (1 / 2 : ℝ)]
  have hsqrt_T'1 : Real.sqrt (T₁ + y) ≤ 2 * Tbf ^ (1 / 2 : ℝ) :=
    (Real.sqrt_le_sqrt hT'12.le).trans hsqrt_T'2
  exact ⟨hp_ge10, h20pi_p, hTbf_neg_half, hT'1_pow, hT'2_pow, hlog_T'1, hlog_T'2,
    hsqrt_T'1, hsqrt_T'2⟩

private lemma cgg_baseErr_sum_bound {C_osc : ℝ} (hC_osc : 0 < C_osc)
    (hosc : ∀ (x t : ℝ), 10 ≤ x → 10 * x ≤ t →
      let c := 1 + 1 / Real.log x
      Summable (fun n : ℕ ↦
        if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * x| + Real.sqrt t))) ∧
      ∑' n : ℕ,
        (if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * x| + Real.sqrt t))) ≤
          C_osc * ((x + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) +
            (Real.log x) ^ 2 / t))
    {y Theta T₁ T₂ : ℝ} {p : ℕ} (hTheta : 2 ≤ Theta)
    (hT₀ : Real.exp (40 * Real.pi * Real.exp (Real.pi / |y|) + Real.exp 7) ≤ midHeight T₁ T₂)
    (hT₁ : 10 * (|y| + 1) ≤ T₁) (h12 : T₁ < T₂) (h21 : T₂ < 2 * T₁)
    (hTbf : Real.exp (Real.exp 7) ≤ midHeight T₁ T₂)
    (hll_Theta : Theta ^ 2 ≤ Real.log (Real.log (midHeight T₁ T₂)))
    (hll_y : |y|⁻¹ ≤ Real.log (midHeight T₁ T₂) / Real.log (Real.log (midHeight T₁ T₂)))
    (hp : p.Prime)
    (hx_lo : primeScaleLower (midHeight T₁ T₂) Theta ≤ (p : ℝ))
    (hx_hi : (p : ℝ) ≤ primeScaleUpper y (midHeight T₁ T₂) Theta)
    (N : ℕ) :
    let Tbf := midHeight T₁ T₂
    let L := subExpScale Tbf
    let c := rightAbscissa (p : ℝ)
    ∑ n ∈ Finset.Icc 1 N,
      (1 / (n : ℝ) ^ c) *
        ((T₁ + y) ^ (c - 1 / 2) +
          (T₁ + y) ^ (c + 1 / 2) / (|(T₁ + y) - 2 * Real.pi * (n : ℝ) * p| +
            (T₁ + y) ^ (1 / 2 : ℝ)) +
          (T₂ + y) ^ (c + 1 / 2) / (|(T₂ + y) - 2 * Real.pi * (n : ℝ) * p| +
            (T₂ + y) ^ (1 / 2 : ℝ))) ≤
      (45 * Real.exp 2 + 288 * Real.exp 2 / (Real.log 2) ^ 2 +
        (2 * C_osc / Real.log 2) *
          (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2)) *
        (Tbf * L ^ (-Theta + 1)) := by
  set Tbf := midHeight T₁ T₂
  set L := subExpScale Tbf
  set c := rightAbscissa (p : ℝ)
  set T'₁ := T₁ + y
  set T'₂ := T₂ + y
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  obtain ⟨hlog1096, _, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨hL_gt1, hlog_le_L, hlog2_le_L, _⟩ := subExpScale_bounds hTbf
  obtain ⟨_, _, _, _, _, _, hT'2_Tbf⟩ := midHeight_comparability hT₁ h12 h21
  have hT'12 : T'₁ < T'₂ := by dsimp [T'₁, T'₂]; linarith only [h12]
  have hT'1_pos : 0 < T'₁ := by linarith only [hT₁, abs_nonneg y, neg_abs_le y]
  have hT'2_pos : 0 < T'₂ := by linarith only [hT'1_pos, hT'12]
  obtain ⟨_, hlogp_lo, hlogp_hi, hc_gt1, _, hp_pos⟩ :=
    log_prime_approx hTheta hTbf hll_Theta hll_y hx_lo hx_hi
  obtain ⟨hp_ge10, h20pi_p, hTbf_neg_half, hT'1_pow, hT'2_pow, hlog_T'1, hlog_T'2,
    hsqrt_T'1, hsqrt_T'2⟩ :=
    prime_range_extra_bounds hTheta hT₀ hT₁ h12 h21 hTbf hll_Theta hll_y hp hx_lo hx_hi
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_neg_le : L ^ (-Theta) ≤ L ^ (-Theta + 1) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith only [])
  have hL_split : L ^ (-Theta) * L = L ^ (-Theta + 1) := by
    nth_rw 2 [← Real.rpow_one L]
    rw [← Real.rpow_add (by linarith only [hL_gt1])]
  have hlogp_sq_le : (Real.log (p : ℝ)) ^ 2 ≤ 4 * L := by
    have h1 : (Real.log (p : ℝ)) ^ 2 ≤ (2 * Real.log Tbf) ^ 2 :=
      sq_le_sq' (by linarith only [hlog1096, hlogp_lo]) hlogp_hi
    have h2 : (2 * Real.log Tbf) ^ 2 = 4 * (Real.log Tbf) ^ 2 := by ring
    linarith only [h1, h2, hlog2_le_L]
  let term : ℕ → ℝ := fun n ↦
    (1 / (n : ℝ) ^ c) *
      (T'₁ ^ (c - 1 / 2) +
        T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| + T'₁ ^ (1 / 2 : ℝ)) +
        T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (n : ℝ) * p| + T'₂ ^ (1 / 2 : ℝ)))
  rcases eq_or_ne N 0 with rfl | _hN0
  · simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]; positivity
  have hsplit_sum : ∑ n ∈ Finset.Icc 1 N, term n =
      term 1 + ∑ n ∈ Finset.Icc 2 N, term n := by
    have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have hn1_bound : term 1 ≤ 45 * Real.exp 2 * (Tbf * L ^ (-Theta + 1)) := by
    have hpi_p_nn : 0 ≤ 2 * Real.pi * (p : ℝ) := by positivity
    have hpi2 : 2 * Real.pi * (p : ℝ) ≤ T'₁ / 2 := by linarith only [h20pi_p, hpi_p_nn]
    have hden1 : T'₁ / 2 ≤ |T'₁ - 2 * Real.pi * (p : ℝ)| + T'₁ ^ (1 / 2 : ℝ) := by
      linarith only [hpi2, le_abs_self (T'₁ - 2 * Real.pi * (p : ℝ)),
        Real.rpow_nonneg hT'1_pos.le (1 / 2 : ℝ)]
    have hden2 : T'₂ / 2 ≤ |T'₂ - 2 * Real.pi * (p : ℝ)| + T'₂ ^ (1 / 2 : ℝ) := by
      linarith only [hpi2, hT'12, le_abs_self (T'₂ - 2 * Real.pi * (p : ℝ)),
        Real.rpow_nonneg hT'2_pos.le (1 / 2 : ℝ)]
    have hq1 : T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (p : ℝ)| + T'₁ ^ (1 / 2 : ℝ)) ≤
        2 * T'₁ ^ (c - 1 / 2) := by
      calc T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (p : ℝ)| + T'₁ ^ (1 / 2 : ℝ))
          ≤ T'₁ ^ (c + 1 / 2) / (T'₁ / 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hT'1_pos.le _) (by positivity) hden1
        _ = 2 * (T'₁ ^ (c + 1 / 2) * T'₁ ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [hT'1_pos.ne']
        _ = 2 * T'₁ ^ (c - 1 / 2) := by
            rw [← Real.rpow_add hT'1_pos, show c + 1 / 2 + (-1 : ℝ) = c - 1 / 2 by ring]
    have hq2 : T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (p : ℝ)| + T'₂ ^ (1 / 2 : ℝ)) ≤
        2 * T'₂ ^ (c - 1 / 2) := by
      calc T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (p : ℝ)| + T'₂ ^ (1 / 2 : ℝ))
          ≤ T'₂ ^ (c + 1 / 2) / (T'₂ / 2) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hT'2_pos.le _) (by positivity) hden2
        _ = 2 * (T'₂ ^ (c + 1 / 2) * T'₂ ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; field_simp [hT'2_pos.ne']
        _ = 2 * T'₂ ^ (c - 1 / 2) := by
            rw [← Real.rpow_add hT'2_pos, show c + 1 / 2 + (-1 : ℝ) = c - 1 / 2 by ring]
    dsimp [term]
    simp only [Nat.cast_one, mul_one, Real.one_rpow, div_one, one_mul]
    calc T'₁ ^ (c - 1 / 2) +
          T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (p : ℝ)| + T'₁ ^ (1 / 2 : ℝ)) +
          T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (p : ℝ)| + T'₂ ^ (1 / 2 : ℝ))
        ≤ T'₁ ^ (c - 1 / 2) + 2 * T'₁ ^ (c - 1 / 2) + 2 * T'₂ ^ (c - 1 / 2) :=
          add_le_add (add_le_add le_rfl hq1) hq2
      _ ≤ 9 * Real.exp 2 * Tbf * L ^ (-Theta) +
          2 * (9 * Real.exp 2 * Tbf * L ^ (-Theta)) +
          2 * (9 * Real.exp 2 * Tbf * L ^ (-Theta)) := by gcongr
      _ = 45 * Real.exp 2 * Tbf * L ^ (-Theta) := by ring
      _ ≤ 45 * Real.exp 2 * Tbf * L ^ (-Theta + 1) := by gcongr
      _ = 45 * Real.exp 2 * (Tbf * L ^ (-Theta + 1)) := by ring
  have hpart1 : ∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ c) * T'₁ ^ (c - 1 / 2) ≤
      (288 * Real.exp 2 / (Real.log 2) ^ 2) * (Tbf * L ^ (-Theta + 1)) := by
    have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith only [hlog1096, hlogp_lo]
    have heps0 : 0 < 1 / Real.log (p : ℝ) := div_pos one_pos hlogp_pos
    have heps1 : 1 / Real.log (p : ℝ) ≤ 1 := by
      rw [div_le_one hlogp_pos]; linarith only [hlog1096, hlogp_lo]
    obtain ⟨hsumm_log, htsum_log⟩ := log_div_rpow_summable_and_bound heps0 heps1
    have hlog_inv : ∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ c) ≤
        (8 / (Real.log 2) ^ 2) * (Real.log (p : ℝ)) ^ 2 := by
      have hle_n : ∀ n ∈ Finset.Icc 2 N,
          1 / (n : ℝ) ^ c ≤ (1 / Real.log 2) * (Real.log n / (n : ℝ) ^ (1 + 1 / Real.log p)) := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hlogn : Real.log 2 ≤ Real.log n :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
        have hc_eq : c = 1 + 1 / Real.log (p : ℝ) := rfl
        rw [← hc_eq]
        calc 1 / (n : ℝ) ^ c = (Real.log 2 / Real.log 2) / (n : ℝ) ^ c := by
              rw [div_self hlog2_pos.ne']
          _ ≤ (Real.log n / Real.log 2) / (n : ℝ) ^ c := by gcongr
          _ = (1 / Real.log 2) * (Real.log n / (n : ℝ) ^ c) := by ring
      calc ∑ n ∈ Finset.Icc 2 N, 1 / (n : ℝ) ^ c
          ≤ ∑ n ∈ Finset.Icc 2 N,
              (1 / Real.log 2) * (Real.log n / (n : ℝ) ^ (1 + 1 / Real.log p)) :=
            Finset.sum_le_sum hle_n
        _ = (1 / Real.log 2) * ∑ n ∈ Finset.Icc 2 N,
              Real.log n / (n : ℝ) ^ (1 + 1 / Real.log p) := by rw [← Finset.mul_sum]
        _ ≤ (1 / Real.log 2) * ∑' n : ℕ, Real.log n / (n : ℝ) ^ (1 + 1 / Real.log p) := by
            gcongr
            exact hsumm_log.sum_le_tsum _ fun k _ ↦
              div_nonneg (Real.log_natCast_nonneg k) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        _ ≤ (1 / Real.log 2) * (8 / (Real.log 2 * (1 / Real.log (p : ℝ)) ^ 2)) := by
            gcongr
        _ = (8 / (Real.log 2) ^ 2) * (Real.log (p : ℝ)) ^ 2 := by
            field_simp [hlog2_pos.ne']
    rw [← Finset.sum_mul]
    calc (∑ n ∈ Finset.Icc 2 N, 1 / (n : ℝ) ^ c) * T'₁ ^ (c - 1 / 2)
        ≤ ((8 / (Real.log 2) ^ 2) * (4 * L)) * (9 * Real.exp 2 * Tbf * L ^ (-Theta)) := by
          gcongr; exact hlog_inv.trans (mul_le_mul_of_nonneg_left hlogp_sq_le (by positivity))
      _ = (288 * Real.exp 2 / (Real.log 2) ^ 2) * (Tbf * (L ^ (-Theta) * L)) := by ring
      _ = (288 * Real.exp 2 / (Real.log 2) ^ 2) * (Tbf * L ^ (-Theta + 1)) := by rw [hL_split]
  have hosc_t : ∀ t : ℝ, 10 * (p : ℝ) ≤ t → t ≤ 3 * Tbf →
      Real.log t ≤ 2 * Real.log Tbf → Real.sqrt t ≤ 2 * Tbf ^ (1 / 2 : ℝ) →
      t ^ (c - 1 / 2) ≤ 9 * Real.exp 2 * Tbf * L ^ (-Theta) →
      ∑ n ∈ Finset.Icc 2 N,
          (1 / (n : ℝ) ^ c) * (t ^ (c + 1 / 2) / (|t - 2 * Real.pi * (n : ℝ) * p| +
            t ^ (1 / 2 : ℝ))) ≤
        (C_osc / Real.log 2) * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
          (Tbf * L ^ (-Theta + 1)) := by
    intro t hpt _ht_le hlogt_le hsqrtt_le ht_pow
    have hp_real : (10 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge10
    have ht_pos : 0 < t := by linarith only [hp_pos, hpt]
    obtain ⟨hsumm_o, htsum_o⟩ := hosc (p : ℝ) t hp_real hpt
    have hpt_le : ∀ n ∈ Finset.Icc 2 N,
        (1 / (n : ℝ) ^ c) * (t ^ (c + 1 / 2) / (|t - 2 * Real.pi * (n : ℝ) * p| +
          t ^ (1 / 2 : ℝ))) ≤
        (t ^ (c + 1 / 2) / Real.log 2) *
          (if n < 2 then 0
          else Real.log n / ((n : ℝ) ^ (1 + 1 / Real.log (p : ℝ)) *
            (|t - 2 * Real.pi * (n : ℝ) * (p : ℝ)| + Real.sqrt t))) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [ite_eq_right (not_lt.mpr hn2), ← Real.sqrt_eq_rpow]
      have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hc_eq : c = 1 + 1 / Real.log (p : ℝ) := rfl
      have hden_pos : 0 < |t - 2 * Real.pi * (n : ℝ) * p| + Real.sqrt t := by positivity
      have hn_pow_nn : 0 ≤ (n : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg n) c
      rw [← hc_eq]
      calc (1 / (n : ℝ) ^ c) * (t ^ (c + 1 / 2) / (|t - 2 * Real.pi * (n : ℝ) * p| + Real.sqrt t))
          = (t ^ (c + 1 / 2) / Real.log 2) *
              (Real.log 2 / ((n : ℝ) ^ c * (|t - 2 * Real.pi * (n : ℝ) * p| + Real.sqrt t))) := by
            field_simp [hlog2_pos.ne']
        _ ≤ (t ^ (c + 1 / 2) / Real.log 2) *
              (Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * (n : ℝ) * p| + Real.sqrt t))) := by
            gcongr
    have htsum_mul :
        t ^ (c + 1 / 2) * (((p : ℝ) + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) +
            (Real.log (p : ℝ)) ^ 2 / t) ≤
          (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) * (Tbf * L ^ (-Theta + 1)) := by
      have htc_ne : t ^ (c + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
      have hdiv_t : t ^ (c + 1 / 2) / t = t ^ (c - 1 / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
      have heq_main : t ^ (c + 1 / 2) *
            (((p : ℝ) + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) +
              (Real.log (p : ℝ)) ^ 2 / t) =
          (p : ℝ) * Real.log t + Real.sqrt t * (Real.log t) ^ 2 +
            t ^ (c - 1 / 2) * (Real.log (p : ℝ)) ^ 2 := by
        calc t ^ (c + 1 / 2) *
              (((p : ℝ) + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) +
                (Real.log (p : ℝ)) ^ 2 / t)
            = ((p : ℝ) + Real.sqrt t * Real.log t) * Real.log t +
                (t ^ (c + 1 / 2) / t) * (Real.log (p : ℝ)) ^ 2 := by
              field_simp [htc_ne]
          _ = (p : ℝ) * Real.log t + Real.sqrt t * (Real.log t) ^ 2 +
                t ^ (c - 1 / 2) * (Real.log (p : ℝ)) ^ 2 := by rw [hdiv_t]; ring
      rw [heq_main]
      have ht_ge1 : (1 : ℝ) ≤ t := by linarith only [hp_real, hpt]
      have hp_log : (p : ℝ) * Real.log t ≤
          2 * Real.exp (Real.pi / |y|) * (Tbf * L ^ (-Theta + 1)) := by
        calc (p : ℝ) * Real.log t
            ≤ (Real.exp (Real.pi / |y|) * (Tbf * L ^ (-Theta))) * (2 * Real.log Tbf) := by
              refine mul_le_mul hx_hi hlogt_le (Real.log_nonneg ht_ge1) ?_
              exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hTbf_pos.le
                (Real.rpow_nonneg (by linarith only [hL_gt1]) _))
          _ ≤ (Real.exp (Real.pi / |y|) * (Tbf * L ^ (-Theta))) * (2 * L) := by gcongr
          _ = 2 * Real.exp (Real.pi / |y|) * (Tbf * (L ^ (-Theta) * L)) := by ring
          _ = 2 * Real.exp (Real.pi / |y|) * (Tbf * L ^ (-Theta + 1)) := by rw [hL_split]
      have hsq_log : Real.sqrt t * (Real.log t) ^ 2 ≤ 8 * (Tbf * L ^ (-Theta + 1)) := by
        have hlogt_sq : (Real.log t) ^ 2 ≤ 4 * L := by
          have h1 : (Real.log t) ^ 2 ≤ (2 * Real.log Tbf) ^ 2 :=
            sq_le_sq' (by linarith only [Real.log_nonneg ht_ge1, hlog1096]) hlogt_le
          have h2 : (2 * Real.log Tbf) ^ 2 = 4 * (Real.log Tbf) ^ 2 := by ring
          linarith only [h1, h2, hlog2_le_L]
        calc Real.sqrt t * (Real.log t) ^ 2
            ≤ (2 * Tbf ^ (1 / 2 : ℝ)) * (4 * L) := by gcongr
          _ = 8 * ((Tbf * Tbf ^ (-1 / 2 : ℝ)) * L) := by
              have hhalf : Tbf ^ (1 / 2 : ℝ) = Tbf * Tbf ^ (-1 / 2 : ℝ) := by
                nth_rw 2 [← Real.rpow_one Tbf]
                rw [← Real.rpow_add hTbf_pos]; congr 1; ring
              rw [hhalf]; ring
          _ ≤ 8 * ((Tbf * L ^ (-Theta)) * L) := by gcongr
          _ = 8 * (Tbf * (L ^ (-Theta) * L)) := by ring
          _ = 8 * (Tbf * L ^ (-Theta + 1)) := by rw [hL_split]
      have ht_logp : t ^ (c - 1 / 2) * (Real.log (p : ℝ)) ^ 2 ≤
          36 * Real.exp 2 * (Tbf * L ^ (-Theta + 1)) := by
        calc t ^ (c - 1 / 2) * (Real.log (p : ℝ)) ^ 2
            ≤ (9 * Real.exp 2 * Tbf * L ^ (-Theta)) * (4 * L) := by gcongr
          _ = 36 * Real.exp 2 * (Tbf * (L ^ (-Theta) * L)) := by ring
          _ = 36 * Real.exp 2 * (Tbf * L ^ (-Theta + 1)) := by rw [hL_split]
      calc (p : ℝ) * Real.log t + Real.sqrt t * (Real.log t) ^ 2 +
            t ^ (c - 1 / 2) * (Real.log (p : ℝ)) ^ 2
          ≤ 2 * Real.exp (Real.pi / |y|) * (Tbf * L ^ (-Theta + 1)) +
              8 * (Tbf * L ^ (-Theta + 1)) + 36 * Real.exp 2 * (Tbf * L ^ (-Theta + 1)) :=
            add_le_add (add_le_add hp_log hsq_log) ht_logp
        _ = (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) * (Tbf * L ^ (-Theta + 1)) := by
            ring
    have hc_eq : c = 1 + 1 / Real.log (p : ℝ) := rfl
    calc ∑ n ∈ Finset.Icc 2 N,
            (1 / (n : ℝ) ^ c) * (t ^ (c + 1 / 2) / (|t - 2 * Real.pi * (n : ℝ) * p| +
              t ^ (1 / 2 : ℝ)))
        ≤ ∑ n ∈ Finset.Icc 2 N, (t ^ (c + 1 / 2) / Real.log 2) *
            (if n < 2 then 0
            else Real.log n / ((n : ℝ) ^ (1 + 1 / Real.log (p : ℝ)) *
              (|t - 2 * Real.pi * (n : ℝ) * (p : ℝ)| + Real.sqrt t))) :=
          Finset.sum_le_sum hpt_le
      _ = (t ^ (c + 1 / 2) / Real.log 2) * ∑ n ∈ Finset.Icc 2 N,
            (if n < 2 then 0
            else Real.log n / ((n : ℝ) ^ (1 + 1 / Real.log (p : ℝ)) *
              (|t - 2 * Real.pi * (n : ℝ) * (p : ℝ)| + Real.sqrt t))) := by
          rw [← Finset.mul_sum]
      _ ≤ (t ^ (c + 1 / 2) / Real.log 2) * ∑' n : ℕ,
            (if n < 2 then 0
            else Real.log n / ((n : ℝ) ^ (1 + 1 / Real.log (p : ℝ)) *
              (|t - 2 * Real.pi * (n : ℝ) * (p : ℝ)| + Real.sqrt t))) := by
          gcongr
          exact hsumm_o.sum_le_tsum _ fun k _ ↦ by split_ifs <;> positivity
      _ ≤ (t ^ (c + 1 / 2) / Real.log 2) *
            (C_osc * (((p : ℝ) + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) +
              (Real.log (p : ℝ)) ^ 2 / t)) := by
          gcongr
          simpa only [← hc_eq] using htsum_o
      _ = (C_osc / Real.log 2) * (t ^ (c + 1 / 2) *
            (((p : ℝ) + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) +
              (Real.log (p : ℝ)) ^ 2 / t)) := by ring
      _ ≤ (C_osc / Real.log 2) *
            ((2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) * (Tbf * L ^ (-Theta + 1))) := by
          gcongr
      _ = (C_osc / Real.log 2) * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
            (Tbf * L ^ (-Theta + 1)) := by ring
  have h10p_T'1 : 10 * (p : ℝ) ≤ T'₁ := by
    have h1 : (10 : ℝ) ≤ 20 * Real.pi := by linarith only [Real.two_le_pi]
    have h2 : 10 * (p : ℝ) ≤ 20 * Real.pi * (p : ℝ) := mul_le_mul_of_nonneg_right h1 hp_pos.le
    linarith only [h2, h20pi_p]
  have h10p_T'2 : 10 * (p : ℝ) ≤ T'₂ := h10p_T'1.trans hT'12.le
  have hpart2 : ∑ n ∈ Finset.Icc 2 N,
      (1 / (n : ℝ) ^ c) * (T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| +
        T'₁ ^ (1 / 2 : ℝ))) ≤
      (C_osc / Real.log 2) * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
        (Tbf * L ^ (-Theta + 1)) :=
    hosc_t T'₁ h10p_T'1 (hT'12.le.trans hT'2_Tbf) hlog_T'1 hsqrt_T'1 hT'1_pow
  have hpart3 : ∑ n ∈ Finset.Icc 2 N,
      (1 / (n : ℝ) ^ c) * (T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (n : ℝ) * p| +
        T'₂ ^ (1 / 2 : ℝ))) ≤
      (C_osc / Real.log 2) * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
        (Tbf * L ^ (-Theta + 1)) :=
    hosc_t T'₂ h10p_T'2 hT'2_Tbf hlog_T'2 hsqrt_T'2 hT'2_pow
  have hge2_sum : ∑ n ∈ Finset.Icc 2 N, term n =
      (∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ c) * T'₁ ^ (c - 1 / 2)) +
      (∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ c) *
        (T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| + T'₁ ^ (1 / 2 : ℝ)))) +
      (∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ c) *
        (T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (n : ℝ) * p| + T'₂ ^ (1 / 2 : ℝ)))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [term]; ring
  change ∑ n ∈ Finset.Icc 1 N, term n ≤ _
  rw [hsplit_sum, hge2_sum]
  calc term 1 + ((∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ c) * T'₁ ^ (c - 1 / 2)) +
        (∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ c) *
          (T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| + T'₁ ^ (1 / 2 : ℝ)))) +
        (∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ) ^ c) *
          (T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (n : ℝ) * p| + T'₂ ^ (1 / 2 : ℝ)))))
      ≤ 45 * Real.exp 2 * (Tbf * L ^ (-Theta + 1)) +
          ((288 * Real.exp 2 / (Real.log 2) ^ 2) * (Tbf * L ^ (-Theta + 1)) +
          (C_osc / Real.log 2) * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
            (Tbf * L ^ (-Theta + 1)) +
          (C_osc / Real.log 2) * (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2) *
            (Tbf * L ^ (-Theta + 1))) :=
        add_le_add hn1_bound (add_le_add (add_le_add hpart1 hpart2) hpart3)
    _ = (45 * Real.exp 2 + 288 * Real.exp 2 / (Real.log 2) ^ 2 +
          (2 * C_osc / Real.log 2) *
            (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2)) *
          (Tbf * L ^ (-Theta + 1)) := by ring

/-! ### Main CGG-twisted zeta integral decomposition -/

private noncomputable def twistedZetaMain (j : ℤ) (y : ℝ) (p : ℕ) (T₁ T₂ : ℝ) : ℂ :=
  (p : ℂ) * (p : ℂ) ^ (-(y : ℂ) * Complex.I) *
    ∑ n ∈ Finset.Ioc ⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊
        ⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊,
      cggMainFactor j ((n : ℝ) * (p : ℝ))

private lemma twistedZetaInt_approx_bound (y Theta : ℝ) (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∃ T₀ > 0, ∀ (j : ℤ) (T₁ T₂ : ℝ) (p : ℕ),
      (j = 0 ∨ j = 1 ∨ j = -1) →
      T₀ ≤ midHeight T₁ T₂ →
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      Real.exp (Real.exp 7) ≤ midHeight T₁ T₂ →
      Theta ^ 2 ≤ Real.log (Real.log (midHeight T₁ T₂)) →
      |y|⁻¹ ≤ Real.log (midHeight T₁ T₂) / Real.log (Real.log (midHeight T₁ T₂)) →
      p.Prime →
      primeScaleLower (midHeight T₁ T₂) Theta ≤ (p : ℝ) →
      (p : ℝ) ≤ primeScaleUpper y (midHeight T₁ T₂) Theta →
      ‖twistedZetaInt j y (p : ℝ) T₁ T₂ - twistedZetaMain j y p T₁ T₂‖ ≤
        C * (Real.log (T₁ + y)) ^ j.natAbs *
          (midHeight T₁ T₂ * subExpScale (midHeight T₁ T₂) ^ (-Theta + 1)) := by
  obtain ⟨C_cgg, hC_cgg, hcgg⟩ := conrey_ghosh_gonek_chi_integral y
  obtain ⟨C_osc, hC_osc, hosc⟩ := technical_oscillatory_denom_bound
  set T₀ : ℝ := Real.exp (40 * Real.pi * Real.exp (Real.pi / |y|) + Real.exp 7)
  set C_err : ℝ :=
    C_cgg * (45 * Real.exp 2 + 288 * Real.exp 2 / (Real.log 2) ^ 2 +
      (2 * C_osc / Real.log 2) *
        (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2))
  refine ⟨C_err, by positivity, T₀, Real.exp_pos _,
    fun j T₁ T₂ p hj hT₀ hT₁ h12 h21 hTbf hll_Theta hll_y hp hx_lo hx_hi ↦ ?_⟩
  set Tbf := midHeight T₁ T₂
  set L_scale := subExpScale Tbf
  set c := rightAbscissa (p : ℝ)
  set T'₁ := T₁ + y
  set T'₂ := T₂ + y
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨_, hlogp_lo, _, hc_gt1, hc_le2, _⟩ :=
    log_prime_approx hTheta hTbf hll_Theta hll_y hx_lo hx_hi
  obtain ⟨hpc_eq, _⟩ := rpow_rightAbscissa_bounds hTbf hp_pos hlogp_lo
  obtain ⟨_, _, _, _, hT'1_ge10, _, _⟩ := midHeight_comparability hT₁ h12 h21
  have hT'12 : T'₁ < T'₂ := by dsimp [T'₁, T'₂]; linarith
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pip_pos : 0 < 2 * Real.pi * (p : ℝ) := by positivity
  refine le_of_forall_pos_le_add fun eps heps ↦ ?_
  let ker : ℝ → ℂ := fun t ↦
    PaperLib.RiemannZeta.chiFactor
        (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
      cggFactor j ((c : ℂ) - (t : ℂ) * Complex.I)
  have hker_cont : ContinuousOn ker (Icc T₁ T₂) :=
    continuousOn_cggFactor_mul_chiFactor hc_gt1 hT₁ hj
  obtain ⟨B_ker, hB_ker⟩ := isCompact_Icc.exists_bound_of_continuousOn hker_cont
  set M_ker : ℝ := max B_ker 1
  have hM_ker_pos : 0 < M_ker := by positivity
  have hker_le : ∀ t ∈ Icc T₁ T₂, ‖ker t‖ ≤ M_ker := fun t ht ↦
    (hB_ker t ht).trans (le_max_left B_ker 1)
  let term : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0
    else (n : ℂ) ^ ((y : ℂ) * Complex.I) * ker t *
      (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))
  have hterm_norm : ∀ n : ℕ, ∀ t ∈ Icc T₁ T₂,
      ‖term n t‖ ≤ (M_ker * (p : ℝ) ^ (-c)) * (n : ℝ) ^ (-c) := by
    intro n t ht
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [term, ↓reduceIte, norm_zero, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hM_ker_pos.le (Real.rpow_nonneg hp_pos.le _))
        (Real.rpow_nonneg le_rfl _)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hnp_pos : 0 < (n : ℝ) * (p : ℝ) := mul_pos hn_pos hp_pos
      dsimp [term]
      rw [ite_eq_right hn0, norm_mul, norm_mul,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
        Complex.norm_cpow_eq_rpow_re_of_pos hnp_pos]
      simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        Real.rpow_zero, one_mul, neg_re, sub_re, sub_zero, Real.mul_rpow hn_pos.le hp_pos.le]
      calc ‖ker t‖ * ((n : ℝ) ^ (-c) * (p : ℝ) ^ (-c))
          ≤ M_ker * ((n : ℝ) ^ (-c) * (p : ℝ) ^ (-c)) := by gcongr; exact hker_le t ht
        _ = (M_ker * (p : ℝ) ^ (-c)) * (n : ℝ) ^ (-c) := by ring
  have hsumm_c : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-c)) :=
    (Real.summable_nat_rpow_inv.mpr hc_gt1).congr fun n ↦
      (Real.rpow_neg (Nat.cast_nonneg n) c).symm
  have hDelta_pos : 0 < T₂ - T₁ := by linarith
  have hdiff_tend : Tendsto (fun k : ℕ ↦
      (∑' n : ℕ, (n : ℝ) ^ (-c)) - ∑ n ∈ Finset.range k, (n : ℝ) ^ (-c)) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ∑' n : ℕ, (n : ℝ) ^ (-c))).sub
      hsumm_c.hasSum.tendsto_sum_nat
    simpa only [sub_self] using h1
  have hpc_neg_pos : 0 < (p : ℝ) ^ (-c) := Real.rpow_pos_of_pos hp_pos _
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hdiff_tend)
    (eps / ((p : ℝ) * M_ker * (p : ℝ) ^ (-c) * (T₂ - T₁))) (by positivity)
  set B_idx : ℕ := ⌊T'₂ / (2 * Real.pi * (p : ℝ))⌋₊
  set A_idx : ℕ := ⌊T'₁ / (2 * Real.pi * (p : ℝ))⌋₊
  set N : ℕ := max N₀ (B_idx + 1)
  have htail_lt : (∑' i : ℕ, ((i + (N + 1) : ℕ) : ℝ) ^ (-c)) <
      eps / ((p : ℝ) * M_ker * (p : ℝ) ^ (-c) * (T₂ - T₁)) := by
    have h1 := hN₀ (N + 1) (by omega)
    have hsp := hsumm_c.sum_add_tsum_nat_add (N + 1)
    have heq_sub : (∑' i : ℕ, ((i + (N + 1) : ℕ) : ℝ) ^ (-c)) =
        (∑' n : ℕ, (n : ℝ) ^ (-c)) - ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ (-c) :=
      eq_sub_of_add_eq' hsp
    rw [Real.dist_eq, sub_zero, ← heq_sub,
      abs_of_nonneg (tsum_nonneg fun i ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h1
    exact h1
  have hterm_cont : ∀ n : ℕ, ContinuousOn (term n) (Icc T₁ T₂) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa [term] using continuousOn_const
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hnp_ne : (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_pos hn_pos hp_pos).ne'
      have hpow : Continuous (fun t : ℝ ↦
          (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hnp_ne)
      have heq : EqOn (term n)
          (fun t : ℝ ↦ (n : ℂ) ^ ((y : ℂ) * Complex.I) * ker t *
            (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)))
          (Icc T₁ T₂) := fun t _ ↦ by dsimp [term]; rw [ite_eq_right hn0]
      exact ((continuousOn_const.mul hker_cont).mul hpow.continuousOn).congr heq
  have hcont_sum : ∀ s : Finset ℕ, ContinuousOn (fun t : ℝ ↦ ∑ n ∈ s, term n t) (Icc T₁ T₂) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s has ih =>
      rw [show (fun t : ℝ ↦ ∑ n ∈ insert a s, term n t) =
          fun t : ℝ ↦ term a t + ∑ n ∈ s, term n t from funext fun _ ↦ Finset.sum_insert has]
      exact (hterm_cont a).add ih
  have hint_sum : ∀ s : Finset ℕ,
      (∫ t in T₁..T₂, ∑ n ∈ s, term n t) = ∑ n ∈ s, ∫ t in T₁..T₂, term n t := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [show (fun t : ℝ ↦ ∑ n ∈ insert a s, term n t) =
          fun t : ℝ ↦ term a t + ∑ n ∈ s, term n t from funext fun _ ↦ Finset.sum_insert has,
        intervalIntegral.integral_add ((hterm_cont a).intervalIntegrable_of_Icc h12.le)
          ((hcont_sum s).intervalIntegrable_of_Icc h12.le), ih, Finset.sum_insert has]
  have hsumm_shift :
      Summable (fun i : ℕ ↦ (M_ker * (p : ℝ) ^ (-c)) * ((i + (N + 1) : ℕ) : ℝ) ^ (-c)) :=
    (hsumm_c.comp_injective fun _ _ h ↦ by omega).mul_left (M_ker * (p : ℝ) ^ (-c))
  have hsplit_int :
      (∫ t in T₁..T₂, twistedZetaIntegrand j y (p : ℝ) t) =
        (∑ n ∈ Finset.Icc 1 N, ∫ t in T₁..T₂, term n t) +
          ∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t := by
    have h_eq : ∀ t : ℝ,
        twistedZetaIntegrand j y (p : ℝ) t =
          (∑ n ∈ Finset.Icc 1 N, term n t) + ∑' i : ℕ, term (i + (N + 1)) t := by
      intro t
      have hre : 1 < ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I).re := by
        simpa using hc_gt1
      have hterm_eq : ∀ n : ℕ,
          LSeries.term 1 ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) n *
            (ker t * (p : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))) =
          term n t := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [term]
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
          rw [LSeries.term_of_ne_zero hn0, Pi.one_apply, one_div, ← Complex.cpow_neg]
          have hnc : (n : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I)) =
              (n : ℂ) ^ ((y : ℂ) * Complex.I) *
                (n : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) := by
            rw [← Complex.cpow_add _ _ hn_ne]
            congr 1; ring
          have hnp : (n : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) *
              (p : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) =
              (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) := by
            rw [← Complex.ofReal_natCast n, ← Complex.ofReal_natCast p,
              ← Complex.mul_cpow_ofReal_nonneg hn_pos.le hp_pos.le, Complex.ofReal_mul]
          dsimp [term]
          rw [ite_eq_right hn0, hnc]
          calc (n : ℂ) ^ ((y : ℂ) * Complex.I) * (n : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) *
                (ker t * (p : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)))
              = (n : ℂ) ^ ((y : ℂ) * Complex.I) * ker t *
                  ((n : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) *
                    (p : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))) := by ring
            _ = (n : ℂ) ^ ((y : ℂ) * Complex.I) * ker t *
                  (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) := by
                rw [hnp]
      have hsumm_L : Summable (fun n : ℕ ↦
          LSeries.term 1 ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) n) :=
        LSeriesSummable_one_iff.mpr hre
      have hsumm_t : Summable (fun n : ℕ ↦ term n t) :=
        (hsumm_L.mul_right (ker t * (p : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)))).congr
          hterm_eq
      have htsum_eq : twistedZetaIntegrand j y (p : ℝ) t = ∑' n : ℕ, term n t := by
        dsimp [twistedZetaIntegrand]
        rw [show rightAbscissa (p : ℝ) = c from rfl,
          ← LSeries_one_eq_riemannZeta hre, LSeries]
        have hmul : cggFactor j ((c : ℂ) - (t : ℂ) * Complex.I) *
              (∑' n : ℕ, LSeries.term 1 ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) n) *
              PaperLib.RiemannZeta.chiFactor
                (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
              (p : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) =
            (∑' n : ℕ, LSeries.term 1 ((c : ℂ) - (t : ℂ) * Complex.I - (y : ℂ) * Complex.I) n) *
              (ker t * (p : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))) := by
          dsimp [ker]; ring
        rw [hmul, ← hsumm_L.tsum_mul_right]
        exact tsum_congr hterm_eq
      rw [htsum_eq, ← hsumm_t.sum_add_tsum_nat_add (N + 1)]
      congr 1
      have hrange_eq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hrange_eq, Finset.sum_insert (by simp)]
      simp [term]
    simp_rw [h_eq]
    have h_int1 : IntervalIntegrable (fun t ↦ ∑ n ∈ Finset.Icc 1 N, term n t) volume T₁ T₂ :=
      (hcont_sum (Finset.Icc 1 N)).intervalIntegrable_of_Icc h12.le
    have h_tail_cont : ContinuousOn (fun t ↦ ∑' i : ℕ, term (i + (N + 1)) t) (Icc T₁ T₂) :=
      continuousOn_tsum (fun i ↦ hterm_cont (i + (N + 1))) hsumm_shift
        fun i t ht ↦ hterm_norm (i + (N + 1)) t ht
    rw [intervalIntegral.integral_add h_int1 (h_tail_cont.intervalIntegrable_of_Icc h12.le),
      hint_sum (Finset.Icc 1 N)]
  have htail_int :
      ‖(((p : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t‖ ≤ eps := by
    have h_pt : ∀ t ∈ Set.uIoc T₁ T₂,
        ‖∑' i : ℕ, term (i + (N + 1)) t‖ ≤
          M_ker * (p : ℝ) ^ (-c) * ∑' i : ℕ, ((i + (N + 1) : ℕ) : ℝ) ^ (-c) := by
      intro t ht
      rw [Set.uIoc_of_le h12.le] at ht
      have ht_icc : t ∈ Icc T₁ T₂ := ⟨ht.1.le, ht.2⟩
      have hsumm_norm_t : Summable (fun i : ℕ ↦ ‖term (i + (N + 1)) t‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun i ↦ hterm_norm (i + (N + 1)) t ht_icc) hsumm_shift
      calc ‖∑' i : ℕ, term (i + (N + 1)) t‖
          ≤ ∑' i : ℕ, ‖term (i + (N + 1)) t‖ := norm_tsum_le_tsum_norm hsumm_norm_t
        _ ≤ ∑' i : ℕ, (M_ker * (p : ℝ) ^ (-c)) * ((i + (N + 1) : ℕ) : ℝ) ^ (-c) :=
            hsumm_norm_t.tsum_le_tsum (fun i ↦ hterm_norm (i + (N + 1)) t ht_icc) hsumm_shift
        _ = M_ker * (p : ℝ) ^ (-c) * ∑' i : ℕ, ((i + (N + 1) : ℕ) : ℝ) ^ (-c) := tsum_mul_left
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const h_pt
    rw [abs_of_pos hDelta_pos] at hb
    have hnorm_pref : ‖((p : ℝ) : ℂ) / (2 * (Real.pi : ℂ))‖ ≤ (p : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp_pos.le,
        show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg h2pi_pos.le]
      exact div_le_self hp_pos.le (by linarith [Real.two_le_pi])
    rw [norm_mul]
    calc ‖((p : ℝ) : ℂ) / (2 * (Real.pi : ℂ))‖ *
          ‖∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t‖
        ≤ (p : ℝ) * ((M_ker * (p : ℝ) ^ (-c) *
            ∑' i : ℕ, ((i + (N + 1) : ℕ) : ℝ) ^ (-c)) * (T₂ - T₁)) :=
          mul_le_mul hnorm_pref hb (norm_nonneg _) hp_pos.le
      _ = (p : ℝ) * M_ker * (p : ℝ) ^ (-c) * (T₂ - T₁) *
            (∑' i : ℕ, ((i + (N + 1) : ℕ) : ℝ) ^ (-c)) := by ring
      _ ≤ (p : ℝ) * M_ker * (p : ℝ) ^ (-c) * (T₂ - T₁) *
            (eps / ((p : ℝ) * M_ker * (p : ℝ) ^ (-c) * (T₂ - T₁))) := by gcongr
      _ = eps := by
          field_simp [hp_pos.ne', hM_ker_pos.ne', hpc_neg_pos.ne', hDelta_pos.ne']
  let nMain : ℕ → ℂ := fun n ↦
    if T'₁ < 2 * Real.pi * ((n : ℝ) * p) ∧ 2 * Real.pi * ((n : ℝ) * p) ≤ T'₂ then
      (p : ℂ) * (p : ℂ) ^ (-(y : ℂ) * Complex.I) * cggMainFactor j ((n : ℝ) * p)
    else 0
  have hmain_eq : ∑ n ∈ Finset.Icc 1 N, nMain n = twistedZetaMain j y p T₁ T₂ := by
    have hiff : ∀ n : ℕ,
        (T'₁ < 2 * Real.pi * ((n : ℝ) * p) ∧ 2 * Real.pi * ((n : ℝ) * p) ≤ T'₂) ↔
          n ∈ Finset.Ioc A_idx B_idx := by
      intro n
      rw [Finset.mem_Ioc]
      have hlo : T'₁ < 2 * Real.pi * ((n : ℝ) * p) ↔ A_idx < n := by
        rw [show 2 * Real.pi * ((n : ℝ) * p) = (2 * Real.pi * p) * n by ring,
          ← div_lt_iff₀' h2pip_pos]
        exact (Nat.floor_lt (div_nonneg (by linarith) h2pip_pos.le)).symm
      have hhi : 2 * Real.pi * ((n : ℝ) * p) ≤ T'₂ ↔ n ≤ B_idx := by
        rw [show 2 * Real.pi * ((n : ℝ) * p) = (2 * Real.pi * p) * n by ring,
          ← le_div_iff₀' h2pip_pos]
        exact (Nat.le_floor_iff (div_nonneg (by linarith) h2pip_pos.le)).symm
      exact and_congr hlo hhi
    have hsub : Finset.Ioc A_idx B_idx ⊆ Finset.Icc 1 N := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    dsimp [twistedZetaMain]
    rw [Finset.mul_sum, ← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      dsimp [nMain]; rw [ite_eq_left ((hiff n).mpr hn)]
    · intro n _ hn
      dsimp [nMain]; rw [ite_eq_right (fun h ↦ hn ((hiff n).mp h))]
  have hterm_cgg : ∀ n ∈ Finset.Icc 1 N,
      ‖(((p : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, term n t) - nMain n‖ ≤
        C_cgg * (Real.log T'₁) ^ j.natAbs *
          ((1 / (n : ℝ) ^ c) *
            (T'₁ ^ (c - 1 / 2) +
              T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| + T'₁ ^ (1 / 2 : ℝ)) +
              T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (n : ℝ) * p| + T'₂ ^ (1 / 2 : ℝ)))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    set v : ℝ := (n : ℝ) * (p : ℝ)
    have hv_pos : 0 < v := mul_pos hn_pos hp_pos
    have hcgg_n := hcgg T₁ T₂ c v j hT₁ h12 h21 (by linarith) (by linarith) hv_pos hj
    have hcoeff : -((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (-Complex.I)) =
        (1 / (2 * (Real.pi : ℂ))) := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne, Complex.I_ne_zero]
    have hint_n_eq : (((p : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, term n t) =
        ((p : ℂ) * (n : ℂ) ^ ((y : ℂ) * Complex.I)) *
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (∫ t in T₂..T₁,
              PaperLib.RiemannZeta.chiFactor
                  (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
                cggFactor j ((c : ℂ) - (t : ℂ) * Complex.I) *
                (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) * (-Complex.I))) := by
      let g_n : ℝ → ℂ := fun t ↦
        PaperLib.RiemannZeta.chiFactor (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
          cggFactor j ((c : ℂ) - (t : ℂ) * Complex.I) *
          (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I))
      have hterm_n :
          (fun t : ℝ ↦ term n t) = fun t : ℝ ↦ (n : ℂ) ^ ((y : ℂ) * Complex.I) * g_n t := by
        ext t; dsimp [term, ker, g_n, v]; rw [ite_eq_right (by omega)]; ring
      change (((p : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, term n t) =
        ((p : ℂ) * (n : ℂ) ^ ((y : ℂ) * Complex.I)) *
          ((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ t in T₂..T₁, g_n t * (-Complex.I)))
      rw [Complex.ofReal_natCast, hterm_n, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_symm T₁ T₂, intervalIntegral.integral_mul_const]
      calc ((p : ℂ) / (2 * (Real.pi : ℂ))) *
            ((n : ℂ) ^ ((y : ℂ) * Complex.I) * ∫ t in T₁..T₂, g_n t)
          = ((p : ℂ) * (n : ℂ) ^ ((y : ℂ) * Complex.I)) *
              (-((1 / (2 * (Real.pi : ℂ) * Complex.I)) * (-Complex.I)) *
                ∫ t in T₁..T₂, g_n t) := by rw [hcoeff]; ring
        _ = ((p : ℂ) * (n : ℂ) ^ ((y : ℂ) * Complex.I)) *
              ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
                (-((∫ t in T₁..T₂, g_n t) * (-Complex.I)))) := by ring
    have hmain_n_eq : nMain n =
        ((p : ℂ) * (n : ℂ) ^ ((y : ℂ) * Complex.I)) *
          (if T₁ + y < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T₂ + y then
            (v : ℂ) ^ (-(y : ℂ) * Complex.I) * CircleMethod.stdExp v * cggMainFactor j v
          else 0) := by
      dsimp [nMain, v, T'₁]
      by_cases hcond : T₁ + y < 2 * Real.pi * ((n : ℝ) * (p : ℝ)) ∧
          2 * Real.pi * ((n : ℝ) * (p : ℝ)) ≤ T₂ + y
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        have hadd : CircleMethod.stdExp ((n : ℝ) * (p : ℝ)) = 1 := by
          rw [show (n : ℝ) * (p : ℝ) = ((n * p : ℕ) : ℝ) by push_cast; ring]
          exact CircleMethod.stdExp_natCast (n * p)
        have hcp : (n : ℂ) ^ ((y : ℂ) * Complex.I) *
            (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I) =
            (p : ℂ) ^ (-(y : ℂ) * Complex.I) := by
          rw [Complex.ofReal_mul, ← Complex.ofReal_natCast n, ← Complex.ofReal_natCast p,
            Complex.mul_cpow_ofReal_nonneg hn_pos.le hp_pos.le,
            ← mul_assoc, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
            show (y : ℂ) * Complex.I + -(y : ℂ) * Complex.I = 0 by ring,
            Complex.cpow_zero, one_mul, Complex.ofReal_natCast]
        rw [hadd, mul_one]
        calc (p : ℂ) * (p : ℂ) ^ (-(y : ℂ) * Complex.I) * cggMainFactor j ((n : ℝ) * p)
            = (p : ℂ) * ((n : ℂ) ^ ((y : ℂ) * Complex.I) *
                (((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I)) *
                cggMainFactor j ((n : ℝ) * p) := by rw [hcp]
          _ = (p : ℂ) * (n : ℂ) ^ ((y : ℂ) * Complex.I) *
                ((((n : ℝ) * (p : ℝ) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I) *
                  cggMainFactor j ((n : ℝ) * p)) := by ring
      · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
    have hnorm_pn : ‖(p : ℂ) * (n : ℂ) ^ ((y : ℂ) * Complex.I)‖ = (p : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn1]
      simp [Real.rpow_zero]
    have hp_vc_le : (p : ℝ) / v ^ c ≤ 1 / (n : ℝ) ^ c := by
      have hvc : v ^ c = (n : ℝ) ^ c * (p : ℝ) ^ c :=
        Real.mul_rpow hn_pos.le hp_pos.le
      rw [hvc, hpc_eq]
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (p : ℝ) / ((n : ℝ) ^ c * (Real.exp 1 * (p : ℝ)))
          = (1 / Real.exp 1) * (1 / (n : ℝ) ^ c) := by field_simp [hp_pos.ne']
        _ ≤ 1 * (1 / (n : ℝ) ^ c) := by
            gcongr; rw [div_le_one (Real.exp_pos 1)]; exact hexp1
        _ = 1 / (n : ℝ) ^ c := one_mul _
    rw [hint_n_eq, hmain_n_eq, ← mul_sub, norm_mul, hnorm_pn]
    have hmul_cgg : (p : ℝ) *
          ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              (∫ t in T₂..T₁,
                PaperLib.RiemannZeta.chiFactor
                    (1 - ((c : ℂ) - (t : ℂ) * Complex.I) + (y : ℂ) * Complex.I) *
                  cggFactor j ((c : ℂ) - (t : ℂ) * Complex.I) *
                  (v : ℂ) ^ (-((c : ℂ) - (t : ℂ) * Complex.I)) * (-Complex.I)) -
            (if T₁ + y < 2 * Real.pi * v ∧ 2 * Real.pi * v ≤ T₂ + y then
              (v : ℂ) ^ (-(y : ℂ) * Complex.I) * CircleMethod.stdExp v * cggMainFactor j v
            else 0)‖ ≤
        C_cgg * (Real.log T'₁) ^ j.natAbs *
          ((p : ℝ) / v ^ c *
            (T'₁ ^ (c - 1 / 2) +
              T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| + T'₁ ^ (1 / 2 : ℝ)) +
              T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (n : ℝ) * p| + T'₂ ^ (1 / 2 : ℝ)))) := by
      calc (p : ℝ) * ‖_‖
          ≤ (p : ℝ) * (C_cgg * ((Real.log (T₁ + y)) ^ j.natAbs / v ^ c) *
              ((T₁ + y) ^ (c - 1 / 2) +
                (T₁ + y) ^ (c + 1 / 2) /
                  (|(T₁ + y) - 2 * Real.pi * v| + (T₁ + y) ^ (1 / 2 : ℝ)) +
                (T₂ + y) ^ (c + 1 / 2) /
                  (|(T₂ + y) - 2 * Real.pi * v| + (T₂ + y) ^ (1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hcgg_n hp_pos.le
        _ = C_cgg * (Real.log T'₁) ^ j.natAbs *
              ((p : ℝ) / v ^ c *
                (T'₁ ^ (c - 1 / 2) +
                  T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| + T'₁ ^ (1 / 2 : ℝ)) +
                  T'₂ ^ (c + 1 / 2) /
                    (|T'₂ - 2 * Real.pi * (n : ℝ) * p| + T'₂ ^ (1 / 2 : ℝ)))) := by
            dsimp only [v, T'₁, T'₂]; simp only [mul_assoc]; ring
    have hlogT'1_nn : 0 ≤ Real.log T'₁ := Real.log_nonneg (by linarith)
    have hT'1_pos : 0 < T'₁ := by linarith
    have hT'2_pos : 0 < T'₂ := by linarith
    exact hmul_cgg.trans (by gcongr)
  have hsum_err :
      ‖∑ n ∈ Finset.Icc 1 N,
          ((((p : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, term n t) - nMain n)‖ ≤
        C_err * (Real.log T'₁) ^ j.natAbs * (Tbf * L_scale ^ (-Theta + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.Icc 1 N,
            ‖(((p : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, term n t) - nMain n‖
        ≤ ∑ n ∈ Finset.Icc 1 N,
            C_cgg * (Real.log T'₁) ^ j.natAbs *
              ((1 / (n : ℝ) ^ c) *
                (T'₁ ^ (c - 1 / 2) +
                  T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| + T'₁ ^ (1 / 2 : ℝ)) +
                  T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (n : ℝ) * p| + T'₂ ^ (1 / 2 : ℝ)))) :=
          Finset.sum_le_sum hterm_cgg
      _ = C_cgg * (Real.log T'₁) ^ j.natAbs *
            ∑ n ∈ Finset.Icc 1 N,
              (1 / (n : ℝ) ^ c) *
                (T'₁ ^ (c - 1 / 2) +
                  T'₁ ^ (c + 1 / 2) / (|T'₁ - 2 * Real.pi * (n : ℝ) * p| + T'₁ ^ (1 / 2 : ℝ)) +
                  T'₂ ^ (c + 1 / 2) / (|T'₂ - 2 * Real.pi * (n : ℝ) * p| + T'₂ ^ (1 / 2 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ C_cgg * (Real.log T'₁) ^ j.natAbs *
            ((45 * Real.exp 2 + 288 * Real.exp 2 / (Real.log 2) ^ 2 +
              (2 * C_osc / Real.log 2) *
                (2 * Real.exp (Real.pi / |y|) + 8 + 36 * Real.exp 2)) *
              (Tbf * L_scale ^ (-Theta + 1))) := by
          have hlogT'1_nn : 0 ≤ Real.log T'₁ := Real.log_nonneg (by linarith only [hT'1_ge10])
          gcongr
          exact cgg_baseErr_sum_bound hC_osc hosc hTheta hT₀ hT₁ h12 h21 hTbf hll_Theta hll_y
            hp hx_lo hx_hi N
      _ = C_err * (Real.log T'₁) ^ j.natAbs * (Tbf * L_scale ^ (-Theta + 1)) := by
          dsimp [C_err]; ring
  dsimp [twistedZetaInt]
  rw [hsplit_int, mul_add, Finset.mul_sum, ← hmain_eq,
    show (∑ n ∈ Finset.Icc 1 N, ((p : ℂ) / (2 * (Real.pi : ℂ))) * ∫ t in T₁..T₂, term n t) +
        ((p : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t) -
        ∑ n ∈ Finset.Icc 1 N, nMain n =
      (∑ n ∈ Finset.Icc 1 N,
        (((p : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, term n t) - nMain n)) +
      ((p : ℂ) / (2 * (Real.pi : ℂ))) * (∫ t in T₁..T₂, ∑' i : ℕ, term (i + (N + 1)) t) by
    rw [Finset.sum_sub_distrib]; ring]
  exact (norm_add_le _ _).trans (add_le_add hsum_err htail_int)

/-! ### Section 3.4 & 3.5: Main bounds on `contourJ2` and `contourJ3` -/

private lemma card_Ioc_mul_prime_sub_delta_le {y T₁ T₂ : ℝ} {p : ℕ}
    (hT₁ : 10 * (|y| + 1) ≤ T₁) (h12 : T₁ < T₂) (hp : p.Prime) :
    let T'₁ := T₁ + y
    let T'₂ := T₂ + y
    let A := ⌊T'₁ / (2 * Real.pi * (p : ℝ))⌋₊
    let B := ⌊T'₂ / (2 * Real.pi * (p : ℝ))⌋₊
    (p : ℝ) * (((Finset.Ioc A B).card : ℕ) : ℝ) ≤ deltaSpan T₁ T₂ / (2 * Real.pi) + (p : ℝ) ∧
      |(p : ℝ) * (((Finset.Ioc A B).card : ℕ) : ℝ) - deltaSpan T₁ T₂ / (2 * Real.pi)| ≤
        (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h2pip_pos : 0 < 2 * Real.pi * (p : ℝ) := by positivity
  have hT'1_nn : 0 ≤ T₁ + y := by linarith [abs_nonneg y, neg_abs_le y]
  have hT'2_nn : 0 ≤ T₂ + y := by linarith
  have hA_le_B : ⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊ ≤
      ⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) h2pip_pos.le)
  have hcard : ((Finset.Ioc ⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊
      ⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊).card : ℝ) =
      (⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊ : ℝ) -
        (⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊ : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub hA_le_B]
  have hA_lo : (T₁ + y) / (2 * Real.pi * (p : ℝ)) - 1 <
      (⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((T₁ + y) / (2 * Real.pi * (p : ℝ)))]
  have hA_hi : (⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊ : ℝ) ≤
      (T₁ + y) / (2 * Real.pi * (p : ℝ)) :=
    Nat.floor_le (div_nonneg hT'1_nn h2pip_pos.le)
  have hB_lo : (T₂ + y) / (2 * Real.pi * (p : ℝ)) - 1 <
      (⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((T₂ + y) / (2 * Real.pi * (p : ℝ)))]
  have hB_hi : (⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊ : ℝ) ≤
      (T₂ + y) / (2 * Real.pi * (p : ℝ)) :=
    Nat.floor_le (div_nonneg hT'2_nn h2pip_pos.le)
  have hdiff_eq : (T₂ + y) / (2 * Real.pi * (p : ℝ)) - (T₁ + y) / (2 * Real.pi * (p : ℝ)) =
      deltaSpan T₁ T₂ / (2 * Real.pi * (p : ℝ)) := by
    rw [deltaSpan_eq]; ring
  have habs : |(p : ℝ) * (((Finset.Ioc ⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊
      ⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊).card : ℕ) : ℝ) -
      deltaSpan T₁ T₂ / (2 * Real.pi)| ≤ (p : ℝ) := by
    rw [hcard, abs_le]
    have heq : (p : ℝ) * ((T₂ + y) / (2 * Real.pi * (p : ℝ)) -
        (T₁ + y) / (2 * Real.pi * (p : ℝ))) = deltaSpan T₁ T₂ / (2 * Real.pi) := by
      rw [hdiff_eq]; field_simp [hp_pos.ne']
    constructor <;> nlinarith
  exact ⟨by linarith [(abs_le.mp habs).2], habs⟩

/-- Unconditional upper bound on the reflected `log π` integral (`Section 3.4`,
`\eqref{eq:J2bound}`). -/
theorem contourJ2_bound (y Theta : ℝ) (hy : y ≠ 0) (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∃ T₀ > 0, ∀ (T₁ T₂ : ℝ) (p : ℕ),
      T₀ ≤ midHeight T₁ T₂ →
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      let Tbf := midHeight T₁ T₂
      let Delta := deltaSpan T₁ T₂
      let L_scale := subExpScale Tbf
      Real.exp (Real.exp 7) ≤ Tbf →
      Theta ^ 2 ≤ Real.log (Real.log Tbf) →
      |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf) →
      p.Prime →
      primeScaleLower Tbf Theta ≤ (p : ℝ) →
      (p : ℝ) ≤ primeScaleUpper y Tbf Theta →
      ‖contourJ2 y (p : ℝ) T₁ T₂‖ ≤ C * (Delta + Tbf * L_scale ^ (-Theta + 1)) := by
  obtain ⟨C_tz, hC_tz, T₀, hT₀_pos, htz⟩ := twistedZetaInt_approx_bound y Theta hTheta
  have hlog_pi_pos : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.two_le_pi])
  set C_tot : ℝ := Real.log Real.pi * (1 + Real.exp (Real.pi / |y|) + C_tz)
  refine ⟨C_tot, by positivity, T₀, hT₀_pos,
    fun T₁ T₂ p hT₀ hT₁ h12 h21 hTbf hll_Theta hll_y hp hx_lo hx_hi ↦ ?_⟩
  set Tbf := midHeight T₁ T₂
  set Delta := deltaSpan T₁ T₂
  set L_scale := subExpScale Tbf
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨hL_gt1, _, _, _⟩ := subExpScale_bounds hTbf
  have hL_neg_le : L_scale ^ (-Theta) ≤ L_scale ^ (-Theta + 1) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  have hDelta_nn : 0 ≤ Delta := by dsimp only [Delta]; rw [deltaSpan_eq]; linarith
  have hdec := htz 0 T₁ T₂ p (Or.inl rfl) hT₀ hT₁ h12 h21 hTbf hll_Theta hll_y hp hx_lo hx_hi
  simp only [Int.natAbs_zero, pow_zero, mul_one] at hdec
  have hmain_bd : ‖twistedZetaMain 0 y p T₁ T₂‖ ≤
      Delta + Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 1)) := by
    dsimp only [twistedZetaMain]
    simp only [cggMainFactor_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos hp.pos, Complex.norm_natCast]
    simp only [neg_mul, neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, neg_zero, Real.rpow_zero, mul_one]
    have hcard := (card_Ioc_mul_prime_sub_delta_le hT₁ h12 hp).1
    have hDelta_div : Delta / (2 * Real.pi) ≤ Delta :=
      div_le_self hDelta_nn (by linarith [Real.two_le_pi])
    have hp_le : (p : ℝ) ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 1)) := by
      calc (p : ℝ) ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := hx_hi
        _ ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 1)) := by gcongr
    linarith
  have htri : ‖twistedZetaInt 0 y (p : ℝ) T₁ T₂‖ ≤
      ‖twistedZetaMain 0 y p T₁ T₂‖ +
        ‖twistedZetaInt 0 y (p : ℝ) T₁ T₂ - twistedZetaMain 0 y p T₁ T₂‖ := by
    simpa using norm_add_le (twistedZetaMain 0 y p T₁ T₂)
      (twistedZetaInt 0 y (p : ℝ) T₁ T₂ - twistedZetaMain 0 y p T₁ T₂)
  have htz_bd : ‖twistedZetaInt 0 y (p : ℝ) T₁ T₂‖ ≤
      (1 + Real.exp (Real.pi / |y|) + C_tz) * (Delta + Tbf * L_scale ^ (-Theta + 1)) := by
    have hTL_nn : 0 ≤ Tbf * L_scale ^ (-Theta + 1) := by positivity
    have hexp_ge1 : 1 ≤ Real.exp (Real.pi / |y|) :=
      Real.one_le_exp (div_pos Real.pi_pos (abs_pos.mpr hy)).le
    have h1 : Delta ≤ (1 + Real.exp (Real.pi / |y|) + C_tz) * Delta :=
      le_mul_of_one_le_left hDelta_nn (by linarith only [hexp_ge1, hC_tz])
    linarith [htri, hmain_bd, hdec]
  rw [contourJ2_eq_neg_log_pi_mul_twistedZetaInt, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hlog_pi_pos.le]
  calc Real.log Real.pi * ‖twistedZetaInt 0 y (p : ℝ) T₁ T₂‖
      ≤ Real.log Real.pi *
          ((1 + Real.exp (Real.pi / |y|) + C_tz) * (Delta + Tbf * L_scale ^ (-Theta + 1))) :=
        mul_le_mul_of_nonneg_left htz_bd hlog_pi_pos.le
    _ = C_tot * (Delta + Tbf * L_scale ^ (-Theta + 1)) := by dsimp [C_tot]; ring

private lemma cggMainFactor_sub_log_Tbf_le {y T₁ T₂ : ℝ} {p n : ℕ} {j : ℤ}
    (hj : j = 1 ∨ j = -1) (hT₁ : 10 * (|y| + 1) ≤ T₁) (h12 : T₁ < T₂) (h21 : T₂ < 2 * T₁)
    (hp : p.Prime)
    (hn : n ∈ Finset.Ioc ⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊
      ⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊) :
    ‖cggMainFactor j ((n : ℝ) * (p : ℝ)) - (Real.log (midHeight T₁ T₂) : ℂ)‖ ≤ 4 := by
  set Tbf := midHeight T₁ T₂
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h2pip_pos : 0 < 2 * Real.pi * (p : ℝ) := by positivity
  obtain ⟨_, _, _, _, hT'1_ge10, hTbf_T'1, hT'2_Tbf⟩ := midHeight_comparability hT₁ h12 h21
  have hTbf_pos : 0 < Tbf := by dsimp only [Tbf]; rw [midHeight_eq]; linarith [abs_nonneg y]
  rw [Finset.mem_Ioc] at hn
  have hlo : (T₁ + y) / (2 * Real.pi * (p : ℝ)) < (n : ℝ) :=
    (Nat.floor_lt (div_nonneg (by linarith) h2pip_pos.le)).mp hn.1
  have hhi : (n : ℝ) ≤ (T₂ + y) / (2 * Real.pi * (p : ℝ)) :=
    (Nat.le_floor_iff (div_nonneg (by linarith) h2pip_pos.le)).mp hn.2
  have hnp_lo : (1 / 4 : ℝ) * Tbf ≤ Real.pi * ((n : ℝ) * p) := by
    have := (div_lt_iff₀ h2pip_pos).mp hlo; linarith
  have hnp_hi : Real.pi * ((n : ℝ) * p) ≤ (3 / 2 : ℝ) * Tbf := by
    have := (le_div_iff₀ h2pip_pos).mp hhi; linarith
  have hnp_pos : 0 < Real.pi * ((n : ℝ) * p) := by linarith
  have hlog_eq : Complex.log ((Real.pi * ((n : ℝ) * p) : ℝ) : ℂ) =
      (Real.log (Real.pi * ((n : ℝ) * p)) : ℂ) :=
    (Complex.ofReal_log hnp_pos.le).symm
  have hlog_diff : |Real.log (Real.pi * ((n : ℝ) * p)) - Real.log Tbf| ≤ 2 := by
    rw [← Real.log_div hnp_pos.ne' hTbf_pos.ne', abs_le]
    have hdiv_lo : (1 / 4 : ℝ) ≤ Real.pi * ((n : ℝ) * p) / Tbf := (le_div_iff₀ hTbf_pos).mpr hnp_lo
    have hdiv_hi : Real.pi * ((n : ℝ) * p) / Tbf ≤ 3 / 2 := (div_le_iff₀ hTbf_pos).mpr hnp_hi
    have hlog4 : -(2 : ℝ) ≤ Real.log (1 / 4 : ℝ) := by
      have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]; nlinarith
      have h14 : Real.exp (-2 : ℝ) < 1 / 4 := by
        rw [Real.exp_neg, ← one_div]; exact one_div_lt_one_div_of_lt (by norm_num) he2
      have := Real.log_le_log (Real.exp_pos _) h14.le
      rwa [Real.log_exp] at this
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact ⟨hlog4.trans (Real.log_le_log (by norm_num) hdiv_lo),
      (Real.log_le_log (div_pos hnp_pos hTbf_pos) hdiv_hi).trans hlog32⟩
  have hpi_half : ‖(Real.pi : ℂ) * Complex.I / 2‖ ≤ 2 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg zero_le_two]
    linarith [Real.pi_le_four]
  rcases hj with rfl | rfl
  · rw [cggMainFactor_one, hlog_eq,
      show (Real.log (Real.pi * ((n : ℝ) * p)) : ℂ) - (Real.pi : ℂ) * Complex.I / 2 -
          (Real.log Tbf : ℂ) =
        ((Real.log (Real.pi * ((n : ℝ) * p)) - Real.log Tbf : ℝ) : ℂ) -
          (Real.pi : ℂ) * Complex.I / 2 by push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  · rw [cggMainFactor_neg_one, hlog_eq,
      show (Real.log (Real.pi * ((n : ℝ) * p)) : ℂ) + (Real.pi : ℂ) * Complex.I / 2 -
          (Real.log Tbf : ℂ) =
        ((Real.log (Real.pi * ((n : ℝ) * p)) - Real.log Tbf : ℝ) : ℂ) +
          (Real.pi : ℂ) * Complex.I / 2 by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]; linarith

/-- Unconditional asymptotic evaluation of the reflected digamma integral (`Section 3.5`,
`\eqref{eq:J3estimate}`). -/
theorem contourJ3_asymptotic (y Theta : ℝ) (hy : y ≠ 0) (hTheta : 2 ≤ Theta) :
    ∃ C > 0, ∃ T₀ > 0, ∀ (T₁ T₂ : ℝ) (p : ℕ),
      T₀ ≤ midHeight T₁ T₂ →
      10 * (|y| + 1) ≤ T₁ → T₁ < T₂ → T₂ < 2 * T₁ →
      let Tbf := midHeight T₁ T₂
      let Delta := deltaSpan T₁ T₂
      let L_scale := subExpScale Tbf
      Real.exp (Real.exp 7) ≤ Tbf →
      Theta ^ 2 ≤ Real.log (Real.log Tbf) →
      |y|⁻¹ ≤ Real.log Tbf / Real.log (Real.log Tbf) →
      p.Prime →
      primeScaleLower Tbf Theta ≤ (p : ℝ) →
      (p : ℝ) ≤ primeScaleUpper y Tbf Theta →
      ‖contourJ3 y (p : ℝ) T₁ T₂ -
          ((p : ℂ) ^ (-(y : ℂ) * Complex.I) / (2 * (Real.pi : ℂ)) *
            (Delta : ℂ) * (Real.log Tbf : ℂ))‖ ≤
        C * (Delta + Tbf * L_scale ^ (-Theta + 2)) := by
  obtain ⟨C_tz, hC_tz, T₀, hT₀_pos, htz⟩ := twistedZetaInt_approx_bound y Theta hTheta
  set C_tot : ℝ := 4 + 5 * Real.exp (Real.pi / |y|) + 2 * C_tz
  refine ⟨C_tot, by positivity, T₀, hT₀_pos,
    fun T₁ T₂ p hT₀ hT₁ h12 h21 hTbf hll_Theta hll_y hp hx_lo hx_hi ↦ ?_⟩
  set Tbf := midHeight T₁ T₂
  set Delta := deltaSpan T₁ T₂
  set L_scale := subExpScale Tbf
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  obtain ⟨_, _, _, hc_gt1, _, _⟩ := log_prime_approx hTheta hTbf hll_Theta hll_y hx_lo hx_hi
  obtain ⟨hlog1096, _, _⟩ := log_log_ge_seven_of_exp_exp_seven_le hTbf
  obtain ⟨hL_gt1, hlog_le_L, _, _⟩ := subExpScale_bounds hTbf
  obtain ⟨_, _, _, _, _, _, hT'2_Tbf⟩ := midHeight_comparability hT₁ h12 h21
  have hTbf_pos : 0 < Tbf := lt_of_lt_of_le (Real.exp_pos _) hTbf
  have hlogTbf_pos : 0 < Real.log Tbf := by linarith
  have hDelta_nn : 0 ≤ Delta := by dsimp only [Delta]; rw [deltaSpan_eq]; linarith
  have hL_pow0 : L_scale ^ (-Theta) ≤ L_scale ^ (-Theta + 2) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  have hL_pow1 : L_scale ^ (-Theta + 1) ≤ L_scale ^ (-Theta + 2) :=
    Real.rpow_le_rpow_of_exponent_le hL_gt1.le (by linarith)
  have hL_neg1 : L_scale ^ (-Theta) * L_scale = L_scale ^ (-Theta + 1) := by
    nth_rw 2 [← Real.rpow_one L_scale]; rw [← Real.rpow_add (by linarith)]
  have hL_split2 : L_scale ^ (-Theta + 1) * L_scale = L_scale ^ (-Theta + 2) := by
    nth_rw 2 [← Real.rpow_one L_scale]; rw [← Real.rpow_add (by linarith)]; ring_nf
  have hlogT'1_le : Real.log (T₁ + y) ≤ 2 * L_scale := by
    have h1 : Real.log (T₁ + y) ≤ Real.log (3 * Tbf) := Real.log_le_log
      (by linarith [abs_nonneg y, neg_abs_le y]) (by linarith)
    rw [Real.log_mul (by norm_num) hTbf_pos.ne'] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  let M_targ : ℂ :=
    (p : ℂ) ^ (-(y : ℂ) * Complex.I) / (2 * (Real.pi : ℂ)) * (Delta : ℂ) * (Real.log Tbf : ℂ)
  have hj_bound : ∀ j : ℤ, (j = 1 ∨ j = -1) →
      ‖twistedZetaInt j y (p : ℝ) T₁ T₂ - M_targ‖ ≤
        C_tot * (Delta + Tbf * L_scale ^ (-Theta + 2)) := by
    intro j hj
    have hdec := htz j T₁ T₂ p (Or.inr hj) hT₀ hT₁ h12 h21 hTbf hll_Theta hll_y hp hx_lo hx_hi
    have hj_abs : j.natAbs = 1 := by rcases hj with rfl | rfl <;> rfl
    rw [hj_abs, pow_one] at hdec
    have hdec2 : ‖twistedZetaInt j y (p : ℝ) T₁ T₂ - twistedZetaMain j y p T₁ T₂‖ ≤
        2 * C_tz * (Tbf * L_scale ^ (-Theta + 2)) := by
      calc ‖twistedZetaInt j y (p : ℝ) T₁ T₂ - twistedZetaMain j y p T₁ T₂‖
          ≤ C_tz * Real.log (T₁ + y) * (Tbf * L_scale ^ (-Theta + 1)) := hdec
        _ ≤ C_tz * (2 * L_scale) * (Tbf * L_scale ^ (-Theta + 1)) := by gcongr
        _ = 2 * C_tz * (Tbf * (L_scale ^ (-Theta + 1) * L_scale)) := by ring
        _ = 2 * C_tz * (Tbf * L_scale ^ (-Theta + 2)) := by rw [hL_split2]
    set I_n := Finset.Ioc ⌊(T₁ + y) / (2 * Real.pi * (p : ℝ))⌋₊
      ⌊(T₂ + y) / (2 * Real.pi * (p : ℝ))⌋₊
    have hcard_le := (card_Ioc_mul_prime_sub_delta_le hT₁ h12 hp).1
    have hcard_abs := (card_Ioc_mul_prime_sub_delta_le hT₁ h12 hp).2
    have hp_norm2 : ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos]; simp [Real.rpow_zero]
    have hpn_norm : ‖(p : ℂ) * (p : ℂ) ^ (-(y : ℂ) * Complex.I)‖ = (p : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, hp_norm2, mul_one]
    have hp_le2 : (p : ℝ) ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := by
      calc (p : ℝ) ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := hx_hi
        _ ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := by gcongr
    have hp_log_le : (p : ℝ) * Real.log Tbf ≤
        Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := by
      have hx_hi' : (p : ℝ) ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta)) := hx_hi
      calc (p : ℝ) * Real.log Tbf
          ≤ (Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta))) * L_scale := by gcongr
        _ = Real.exp (Real.pi / |y|) * (Tbf * (L_scale ^ (-Theta) * L_scale)) := by ring
        _ = Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 1)) := by rw [hL_neg1]
        _ ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := by gcongr
    have hdiff_split : twistedZetaMain j y p T₁ T₂ - M_targ =
        ((p : ℂ) * (p : ℂ) ^ (-(y : ℂ) * Complex.I) *
          ∑ n ∈ I_n, (cggMainFactor j ((n : ℝ) * p) - (Real.log Tbf : ℂ))) +
        ((p : ℂ) ^ (-(y : ℂ) * Complex.I) * (Real.log Tbf : ℂ) *
          ((((p : ℝ) * (I_n.card : ℝ) - Delta / (2 * Real.pi) : ℝ) : ℂ))) := by
      dsimp only [twistedZetaMain, M_targ, I_n]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    have hpartA : ‖(p : ℂ) * (p : ℂ) ^ (-(y : ℂ) * Complex.I) *
        ∑ n ∈ I_n, (cggMainFactor j ((n : ℝ) * p) - (Real.log Tbf : ℂ))‖ ≤
        4 * Delta + 4 * Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := by
      rw [norm_mul, hpn_norm]
      have hsum_le : ‖∑ n ∈ I_n, (cggMainFactor j ((n : ℝ) * p) - (Real.log Tbf : ℂ))‖ ≤
          (I_n.card : ℝ) * 4 :=
        (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun n hn ↦
          cggMainFactor_sub_log_Tbf_le hj hT₁ h12 h21 hp hn).trans_eq <| by
            rw [Finset.sum_const, nsmul_eq_mul]
      have hDelta_div : Delta / (2 * Real.pi) ≤ Delta :=
        div_le_self hDelta_nn (by linarith [Real.two_le_pi])
      calc (p : ℝ) * ‖∑ n ∈ I_n, (cggMainFactor j ((n : ℝ) * p) - (Real.log Tbf : ℂ))‖
          ≤ (p : ℝ) * ((I_n.card : ℝ) * 4) := by gcongr
        _ = 4 * ((p : ℝ) * (I_n.card : ℝ)) := by ring
        _ ≤ 4 * (Delta / (2 * Real.pi) + (p : ℝ)) := by linarith
        _ ≤ 4 * (Delta + Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2))) := by linarith
        _ = 4 * Delta + 4 * Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := by ring
    have hpartB : ‖(p : ℂ) ^ (-(y : ℂ) * Complex.I) * (Real.log Tbf : ℂ) *
        ((((p : ℝ) * (I_n.card : ℝ) - Delta / (2 * Real.pi) : ℝ) : ℂ))‖ ≤
        Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := by
      rw [norm_mul, norm_mul, hp_norm2, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hlogTbf_pos, Complex.norm_real, Real.norm_eq_abs]
      calc Real.log Tbf * |(p : ℝ) * (I_n.card : ℝ) - Delta / (2 * Real.pi)|
          ≤ Real.log Tbf * (p : ℝ) := by gcongr
        _ = (p : ℝ) * Real.log Tbf := by ring
        _ ≤ Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := hp_log_le
    have hmain_targ : ‖twistedZetaMain j y p T₁ T₂ - M_targ‖ ≤
        4 * Delta + 5 * Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2)) := by
      rw [hdiff_split]; exact (norm_add_le _ _).trans (by linarith)
    have htri := norm_sub_le_norm_sub_add_norm_sub (twistedZetaInt j y (p : ℝ) T₁ T₂)
      (twistedZetaMain j y p T₁ T₂) M_targ
    have hexp_ge1 : 1 ≤ Real.exp (Real.pi / |y|) :=
      Real.one_le_exp (div_pos Real.pi_pos (abs_pos.mpr hy)).le
    have hexp_nn : 0 ≤ Real.exp (Real.pi / |y|) := by linarith only [hexp_ge1]
    have hTL_nn : 0 ≤ Tbf * L_scale ^ (-Theta + 2) := by positivity
    calc ‖twistedZetaInt j y (p : ℝ) T₁ T₂ - M_targ‖
        ≤ 2 * C_tz * (Tbf * L_scale ^ (-Theta + 2)) +
            (4 * Delta + 5 * Real.exp (Real.pi / |y|) * (Tbf * L_scale ^ (-Theta + 2))) := by
          linarith
      _ = 4 * Delta + (5 * Real.exp (Real.pi / |y|) + 2 * C_tz) *
            (Tbf * L_scale ^ (-Theta + 2)) := by ring
      _ ≤ C_tot * Delta + C_tot * (Tbf * L_scale ^ (-Theta + 2)) := by
          gcongr <;> dsimp [C_tot] <;> linarith
      _ = C_tot * (Delta + Tbf * L_scale ^ (-Theta + 2)) := by ring
  rw [contourJ3_eq_half_add_half hp_pos hc_gt1 hT₁ h12,
    show (1 / 2 : ℂ) * twistedZetaInt 1 y (p : ℝ) T₁ T₂ +
        (1 / 2 : ℂ) * twistedZetaInt (-1) y (p : ℝ) T₁ T₂ - M_targ =
      (1 / 2 : ℂ) * (twistedZetaInt 1 y (p : ℝ) T₁ T₂ - M_targ) +
        (1 / 2 : ℂ) * (twistedZetaInt (-1) y (p : ℝ) T₁ T₂ - M_targ) by ring]
  have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num)]
  calc ‖(1 / 2 : ℂ) * (twistedZetaInt 1 y (p : ℝ) T₁ T₂ - M_targ) +
          (1 / 2 : ℂ) * (twistedZetaInt (-1) y (p : ℝ) T₁ T₂ - M_targ)‖
      ≤ ‖(1 / 2 : ℂ) * (twistedZetaInt 1 y (p : ℝ) T₁ T₂ - M_targ)‖ +
          ‖(1 / 2 : ℂ) * (twistedZetaInt (-1) y (p : ℝ) T₁ T₂ - M_targ)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖twistedZetaInt 1 y (p : ℝ) T₁ T₂ - M_targ‖ +
          (1 / 2 : ℝ) * ‖twistedZetaInt (-1) y (p : ℝ) T₁ T₂ - M_targ‖ := by
        rw [norm_mul, norm_mul, hhalf_norm]
    _ ≤ (1 / 2 : ℝ) * (C_tot * (Delta + Tbf * L_scale ^ (-Theta + 2))) +
          (1 / 2 : ℝ) * (C_tot * (Delta + Tbf * L_scale ^ (-Theta + 2))) := by
        gcongr
        · exact hj_bound 1 (Or.inl rfl)
        · exact hj_bound (-1) (Or.inr rfl)
    _ = C_tot * (Delta + Tbf * L_scale ^ (-Theta + 2)) := by ring

end Papers.arxiv_2405_11084
