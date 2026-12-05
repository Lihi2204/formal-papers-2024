module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah M. MacKay, "Non-Equilibrium Noise in
   V-Shape Linear Well Profiles", arXiv:2406.16117 (v1), https://arxiv.org/abs/2406.16117.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Fourier.FourierTransform
public import TauCeti.Probability.Distributions.Laplace.Basic
public import Papers.arxiv_2406_16117.LangevinEuler

import PaperLib.Analysis.FractionalCalculus.CaputoCauchy.Basic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Steady-State Fractional Fokker--Planck Profile and Boundary Cases $\alpha \in \{1, 2\}$

Formalizes Section 2.3 ("The Fractional Fokker--Planck Equation") and Subsubsections 2.3.1
($\alpha = 1$) and 2.3.2 ($\alpha = 2$) of Noah M. MacKay, *Non-Equilibrium Noise in V-Shape
Linear Well Profiles* (`arXiv:2406.16117v1`).

## Main declarations

- `steadyMittagLefflerProfile`: unnormalized steady-state distribution profile
  $f_{\mathrm{st}}(x) = E_{\alpha - 1}(-(F/\sigma^\alpha)|x|^{\alpha - 1})$ (`\label{mlf}`).
- `caputoDeriv_steadyMittagLefflerProfile`, `riemannLiouvilleDeriv_steadyMittagLefflerProfile`,
  `stationaryFFPE_caputo`, `stationaryFFPE_alpha_two`: steady-state fractional Fokker--Planck
  equations (`\label{ffpeq}`, `\label{lap}`) satisfied by $f_{\mathrm{st}}(x)$ on $(0, \infty)$.
- `fourier_eq_paper`, `fourierInv_fourier_eq_paper`, `fourier_sign_mul_exp_neg_abs`,
  `integral_sign_mul_exp_neg_abs_angular`, `realLaplaceTransform_steadyMittagLefflerProfile`:
  Fourier and Laplace transformation formulas (Eqs. 10–12), regularized Fourier transform of
  $\mathrm{sgn}(x)$, and the Laplace-space solution of `\label{lap}`.
- `tsum_gamma_zero_series`, `steadyProfile_alpha_one`, `steadyMittagLefflerProfile_alpha_one`,
  `not_integrable_steadyMittagLefflerProfile_alpha_one`: boundary case $\alpha = 1$ (geometric
  series $E_0(z) = (1 - z)^{-1}$ for $|z| < 1$, flat steady profile $(1 + F/\sigma)^{-1}$ for
  $0 \le F < \sigma$, and non-normalizability $Z_0 = \infty$).
- `steadyProfile_alpha_two`, `integral_steadyProfile_alpha_two`, `gaussianLaplacePDF`,
  `gaussianLaplacePDF_eq_laplacePDFReal`, `integral_gaussianLaplacePDF`,
  `integral_mul_gaussianLaplacePDF`: boundary case $\alpha = 2$ (double-sided exponential
  $\exp(-F|x|/\sigma^2)$, normalization $Z_0 = 2\sigma^2/F$ in `\label{res}`, identification with
  `TauCeti.Probability.laplacePDFReal`, unit integral, and zero mean $\langle x \rangle = 0$).

## Source correspondence

- `main.tex` (`\label{ffpeq}`, `\label{lap}`, `\label{mlf}`,
  `\label{res}`, Eqs. 8–20, Subsubsections 2.3.1 and 2.3.2).
-/

public section

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace Papers.arxiv_2406_16117

/-! ### Steady-State Mittag--Leffler Profile (`\label{ffpeq}`, `\label{lap}`, `\label{mlf}`) -/

/-- Unnormalized steady-state distribution profile
$f_{\mathrm{st}}(x) = E_{\alpha - 1}(-(F / \sigma^\alpha) |x|^{\alpha - 1})$ (`\label{mlf}`). -/
noncomputable def steadyMittagLefflerProfile (F σ α x : ℝ) : ℝ :=
  Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * |x| ^ (α - 1))

/-- Definitional unfolding of `steadyMittagLefflerProfile`. -/
lemma steadyMittagLefflerProfile_def (F σ α x : ℝ) :
    steadyMittagLefflerProfile F σ α x =
      Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * |x| ^ (α - 1)) := by
  rw [steadyMittagLefflerProfile]

/-- Spatial symmetry $f_{\mathrm{st}}(-x) = f_{\mathrm{st}}(x)$. -/
theorem steadyMittagLefflerProfile_neg (F σ α x : ℝ) :
    steadyMittagLefflerProfile F σ α (-x) = steadyMittagLefflerProfile F σ α x := by
  rw [steadyMittagLefflerProfile_def, steadyMittagLefflerProfile_def, abs_neg]

/-- Value at the equilibrium corner node $x = 0$ for $\alpha > 1$: $f_{\mathrm{st}}(0) = 1$. -/
@[simp] theorem steadyMittagLefflerProfile_zero (F σ : ℝ) {α : ℝ} (hα : 1 < α) :
    steadyMittagLefflerProfile F σ α 0 = 1 := by
  rw [steadyMittagLefflerProfile_def, abs_zero, Real.zero_rpow (by linarith), mul_zero,
    Real.mittagLefflerOne_zero]

private lemma caputoDeriv_mittagLefflerOne_mul_rpow {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (w : ℝ) {y : ℝ} (hy : 0 < y) :
    MeasureTheory.caputoDeriv a 0
        (fun s : ℝ ↦ Real.mittagLefflerOne a (w * s ^ a)) y =
      w * Real.mittagLefflerOne a (w * y ^ a) := by
  rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def]
  let G : ℕ → ℝ → ℝ := fun n s ↦
    ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
      (w * s ^ (a - 1) * ((w * s ^ a) ^ n / Real.Gamma (a * n + a)))
  have hG_eq : ∀ w' : ℝ, ∀ n : ℕ, ∀ s ∈ Ioo (0 : ℝ) y,
      ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
          (w' * s ^ (a - 1) * ((w' * s ^ a) ^ n / Real.Gamma (a * n + a))) =
        (w' ^ (n + 1) / Real.Gamma (a * n + a)) *
          (((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * s ^ (a * ((n : ℝ) + 1) - 1)) := by
    intro w' n s hs
    have hs0 : 0 < s := hs.1
    rw [mul_pow, ← Real.rpow_natCast (s ^ a), ← Real.rpow_mul hs0.le,
      show s ^ (a * ((n : ℝ) + 1) - 1) = s ^ (a - 1) * s ^ (a * (n : ℝ)) by
        rw [← Real.rpow_add hs0]; congr 1; ring]
    rw [pow_succ']
    ring
  have hInt_s : IntegrableOn (fun s : ℝ ↦ s ^ (a - 1)) (Ioo 0 y) := by
    have hgam := (Real.GammaIntegral_convergent ha0).mono_set
      (Ioo_subset_Ioi_self : Ioo (0 : ℝ) y ⊆ Ioi 0)
    refine (hgam.const_mul (Real.exp y)).mono'
      (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : 0 < s := hs.1
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      have hexp : 1 ≤ Real.exp y * Real.exp (-s) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith [hs.2]
      calc s ^ (a - 1) = 1 * s ^ (a - 1) := (one_mul _).symm
        _ ≤ (Real.exp y * Real.exp (-s)) * s ^ (a - 1) :=
            mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hs0.le _)
        _ = Real.exp y * (Real.exp (-s) * s ^ (a - 1)) := by ring
  have hInt_ys : IntegrableOn
      (fun s : ℝ ↦ (y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) (Ioo 0 y) := by
    have hrl := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable
      (by linarith : 0 < 1 - a) (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 y))
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl
    simpa only [smul_eq_mul, mul_one] using hrl
  have hbase_int : ∀ n : ℕ, IntegrableOn
      (fun s : ℝ ↦ ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
        s ^ (a * ((n : ℝ) + 1) - 1))
      (Ioo 0 y) := by
    intro n
    have hG1 : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos (by linarith)
    have hmeas : AEStronglyMeasurable
        (fun s : ℝ ↦ ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
          s ^ (a * ((n : ℝ) + 1) - 1))
        (volume.restrict (Ioo 0 y)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine ((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (sub_pos.mpr (mem_Ioo.mp hs).2).ne').div_const _).mul
        (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')
    have h1 : IntegrableOn
        (fun s : ℝ ↦ ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
          s ^ (a * ((n : ℝ) + 1) - 1))
        (Ioo 0 (y / 2)) := by
      have hsub : Ioo (0 : ℝ) (y / 2) ⊆ Ioo 0 y := Ioo_subset_Ioo_right (by linarith)
      refine ((hInt_s.mono_set hsub).const_mul
        (((y / 2) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * y ^ (a * (n : ℝ)))).mono'
        (hmeas.mono_set hsub) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs0 : 0 < s := hs.1
      have hsy : 0 < y - s := by linarith [hs.2]
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hsy.le _) hG1.le)
        (Real.rpow_nonneg hs0.le _))]
      have hys_le : (y - s) ^ ((1 - a) - 1) ≤ (y / 2) ^ ((1 - a) - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2]) (by linarith)
      have hsn_le : s ^ (a * (n : ℝ)) ≤ y ^ (a * (n : ℝ)) :=
        Real.rpow_le_rpow hs0.le (by linarith [hs.2]) (by positivity)
      have hsplit : s ^ (a * ((n : ℝ) + 1) - 1) = s ^ (a - 1) * s ^ (a * (n : ℝ)) := by
        rw [← Real.rpow_add hs0]; congr 1; ring
      rw [hsplit]
      have h1' : (y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a) ≤
          (y / 2) ^ ((1 - a) - 1) / Real.Gamma (1 - a) :=
        div_le_div_of_nonneg_right hys_le hG1.le
      calc ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
            (s ^ (a - 1) * s ^ (a * (n : ℝ)))
          ≤ ((y / 2) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
              (s ^ (a - 1) * y ^ (a * (n : ℝ))) := by
            gcongr
        _ = (((y / 2) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * y ^ (a * (n : ℝ))) *
              s ^ (a - 1) := by ring
    have h2 : IntegrableOn
        (fun s : ℝ ↦ ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
          s ^ (a * ((n : ℝ) + 1) - 1))
        (Ico (y / 2) y) := by
      have hsub : Ico (y / 2) y ⊆ Ioo 0 y := Ico_subset_Ioo_left (by linarith)
      refine ((hInt_ys.mono_set hsub).const_mul
        ((y / 2) ^ (a - 1) * y ^ (a * (n : ℝ)))).mono'
        (hmeas.mono_set hsub) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hsy : 0 < y - s := sub_pos.mpr hs.2
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hsy.le _) hG1.le)
        (Real.rpow_nonneg hs0.le _))]
      have hsa_le : s ^ (a - 1) ≤ (y / 2) ^ (a - 1) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hs.1 (by linarith)
      have hsn_le : s ^ (a * (n : ℝ)) ≤ y ^ (a * (n : ℝ)) :=
        Real.rpow_le_rpow hs0.le hs.2.le (by positivity)
      have hsplit : s ^ (a * ((n : ℝ) + 1) - 1) = s ^ (a - 1) * s ^ (a * (n : ℝ)) := by
        rw [← Real.rpow_add hs0]; congr 1; ring
      rw [hsplit]
      calc ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
            (s ^ (a - 1) * s ^ (a * (n : ℝ)))
          ≤ ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
              ((y / 2) ^ (a - 1) * y ^ (a * (n : ℝ))) := by
            gcongr
        _ = ((y / 2) ^ (a - 1) * y ^ (a * (n : ℝ))) *
              ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) := by ring
    have hunion : Ioo (0 : ℝ) y = Ioo 0 (y / 2) ∪ Ico (y / 2) y := by
      ext s
      simp only [mem_Ioo, mem_union, mem_Ico]
      constructor
      · intro ⟨hs0, hsy⟩
        rcases lt_or_ge s (y / 2) with hlt | hge
        · exact Or.inl ⟨hs0, hlt⟩
        · exact Or.inr ⟨hge, hsy⟩
      · rintro (⟨hs0, hlt⟩ | ⟨hge, hsy⟩)
        · exact ⟨hs0, by linarith⟩
        · exact ⟨by linarith, hsy⟩
    rw [hunion]
    exact h1.union h2
  have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioo 0 y) := fun n ↦
    IntegrableOn.congr_fun ((hbase_int n).const_mul (w ^ (n + 1) / Real.Gamma (a * n + a)))
      (fun s hs ↦ (hG_eq w n s hs).symm) measurableSet_Ioo
  have hG_val : ∀ w' : ℝ, ∀ n : ℕ,
      (∫ s in Ioo (0 : ℝ) y, ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
          (w' * s ^ (a - 1) * ((w' * s ^ a) ^ n / Real.Gamma (a * n + a)))) =
        w' * ((w' * y ^ a) ^ n / Real.Gamma (a * n + 1)) := by
    intro w' n
    rw [setIntegral_congr_fun measurableSet_Ioo (hG_eq w' n), integral_const_mul]
    have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith : 0 < 1 - a)
      (by linarith [show 0 ≤ a * (n : ℝ) by positivity] : -1 < a * ((n : ℝ) + 1) - 1) hy
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    have hrl' : (∫ s in Ioo (0 : ℝ) y,
          ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * s ^ (a * ((n : ℝ) + 1) - 1)) =
        Real.Gamma (a * n + a) / Real.Gamma (a * n + 1) * y ^ (a * n) := by
      simpa only [sub_zero, smul_eq_mul,
        show (a * ((n : ℝ) + 1) - 1) + 1 = a * (n : ℝ) + a by ring,
        show (1 - a) + (a * ((n : ℝ) + 1) - 1) + 1 = a * (n : ℝ) + 1 by ring,
        show (1 - a) + (a * ((n : ℝ) + 1) - 1) = a * (n : ℝ) by ring] using hrl
    have hG_ne : Real.Gamma (a * (n : ℝ) + a) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hypow : y ^ (a * (n : ℝ)) = (y ^ a) ^ n := by
      rw [Real.rpow_mul hy.le, Real.rpow_natCast]
    rw [hrl', hypow, mul_pow, pow_succ']
    field_simp [hG_ne]
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) y, ‖G n s‖ := by
    refine ((Real.hasSum_mittagLeffler ha0 1 (|w| * y ^ a)).summable.mul_left |w|).congr
      fun n ↦ ?_
    rw [← hG_val |w| n]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hys : 0 < y - s := sub_pos.mpr hs.2
    have hG1 : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (a * (n : ℝ) + a) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [G]
    symm
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_div, abs_pow, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hys _), abs_of_pos hG1,
      abs_of_pos (Real.rpow_pos_of_pos hs.1 _),
      abs_of_nonneg (Real.rpow_nonneg hs.1.le _), abs_of_pos hG2]
  have htsum := hasSum_integral_of_summable_integral_norm hG_int hsum_norm
  have hint_eq : ∫ s in Ioo (0 : ℝ) y,
        ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) •
          deriv (fun u : ℝ ↦ Real.mittagLefflerOne a (w * u ^ a)) s =
      ∫ s in Ioo (0 : ℝ) y, ∑' n : ℕ, G n s := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    dsimp only [G]
    rw [smul_eq_mul, (Real.hasDerivAt_mittagLefflerOne_mul_rpow ha0 w hs0).deriv,
      ← (Real.hasSum_mittagLeffler ha0 a (w * s ^ a)).tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) y, G n s)
      (w * Real.mittagLefflerOne a (w * y ^ a)) := by
    rw [funext (hG_val w)]
    exact (Real.hasSum_mittagLeffler ha0 1 (w * y ^ a)).mul_left w
  rw [hint_eq, htsum.unique hsum_val]

/-- On the positive half-line $x > 0$ with $1 < \alpha < 2$, `steadyMittagLefflerProfile` solves
the Caputo fractional steady-state equation
${}^C D_{0+}^{\alpha - 1} f_{\mathrm{st}}(x) + (F\,\mathrm{sgn}(x) / \sigma^\alpha)
f_{\mathrm{st}}(x) = 0$ (`\label{lap}`). -/
theorem caputoDeriv_steadyMittagLefflerProfile (F σ : ℝ) {α x : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : 0 < x) :
    MeasureTheory.caputoDeriv (α - 1) 0 (steadyMittagLefflerProfile F σ α) x +
      (F * Real.sign x / σ ^ α) * steadyMittagLefflerProfile F σ α x = 0 := by
  have ha0 : 0 < α - 1 := by linarith
  have ha1 : α - 1 < 1 := by linarith
  have hcongr : MeasureTheory.caputoDeriv (α - 1) 0 (steadyMittagLefflerProfile F σ α) x =
      MeasureTheory.caputoDeriv (α - 1) 0
        (fun s : ℝ ↦ Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * s ^ (α - 1))) x := by
    rw [MeasureTheory.caputoDeriv_def, MeasureTheory.caputoDeriv_def]
    refine MeasureTheory.riemannLiouvilleIntegral_congr fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hev : steadyMittagLefflerProfile F σ α =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * s ^ (α - 1)) := by
      filter_upwards [eventually_gt_nhds ht0] with s hs
      rw [steadyMittagLefflerProfile_def, abs_of_pos hs]
    exact Filter.EventuallyEq.deriv_eq hev
  rw [hcongr, caputoDeriv_mittagLefflerOne_mul_rpow ha0 ha1 (-(F / σ ^ α)) hx,
    steadyMittagLefflerProfile_def, abs_of_pos hx, Real.sign_of_pos hx]
  ring

/-- Differentiating the steady-state equation (`\label{lap}`) on $(0, \infty)$ yields the
time-independent fractional Fokker--Planck equation (`\label{ffpeq}`, Eq. 8 with
$\partial_t f = 0$ and restoring drift $-F\,\mathrm{sgn}(x) = \mathrm{vWellForce}\,F\,x$). -/
theorem stationaryFFPE_caputo (F : ℝ) {σ α x : ℝ} (hσ : 0 < σ)
    (hα1 : 1 < α) (hα2 : α < 2) (hx : 0 < x) :
    deriv (fun y : ℝ ↦ -vWellForce F y * steadyMittagLefflerProfile F σ α y) x +
      σ ^ α * deriv (fun y : ℝ ↦
        MeasureTheory.caputoDeriv (α - 1) 0 (steadyMittagLefflerProfile F σ α) y) x = 0 := by
  have hdiff_f : DifferentiableAt ℝ (steadyMittagLefflerProfile F σ α) x := by
    have ha0 : 0 < α - 1 := by linarith
    have hev : steadyMittagLefflerProfile F σ α =ᶠ[𝓝 x]
        fun s : ℝ ↦ Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * s ^ (α - 1)) := by
      filter_upwards [eventually_gt_nhds hx] with s hs
      rw [steadyMittagLefflerProfile_def, abs_of_pos hs]
    have hd := Real.hasDerivAt_mittagLefflerOne_mul_rpow ha0 (-(F / σ ^ α)) hx
    exact hd.differentiableAt.congr_of_eventuallyEq hev
  have hdrift : (fun y : ℝ ↦ -vWellForce F y * steadyMittagLefflerProfile F σ α y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ F * steadyMittagLefflerProfile F σ α y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [vWellForce_def, Real.sign_of_pos hy]
    ring
  have hcap : (fun y : ℝ ↦
      MeasureTheory.caputoDeriv (α - 1) 0 (steadyMittagLefflerProfile F σ α) y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ -(F / σ ^ α) * steadyMittagLefflerProfile F σ α y := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have h0 := caputoDeriv_steadyMittagLefflerProfile F σ hα1 hα2 hy
    rw [Real.sign_of_pos hy, mul_one] at h0
    linarith
  have hσ_ne : σ ^ α ≠ 0 := (Real.rpow_pos_of_pos hσ α).ne'
  rw [hdrift.deriv_eq, hcap.deriv_eq, deriv_const_mul F hdiff_f,
    deriv_const_mul (-(F / σ ^ α)) hdiff_f]
  field_simp [hσ_ne]
  ring

private lemma riemannLiouvilleIntegral_one_sub_mittagLefflerOne_mul_rpow {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (w : ℝ) {y : ℝ} (hy : 0 < y) :
    MeasureTheory.riemannLiouvilleIntegral (1 - a) 0
        (fun s : ℝ ↦ Real.mittagLefflerOne a (w * s ^ a)) y =
      y ^ (1 - a) * Real.mittagLeffler a (2 - a) (w * y ^ a) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦
    ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * ((w * s ^ a) ^ n / Real.Gamma (a * n + 1))
  have hF_eq : ∀ w' : ℝ, ∀ n : ℕ, ∀ s ∈ Ioo (0 : ℝ) y,
      ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
          ((w' * s ^ a) ^ n / Real.Gamma (a * n + 1)) =
        (w' ^ n / Real.Gamma (a * n + 1)) *
          (((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * s ^ (a * n)) := by
    intro w' n s hs
    rw [mul_pow, ← Real.rpow_natCast (s ^ a), ← Real.rpow_mul hs.1.le]
    ring
  have hbase_int : ∀ n : ℕ, IntegrableOn
      (fun s : ℝ ↦ ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * s ^ (a * (n : ℝ)))
      (Ioo 0 y) := by
    intro n
    have hc : ContinuousOn (fun s : ℝ ↦ s ^ (a * (n : ℝ))) (Icc 0 y) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by positivity)
    have hrl := MeasureTheory.ContinuousOn.riemannLiouvilleIntegrable (by linarith : 0 < 1 - a) hc
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hrl
    simpa only [smul_eq_mul] using hrl
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 y) := fun n ↦
    IntegrableOn.congr_fun ((hbase_int n).const_mul (w ^ n / Real.Gamma (a * n + 1)))
      (fun s hs ↦ (hF_eq w n s hs).symm) measurableSet_Ioo
  have hF_val : ∀ w' : ℝ, ∀ n : ℕ,
      (∫ s in Ioo (0 : ℝ) y, ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) *
          ((w' * s ^ a) ^ n / Real.Gamma (a * n + 1))) =
        y ^ (1 - a) * ((w' * y ^ a) ^ n / Real.Gamma (a * n + (2 - a))) := by
    intro w' n
    rw [setIntegral_congr_fun measurableSet_Ioo (hF_eq w' n), integral_const_mul]
    have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith : 0 < 1 - a)
      (by linarith [show 0 ≤ a * (n : ℝ) by positivity] : -1 < a * (n : ℝ)) hy
    rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
    have hrl' : (∫ s in Ioo (0 : ℝ) y,
          ((y - s) ^ ((1 - a) - 1) / Real.Gamma (1 - a)) * s ^ (a * (n : ℝ))) =
        Real.Gamma (a * n + 1) / Real.Gamma (a * n + (2 - a)) * y ^ (1 - a + a * n) := by
      simpa only [sub_zero, smul_eq_mul,
        show (1 - a) + a * (n : ℝ) + 1 = a * (n : ℝ) + (2 - a) by ring,
        show (1 - a) + a * (n : ℝ) = 1 - a + a * (n : ℝ) by ring] using hrl
    have hG_ne : Real.Gamma (a * (n : ℝ) + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hypow : y ^ (1 - a + a * (n : ℝ)) = y ^ (1 - a) * (y ^ a) ^ n := by
      rw [Real.rpow_add hy, Real.rpow_mul hy.le, Real.rpow_natCast]
    rw [hrl', hypow, mul_pow]
    field_simp [hG_ne]
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) y, ‖F n s‖ := by
    refine ((Real.hasSum_mittagLeffler ha0 (2 - a) (|w| * y ^ a)).summable.mul_left
      (y ^ (1 - a))).congr fun n ↦ ?_
    rw [← hF_val |w| n]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hys : 0 < y - s := sub_pos.mpr hs.2
    have hG1 : 0 < Real.Gamma (1 - a) := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (a * n + 1) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [F]
    symm
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_pow, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hys _), abs_of_pos hG1,
      abs_of_nonneg (Real.rpow_nonneg hs.1.le _), abs_of_pos hG2]
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : MeasureTheory.riemannLiouvilleIntegral (1 - a) 0
        (fun s : ℝ ↦ Real.mittagLefflerOne a (w * s ^ a)) y =
      ∫ s in Ioo (0 : ℝ) y, ∑' n : ℕ, F n s := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    dsimp only [F]
    rw [smul_eq_mul, Real.mittagLefflerOne_def,
      ← (Real.hasSum_mittagLeffler ha0 1 (w * s ^ a)).tsum_eq, ← tsum_mul_left]
  have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Ioo (0 : ℝ) y, F n s)
      (y ^ (1 - a) * Real.mittagLeffler a (2 - a) (w * y ^ a)) := by
    rw [funext (hF_val w)]
    exact (Real.hasSum_mittagLeffler ha0 (2 - a) (w * y ^ a)).mul_left _
  rw [hint_eq, htsum.unique hsum_val]

/-- For the Riemann--Liouville fractional derivative of order $a = \alpha - 1 \in (0, 1)$ (Eq. 13),
$D_{0+}^{\alpha - 1} f_{\mathrm{st}}(x) + (F\,\mathrm{sgn}(x)/\sigma^\alpha) f_{\mathrm{st}}(x)
= x^{-(\alpha - 1)} / \Gamma(2 - \alpha)$ on $(0, \infty)$. -/
theorem riemannLiouvilleDeriv_steadyMittagLefflerProfile (F σ : ℝ) {α x : ℝ}
    (hα1 : 1 < α) (hα2 : α < 2) (hx : 0 < x) :
    MeasureTheory.riemannLiouvilleDeriv (α - 1) 0 (steadyMittagLefflerProfile F σ α) x +
      (F * Real.sign x / σ ^ α) * steadyMittagLefflerProfile F σ α x =
        x ^ (-(α - 1)) / Real.Gamma (2 - α) := by
  have ha0 : 0 < α - 1 := by linarith
  have ha1 : α - 1 < 1 := by linarith
  let a : ℝ := α - 1
  let w : ℝ := -(F / σ ^ α)
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - a) 0
      (steadyMittagLefflerProfile F σ α) =ᶠ[𝓝 x]
      fun y : ℝ ↦ y ^ (1 - a) * Real.mittagLeffler a (2 - a) (w * y ^ a) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hcongr : MeasureTheory.riemannLiouvilleIntegral (1 - a) 0
          (steadyMittagLefflerProfile F σ α) y =
        MeasureTheory.riemannLiouvilleIntegral (1 - a) 0
          (fun s : ℝ ↦ Real.mittagLefflerOne a (w * s ^ a)) y := by
      refine MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      rw [steadyMittagLefflerProfile_def, abs_of_pos hs.1]
    rw [hcongr, riemannLiouvilleIntegral_one_sub_mittagLefflerOne_mul_rpow ha0 ha1 w hy]
  have hd_prab := Real.hasDerivAt_rpow_mul_prabhakar ha0 (2 - a) 1 w hx
  have hfun_eq : (fun y : ℝ ↦ y ^ ((2 - a) - 1) * Real.prabhakar a (2 - a) 1 (w * y ^ a)) =
      fun y : ℝ ↦ y ^ (1 - a) * Real.mittagLeffler a (2 - a) (w * y ^ a) := by
    ext y
    rw [Real.prabhakar_one_gamma, show (2 - a) - 1 = 1 - a by ring]
  rw [hfun_eq] at hd_prab
  have hd := hd_prab.congr_of_eventuallyEq hev
  have hrl_val : MeasureTheory.riemannLiouvilleDeriv a 0
      (steadyMittagLefflerProfile F σ α) x =
      x ^ (-a) * Real.mittagLeffler a (1 - a) (w * x ^ a) := by
    rw [MeasureTheory.riemannLiouvilleDeriv_def, hd.deriv, Real.prabhakar_one_gamma,
      show (2 - a) - 2 = -a by ring, show (2 - a) - 1 = 1 - a by ring]
  have hshift := Real.mul_mittagLeffler_add_left ha0 (1 - a) (w * x ^ a)
  rw [show a + (1 - a) = 1 by ring, ← Real.mittagLefflerOne_def] at hshift
  have hxpow : x ^ (-a) * x ^ a = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  have hrl_decomp : MeasureTheory.riemannLiouvilleDeriv a 0
      (steadyMittagLefflerProfile F σ α) x =
      x ^ (-a) / Real.Gamma (1 - a) + w * Real.mittagLefflerOne a (w * x ^ a) := by
    rw [hrl_val]
    calc x ^ (-a) * Real.mittagLeffler a (1 - a) (w * x ^ a)
        = x ^ (-a) * ((Real.Gamma (1 - a))⁻¹ +
            (w * x ^ a) * Real.mittagLefflerOne a (w * x ^ a)) := by
          congr 1; linarith
      _ = x ^ (-a) / Real.Gamma (1 - a) +
            w * (x ^ (-a) * x ^ a) * Real.mittagLefflerOne a (w * x ^ a) := by
          rw [div_eq_mul_inv]; ring
      _ = x ^ (-a) / Real.Gamma (1 - a) + w * Real.mittagLefflerOne a (w * x ^ a) := by
          rw [hxpow, mul_one]
  change MeasureTheory.riemannLiouvilleDeriv a 0 (steadyMittagLefflerProfile F σ α) x +
      (F * Real.sign x / σ ^ α) * steadyMittagLefflerProfile F σ α x =
    x ^ (-a) / Real.Gamma (2 - α)
  rw [hrl_decomp, steadyMittagLefflerProfile_def, abs_of_pos hx, Real.sign_of_pos hx,
    show 1 - a = 2 - α by dsimp only [a]; ring]
  dsimp only [a, w]
  ring

/-! ### Fourier and Laplace Transforms (Eqs. 10–12) -/

/-- The canonical 1D Fourier transform $\mathcal{F}[f](k)$ matches Eq. (10a):
$\int_{-\infty}^\infty e^{-i 2\pi k x} f(x)\,dx$. -/
theorem fourier_eq_paper (f : ℝ → ℂ) (k : ℝ) :
    𝓕 f k = ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * k) * Complex.I) * f x := by
  simpa [smul_eq_mul] using Real.fourier_real_eq_integral_exp_smul f k

/-- The canonical 1D inverse Fourier transform $\mathcal{F}^{-1}[\tilde{f}](x)$ matches Eq. (11a):
$\int_{-\infty}^\infty e^{i 2\pi k x} \tilde{f}(k)\,dk$, inverting `𝓕` for continuous $L^1$
functions with integrable transform. -/
theorem fourierInv_fourier_eq_paper {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (h'f : Integrable (𝓕 f)) (x : ℝ) :
    (∫ k : ℝ, Complex.exp (↑(2 * Real.pi * k * x) * Complex.I) * 𝓕 f k) = f x := by
  have h1 : 𝓕⁻ (𝓕 f) x =
      ∫ k : ℝ, Complex.exp (↑(2 * Real.pi * k * x) * Complex.I) * 𝓕 f k := by
    have h0 := Real.fourierInv_eq' (𝓕 f) x
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial] at h0
    rw [h0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [show 2 * Real.pi * (x * k) = 2 * Real.pi * k * x by ring]
  rw [← h1, hc.fourierInv_fourier_eq hf h'f]

private lemma ofReal_add_ofReal_mul_I_ne_zero {a b : ℝ} (ha : a ≠ 0) :
    (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
  exact ha hre

private lemma integral_sign_exp_neg_abs_mul_exp_neg_I {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
        ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ)) =
      (-2 * (ω : ℂ) * Complex.I) / ((ε : ℂ) ^ 2 + (ω : ℂ) ^ 2) := by
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
      ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ)
  change ∫ x : ℝ, g x = _
  have hint_pos : IntegrableOn g (Ioi (0 : ℝ)) := by
    have ha : (-(ε : ℂ) - (ω : ℂ) * Complex.I).re < 0 := by simpa using hε
    refine (integrableOn_exp_mul_complex_Ioi ha 0).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    dsimp only [g]
    rw [Real.sign_of_pos hx0, one_mul, abs_of_pos hx0, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint_neg : IntegrableOn g (Iio (0 : ℝ)) := by
    have ha : (-(ε : ℂ) + (ω : ℂ) * Complex.I).re < 0 := by simpa using hε
    have hcomp : IntegrableOn (fun x : ℝ ↦ g (-x)) (Ioi (0 : ℝ)) := by
      refine (integrableOn_exp_mul_complex_Ioi ha 0).neg.congr_fun (fun x hx ↦ ?_)
        measurableSet_Ioi
      have hx0 : 0 < x := hx
      dsimp only [g, Pi.neg_apply]
      rw [Real.sign_neg, Real.sign_of_pos hx0, abs_neg, abs_of_pos hx0, neg_one_mul]
      simp only [Complex.ofReal_neg, Complex.ofReal_exp]
      rw [mul_neg, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    have hcomp' : IntegrableOn (g ∘ Neg.neg) (Neg.neg ⁻¹' Iio (0 : ℝ)) := by rwa [hpre]
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp'
  have hint_all : Integrable g := by
    have hint_Iic : IntegrableOn g (Iic (0 : ℝ)) := hint_neg.congr_set_ae Iio_ae_eq_Iic.symm
    rw [← integrableOn_univ, ← Iic_union_Ioi]
    exact hint_Iic.union hint_pos
  have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hint_all
  rw [compl_Iic] at hsplit
  have hd1 : (ε : ℂ) + (ω : ℂ) * Complex.I ≠ 0 := ofReal_add_ofReal_mul_I_ne_zero hε.ne'
  have hd2 : (ε : ℂ) - (ω : ℂ) * Complex.I ≠ 0 := by
    simpa [sub_eq_add_neg, neg_mul] using ofReal_add_ofReal_mul_I_ne_zero (b := -ω) hε.ne'
  have hIoi : ∫ x in Ioi (0 : ℝ), g x = 1 / ((ε : ℂ) + (ω : ℂ) * Complex.I) := by
    have ha : (-(ε : ℂ) - (ω : ℂ) * Complex.I).re < 0 := by simpa using hε
    have hcongr : ∫ x in Ioi (0 : ℝ), g x =
        ∫ x in Ioi (0 : ℝ), Complex.exp ((-(ε : ℂ) - (ω : ℂ) * Complex.I) * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      dsimp only [g]
      rw [Real.sign_of_pos hx0, one_mul, abs_of_pos hx0, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hcongr, integral_exp_mul_complex_Ioi ha 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hden' : -(ε : ℂ) - (ω : ℂ) * Complex.I ≠ 0 := by
      intro h0; exact hd1 (by linear_combination -h0)
    field_simp [hd1, hden']
    ring
  have hIic : ∫ x in Iic (0 : ℝ), g x = -(1 / ((ε : ℂ) - (ω : ℂ) * Complex.I)) := by
    have hswap : ∫ x in Iic (0 : ℝ), g x = ∫ x in Ioi (0 : ℝ), g (-x) := by
      simp [integral_comp_neg_Ioi]
    rw [hswap]
    have ha : (-(ε : ℂ) + (ω : ℂ) * Complex.I).re < 0 := by simpa using hε
    have hcongr : ∫ x in Ioi (0 : ℝ), g (-x) =
        ∫ x in Ioi (0 : ℝ), -Complex.exp ((-(ε : ℂ) + (ω : ℂ) * Complex.I) * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      dsimp only [g]
      rw [Real.sign_neg, Real.sign_of_pos hx0, abs_neg, abs_of_pos hx0, neg_one_mul]
      simp only [Complex.ofReal_neg, Complex.ofReal_exp]
      rw [mul_neg, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hcongr, integral_neg, integral_exp_mul_complex_Ioi ha 0, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    have hden' : -(ε : ℂ) + (ω : ℂ) * Complex.I ≠ 0 := by
      intro h0; exact hd2 (by linear_combination -h0)
    field_simp [hd2, hden']
    ring
  rw [← hsplit, hIic, hIoi]
  have hd3 : (ε : ℂ) ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < ε ^ 2 + ω ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hprod : ((ε : ℂ) + (ω : ℂ) * Complex.I) * ((ε : ℂ) - (ω : ℂ) * Complex.I) =
      (ε : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by
    linear_combination -((ω : ℂ) ^ 2) * Complex.I_sq
  calc -(1 / ((ε : ℂ) - (ω : ℂ) * Complex.I)) + 1 / ((ε : ℂ) + (ω : ℂ) * Complex.I)
      = (((ε : ℂ) - (ω : ℂ) * Complex.I) - ((ε : ℂ) + (ω : ℂ) * Complex.I)) /
          (((ε : ℂ) + (ω : ℂ) * Complex.I) * ((ε : ℂ) - (ω : ℂ) * Complex.I)) := by
          field_simp [hd1, hd2]
          ring
    _ = (-2 * (ω : ℂ) * Complex.I) / ((ε : ℂ) ^ 2 + (ω : ℂ) ^ 2) := by
          rw [hprod]
          ring_nf

/-- Regularized ordinary-frequency Fourier transform (Eq. 10a + Eq. 12) of the signum function
$x \mapsto \mathrm{sgn}(x) e^{-\varepsilon |x|}$ ($\varepsilon > 0$):
$\mathcal{F}[\mathrm{sgn}(x)e^{-\varepsilon|x|}](k) = -4\pi k i / (\varepsilon^2 + (2\pi k)^2)$. -/
theorem fourier_sign_mul_exp_neg_abs {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    𝓕 (fun x : ℝ ↦ ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ)) k =
      (-4 * Real.pi * k * Complex.I) / ((ε : ℂ) ^ 2 + ((2 * Real.pi * k : ℝ) : ℂ) ^ 2) := by
  rw [fourier_eq_paper]
  have hcongr : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * k) * Complex.I) *
      ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ)) =
      ∫ x : ℝ, Complex.exp (-Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) * (x : ℂ)) *
        ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (↑(-2 * Real.pi * x * k) * Complex.I : ℂ) =
      -Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) * (x : ℂ) by push_cast; ring]
  rw [hcongr, integral_sign_exp_neg_abs_mul_exp_neg_I hε (2 * Real.pi * k)]
  push_cast
  ring

/-- As $\varepsilon \to 0^+$, the regularized ordinary-frequency Fourier transform of $\mathrm{sgn}$
converges for $k \ne 0$ to the purely imaginary limit $(i \pi k)^{-1}$. -/
theorem tendsto_fourier_sign_mul_exp_neg_abs {k : ℝ} (hk : k ≠ 0) :
    Tendsto (fun ε : ℝ ↦
      𝓕 (fun x : ℝ ↦ ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ)) k)
      (𝓝[>] 0) (𝓝 (1 / (Complex.I * Real.pi * k))) := by
  have heq : (fun ε : ℝ ↦
      𝓕 (fun x : ℝ ↦ ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ)) k) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (-4 * Real.pi * k * Complex.I : ℂ) /
        ((ε : ℂ) ^ 2 + ((2 * Real.pi * k : ℝ) : ℂ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact fourier_sign_mul_exp_neg_abs hε k
  refine Tendsto.congr' heq.symm ?_
  have hden0 : ((0 : ℂ) ^ 2 + ((2 * Real.pi * k : ℝ) : ℂ) ^ 2) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 * Real.pi * k) ^ 2 := by positivity
    simpa using Complex.ofReal_ne_zero.mpr hpos.ne'
  have hlim : Tendsto (fun ε : ℝ ↦ (-4 * Real.pi * k * Complex.I : ℂ) /
      ((ε : ℂ) ^ 2 + ((2 * Real.pi * k : ℝ) : ℂ) ^ 2)) (𝓝[>] 0)
      (𝓝 ((-4 * Real.pi * k * Complex.I : ℂ) /
        ((0 : ℂ) ^ 2 + ((2 * Real.pi * k : ℝ) : ℂ) ^ 2))) := by
    refine ContinuousWithinAt.tendsto ?_
    fun_prop (disch := exact hden0)
  have hval : (-4 * Real.pi * k * Complex.I : ℂ) /
      ((0 : ℂ) ^ 2 + ((2 * Real.pi * k : ℝ) : ℂ) ^ 2) = 1 / (Complex.I * Real.pi * k) := by
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hden_ne : (0 : ℂ) ^ 2 + ((2 * Real.pi * k : ℝ) : ℂ) ^ 2 ≠ 0 := hden0
    rw [zero_pow two_ne_zero, zero_add] at hden_ne ⊢
    push_cast at hden_ne ⊢
    field_simp [Complex.I_ne_zero, hpi_ne, hk_ne, hden_ne]
    rw [Complex.I_sq]
    ring
  rwa [hval] at hlim

/-- Regularized angular-frequency Fourier integral of $\mathrm{sgn}$ (Burrows--Colwell convention
in Eq. 12): $\int_{-\infty}^\infty e^{-i\omega x}\mathrm{sgn}(x)e^{-\varepsilon|x|}\,dx =
-2\omega i / (\varepsilon^2 + \omega^2)$, tending as $\varepsilon \to 0^+$ to $\frac{2}{i\omega}$
for $\omega \ne 0$. -/
theorem integral_sign_mul_exp_neg_abs_angular {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    (∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
        ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ)) =
      (-2 * (ω : ℂ) * Complex.I) / ((ε : ℂ) ^ 2 + (ω : ℂ) ^ 2) :=
  integral_sign_exp_neg_abs_mul_exp_neg_I hε ω

/-- As $\varepsilon \to 0^+$, the regularized angular-frequency Fourier integral of $\mathrm{sgn}$
converges to $\frac{2}{i\omega}$ for every $\omega \ne 0$ (Eq. 12). -/
theorem tendsto_integral_sign_mul_exp_neg_abs_angular {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun ε : ℝ ↦
      ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
        ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (2 / (Complex.I * ω))) := by
  have heq : (fun ε : ℝ ↦
      ∫ x : ℝ, Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) *
        ((Real.sign x * Real.exp (-ε * |x|) : ℝ) : ℂ)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (-2 * (ω : ℂ) * Complex.I) / ((ε : ℂ) ^ 2 + (ω : ℂ) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_sign_mul_exp_neg_abs_angular hε ω
  refine Tendsto.congr' heq.symm ?_
  have hden0 : ((0 : ℂ) ^ 2 + (ω : ℂ) ^ 2) ≠ 0 := by
    have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    simpa using pow_ne_zero 2 hω_ne
  have hlim : Tendsto (fun ε : ℝ ↦ (-2 * (ω : ℂ) * Complex.I) / ((ε : ℂ) ^ 2 + (ω : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 ((-2 * (ω : ℂ) * Complex.I) / ((0 : ℂ) ^ 2 + (ω : ℂ) ^ 2))) := by
    refine ContinuousWithinAt.tendsto ?_
    fun_prop (disch := exact hden0)
  have hval : (-2 * (ω : ℂ) * Complex.I) / ((0 : ℂ) ^ 2 + (ω : ℂ) ^ 2) = 2 / (Complex.I * ω) := by
    have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    rw [zero_pow two_ne_zero, zero_add]
    field_simp [Complex.I_ne_zero, hω_ne]
    rw [Complex.I_sq]
    ring
  rwa [hval] at hlim

/-- Real Laplace transform of `steadyMittagLefflerProfile F σ α` on $(0, \infty)$ for
$\alpha > 1$ (in particular $1 < \alpha < 2$), $F, \sigma > 0$, and
$s > (F / \sigma^\alpha)^{1 / (\alpha - 1)}$:
$\mathcal{L}[f_{\mathrm{st}}](s) = s^{\alpha - 2} / (s^{\alpha - 1} + F / \sigma^\alpha)$
(Section 2.3, solving `\label{lap}` in Laplace space). -/
theorem realLaplaceTransform_steadyMittagLefflerProfile {F σ α s : ℝ}
    (hF : 0 < F) (hσ : 0 < σ) (hα1 : 1 < α) (hs : 0 < s)
    (hw : F / σ ^ α < s ^ (α - 1)) :
    LaplaceTransform.realLaplaceTransform (steadyMittagLefflerProfile F σ α) s =
      s ^ (α - 2) / (s ^ (α - 1) + F / σ ^ α) := by
  have ha0 : 0 < α - 1 := sub_pos.mpr hα1
  have habs : |-(F / σ ^ α)| < s ^ (α - 1) := by
    rw [abs_neg, abs_of_pos (by positivity)]
    exact hw
  have hcongr : LaplaceTransform.realLaplaceTransform (steadyMittagLefflerProfile F σ α) s =
      LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * t ^ (α - 1))) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [steadyMittagLefflerProfile_def, abs_of_pos ht]
  rw [hcongr, LaplaceTransform.realLaplaceTransform_mittagLefflerOne ha0 hs habs,
    show (α - 1) - 1 = α - 2 by ring, sub_neg_eq_add]

/-- Complex Laplace transform evaluation at real frequency $s > 0$ (Eq. 10b), connecting
`LaplaceTransform.laplaceTransform` to `realLaplaceTransform_steadyMittagLefflerProfile`. -/
theorem laplaceTransform_steadyMittagLefflerProfile_ofReal {F σ α s : ℝ}
    (hF : 0 < F) (hσ : 0 < σ) (hα1 : 1 < α) (hs : 0 < s)
    (hw : F / σ ^ α < s ^ (α - 1)) :
    LaplaceTransform.laplaceTransform (steadyMittagLefflerProfile F σ α) (s : ℂ) =
      ((s ^ (α - 2) / (s ^ (α - 1) + F / σ ^ α) : ℝ) : ℂ) := by
  rw [LaplaceTransform.laplaceTransform_ofReal,
    realLaplaceTransform_steadyMittagLefflerProfile hF hσ hα1 hs hw]

/-! ### Boundary Case $\alpha = 1$: Geometric Series and Non-Normalizability -/

/-- At $a = \alpha - 1 = 0$, the Mittag--Leffler series
$\sum_{k=0}^\infty z^k / \Gamma(0 \cdot k + 1)$ reduces to the geometric series $(1 - z)^{-1}$ for
$|z| < 1$ (Eq. 16). -/
theorem tsum_gamma_zero_series {z : ℝ} (hz : |z| < 1) :
    (∑' k : ℕ, z ^ k / Real.Gamma ((0 : ℝ) * k + 1)) = (1 - z)⁻¹ := by
  have hterm : (fun k : ℕ ↦ z ^ k / Real.Gamma ((0 : ℝ) * k + 1)) = fun k : ℕ ↦ z ^ k := by
    ext k
    simp [Real.Gamma_one]
  rw [hterm]
  exact tsum_geometric_of_abs_lt_one hz

/-- Evaluation of `Real.mittagLefflerOne 0 z = (1 - z)⁻¹` for $|z| < 1$ (Eq. 15). -/
theorem mittagLefflerOne_zero_param {z : ℝ} (hz : |z| < 1) :
    Real.mittagLefflerOne 0 z = (1 - z)⁻¹ := by
  rw [Real.mittagLefflerOne_def, Real.mittagLeffler_def, Complex.mittagLeffler_def]
  have hterm : (fun n : ℕ ↦ (z : ℂ) ^ n / Complex.Gamma ((0 : ℂ) * n + 1)) =
      fun n : ℕ ↦ (z : ℂ) ^ n := by
    ext n
    simp [Complex.Gamma_one]
  simp_rw [Complex.ofReal_zero, Complex.ofReal_one, hterm]
  have hnorm : ‖(z : ℂ)‖ < 1 := by simpa using hz
  rw [tsum_geometric_of_norm_lt_one hnorm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_inv, Complex.ofReal_re]

/-- Under the Lévy condition $0 \le F < \sigma$, substituting $z = -F/\sigma$ at $\alpha = 1$ gives
the spatially constant steady profile $f_{\mathrm{st}}(x) = (1 + F/\sigma)^{-1}$ (Eq. 16). -/
theorem steadyProfile_alpha_one {F σ : ℝ} (hF : 0 ≤ F) (hFσ : F < σ) :
    (∑' k : ℕ, (-F / σ) ^ k / Real.Gamma ((0 : ℝ) * k + 1)) = (1 + F / σ)⁻¹ := by
  have hσ : 0 < σ := lt_of_le_of_lt hF hFσ
  have hz : |-F / σ| < 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg hF, abs_of_pos hσ, div_lt_one hσ]
    exact hFσ
  rw [tsum_gamma_zero_series hz]
  congr 1
  ring

/-- At $\alpha = 1$ and $0 \le F < \sigma$, `steadyMittagLefflerProfile F σ 1 x` reduces to the
spatially constant steady profile $(1 + F/\sigma)^{-1}$ for all $x \in \mathbb{R}$ (Eq. 16). -/
theorem steadyMittagLefflerProfile_alpha_one {F σ : ℝ} (hF : 0 ≤ F) (hFσ : F < σ) (x : ℝ) :
    steadyMittagLefflerProfile F σ 1 x = (1 + F / σ)⁻¹ := by
  have hσ : 0 < σ := lt_of_le_of_lt hF hFσ
  have hz : |-(F / σ)| < 1 := by
    rw [abs_neg, abs_div, abs_of_nonneg hF, abs_of_pos hσ, div_lt_one hσ]
    exact hFσ
  rw [steadyMittagLefflerProfile_def, sub_self, Real.rpow_zero, Real.rpow_one, mul_one,
    mittagLefflerOne_zero_param hz]
  congr 1
  ring

/-- Non-normalizability at $\alpha = 1$ (Eq. 17): the constant steady-state profile
`steadyMittagLefflerProfile F σ 1` is not integrable on $\mathbb{R}$ ($Z_0 = \infty$). -/
theorem not_integrable_steadyMittagLefflerProfile_alpha_one {F σ : ℝ}
    (hF : 0 ≤ F) (hFσ : F < σ) :
    ¬ Integrable (steadyMittagLefflerProfile F σ 1) := by
  have hσ : 0 < σ := lt_of_le_of_lt hF hFσ
  have hfn : steadyMittagLefflerProfile F σ 1 = fun _ : ℝ ↦ (1 + F / σ)⁻¹ :=
    funext (steadyMittagLefflerProfile_alpha_one hF hFσ)
  rw [hfn]
  have hpos : (1 + F / σ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [MeasureTheory.integrable_const_iff_isFiniteMeasure hpos]
  intro hfin
  have := hfin.measure_univ_lt_top
  simp at this

/-! ### Boundary Case $\alpha = 2$: Laplace Distribution and Zero Mean -/

/-- At $\alpha = 2$, `steadyMittagLefflerProfile` reduces to the double-sided exponential
$f_{\mathrm{st}}(x) = \exp(-F |x| / \sigma^2)$ (Eq. 18). -/
theorem steadyProfile_alpha_two (F σ x : ℝ) :
    steadyMittagLefflerProfile F σ 2 x = Real.exp (-(F / σ ^ 2) * |x|) := by
  rw [steadyMittagLefflerProfile_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.mittagLefflerOne_one, Real.rpow_two]

/-- Normalized probability density function at $\alpha = 2$:
$\rho_2(x) = \frac{F}{2\sigma^2} \exp\!\left(-\frac{F}{\sigma^2}|x|\right)$ (Eq. 25b). -/
noncomputable def gaussianLaplacePDF (F σ x : ℝ) : ℝ :=
  (F / (2 * σ ^ 2)) * Real.exp (-(F / σ ^ 2) * |x|)

/-- Definitional unfolding of `gaussianLaplacePDF`. -/
lemma gaussianLaplacePDF_def (F σ x : ℝ) :
    gaussianLaplacePDF F σ x = (F / (2 * σ ^ 2)) * Real.exp (-(F / σ ^ 2) * |x|) := by
  rw [gaussianLaplacePDF]

/-- Away from $x = 0$, `gaussianLaplacePDF F σ` solves the classical steady-state Fokker--Planck
equation (`\label{ffpeq}` at $\alpha = 2, \partial_t \rho = 0$):
$\frac{d}{dx}[-F(x)\rho_2(x)] + \sigma^2 \rho_2''(x) = 0$. -/
theorem stationaryFFPE_alpha_two {F σ x : ℝ} (hσ : 0 < σ) (hx : x ≠ 0) :
    deriv (fun y : ℝ ↦ -vWellForce F y * gaussianLaplacePDF F σ y) x +
      σ ^ 2 * deriv (deriv (gaussianLaplacePDF F σ)) x = 0 := by
  let c : ℝ := F / σ ^ 2
  have hasDeriv_g : ∀ y : ℝ, y ≠ 0 →
      HasDerivAt (gaussianLaplacePDF F σ) (-c * Real.sign y * gaussianLaplacePDF F σ y) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hneg | hpos
    · have hev : gaussianLaplacePDF F σ =ᶠ[𝓝 y]
          fun z : ℝ ↦ (F / (2 * σ ^ 2)) * Real.exp (c * z) := by
        filter_upwards [eventually_lt_nhds hneg] with z hz
        rw [gaussianLaplacePDF_def, abs_of_neg hz]
        congr 2
        dsimp only [c]
        ring
      have hd : HasDerivAt (fun z : ℝ ↦ (F / (2 * σ ^ 2)) * Real.exp (c * z))
          ((F / (2 * σ ^ 2)) * (Real.exp (c * y) * c)) y := by
        have hd1 : HasDerivAt (fun z : ℝ ↦ c * z) c y := by
          simpa using (hasDerivAt_id y).const_mul c
        exact ((Real.hasDerivAt_exp _).comp y hd1).const_mul (F / (2 * σ ^ 2))
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [Real.sign_of_neg hneg, gaussianLaplacePDF_def, abs_of_neg hneg]
      dsimp only [c]
      rw [show -(F / σ ^ 2) * -y = F / σ ^ 2 * y by ring]
      ring
    · have hev : gaussianLaplacePDF F σ =ᶠ[𝓝 y]
          fun z : ℝ ↦ (F / (2 * σ ^ 2)) * Real.exp (-c * z) := by
        filter_upwards [eventually_gt_nhds hpos] with z hz
        rw [gaussianLaplacePDF_def, abs_of_pos hz]
      have hd : HasDerivAt (fun z : ℝ ↦ (F / (2 * σ ^ 2)) * Real.exp (-c * z))
          ((F / (2 * σ ^ 2)) * (Real.exp (-c * y) * (-c))) y := by
        have hd1 : HasDerivAt (fun z : ℝ ↦ -c * z) (-c) y := by
          simpa using (hasDerivAt_id y).const_mul (-c)
        exact ((Real.hasDerivAt_exp _).comp y hd1).const_mul (F / (2 * σ ^ 2))
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [Real.sign_of_pos hpos, gaussianLaplacePDF_def, abs_of_pos hpos]
      dsimp only [c]
      ring
  have hderiv1_eq : deriv (gaussianLaplacePDF F σ) =ᶠ[𝓝 x]
      fun y : ℝ ↦ -c * Real.sign x * gaussianLaplacePDF F σ y := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · filter_upwards [eventually_lt_nhds hneg] with y hy
      rw [(hasDeriv_g y hy.ne).deriv, Real.sign_of_neg hy, Real.sign_of_neg hneg]
    · filter_upwards [eventually_gt_nhds hpos] with y hy
      rw [(hasDeriv_g y hy.ne').deriv, Real.sign_of_pos hy, Real.sign_of_pos hpos]
  have hderiv2 : deriv (deriv (gaussianLaplacePDF F σ)) x =
      (-c * Real.sign x) * (-c * Real.sign x * gaussianLaplacePDF F σ x) := by
    rw [hderiv1_eq.deriv_eq, deriv_const_mul _ (hasDeriv_g x hx).differentiableAt,
      (hasDeriv_g x hx).deriv]
  have hdrift_eq : (fun y : ℝ ↦ -vWellForce F y * gaussianLaplacePDF F σ y) =ᶠ[𝓝 x]
      fun y : ℝ ↦ (F * Real.sign x) * gaussianLaplacePDF F σ y := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · filter_upwards [eventually_lt_nhds hneg] with y hy
      rw [vWellForce_def, Real.sign_of_neg hy, Real.sign_of_neg hneg]
      ring
    · filter_upwards [eventually_gt_nhds hpos] with y hy
      rw [vWellForce_def, Real.sign_of_pos hy, Real.sign_of_pos hpos]
      ring
  have hsign_sq : Real.sign x * Real.sign x = 1 := by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [Real.sign_of_neg hneg]; norm_num
    · rw [Real.sign_of_pos hpos]; norm_num
  rw [hdrift_eq.deriv_eq, deriv_const_mul _ (hasDeriv_g x hx).differentiableAt,
    (hasDeriv_g x hx).deriv, hderiv2]
  dsimp only [c]
  have hσ_ne : σ ^ 2 ≠ 0 := (pow_pos hσ 2).ne'
  calc (F * Real.sign x) * (-(F / σ ^ 2) * Real.sign x * gaussianLaplacePDF F σ x) +
        σ ^ 2 * (-(F / σ ^ 2) * Real.sign x * (-(F / σ ^ 2) * Real.sign x *
          gaussianLaplacePDF F σ x))
      = -(F ^ 2 / σ ^ 2) * (Real.sign x * Real.sign x) * gaussianLaplacePDF F σ x +
          (F ^ 2 / σ ^ 2) * (Real.sign x * Real.sign x) * gaussianLaplacePDF F σ x := by
          field_simp [hσ_ne]
    _ = 0 := by rw [hsign_sq]; ring

/-- Identification of `gaussianLaplacePDF F σ` with the canonical symmetric Laplace density
`TauCeti.Probability.laplacePDFReal 0 (σ ^ 2 / F)` centered at $0$ with scale $b = \sigma^2 / F$. -/
theorem gaussianLaplacePDF_eq_laplacePDFReal {F σ : ℝ} (hF : 0 < F) (hσ : 0 < σ) (x : ℝ) :
    gaussianLaplacePDF F σ x = TauCeti.Probability.laplacePDFReal 0 (σ ^ 2 / F) x := by
  have hb : 0 < σ ^ 2 / F := by positivity
  rw [gaussianLaplacePDF_def, TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero]
  have h1 : (2 * (σ ^ 2 / F))⁻¹ = F / (2 * σ ^ 2) := by
    field_simp [hF.ne', hσ.ne']
  have h2 : -|x| / (σ ^ 2 / F) = -(F / σ ^ 2) * |x| := by
    field_simp [hF.ne', hσ.ne']
  rw [h1, h2]

/-- Spatial normalization of $\rho_2$: $\int_{-\infty}^\infty \rho_2(x)\,dx = 1$ for
$F, \sigma > 0$. -/
theorem integral_gaussianLaplacePDF {F σ : ℝ} (hF : 0 < F) (hσ : 0 < σ) :
    ∫ x : ℝ, gaussianLaplacePDF F σ x = 1 := by
  have hb : 0 < σ ^ 2 / F := by positivity
  have hfn : (fun x : ℝ ↦ gaussianLaplacePDF F σ x) =
      TauCeti.Probability.laplacePDFReal 0 (σ ^ 2 / F) :=
    funext (gaussianLaplacePDF_eq_laplacePDFReal hF hσ)
  rw [hfn]
  exact TauCeti.Probability.integral_laplacePDFReal hb 0

/-- Normalization integral (`\label{res}`, Eq. 19):
$Z_0 = \int_{-\infty}^\infty \exp\!\left(-\frac{F}{\sigma^2}|x|\right)dx = \frac{2\sigma^2}{F}$. -/
theorem integral_steadyProfile_alpha_two {F σ : ℝ} (hF : 0 < F) (hσ : 0 < σ) :
    ∫ x : ℝ, steadyMittagLefflerProfile F σ 2 x = 2 * σ ^ 2 / F := by
  have hfn : (fun x : ℝ ↦ steadyMittagLefflerProfile F σ 2 x) =
      fun x : ℝ ↦ (2 * σ ^ 2 / F) * gaussianLaplacePDF F σ x := by
    ext x
    rw [steadyProfile_alpha_two, gaussianLaplacePDF_def]
    field_simp [hF.ne', hσ.ne']
  rw [hfn, integral_const_mul, integral_gaussianLaplacePDF hF hσ, mul_one]

/-- Mean equilibrium position at $\alpha = 2$ vanishes: $\langle x \rangle = 0$ (Eq. 20). -/
theorem integral_mul_gaussianLaplacePDF {F σ : ℝ} (hF : 0 < F) (hσ : 0 < σ) :
    ∫ x : ℝ, x * gaussianLaplacePDF F σ x = 0 := by
  have hb : 0 < σ ^ 2 / F := by positivity
  have hfn : (fun x : ℝ ↦ x * gaussianLaplacePDF F σ x) =
      fun x : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 (σ ^ 2 / F) x • id x := by
    ext x
    rw [gaussianLaplacePDF_eq_laplacePDFReal hF hσ, smul_eq_mul, id_eq, mul_comm]
  rw [hfn, ← TauCeti.Probability.integral_laplaceMeasure_eq 0 (σ ^ 2 / F) id]
  exact TauCeti.Probability.integral_id_laplaceMeasure hb 0

/-- Second moment at $\alpha = 2$: $\langle x^2 \rangle = 2\sigma^4 / F^2$. -/
theorem integral_sq_mul_gaussianLaplacePDF {F σ : ℝ} (hF : 0 < F) (hσ : 0 < σ) :
    ∫ x : ℝ, x ^ 2 * gaussianLaplacePDF F σ x = 2 * σ ^ 4 / F ^ 2 := by
  have hb : 0 < σ ^ 2 / F := by positivity
  have hfn : (fun x : ℝ ↦ x ^ 2 * gaussianLaplacePDF F σ x) =
      fun x : ℝ ↦ TauCeti.Probability.laplacePDFReal 0 (σ ^ 2 / F) x • |x - 0| ^ 2 := by
    ext x
    rw [gaussianLaplacePDF_eq_laplacePDFReal hF hσ, smul_eq_mul, sub_zero, sq_abs, mul_comm]
  rw [hfn, ← TauCeti.Probability.integral_laplaceMeasure_eq 0 (σ ^ 2 / F) (fun y : ℝ ↦ |y - 0| ^ 2),
    TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 2]
  norm_num
  field_simp [hF.ne']

end Papers.arxiv_2406_16117

end
