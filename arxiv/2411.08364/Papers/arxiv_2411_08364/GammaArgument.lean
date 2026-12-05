module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import Papers.arxiv_2411_08364.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import PaperLib.Analysis.SpecialFunctions.VerticalStirling

/-!
# Smooth Vertical Argument Lift and Asymptotics for `G(s)`

This module defines a continuous (in fact, real-analytic on `(0, ∞)`) global vertical argument
lift `GeneralDirichletSeries.argLiftG` of the functional-equation factor
`t ↦ d.G ((σ : ℂ) + (t : ℂ) * I)` for `t > 0`, proves its exponential polar factorization and
critical-line specialization, establishes its derivative formula and eventual strict monotonicity
(Roy and You, `arXiv:2411.08364`, Lemma 2.9), and proves the uniform vertical argument variation
asymptotic on horizontal-strip edges (`\eqref{bdphi3}` and `\eqref{bb1}`).

## Main declarations

* `Papers.arxiv_2411_08364.GeneralDirichletSeries.argLiftG`, `argLiftG_def`: smooth vertical
  argument lift of `t ↦ d.G (σ + it)` for `t > 0`.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.G_eq_norm_mul_exp_argLiftG`,
  `continuousOn_argLiftG`, `isArgLift_argLiftG`, `G_critical_line_eq_exp_argLiftG`:
  polar decomposition, continuity on `(0, ∞)`, `Complex.IsArgLift` certificate, and
  critical-line unit-modulus identity.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.hasDerivAt_argLiftG`,
  `differentiableAt_argLiftG`, `exists_deriv_argLiftG_lt_zero`,
  `exists_strictAntiOn_argLiftG`: derivative in terms of `Complex.digamma`, negative-derivative
  threshold, and eventual strict antitone behavior.
* `Papers.arxiv_2411_08364.GeneralDirichletSeries.exists_abs_argLiftG_sub_asymptotic_le`:
  uniform $O(|\sigma| + 1)$ vertical argument variation asymptotic on `t₀ ≤ T`, `2 * |σ| ≤ T`,
  `0 ≤ U`.

## Source correspondence

`main.tex` (`arXiv:2411.08364`, Section 2 and Section 4):
* Lemma `\label{Monotone}`: `GeneralDirichletSeries.hasDerivAt_argLiftG`,
  `GeneralDirichletSeries.exists_deriv_argLiftG_lt_zero`,
  `GeneralDirichletSeries.exists_strictAntiOn_argLiftG`
* Equations `\eqref{bdphi3}` and `\eqref{bb1}`:
  `GeneralDirichletSeries.exists_abs_argLiftG_sub_asymptotic_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Set Topology

namespace GeneralDirichletSeries

/-! ### 1. Global Vertical Argument Lift and Polar Factorization -/

/-- Smooth global vertical argument lift of `t ↦ d.G ((σ : ℂ) + (t : ℂ) * I)` for `t > 0`:
`2 * t * log λ - ∑ i, ((logGamma (α_i * (δ - σ) + β_i + α_i * t * I)).im +`
`(logGamma (α_i * σ + β_i + α_i * t * I)).im)`. -/
noncomputable def argLiftG (d : GeneralDirichletSeries) (σ t : ℝ) : ℝ :=
  2 * t * Real.log d.lamFactor -
    ∑ i : Fin d.k,
      ((TauCeti.logGamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * t : ℝ) * I)).im +
       (TauCeti.logGamma ((d.α i * σ + d.β i : ℝ) + (d.α i * t : ℝ) * I)).im)

/-- Definitional unfolding lemma for `GeneralDirichletSeries.argLiftG`. -/
theorem argLiftG_def (d : GeneralDirichletSeries) (σ t : ℝ) :
    d.argLiftG σ t =
      2 * t * Real.log d.lamFactor -
        ∑ i : Fin d.k,
          ((TauCeti.logGamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * t : ℝ) * I)).im +
           (TauCeti.logGamma ((d.α i * σ + d.β i : ℝ) + (d.α i * t : ℝ) * I)).im) := by
  rfl

private theorem add_mul_I_mem_slitPlane_of_pos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ((a : ℂ) + (b : ℂ) * I) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
  simp [hb.ne']

private theorem continuousOn_im_logGamma_add_mul_I (a : ℝ) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun t : ℝ ↦ (TauCeti.logGamma ((a : ℂ) + ((α * t : ℝ) : ℂ) * I)).im)
      (Set.Ioi 0) := by
  have hγ : Continuous (fun t : ℝ ↦ (a : ℂ) + ((α * t : ℝ) : ℂ) * I) :=
    continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)
  have hmap : Set.MapsTo (fun t : ℝ ↦ (a : ℂ) + ((α * t : ℝ) : ℂ) * I)
      (Set.Ioi 0) Complex.slitPlane := fun t ht ↦
    add_mul_I_mem_slitPlane_of_pos a (mul_pos hα ht)
  exact Complex.continuous_im.comp_continuousOn
    (TauCeti.differentiableOn_logGamma.continuousOn.comp hγ.continuousOn hmap)

/-- Polar factorization of `d.G (σ + it)` for `t > 0` in terms of `d.argLiftG σ t`. -/
theorem G_eq_norm_mul_exp_argLiftG (d : GeneralDirichletSeries) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    d.G ((σ : ℂ) + (t : ℂ) * I) =
      (‖d.G ((σ : ℂ) + (t : ℂ) * I)‖ : ℂ) * Complex.exp ((d.argLiftG σ t : ℂ) * I) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  let z₁ : Fin d.k → ℂ := fun i ↦
    ((d.α i * (d.δ - σ) + d.β i : ℝ) : ℂ) + ((d.α i * t : ℝ) : ℂ) * I
  let z₂ : Fin d.k → ℂ := fun i ↦
    ((d.α i * σ + d.β i : ℝ) : ℂ) + ((d.α i * t : ℝ) : ℂ) * I
  have hz₁_mem : ∀ i : Fin d.k, z₁ i ∈ Complex.slitPlane := fun i ↦
    add_mul_I_mem_slitPlane_of_pos _ (mul_pos (d.α_pos i) ht)
  have hz₂_mem : ∀ i : Fin d.k, z₂ i ∈ Complex.slitPlane := fun i ↦
    add_mul_I_mem_slitPlane_of_pos _ (mul_pos (d.α_pos i) ht)
  have hΩ₁ : d.Ω ((d.δ : ℂ) - s) =
      ∏ i : Fin d.k, Complex.exp (starRingEnd ℂ (TauCeti.logGamma (z₁ i))) := by
    rw [d.Ω_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have harg : (d.α i : ℂ) * ((d.δ : ℂ) - s) + (d.β i : ℂ) = starRingEnd ℂ (z₁ i) := by
      apply Complex.ext
      · simp only [s, z₁, add_re, mul_re, sub_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
          mul_one, sub_zero, add_zero, Complex.conj_re]
        ring
      · simp only [s, z₁, add_im, mul_im, sub_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
          mul_one, zero_sub, add_zero, zero_add, Complex.conj_im]
        ring
    rw [harg, Complex.Gamma_conj, ← TauCeti.exp_logGamma (hz₁_mem i), Complex.exp_conj]
  have hΩ₂ : d.Ω s = ∏ i : Fin d.k, Complex.exp (TauCeti.logGamma (z₂ i)) := by
    rw [d.Ω_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have harg : (d.α i : ℂ) * s + (d.β i : ℂ) = z₂ i := by
      apply Complex.ext
      · simp only [s, z₂, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          sub_zero, add_zero]
        ring
      · simp only [s, z₂, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
          zero_add, add_zero]
        ring
    rw [harg, ← TauCeti.exp_logGamma (hz₂_mem i)]
  have hlam : (d.lamFactor : ℂ) ^ (2 * s - (d.δ : ℂ)) =
      Complex.exp ((Real.log d.lamFactor : ℂ) * (2 * s - (d.δ : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr d.lamFactor_pos.ne'),
      Complex.ofReal_log d.lamFactor_pos.le]
  let W : ℂ := (Real.log d.lamFactor : ℂ) * (2 * s - (d.δ : ℂ)) +
    ∑ i : Fin d.k, (starRingEnd ℂ (TauCeti.logGamma (z₁ i)) - TauCeti.logGamma (z₂ i))
  have hG_exp : d.G s = Complex.exp W := by
    rw [d.G_def, hlam, hΩ₁, hΩ₂, ← Finset.prod_div_distrib]
    have hquot : ∏ i : Fin d.k,
        Complex.exp (starRingEnd ℂ (TauCeti.logGamma (z₁ i))) /
          Complex.exp (TauCeti.logGamma (z₂ i)) =
        Complex.exp (∑ i : Fin d.k,
          (starRingEnd ℂ (TauCeti.logGamma (z₁ i)) - TauCeti.logGamma (z₂ i))) := by
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Complex.exp_sub]
    rw [hquot, ← Complex.exp_add]
  have hs2 : (Real.log d.lamFactor : ℂ) * (2 * s - (d.δ : ℂ)) =
      (((2 * σ - d.δ) * Real.log d.lamFactor : ℝ) : ℂ) +
        ((2 * t * Real.log d.lamFactor : ℝ) : ℂ) * I := by
    simp only [s]
    push_cast
    ring
  have hW_im : W.im = d.argLiftG σ t := by
    rw [d.argLiftG_def]
    dsimp only [W]
    rw [hs2, add_im, Complex.im_sum]
    simp only [z₁, z₂, add_im, mul_im, sub_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, add_zero, zero_add, Complex.conj_im]
    rw [Finset.sum_congr rfl (fun i _ ↦
      show -(TauCeti.logGamma (((d.α i * (d.δ - σ) + d.β i : ℝ) : ℂ) +
        ((d.α i * t : ℝ) : ℂ) * I)).im -
        (TauCeti.logGamma (((d.α i * σ + d.β i : ℝ) : ℂ) + ((d.α i * t : ℝ) : ℂ) * I)).im =
        -((TauCeti.logGamma (((d.α i * (d.δ - σ) + d.β i : ℝ) : ℂ) +
          ((d.α i * t : ℝ) : ℂ) * I)).im +
          (TauCeti.logGamma (((d.α i * σ + d.β i : ℝ) : ℂ) +
            ((d.α i * t : ℝ) : ℂ) * I)).im) by ring)]
    rw [Finset.sum_neg_distrib]
    ring
  rw [hG_exp]
  conv_lhs => rw [← Complex.re_add_im W, Complex.exp_add, ← Complex.ofReal_exp, hW_im]
  rw [Complex.norm_exp, Complex.ofReal_exp]

/-- Continuity of `d.argLiftG σ` on `(0, ∞)`. -/
theorem continuousOn_argLiftG (d : GeneralDirichletSeries) (σ : ℝ) :
    ContinuousOn (d.argLiftG σ) (Set.Ioi 0) := by
  have hfun : d.argLiftG σ = fun t : ℝ ↦ 2 * t * Real.log d.lamFactor -
      ∑ i : Fin d.k,
        ((TauCeti.logGamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * t : ℝ) * I)).im +
         (TauCeti.logGamma ((d.α i * σ + d.β i : ℝ) + (d.α i * t : ℝ) * I)).im) := by
    ext t; exact d.argLiftG_def σ t
  rw [hfun]
  refine ContinuousOn.sub ?_ (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_)
  · exact ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  · exact (continuousOn_im_logGamma_add_mul_I (d.α i * (d.δ - σ) + d.β i) (d.α_pos i)).add
      (continuousOn_im_logGamma_add_mul_I (d.α i * σ + d.β i) (d.α_pos i))

/-- `d.argLiftG σ` is a continuous argument lift of `t ↦ d.G (σ + it)` on any positive vertical
segment `[T₁, T₂]` (`0 < T₁`). -/
theorem isArgLift_argLiftG (d : GeneralDirichletSeries) (σ : ℝ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) :
    Complex.IsArgLift (fun t ↦ d.G ((σ : ℂ) + (t : ℂ) * I)) T₁ T₂ (d.argLiftG σ) := by
  have hsub : Set.Icc T₁ T₂ ⊆ Set.Ioi 0 := fun _ ht ↦ lt_of_lt_of_le hT₁ ht.1
  exact ⟨(d.continuousOn_argLiftG σ).mono hsub,
    fun t ht ↦ d.G_eq_norm_mul_exp_argLiftG σ (hsub ht)⟩

/-- On the critical line `σ = δ / 2` (`t > 0`), `d.G (δ / 2 + it) = exp (argLiftG (δ / 2) t * I)`.
-/
theorem G_critical_line_eq_exp_argLiftG (d : GeneralDirichletSeries) {t : ℝ} (ht : 0 < t) :
    d.G ((d.δ / 2 : ℝ) + (t : ℂ) * I) = Complex.exp ((d.argLiftG (d.δ / 2) t : ℂ) * I) := by
  rw [d.G_eq_norm_mul_exp_argLiftG (d.δ / 2) ht, d.norm_G_critical_line ht.ne',
    Complex.ofReal_one, one_mul]

/-! ### 2. Derivative and Eventual Monotonicity (Lemma 2.9) -/

private theorem hasDerivAt_im_logGamma_add_mul_I (a : ℝ) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (TauCeti.logGamma ((a : ℂ) + ((α * u : ℝ) : ℂ) * I)).im)
      (α * (Complex.digamma ((a : ℂ) + ((α * t : ℝ) : ℂ) * I)).re) t := by
  let γ : ℝ → ℂ := fun u ↦ (a : ℂ) + ((α * u : ℝ) : ℂ) * I
  have hγ : HasDerivAt γ ((α : ℂ) * I) t := by
    have hfun : γ = fun u : ℝ ↦ (a : ℂ) + (u : ℂ) * ((α : ℂ) * I) := by
      ext u; simp only [γ, Complex.ofReal_mul]; ring
    rw [hfun]
    have hofR : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id (t : ℂ)).comp_ofReal
    simpa only [one_mul] using (hofR.mul_const ((α : ℂ) * I)).const_add (a : ℂ)
  have hz : γ t ∈ Complex.slitPlane := add_mul_I_mem_slitPlane_of_pos a (mul_pos hα ht)
  have hlog : HasDerivAt TauCeti.logGamma (Complex.digamma (γ t)) (γ t) := by
    have hdiff : DifferentiableAt ℂ TauCeti.logGamma (γ t) :=
      TauCeti.differentiableOn_logGamma.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hz)
    simpa only [TauCeti.deriv_logGamma hz] using hdiff.hasDerivAt
  have hcomp : HasDerivAt (fun u : ℝ ↦ TauCeti.logGamma (γ u))
      (((α : ℂ) * I) * Complex.digamma (γ t)) t :=
    hlog.scomp t hγ
  have him : HasDerivAt (fun u : ℝ ↦ (TauCeti.logGamma (γ u)).im)
      ((((α : ℂ) * I) * Complex.digamma (γ t)).im) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hcomp
  refine him.congr_deriv ?_
  dsimp only [γ]
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul,
    sub_zero, add_zero, zero_add]

/-- Exact derivative of `t ↦ d.argLiftG σ t` for `t > 0` in terms of `Complex.digamma`. -/
theorem hasDerivAt_argLiftG (d : GeneralDirichletSeries) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (d.argLiftG σ)
      (2 * Real.log d.lamFactor -
        ∑ i : Fin d.k, d.α i *
          ((Complex.digamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re +
           (Complex.digamma ((d.α i * σ + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re))
      t := by
  have hfun : d.argLiftG σ = fun u : ℝ ↦ 2 * u * Real.log d.lamFactor -
      ∑ i : Fin d.k,
        ((TauCeti.logGamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * u : ℝ) * I)).im +
         (TauCeti.logGamma ((d.α i * σ + d.β i : ℝ) + (d.α i * u : ℝ) * I)).im) := by
    ext u; exact d.argLiftG_def σ u
  rw [hfun]
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u * Real.log d.lamFactor)
      (2 * Real.log d.lamFactor) t := by
    have h := (((hasDerivAt_id t).const_mul (2 : ℝ)).mul_const (Real.log d.lamFactor))
    simpa only [id, mul_one] using h
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ i : Fin d.k,
        ((TauCeti.logGamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * u : ℝ) * I)).im +
         (TauCeti.logGamma ((d.α i * σ + d.β i : ℝ) + (d.α i * u : ℝ) * I)).im))
      (∑ i : Fin d.k, d.α i *
        ((Complex.digamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re +
         (Complex.digamma ((d.α i * σ + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re)) t := by
    have hterm := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d.k))) fun i _ ↦
      (hasDerivAt_im_logGamma_add_mul_I (d.α i * (d.δ - σ) + d.β i) (d.α_pos i) ht).add
        (hasDerivAt_im_logGamma_add_mul_I (d.α i * σ + d.β i) (d.α_pos i) ht)
    refine hterm.congr_deriv ?_
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  exact hlin.sub hsum

/-- Differentiability of `d.argLiftG σ` at every `t > 0`. -/
theorem differentiableAt_argLiftG (d : GeneralDirichletSeries) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (d.argLiftG σ) t :=
  (d.hasDerivAt_argLiftG σ ht).differentiableAt

private theorem one_sub_cos_pi_div_four_pos : 0 < 1 - Real.cos (Real.pi / 4) := by
  rw [Real.cos_pi_div_four]
  have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  linarith

private theorem abs_arg_add_mul_I_le_three_pi_div_four {a b : ℝ} (hb : 0 < b) (hab : |a| ≤ b) :
    |((a : ℂ) + (b : ℂ) * I).arg| ≤ Real.pi - Real.pi / 4 := by
  rw [Complex.arg_add_mul_I_of_pos hb]
  have harctan : |Real.arctan (a / b)| ≤ Real.pi / 4 := by
    have h1 := abs_le.mp (show |a / b| ≤ 1 by rwa [abs_div, abs_of_pos hb, div_le_one hb])
    exact abs_le.mpr ⟨by rw [← Real.arctan_one, ← Real.arctan_neg]; exact Real.arctan_mono h1.1,
      by rw [← Real.arctan_one]; exact Real.arctan_mono h1.2⟩
  rw [abs_le]
  have h := abs_le.mp harctan
  constructor <;> linarith [Real.pi_pos]

private theorem re_digamma_add_mul_I_ge {a b : ℝ} (hb : 1 ≤ b) (hab : |a| ≤ b) :
    Real.log b - (1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2) ≤
      (Complex.digamma ((a : ℂ) + (b : ℂ) * I)).re := by
  have hbp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  set z : ℂ := (a : ℂ) + (b : ℂ) * I
  have harg : |z.arg| ≤ Real.pi - Real.pi / 4 := abs_arg_add_mul_I_le_three_pi_div_four hbp hab
  have hbd := Complex.norm_digamma_sub_log_le_of_abs_arg_le (s := z) (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos]) harg
  have hnorm_ge : 1 ≤ ‖z‖ := by
    have him : b ≤ ‖z‖ := by simpa [z, abs_of_pos hbp] using Complex.abs_im_le_norm z
    exact hb.trans him
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hnorm_ge
  have hM0 : 0 ≤ 1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2 := by
    have hcos := one_sub_cos_pi_div_four_pos
    positivity
  have hre_diff : |(Complex.digamma z).re - (Complex.log z).re| ≤
      1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2 := by
    have h1 : |(Complex.digamma z).re - (Complex.log z).re| ≤
        ‖Complex.digamma z - Complex.log z‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (Complex.digamma z - Complex.log z)
    exact h1.trans (hbd.trans (div_le_self hM0 hnorm_ge))
  have hlog_ge : Real.log b ≤ (Complex.log z).re := by
    rw [Complex.log_re]
    have him : b ≤ ‖z‖ := by simpa [z, abs_of_pos hbp] using Complex.abs_im_le_norm z
    exact Real.log_le_log hbp him
  linarith [(abs_le.mp hre_diff).1]

/-- For fixed `σ`, `deriv (d.argLiftG σ) t < 0` for all sufficiently large `t` (Lemma 2.9). -/
theorem exists_deriv_argLiftG_lt_zero (d : GeneralDirichletSeries) (σ : ℝ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t → deriv (d.argLiftG σ) t < 0 := by
  let M₀ : ℝ := 1 + 4 / (1 - Real.cos (Real.pi / 4)) ^ 2
  let L : ℝ := (|Real.log d.lamFactor| + 1) / d.A
  let t₀ : ℝ := max 1 (∑ i : Fin d.k,
    (1 + Real.exp (L + M₀) + |d.α i * (d.δ - σ) + d.β i| + |d.α i * σ + d.β i|) / d.α i)
  refine ⟨t₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  have htp : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ht
  rw [(d.hasDerivAt_argLiftG σ htp).deriv]
  have hterm : ∀ i : Fin d.k,
      2 * L ≤ (Complex.digamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re +
        (Complex.digamma ((d.α i * σ + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re := by
    intro i
    have hα := d.α_pos i
    have hsum_le : (1 + Real.exp (L + M₀) + |d.α i * (d.δ - σ) + d.β i| +
        |d.α i * σ + d.β i|) / d.α i ≤ t := by
      have hsingle := Finset.single_le_sum (f := fun j : Fin d.k ↦
        (1 + Real.exp (L + M₀) + |d.α j * (d.δ - σ) + d.β j| + |d.α j * σ + d.β j|) / d.α j)
        (fun j _ ↦ by have := d.α_pos j; positivity) (Finset.mem_univ i)
      exact hsingle.trans ((le_max_right _ _).trans ht)
    have hmul_le : 1 + Real.exp (L + M₀) + |d.α i * (d.δ - σ) + d.β i| +
        |d.α i * σ + d.β i| ≤ d.α i * t := by
      exact (div_le_iff₀' hα).mp hsum_le
    have hb1 : 1 ≤ d.α i * t := by
      linarith [Real.exp_pos (L + M₀), abs_nonneg (d.α i * (d.δ - σ) + d.β i),
        abs_nonneg (d.α i * σ + d.β i)]
    have hba₁ : |d.α i * (d.δ - σ) + d.β i| ≤ d.α i * t := by
      linarith [Real.exp_pos (L + M₀), abs_nonneg (d.α i * σ + d.β i)]
    have hba₂ : |d.α i * σ + d.β i| ≤ d.α i * t := by
      linarith [Real.exp_pos (L + M₀), abs_nonneg (d.α i * (d.δ - σ) + d.β i)]
    have hexp_le : Real.exp (L + M₀) ≤ d.α i * t := by
      linarith [abs_nonneg (d.α i * (d.δ - σ) + d.β i), abs_nonneg (d.α i * σ + d.β i)]
    have hlog_ge : L + M₀ ≤ Real.log (d.α i * t) := by
      calc L + M₀ = Real.log (Real.exp (L + M₀)) := (Real.log_exp _).symm
        _ ≤ Real.log (d.α i * t) := Real.log_le_log (Real.exp_pos _) hexp_le
    have hd₁ := re_digamma_add_mul_I_ge hb1 hba₁
    have hd₂ := re_digamma_add_mul_I_ge hb1 hba₂
    linarith
  have hsum_ge : 2 * d.A * L ≤ ∑ i : Fin d.k, d.α i *
      ((Complex.digamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re +
       (Complex.digamma ((d.α i * σ + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re) := by
    calc 2 * d.A * L = ∑ i : Fin d.k, d.α i * (2 * L) := by
          rw [d.A_def, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : Fin d.k, d.α i *
          ((Complex.digamma ((d.α i * (d.δ - σ) + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re +
           (Complex.digamma ((d.α i * σ + d.β i : ℝ) + (d.α i * t : ℝ) * I)).re) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (d.α_pos i).le
  have hA_ne : d.A ≠ 0 := d.A_pos.ne'
  have hmain : 2 * Real.log d.lamFactor < 2 * d.A * L := by
    have hAL : 2 * d.A * L = 2 * (|Real.log d.lamFactor| + 1) := by
      simp only [L]
      field_simp [hA_ne]
    linarith [le_abs_self (Real.log d.lamFactor)]
  linarith

/-- For fixed `σ`, `d.argLiftG σ` is strictly antitone on `[t₀, ∞)` for sufficiently large
`t₀ > 0`. -/
theorem exists_strictAntiOn_argLiftG (d : GeneralDirichletSeries) (σ : ℝ) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ StrictAntiOn (d.argLiftG σ) (Set.Ici t₀) := by
  obtain ⟨t₀, ht₀, hderiv⟩ := d.exists_deriv_argLiftG_lt_zero σ
  refine ⟨t₀, ht₀, strictAntiOn_of_deriv_neg (convex_Ici t₀) ?_ ?_⟩
  · exact (d.continuousOn_argLiftG σ).mono fun t ht ↦ lt_of_lt_of_le ht₀ ht
  · exact fun t ht ↦ hderiv t (interior_subset ht)

/-! ### 3. Vertical Argument Variation Asymptotic (`\eqref{bdphi3}` and `\eqref{bb1}`) -/

private theorem im_stirlingApprox_zero_add_mul_I (a b : ℝ) :
    (Complex.stirlingApprox 0 ((a : ℂ) + (b : ℂ) * I)).im =
      (a - 1 / 2) * ((a : ℂ) + (b : ℂ) * I).arg + b * Real.log ‖(a : ℂ) + (b : ℂ) * I‖ - b := by
  set z : ℂ := (a : ℂ) + (b : ℂ) * I
  have hsub : z - 1 / 2 = ((a - 1 / 2 : ℝ) : ℂ) + (b : ℂ) * I := by
    simp only [z]
    push_cast
    ring
  rw [Complex.stirlingApprox_zero, hsub]
  simp only [z, add_im, sub_im, mul_im, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add, Complex.log_re, Complex.log_im]

private theorem abs_im_logGamma_add_mul_I_sub_le {a b : ℝ} (hb : 1 ≤ b) (hab : |a| ≤ b) :
    |(TauCeti.logGamma ((a : ℂ) + (b : ℂ) * I)).im - (b * Real.log b - b)| ≤
      (Real.pi + 1 / 2) * |a| + (Complex.stirlingSectorConst 0 (Real.pi / 4) + Real.pi / 2) := by
  have hbp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  set z : ℂ := (a : ℂ) + (b : ℂ) * I
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero (add_mul_I_mem_slitPlane_of_pos a hbp)
  have harg : |z.arg| ≤ Real.pi - Real.pi / 4 := abs_arg_add_mul_I_le_three_pi_div_four hbp hab
  have hst := Complex.norm_logGamma_sub_stirlingApprox_le 0 (s := z) (δ := Real.pi / 4)
    (by positivity) (by linarith [Real.pi_pos]) harg hz0
  rw [max_eq_right zero_le_one, pow_one] at hst
  have hnorm_ge : 1 ≤ ‖z‖ := by
    have him : b ≤ ‖z‖ := by simpa [z, abs_of_pos hbp] using Complex.abs_im_le_norm z
    exact hb.trans him
  have hC0 : 0 ≤ Complex.stirlingSectorConst 0 (Real.pi / 4) :=
    Complex.stirlingSectorConst_nonneg 0 (div_pos Real.pi_pos (by norm_num))
      (by linarith [Real.pi_pos])
  have h1 : |(TauCeti.logGamma z).im - (Complex.stirlingApprox 0 z).im| ≤
      Complex.stirlingSectorConst 0 (Real.pi / 4) := by
    have him_le : |(TauCeti.logGamma z).im - (Complex.stirlingApprox 0 z).im| ≤
        ‖TauCeti.logGamma z - Complex.stirlingApprox 0 z‖ := by
      simpa only [Complex.sub_im] using
        Complex.abs_im_le_norm (TauCeti.logGamma z - Complex.stirlingApprox 0 z)
    exact him_le.trans (hst.trans (div_le_self hC0 hnorm_ge))
  have h2 : |(a - 1 / 2) * z.arg| ≤ Real.pi * |a| + Real.pi / 2 := by
    rw [abs_mul]
    have harg_le : |z.arg| ≤ Real.pi := Complex.abs_arg_le_pi z
    have ha_le : |a - 1 / 2| ≤ |a| + 1 / 2 := by
      calc |a - 1 / 2| = |a + -(1 / 2 : ℝ)| := by ring_nf
        _ ≤ |a| + |-(1 / 2 : ℝ)| := abs_add_le _ _
        _ = |a| + 1 / 2 := by norm_num
    calc |a - 1 / 2| * |z.arg| ≤ (|a| + 1 / 2) * Real.pi :=
          mul_le_mul ha_le harg_le (abs_nonneg _) (by linarith [abs_nonneg a])
      _ = Real.pi * |a| + Real.pi / 2 := by ring
  have hlog_bound : |Real.log ‖z‖ - Real.log b| ≤ a ^ 2 / b ^ 2 / 2 := by
    have hdiff : Real.log ‖z‖ - Real.log b = Real.log (1 + a ^ 2 / b ^ 2) / 2 := by
      rw [Complex.norm_add_mul_I, Real.log_sqrt (by positivity),
        show Real.log b = Real.log (b ^ 2) / 2 by rw [Real.log_pow]; ring,
        ← sub_div, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp; ring
    have hnn : 0 ≤ Real.log (1 + a ^ 2 / b ^ 2) :=
      Real.log_nonneg (by linarith [div_nonneg (sq_nonneg a) (sq_nonneg b)])
    rw [hdiff, abs_of_nonneg (div_nonneg hnn zero_le_two)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + a ^ 2 / b ^ 2)]
  have h3 : |b * Real.log ‖z‖ - b * Real.log b| ≤ |a| / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hbp]
    have hsq : b * (a ^ 2 / b ^ 2 / 2) = |a| * (|a| / b) / 2 := by
      rw [← sq_abs a]
      field_simp [hbp.ne']
    have hab1 : |a| / b ≤ 1 := (div_le_one hbp).mpr hab
    calc b * |Real.log ‖z‖ - Real.log b|
        ≤ b * (a ^ 2 / b ^ 2 / 2) := mul_le_mul_of_nonneg_left hlog_bound hbp.le
      _ = |a| * (|a| / b) / 2 := hsq
      _ ≤ |a| * 1 / 2 := by gcongr
      _ = |a| / 2 := by ring
  have hdecomp : (TauCeti.logGamma z).im - (b * Real.log b - b) =
      ((TauCeti.logGamma z).im - (Complex.stirlingApprox 0 z).im) +
        (a - 1 / 2) * z.arg + (b * Real.log ‖z‖ - b * Real.log b) := by
    rw [im_stirlingApprox_zero_add_mul_I]
    ring
  rw [hdecomp]
  have htri1 := abs_add_le
    (((TauCeti.logGamma z).im - (Complex.stirlingApprox 0 z).im) + (a - 1 / 2) * z.arg)
    (b * Real.log ‖z‖ - b * Real.log b)
  have htri2 := abs_add_le
    ((TauCeti.logGamma z).im - (Complex.stirlingApprox 0 z).im) ((a - 1 / 2) * z.arg)
  linarith

/-- Uniform vertical argument variation asymptotic on `t₀ ≤ T`, `2 * |σ| ≤ T`, `0 ≤ U`:
`d.argLiftG σ T - d.argLiftG σ (T + U)` equals
`2 * A * ((T + U) log (T + U) - T log T) + (2 * B - 2 * log λ) * U` up to `O(|σ| + 1)`
(`\eqref{bdphi3}` and `\eqref{bb1}`). -/
theorem exists_abs_argLiftG_sub_asymptotic_le (d : GeneralDirichletSeries) :
    ∃ t₀ C : ℝ, 1 ≤ t₀ ∧ 0 < C ∧
      ∀ (σ T U : ℝ), t₀ ≤ T → 2 * |σ| ≤ T → 0 ≤ U →
        |(d.argLiftG σ T - d.argLiftG σ (T + U)) -
          (2 * d.A * ((T + U) * Real.log (T + U) - T * Real.log T) +
            (2 * d.B - 2 * Real.log d.lamFactor) * U)| ≤ C * (|σ| + 1) := by
  let K : ℝ := Complex.stirlingSectorConst 0 (Real.pi / 4) + Real.pi / 2
  have hC0 : 0 ≤ Complex.stirlingSectorConst 0 (Real.pi / 4) :=
    Complex.stirlingSectorConst_nonneg 0 (div_pos Real.pi_pos (by norm_num))
      (by linarith [Real.pi_pos])
  have hK : 0 ≤ K := add_nonneg hC0 (div_nonneg Real.pi_pos.le zero_le_two)
  let t₀ : ℝ := 1 + ∑ i : Fin d.k, (1 + 2 * (d.α i * |d.δ| + |d.β i|)) / d.α i
  let C : ℝ := 1 + ∑ i : Fin d.k,
    (4 * ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K))
  have ht₀ : 1 ≤ t₀ := by
    have hsum_nn : 0 ≤ ∑ i : Fin d.k, (1 + 2 * (d.α i * |d.δ| + |d.β i|)) / d.α i :=
      Finset.sum_nonneg fun i _ ↦ by have := d.α_pos i; positivity
    linarith
  have hC : 0 < C := by
    have hsum_nn : 0 ≤ ∑ i : Fin d.k,
        (4 * ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K)) :=
      Finset.sum_nonneg fun i _ ↦ by
        have := (d.α_pos i).le
        have hpi := Real.pi_pos.le
        positivity
    linarith
  refine ⟨t₀, C, ht₀, hC, fun σ T U hT hσ hU ↦ ?_⟩
  let err : ℝ → ℝ → ℝ := fun a b ↦
    (TauCeti.logGamma ((a : ℂ) + (b : ℂ) * I)).im - (b * Real.log b - b)
  let a₁ : Fin d.k → ℝ := fun i ↦ d.α i * (d.δ - σ) + d.β i
  let a₂ : Fin d.k → ℝ := fun i ↦ d.α i * σ + d.β i
  have hT_pos : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ht₀) hT
  have hTU_pos : 0 < T + U := by linarith
  have herr_bd : ∀ (i : Fin d.k) (t : ℝ), t₀ ≤ t → 2 * |σ| ≤ t →
      |err (a₁ i) (d.α i * t)| ≤
        ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K) * (|σ| + 1) ∧
      |err (a₂ i) (d.α i * t)| ≤
        ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K) * (|σ| + 1) := by
    intro i t ht hσt
    have hα := d.α_pos i
    have hα_nn : 0 ≤ d.α i := hα.le
    have hδ_nn : 0 ≤ d.α i * |d.δ| := mul_nonneg hα_nn (abs_nonneg d.δ)
    have hsingle : (1 + 2 * (d.α i * |d.δ| + |d.β i|)) / d.α i ≤ t := by
      have hs := Finset.single_le_sum (f := fun j : Fin d.k ↦
        (1 + 2 * (d.α j * |d.δ| + |d.β j|)) / d.α j)
        (fun j _ ↦ by have := d.α_pos j; positivity) (Finset.mem_univ i)
      linarith
    have hmul : 1 + 2 * (d.α i * |d.δ| + |d.β i|) ≤ d.α i * t := (div_le_iff₀' hα).mp hsingle
    have hb : 1 ≤ d.α i * t := by linarith [abs_nonneg (d.β i)]
    have hhalf : d.α i * |d.δ| + |d.β i| ≤ d.α i * t / 2 := by linarith
    have hσ_half : d.α i * |σ| ≤ d.α i * t / 2 := by nlinarith
    have ha₁_le : |a₁ i| ≤ d.α i * t := by
      have htri1 : |a₁ i| ≤ |d.α i * (d.δ - σ)| + |d.β i| := abs_add_le _ _
      have htri2 : |d.α i * (d.δ - σ)| = d.α i * |d.δ - σ| := by
        rw [abs_mul, abs_of_pos hα]
      have htri3 : |d.δ - σ| ≤ |d.δ| + |σ| := by
        calc |d.δ - σ| = |d.δ + -σ| := by ring_nf
          _ ≤ |d.δ| + |-σ| := abs_add_le _ _
          _ = |d.δ| + |σ| := by rw [abs_neg]
      have hmul3 : d.α i * |d.δ - σ| ≤ d.α i * (|d.δ| + |σ|) :=
        mul_le_mul_of_nonneg_left htri3 hα_nn
      linarith
    have ha₂_le : |a₂ i| ≤ d.α i * t := by
      have htri1 : |a₂ i| ≤ |d.α i * σ| + |d.β i| := abs_add_le _ _
      have htri2 : |d.α i * σ| = d.α i * |σ| := by rw [abs_mul, abs_of_pos hα]
      linarith
    have h1_sig : 1 ≤ |σ| + 1 := by linarith [abs_nonneg σ]
    have hσ_sig : d.α i * |σ| ≤ d.α i * (|σ| + 1) := by nlinarith
    have hδ_sig : d.α i * |d.δ| + |d.β i| ≤ (d.α i * |d.δ| + |d.β i|) * (|σ| + 1) :=
      le_mul_of_one_le_right (add_nonneg hδ_nn (abs_nonneg (d.β i))) h1_sig
    have ha₁_sig : |a₁ i| ≤ (d.α i + d.α i * |d.δ| + |d.β i|) * (|σ| + 1) := by
      have htri1 : |a₁ i| ≤ |d.α i * (d.δ - σ)| + |d.β i| := abs_add_le _ _
      have htri2 : |d.α i * (d.δ - σ)| = d.α i * |d.δ - σ| := by
        rw [abs_mul, abs_of_pos hα]
      have htri3 : |d.δ - σ| ≤ |d.δ| + |σ| := by
        calc |d.δ - σ| = |d.δ + -σ| := by ring_nf
          _ ≤ |d.δ| + |-σ| := abs_add_le _ _
          _ = |d.δ| + |σ| := by rw [abs_neg]
      have hmul3 : d.α i * |d.δ - σ| ≤ d.α i * (|d.δ| + |σ|) :=
        mul_le_mul_of_nonneg_left htri3 hα_nn
      linarith
    have ha₂_sig : |a₂ i| ≤ (d.α i + d.α i * |d.δ| + |d.β i|) * (|σ| + 1) := by
      have htri1 : |a₂ i| ≤ |d.α i * σ| + |d.β i| := abs_add_le _ _
      have htri2 : |d.α i * σ| = d.α i * |σ| := by rw [abs_mul, abs_of_pos hα]
      linarith
    have hK_sig : K ≤ K * (|σ| + 1) := le_mul_of_one_le_right hK h1_sig
    have he₁ := abs_im_logGamma_add_mul_I_sub_le hb ha₁_le
    have he₂ := abs_im_logGamma_add_mul_I_sub_le hb ha₂_le
    have hpi_nn : 0 ≤ Real.pi + 1 / 2 := by linarith [Real.pi_pos]
    constructor
    · calc |err (a₁ i) (d.α i * t)|
          ≤ (Real.pi + 1 / 2) * |a₁ i| + K := he₁
        _ ≤ (Real.pi + 1 / 2) * ((d.α i + d.α i * |d.δ| + |d.β i|) * (|σ| + 1)) +
              K * (|σ| + 1) := by gcongr
        _ = ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K) * (|σ| + 1) := by ring
    · calc |err (a₂ i) (d.α i * t)|
          ≤ (Real.pi + 1 / 2) * |a₂ i| + K := he₂
        _ ≤ (Real.pi + 1 / 2) * ((d.α i + d.α i * |d.δ| + |d.β i|) * (|σ| + 1)) +
              K * (|σ| + 1) := by gcongr
        _ = ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K) * (|σ| + 1) := by ring
  have hmain_diff : ∀ (i : Fin d.k),
      ((d.α i * (T + U)) * Real.log (d.α i * (T + U)) - d.α i * (T + U)) -
        ((d.α i * T) * Real.log (d.α i * T) - d.α i * T) =
      d.α i * ((T + U) * Real.log (T + U) - T * Real.log T) +
        (d.α i * Real.log (d.α i) - d.α i) * U := fun i ↦ by
    have hα := d.α_pos i
    rw [Real.log_mul hα.ne' hTU_pos.ne', Real.log_mul hα.ne' hT_pos.ne']
    ring
  have hsum_main :
      ∑ i : Fin d.k, 2 * (d.α i * ((T + U) * Real.log (T + U) - T * Real.log T) +
          (d.α i * Real.log (d.α i) - d.α i) * U) =
        2 * d.A * ((T + U) * Real.log (T + U) - T * Real.log T) + 2 * d.B * U := by
    rw [d.A_def, d.B_def, mul_assoc, mul_assoc (2 : ℝ), Finset.sum_mul, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff_eq :
      (d.argLiftG σ T - d.argLiftG σ (T + U)) -
        (2 * d.A * ((T + U) * Real.log (T + U) - T * Real.log T) +
          (2 * d.B - 2 * Real.log d.lamFactor) * U) =
      ∑ i : Fin d.k,
        (err (a₁ i) (d.α i * (T + U)) - err (a₁ i) (d.α i * T) +
          err (a₂ i) (d.α i * (T + U)) - err (a₂ i) (d.α i * T)) := by
    rw [d.argLiftG_def, d.argLiftG_def]
    have hterm_eq : ∀ i : Fin d.k,
        ((TauCeti.logGamma ((a₁ i : ℂ) + (d.α i * (T + U) : ℝ) * I)).im +
          (TauCeti.logGamma ((a₂ i : ℂ) + (d.α i * (T + U) : ℝ) * I)).im) -
          ((TauCeti.logGamma ((a₁ i : ℂ) + (d.α i * T : ℝ) * I)).im +
            (TauCeti.logGamma ((a₂ i : ℂ) + (d.α i * T : ℝ) * I)).im) =
        2 * (d.α i * ((T + U) * Real.log (T + U) - T * Real.log T) +
            (d.α i * Real.log (d.α i) - d.α i) * U) +
          (err (a₁ i) (d.α i * (T + U)) - err (a₁ i) (d.α i * T) +
            err (a₂ i) (d.α i * (T + U)) - err (a₂ i) (d.α i * T)) := fun i ↦ by
      have hm := hmain_diff i
      dsimp only [err]
      linarith
    have h1 :
        (2 * T * Real.log d.lamFactor -
          ∑ i : Fin d.k,
            ((TauCeti.logGamma ((a₁ i : ℂ) + (d.α i * T : ℝ) * I)).im +
              (TauCeti.logGamma ((a₂ i : ℂ) + (d.α i * T : ℝ) * I)).im)) -
        (2 * (T + U) * Real.log d.lamFactor -
          ∑ i : Fin d.k,
            ((TauCeti.logGamma ((a₁ i : ℂ) + (d.α i * (T + U) : ℝ) * I)).im +
              (TauCeti.logGamma ((a₂ i : ℂ) + (d.α i * (T + U) : ℝ) * I)).im)) =
        -2 * Real.log d.lamFactor * U +
          ∑ i : Fin d.k,
            (((TauCeti.logGamma ((a₁ i : ℂ) + (d.α i * (T + U) : ℝ) * I)).im +
              (TauCeti.logGamma ((a₂ i : ℂ) + (d.α i * (T + U) : ℝ) * I)).im) -
             ((TauCeti.logGamma ((a₁ i : ℂ) + (d.α i * T : ℝ) * I)).im +
              (TauCeti.logGamma ((a₂ i : ℂ) + (d.α i * T : ℝ) * I)).im)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [h1]
    simp_rw [hterm_eq, Finset.sum_add_distrib]
    rw [hsum_main]
    ring
  rw [hdiff_eq]
  have hsum_abs :
      |∑ i : Fin d.k,
        (err (a₁ i) (d.α i * (T + U)) - err (a₁ i) (d.α i * T) +
          err (a₂ i) (d.α i * (T + U)) - err (a₂ i) (d.α i * T))| ≤
      ∑ i : Fin d.k,
        (4 * ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K) * (|σ| + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    obtain ⟨hT1, hT2⟩ := herr_bd i T hT hσ
    obtain ⟨hTU1, hTU2⟩ := herr_bd i (T + U) (by linarith) (by linarith)
    have htri := abs_add_le
      (err (a₁ i) (d.α i * (T + U)) - err (a₁ i) (d.α i * T))
      (err (a₂ i) (d.α i * (T + U)) - err (a₂ i) (d.α i * T))
    have h1 : |err (a₁ i) (d.α i * (T + U)) - err (a₁ i) (d.α i * T)| ≤
        |err (a₁ i) (d.α i * (T + U))| + |err (a₁ i) (d.α i * T)| := abs_sub _ _
    have h2 : |err (a₂ i) (d.α i * (T + U)) - err (a₂ i) (d.α i * T)| ≤
        |err (a₂ i) (d.α i * (T + U))| + |err (a₂ i) (d.α i * T)| := abs_sub _ _
    have heq :
        err (a₁ i) (d.α i * (T + U)) - err (a₁ i) (d.α i * T) +
          err (a₂ i) (d.α i * (T + U)) - err (a₂ i) (d.α i * T) =
        (err (a₁ i) (d.α i * (T + U)) - err (a₁ i) (d.α i * T)) +
          (err (a₂ i) (d.α i * (T + U)) - err (a₂ i) (d.α i * T)) := by ring
    rw [heq]
    linarith
  calc |∑ i : Fin d.k,
        (err (a₁ i) (d.α i * (T + U)) - err (a₁ i) (d.α i * T) +
          err (a₂ i) (d.α i * (T + U)) - err (a₂ i) (d.α i * T))|
      ≤ ∑ i : Fin d.k,
          (4 * ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K) * (|σ| + 1)) :=
        hsum_abs
    _ = (∑ i : Fin d.k,
          (4 * ((Real.pi + 1 / 2) * (d.α i + d.α i * |d.δ| + |d.β i|) + K))) * (|σ| + 1) := by
        rw [← Finset.sum_mul]
    _ ≤ C * (|σ| + 1) := by
        have hpos : 0 ≤ |σ| + 1 := by linarith [abs_nonneg σ]
        dsimp only [C]
        nlinarith

end GeneralDirichletSeries

end Papers.arxiv_2411_08364
