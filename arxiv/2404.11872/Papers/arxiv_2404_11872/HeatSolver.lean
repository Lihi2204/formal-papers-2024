module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Yang, Yanwen Zhao, Jianbo Fang,
   Yanlong Zhang, "On length-preserving and area-preserving inverse curvature flow of planar
   curves with singularities", arXiv:2404.11872, https://arxiv.org/abs/2404.11872, DOI:
   https://doi.org/10.1016/j.jde.2025.113517. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PlanarCurve.LegendreCircle
public import PaperLib.Geometry.PlanarCurve.LegendreSupport
public import Papers.arxiv_2404_11872.Defs
public import Papers.arxiv_2404_11872.HeatModes
public import Papers.arxiv_2404_11872.TangentialFlow

import PaperLib.Analysis.Fourier.HigherWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Global Fourier-Heat Flow Solvers (`arXiv:2404.11872`)

Global existence and `C^∞` convergence for nonlocal unit-`ℓ` Legendre flows (`\eqref{jh}`,
`\eqref{jh1}`, `\eqref{jh2}`) via explicit Fourier-heat support functions, and lifting to
gauge-invariant model flows (`\eqref{model}`) via `tangentialReparam`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `heatSupportFun`, `heatCurve`, `isNonlocalUnitFlow_heatCurve`, `contDiff_heatCurve`,
  `periodic_heatCurve`: general Fourier-heat support-function and curve builder.
* `exists_isNonlocalUnitFlow`, `lem2_3`: global existence for prescribed smooth nonlocal terms.
* `exists_isLengthPreservingUnitFlow`: global existence and `C^∞` convergence for `\eqref{jh1}`.
* `tailArea`, `contDiff_tailArea`, `tailArea_nonpos`, `tailArea_eq_zero_of_le_neg_one`,
  `hasDerivAt_tailArea`, `algebraicArea_eq_pi_mul_sq_supportMean_add_tailArea`,
  `exists_isAreaPreservingUnitFlow`: global existence and `C^∞` convergence for `\eqref{jh2}`.

## Source correspondence (`l-convex-2.tex`)

* Section 2 Lemma 2.3: `exists_isNonlocalUnitFlow`, `lem2_3`.
* Sections 3–4 global existence and smooth convergence for `\eqref{jh1}`, `\eqref{jh2}`, and
  `\eqref{model}`: `exists_isLengthPreservingUnitFlow`, `exists_isAreaPreservingUnitFlow`,
  `exists_isLengthPreservingModelFlow`, `exists_isAreaPreservingModelFlow`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral FourierSeries
open scoped ContDiff InnerProductSpace NNReal Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. General Fourier-heat curve builder -/

/-- Support function `a₀(t) + z₀.0 cos θ + z₀.1 sin θ + fourierHeatTail p₀ t θ` evolving higher
harmonics under the heat equation while tracking a scalar mean trajectory `a₀`. -/
noncomputable def heatSupportFun (γ₀ : ℝ → ℝ²) (a₀ : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  a₀ t + steinerPoint γ₀ 0 * Real.cos θ + steinerPoint γ₀ 1 * Real.sin θ +
    fourierHeatTail (legendreSupportFun γ₀) t θ

theorem heatSupportFun_def (γ₀ : ℝ → ℝ²) (a₀ : ℝ → ℝ) :
    heatSupportFun γ₀ a₀ = fun t θ ↦
      a₀ t + steinerPoint γ₀ 0 * Real.cos θ + steinerPoint γ₀ 1 * Real.sin θ +
        fourierHeatTail (legendreSupportFun γ₀) t θ := by rfl

@[simp, grind =] theorem heatSupportFun_apply (γ₀ : ℝ → ℝ²) (a₀ : ℝ → ℝ) (t θ : ℝ) :
    heatSupportFun γ₀ a₀ t θ =
      a₀ t + steinerPoint γ₀ 0 * Real.cos θ + steinerPoint γ₀ 1 * Real.sin θ +
        fourierHeatTail (legendreSupportFun γ₀) t θ := by rfl

/-- Unit-`ℓ` Legendre curve associated with `heatSupportFun γ₀ a₀ t`. -/
noncomputable def heatCurve (γ₀ : ℝ → ℝ²) (a₀ : ℝ → ℝ) (t : ℝ) : ℝ → ℝ² :=
  curveOfSupportFun (heatSupportFun γ₀ a₀ t)

theorem heatCurve_def (γ₀ : ℝ → ℝ²) (a₀ : ℝ → ℝ) :
    heatCurve γ₀ a₀ = fun t ↦ curveOfSupportFun (heatSupportFun γ₀ a₀ t) := by rfl

@[simp, grind =] theorem heatCurve_apply (γ₀ : ℝ → ℝ²) (a₀ : ℝ → ℝ) (t θ : ℝ) :
    heatCurve γ₀ a₀ t θ = curveOfSupportFun (heatSupportFun γ₀ a₀ t) θ := by rfl

private lemma periodic_heatSupportFun (γ₀ : ℝ → ℝ²) (a₀ : ℝ → ℝ) (t : ℝ) :
    Function.Periodic (heatSupportFun γ₀ a₀ t) (2 * Real.pi) := fun θ ↦ by
  simp only [heatSupportFun_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [periodic_fourierHeatTail]

/-- `heatCurve γ₀ a₀ t` is `2π`-periodic for every `t : ℝ`. -/
theorem periodic_heatCurve (γ₀ : ℝ → ℝ²) (a₀ : ℝ → ℝ) (t : ℝ) :
    Function.Periodic (heatCurve γ₀ a₀ t) (2 * Real.pi) := fun θ ↦ by
  simp only [heatCurve_apply, curveOfSupportFun_def, periodic_heatSupportFun γ₀ a₀ t θ,
    (periodic_heatSupportFun γ₀ a₀ t).deriv θ, unitOuterNormal_add_two_pi, unitTangent_add_two_pi]

private lemma contDiffOn_heatSupportFun {γ₀ : ℝ → ℝ²} {a₀ : ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (ha₀ : ContDiffOn ℝ ∞ a₀ (Set.Ici 0)) :
    ContDiffOn ℝ ∞ (Function.uncurry (heatSupportFun γ₀ a₀)) (Set.Ici 0 ×ˢ Set.univ) := by
  have htail := (contDiff_fourierHeatTail (contDiff_legendreSupportFun hγ₀)
    (periodic_legendreSupportFun hγ₀)).contDiffOn (s := Set.Ici 0 ×ˢ Set.univ)
  have ha : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ a₀ p.1) (Set.Ici 0 ×ˢ Set.univ) :=
    ha₀.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ steinerPoint γ₀ 0 * Real.cos p.2)
      (Set.Ici 0 ×ˢ Set.univ) :=
    (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ steinerPoint γ₀ 1 * Real.sin p.2)
      (Set.Ici 0 ×ˢ Set.univ) :=
    (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd)).contDiffOn
  exact ((ha.add hc).add hs).add htail

private lemma contDiff_heatSupportFun {γ₀ : ℝ → ℝ²} {a₀ : ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (ha₀ : ContDiff ℝ ∞ a₀) :
    ContDiff ℝ ∞ (Function.uncurry (heatSupportFun γ₀ a₀)) :=
  (((ha₀.comp contDiff_fst).add (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd))).add
    (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd))).add
    (contDiff_fourierHeatTail (contDiff_legendreSupportFun hγ₀) (periodic_legendreSupportFun hγ₀))

private lemma contDiff_heatSupportFun_slice {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (a₀ : ℝ → ℝ) (t : ℝ) : ContDiff ℝ ∞ (heatSupportFun γ₀ a₀ t) :=
  (((contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).add
    (contDiff_const.mul Real.contDiff_sin)).add
    ((contDiff_fourierHeatTail (contDiff_legendreSupportFun hγ₀)
      (periodic_legendreSupportFun hγ₀)).comp (contDiff_const.prodMk contDiff_id)))

/-- Global `C^∞` smoothness of `Function.uncurry (heatCurve γ₀ a₀)` on `ℝ × ℝ` when `a₀` is
`C^∞` on `ℝ`. -/
theorem contDiff_heatCurve {γ₀ : ℝ → ℝ²} {a₀ : ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (ha₀ : ContDiff ℝ ∞ a₀) :
    ContDiff ℝ ∞ (Function.uncurry (heatCurve γ₀ a₀)) := by
  have hp := contDiff_heatSupportFun hγ₀ ha₀
  have heq : Function.uncurry (heatCurve γ₀ a₀) = fun p : ℝ × ℝ ↦
      heatSupportFun γ₀ a₀ p.1 p.2 • unitOuterNormal p.2 +
        deriv (heatSupportFun γ₀ a₀ p.1) p.2 • unitTangent p.2 :=
    funext fun p ↦ by rw [Function.uncurry_apply_pair, heatCurve_apply, curveOfSupportFun_def]
  rw [heq]
  exact (hp.smul ((contDiff_unitOuterNormal (n := ∞)).comp contDiff_snd)).add
    ((contDiff_uncurry_deriv hp).smul ((contDiff_unitTangent (n := ∞)).comp contDiff_snd))

private lemma contDiffOn_heatCurve {γ₀ : ℝ → ℝ²} {a₀ : ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (ha₀ : ContDiffOn ℝ ∞ a₀ (Set.Ici 0)) :
    ContDiffOn ℝ ∞ (Function.uncurry (heatCurve γ₀ a₀)) (Set.Ici 0 ×ˢ Set.univ) := by
  have hp := contDiffOn_heatSupportFun hγ₀ ha₀
  have heq : Function.uncurry (heatCurve γ₀ a₀) = fun p : ℝ × ℝ ↦
      heatSupportFun γ₀ a₀ p.1 p.2 • unitOuterNormal p.2 +
        deriv (heatSupportFun γ₀ a₀ p.1) p.2 • unitTangent p.2 :=
    funext fun p ↦ by rw [Function.uncurry_apply_pair, heatCurve_apply, curveOfSupportFun_def]
  rw [heq]
  exact (hp.smul ((contDiff_unitOuterNormal (n := ∞)).comp contDiff_snd).contDiffOn).add
    ((contDiffOn_deriv_of_contDiffOn_Ici hp).smul
      ((contDiff_unitTangent (n := ∞)).comp contDiff_snd).contDiffOn)

private lemma steinerPoint_eq_firstHarmonics (γ₀ : ℝ → ℝ²) :
    steinerPoint γ₀ 0 = supportCosCoeff (legendreSupportFun γ₀) 1 ∧
      steinerPoint γ₀ 1 = supportSinCoeff (legendreSupportFun γ₀) 1 := by
  simp [steinerPoint_apply_zero, steinerPoint_apply_one, supportCosCoeff_def, supportSinCoeff_def]

private lemma heatCurve_zero {γ₀ : ℝ → ℝ²} {a₀ : ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (ha₀0 : a₀ 0 = supportMean (legendreSupportFun γ₀)) :
    heatCurve γ₀ a₀ 0 = γ₀ := by
  have hp0 : heatSupportFun γ₀ a₀ 0 = legendreSupportFun γ₀ := funext fun θ ↦ by
    rw [heatSupportFun_apply, ha₀0, (steinerPoint_eq_firstHarmonics γ₀).1,
      (steinerPoint_eq_firstHarmonics γ₀).2]
    exact fourierHeatTail_at_zero (contDiff_legendreSupportFun hγ₀)
      (periodic_legendreSupportFun hγ₀) θ
  rw [show heatCurve γ₀ a₀ 0 = curveOfSupportFun (heatSupportFun γ₀ a₀ 0) from rfl, hp0,
    curveOfSupportFun_legendreSupportFun hγ₀]

private lemma heatCurve_eq_decomp {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (a₀ : ℝ → ℝ) (t θ : ℝ) :
    heatCurve γ₀ a₀ t θ = steinerPoint γ₀ + a₀ t • unitOuterNormal θ +
      curveOfSupportFun (fourierHeatTail (legendreSupportFun γ₀) t) θ := by
  have htail_cd : ContDiff ℝ ∞ (fourierHeatTail (legendreSupportFun γ₀) t) :=
    (contDiff_fourierHeatTail (contDiff_legendreSupportFun hγ₀)
      (periodic_legendreSupportFun hγ₀)).comp (contDiff_const.prodMk contDiff_id)
  have hd : HasDerivAt (heatSupportFun γ₀ a₀ t)
      (-steinerPoint γ₀ 0 * Real.sin θ + steinerPoint γ₀ 1 * Real.cos θ +
        deriv (fourierHeatTail (legendreSupportFun γ₀) t) θ) θ := by
    have h1 := ((hasDerivAt_const θ (a₀ t)).add
      ((Real.hasDerivAt_cos θ).const_mul (steinerPoint γ₀ 0))).add
      ((Real.hasDerivAt_sin θ).const_mul (steinerPoint γ₀ 1))
    have h2 := ((contDiff_infty_iff_deriv.mp htail_cd).1 θ).hasDerivAt
    exact (h1.add h2).congr_deriv (by ring)
  rw [heatCurve_apply, curveOfSupportFun_def, curveOfSupportFun_def, heatSupportFun_apply,
    hd.deriv, unitOuterNormal_def, unitTangent_def]
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
      Fin.isValue, Matrix.cons_val_zero]
    linear_combination steinerPoint γ₀ 0 * Real.cos_sq_add_sin_sq θ
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination steinerPoint γ₀ 1 * Real.cos_sq_add_sin_sq θ

/-- Curvature function `β` of `heatCurve γ₀ a₀ t` equals `a₀ t + u + u''`. -/
theorem legendreCurvatureBeta_heatCurve {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (a₀ : ℝ → ℝ) (t θ : ℝ) :
    legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal θ =
      a₀ t + fourierHeatTail (legendreSupportFun γ₀) t θ +
        deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ := by
  have hp_cd := contDiff_heatSupportFun_slice hγ₀ a₀ t
  have htail_cd : ContDiff ℝ ∞ (fourierHeatTail (legendreSupportFun γ₀) t) :=
    (contDiff_fourierHeatTail (contDiff_legendreSupportFun hγ₀)
      (periodic_legendreSupportFun hγ₀)).comp (contDiff_const.prodMk contDiff_id)
  have hd1 : deriv (heatSupportFun γ₀ a₀ t) = fun u ↦
      -steinerPoint γ₀ 0 * Real.sin u + steinerPoint γ₀ 1 * Real.cos u +
        deriv (fourierHeatTail (legendreSupportFun γ₀) t) u := funext fun u ↦ by
    have h1 := ((hasDerivAt_const u (a₀ t)).add
      ((Real.hasDerivAt_cos u).const_mul (steinerPoint γ₀ 0))).add
      ((Real.hasDerivAt_sin u).const_mul (steinerPoint γ₀ 1))
    have h2 := ((contDiff_infty_iff_deriv.mp htail_cd).1 u).hasDerivAt
    exact ((h1.add h2).congr_deriv (by ring)).deriv
  have hd2 : deriv (deriv (heatSupportFun γ₀ a₀ t)) θ =
      -(steinerPoint γ₀ 0 * Real.cos θ + steinerPoint γ₀ 1 * Real.sin θ) +
        deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ := by
    rw [hd1]
    have h1 := ((Real.hasDerivAt_sin θ).const_mul (-steinerPoint γ₀ 0)).add
      ((Real.hasDerivAt_cos θ).const_mul (steinerPoint γ₀ 1))
    have h2 := ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp htail_cd).2).1
      θ).hasDerivAt
    exact ((h1.add h2).congr_deriv (by ring)).deriv
  rw [heatCurve_def, legendreCurvatureBeta_curveOfSupportFun hp_cd θ, heatSupportFun_apply, hd2]
  ring

private lemma integral_two_pi_deriv_eq_zero_of_per {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g θ = 0 := by
  obtain ⟨hd, hc⟩ := contDiff_one_iff_deriv.mp hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hd θ).hasDerivAt)
    (hc.intervalIntegrable _ _), show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, hper 0,
    sub_self]

/-- Algebraic length of `heatCurve γ₀ a₀ t` equals `2π * a₀ t`. -/
theorem algebraicLength_heatCurve {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (a₀ : ℝ → ℝ) (t : ℝ) :
    algebraicLength (heatCurve γ₀ a₀ t) unitOuterNormal = 2 * Real.pi * a₀ t := by
  have hp0_cd := contDiff_legendreSupportFun hγ₀
  have hp0_per := periodic_legendreSupportFun hγ₀
  have htail_cd : ContDiff ℝ ∞ (fourierHeatTail (legendreSupportFun γ₀) t) :=
    (contDiff_fourierHeatTail hp0_cd hp0_per).comp (contDiff_const.prodMk contDiff_id)
  have htail_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), fourierHeatTail (legendreSupportFun γ₀) t θ =
      0 := by
    have hm := (fourierHeatTail_supportMean_and_firstHarmonics_zero hp0_cd hp0_per t).1
    rw [supportMean_def] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by positivity)
  have htail_d2 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ = 0 :=
    integral_two_pi_deriv_eq_zero_of_per
      ((contDiff_infty_iff_deriv.mp htail_cd).2.of_le (by simp))
      (periodic_fourierHeatTail _ t).deriv
  rw [algebraicLength_def]
  simp_rw [legendreCurvatureBeta_heatCurve hγ₀ a₀ t]
  have hc1 : Continuous fun θ ↦ a₀ t + fourierHeatTail (legendreSupportFun γ₀) t θ :=
    continuous_const.add htail_cd.continuous
  have hc2 : Continuous fun θ ↦ deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp htail_cd).2).2.continuous
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_add intervalIntegrable_const (htail_cd.continuous.intervalIntegrable
      _ _), intervalIntegral.integral_const, htail_mean, htail_d2]
  simp [smul_eq_mul]

/-- Length nonlocal term `L / (2π)` of `heatCurve γ₀ a₀ t` equals `a₀ t`. -/
theorem lengthNonlocalTerm_heatCurve {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (a₀ : ℝ → ℝ) (t : ℝ) :
    lengthNonlocalTerm (heatCurve γ₀ a₀ t) unitOuterNormal = a₀ t := by
  rw [lengthNonlocalTerm_def, algebraicLength_heatCurve hγ₀ a₀ t,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- General Fourier-heat curve builder: if `a₀` solves `a₀' = a₀ - lam` on `[0, +∞)` with
`a₀ 0 = supportMean (legendreSupportFun γ₀)`, then `heatCurve γ₀ a₀` solves the nonlocal unit-`ℓ`
flow `\eqref{jh}`. -/
theorem isNonlocalUnitFlow_heatCurve {γ₀ : ℝ → ℝ²} {a₀ lam : ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (ha₀ : ContDiffOn ℝ ∞ a₀ (Set.Ici 0))
    (ha₀0 : a₀ 0 = supportMean (legendreSupportFun γ₀))
    (hlam : ContDiffOn ℝ ∞ lam (Set.Ici 0))
    (hd : ∀ t ≥ 0, HasDerivWithinAt a₀ (a₀ t - lam t) (Set.Ici 0) t) :
    IsNonlocalUnitFlow γ₀ lam (heatCurve γ₀ a₀) (fun _ ↦ unitOuterNormal) := by
  have hp0_cd := contDiff_legendreSupportFun hγ₀
  have hp0_per := periodic_legendreSupportFun hγ₀
  have hp_cd := contDiffOn_heatSupportFun hγ₀ ha₀
  have hγ_cd := contDiffOn_heatCurve hγ₀ ha₀
  have htail_cd := contDiff_fourierHeatTail hp0_cd hp0_per
  have hf_eq : (fun t θ ↦ legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal θ - lam t) =
      fun t θ ↦ a₀ t - lam t + fourierHeatTail (legendreSupportFun γ₀) t θ +
        deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ := by
    funext t θ; rw [legendreCurvatureBeta_heatCurve hγ₀ a₀ t θ]; ring
  have hf_cd : ContDiffOn ℝ ∞
      (Function.uncurry fun t θ ↦
        legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal θ - lam t)
      (Set.Ici 0 ×ˢ Set.univ) := by
    rw [hf_eq]
    have ha : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ a₀ p.1 - lam p.1) (Set.Ici 0 ×ˢ Set.univ) :=
      (ha₀.sub hlam).comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
    have ht0 : ContDiffOn ℝ ∞ (Function.uncurry (fourierHeatTail (legendreSupportFun γ₀)))
        (Set.Ici 0 ×ˢ Set.univ) := htail_cd.contDiffOn
    have ht2 : ContDiffOn ℝ ∞
        (Function.uncurry fun t θ ↦ deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ)
        (Set.Ici 0 ×ˢ Set.univ) :=
      (contDiff_uncurry_deriv (contDiff_uncurry_deriv htail_cd)).contDiffOn
    exact (ha.add ht0).add ht2
  have hp_time : ∀ t ≥ 0, ∀ θ : ℝ, HasDerivWithinAt (fun s ↦ heatSupportFun γ₀ a₀ s θ)
      (legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal θ - lam t)
      (Set.Ici 0) t := fun t ht θ ↦ by
    have h1 := ((hd t ht).add (hasDerivWithinAt_const t (Set.Ici 0)
      (steinerPoint γ₀ 0 * Real.cos θ))).add
      (hasDerivWithinAt_const t (Set.Ici 0) (steinerPoint γ₀ 1 * Real.sin θ))
    have h2 : HasDerivWithinAt (fun s ↦ fourierHeatTail (legendreSupportFun γ₀) s θ)
        (deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ +
          fourierHeatTail (legendreSupportFun γ₀) t θ) (Set.Ici 0) t :=
      (hasDerivAt_fourierHeatTail_time hp0_cd hp0_per ht θ).hasDerivWithinAt
    refine (h1.add h2).congr_deriv ?_
    rw [legendreCurvatureBeta_heatCurve hγ₀ a₀ t θ]; ring
  refine isNonlocalUnitFlow_iff.mpr ⟨hlam, isGaugeFixedLegendreFlow_iff.mpr
    ⟨hγ_cd, ((contDiff_unitOuterNormal (n := ∞)).comp contDiff_snd).contDiffOn, hf_cd,
      heatCurve_zero hγ₀ ha₀0, rfl, fun t _ ↦ ?_, fun t ht θ ↦ ?_⟩⟩
  · have hcl := isClosedUnitLegendreCurve_curveOfSupportFun
      (contDiff_heatSupportFun_slice hγ₀ a₀ t) (periodic_heatSupportFun γ₀ a₀ t)
    refine ⟨periodic_heatCurve γ₀ a₀ t, periodic_unitOuterNormal, fun θ ↦ ?_,
      hcl.isLegendreCurveOn_univ⟩
    simp only [legendreCurvatureBeta_def, legendreMovingNormal_unitOuterNormal,
      (periodic_heatCurve γ₀ a₀ t).deriv θ, unitTangent_add_two_pi]
  · refine ⟨?_, hasDerivWithinAt_const t (Set.Ici 0) (unitOuterNormal θ)⟩
    have hdp := hasDerivWithinAt_deriv_of_contDiffOn_Ici hp_cd hp_time ht θ
    have hsum := ((hp_time t ht θ).smul_const (unitOuterNormal θ)).add
      (hdp.smul_const (unitTangent θ))
    have heq_f : (fun s ↦ heatCurve γ₀ a₀ s θ) = fun s ↦
        heatSupportFun γ₀ a₀ s θ • unitOuterNormal θ +
          deriv (heatSupportFun γ₀ a₀ s) θ • unitTangent θ :=
      funext fun s ↦ by rw [heatCurve_apply, curveOfSupportFun_def]
    rw [heq_f]
    refine hsum.congr_deriv ?_
    rw [legendreCurvatureL_unitOuterNormal, div_one, legendreMovingNormal_unitOuterNormal, add_comm]

/-! ### 2. Global existence for arbitrary smooth nonlocal terms (Lemma 2.3) -/

private lemma contDiffOn_primitive_Ici {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ici 0)) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ s in (0 : ℝ)..t, g s) (Set.Ici 0) ∧
      ∀ t ≥ 0, HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) (Set.Ici 0) t := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hG_cont : ContinuousOn G (Set.Ici 0) := fun t ht ↦ by
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have hloc : ContinuousOn G (Set.Icc 0 (t + 1)) := by
      have hint : IntervalIntegrable g volume 0 (t + 1) :=
        (hg.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (by linarith)
      simpa only [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] using
        intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
    have hmem : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
      rcases ht0.eq_or_lt with rfl | hpos
      · exact Icc_mem_nhdsGE_of_mem ⟨le_rfl, by norm_num⟩
      · exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hpos (lt_add_one t))
    exact (hloc t ⟨ht0, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin hmem
  have hG_deriv_Ioi : ∀ t > 0, HasDerivAt G (g t) t := fun t ht ↦ by
    have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume := by
      rw [← nhdsWithin_eq_nhds.mpr (Ici_mem_nhds ht)]
      exact hg.continuousOn.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici t
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
      hsm ((hg.continuousOn t ht.le).continuousAt (Ici_mem_nhds ht))
  have hG_deriv : ∀ t ≥ 0, HasDerivWithinAt G (g t) (Set.Ici 0) t := fun t ht ↦
    hasDerivWithinAt_Ici_of_hasDerivAt_Ioi hG_cont hg.continuousOn hG_deriv_Ioi ht
  have hG_cd : ContDiffOn ℝ ∞ G (Set.Ici 0) := by
    rw [contDiffOn_infty]
    intro n
    cases n with
    | zero => exact contDiffOn_zero.mpr hG_cont
    | succ n =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
      refine ⟨fun t ht ↦ (hG_deriv t ht).differentiableWithinAt, fun hω ↦ by simp at hω, ?_⟩
      exact (hg.of_le (by simp)).congr fun t ht ↦
        (hG_deriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  exact ⟨hG_cd, hG_deriv⟩

/-- Global existence of a nonlocal unit-`ℓ` Legendre flow `\eqref{jh}` for any smooth nonlocal
term `lam` on `[0, +∞)`. -/
theorem exists_isNonlocalUnitFlow {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (hlam : ContDiffOn ℝ ∞ lam (Set.Ici 0)) :
    ∃ γ ν : ℝ → ℝ → ℝ², IsNonlocalUnitFlow γ₀ lam γ ν := by
  let p₀ := legendreSupportFun γ₀
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * lam s
  have hg : ContDiffOn ℝ ∞ g (Set.Ici 0) :=
    ((Real.contDiff_exp.comp contDiff_neg).contDiffOn).mul hlam
  obtain ⟨hG_cd, hG_deriv⟩ := contDiffOn_primitive_Ici hg
  let a₀ : ℝ → ℝ := fun t ↦ Real.exp t * (supportMean p₀ - ∫ s in (0 : ℝ)..t, g s)
  have ha₀_cd : ContDiffOn ℝ ∞ a₀ (Set.Ici 0) :=
    Real.contDiff_exp.contDiffOn.mul (contDiffOn_const.sub hG_cd)
  have ha₀0 : a₀ 0 = supportMean p₀ := by simp [a₀]
  have ha₀_deriv : ∀ t ≥ 0, HasDerivWithinAt a₀ (a₀ t - lam t) (Set.Ici 0) t := fun t ht ↦ by
    have hd := (Real.hasDerivAt_exp t).hasDerivWithinAt.mul
      ((hasDerivWithinAt_const t (Set.Ici 0) (supportMean p₀)).sub (hG_deriv t ht))
    refine hd.congr_deriv ?_
    simp only [a₀, g, Pi.sub_apply, zero_sub, mul_neg, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
    ring
  exact ⟨heatCurve γ₀ a₀, fun _ ↦ unitOuterNormal,
    isNonlocalUnitFlow_heatCurve hγ₀ ha₀_cd ha₀0 hlam ha₀_deriv⟩

/-- Lemma 2.3: under flow `\eqref{jh}` with `f = β - λ(t)`, the flow
exists globally on `[0, +∞)` for any smooth nonlocal term `λ(t)` (generalizing Lemma 2.3 by
removing the uniform boundedness hypothesis on `λ`). -/
theorem lem2_3 {γ₀ : ℝ → ℝ²} {lam : ℝ → ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (hlam : ContDiffOn ℝ ∞ lam (Set.Ici 0)) :
    ∃ γ ν : ℝ → ℝ → ℝ², IsNonlocalUnitFlow γ₀ lam γ ν :=
  exists_isNonlocalUnitFlow hγ₀ hlam

/-! ### 3. `C^∞` convergence helpers and length-preserving unit flow -/

private lemma norm_iteratedDeriv_unitOuterNormal (k : ℕ) (θ : ℝ) :
    ‖iteratedDeriv k unitOuterNormal θ‖ ≤ 1 := by
  have heq : ∀ m : ℕ, ∀ x : ℝ, ‖iteratedDeriv m unitOuterNormal x‖ = 1 := fun m ↦ by
    induction m with
    | zero => intro x; simpa only [iteratedDeriv_zero] using norm_unitOuterNormal x
    | succ m ih =>
      intro x
      have h1 : iteratedDeriv (m + 1) unitOuterNormal x = iteratedDeriv m unitTangent x := by
        rw [iteratedDeriv_succ', show deriv unitOuterNormal = unitTangent from
          funext fun u ↦ (hasDerivAt_unitOuterNormal u).deriv]
      have h2 : unitTangent = fun u ↦ unitOuterNormal (u + Real.pi / 2) := funext fun u ↦ by
        rw [unitOuterNormal_def, unitTangent_def, Real.cos_add_pi_div_two,
          Real.sin_add_pi_div_two]
      rw [h1, h2, iteratedDeriv_comp_add_const m unitOuterNormal (Real.pi / 2)]
      exact ih (x + Real.pi / 2)
  exact (heq k θ).le

private lemma norm_iteratedDeriv_unitTangent (k : ℕ) (θ : ℝ) :
    ‖iteratedDeriv k unitTangent θ‖ ≤ 1 := by
  have h1 : unitTangent = deriv unitOuterNormal :=
    funext fun u ↦ (hasDerivAt_unitOuterNormal u).deriv.symm
  rw [h1, ← iteratedDeriv_succ']
  exact norm_iteratedDeriv_unitOuterNormal (k + 1) θ

private lemma tendstoInCInfty_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : TendstoInCInfty (fun _ ↦ f) f :=
  tendstoInCInfty_iff.mpr fun _ ↦
    Metric.tendstoUniformly_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ ↦ by simpa

/-- Uniform `C^k` convergence of scalar-multiplied curves `(c t) • g` when `c t → r`. -/
theorem tendstoUniformly_iteratedDeriv_smul_upto {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) {a : ℝ → ℝ → ℝ} {aInf : ℝ → ℝ} {v : ℝ → ℝ → E} {vInf : ℝ → E}
    (ha_t : ∀ j ≤ k, TendstoUniformly (fun t θ ↦ iteratedDeriv j (a t) θ) (iteratedDeriv j aInf)
      atTop)
    (hv_t : ∀ j ≤ k, TendstoUniformly (fun t θ ↦ iteratedDeriv j (v t) θ) (iteratedDeriv j vInf)
      atTop)
    (ha_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (a t)) (haInf_cd : ContDiff ℝ ∞ aInf)
    (hv_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (v t)) (hvInf_cd : ContDiff ℝ ∞ vInf)
    (haInf_bd : ∀ j ≤ k, ∃ M ≥ 0, ∀ θ : ℝ, |iteratedDeriv j aInf θ| ≤ M)
    (hvInf_bd : ∀ j ≤ k, ∃ M ≥ 0, ∀ θ : ℝ, ‖iteratedDeriv j vInf θ‖ ≤ M) :
    TendstoUniformly (fun t θ ↦ iteratedDeriv k (fun u ↦ a t u • v t u) θ)
      (iteratedDeriv k (fun u ↦ aInf u • vInf u)) atTop := by
  induction k generalizing a aInf v vInf with
  | zero =>
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨Ma, hMa0, hMa⟩ := haInf_bd 0 le_rfl
    obtain ⟨Mv, hMv0, hMv⟩ := hvInf_bd 0 le_rfl
    have hMa1 : 0 < Ma + 1 := by linarith
    have hMv1 : 0 < Mv + 1 := by linarith
    have h1 := Metric.tendstoUniformly_iff.mp (ha_t 0 le_rfl) (ε / (2 * (Mv + 1))) (by positivity)
    have h2 := Metric.tendstoUniformly_iff.mp (hv_t 0 le_rfl) (min 1 (ε / (2 * (Ma + 1))))
      (lt_min zero_lt_one (by positivity))
    filter_upwards [h1, h2] with t ht1 ht2 θ
    simp only [iteratedDeriv_zero, dist_eq_norm, Real.norm_eq_abs] at ht1 ht2 ⊢
    rw [norm_sub_rev]
    have hv_norm : ‖v t θ‖ ≤ Mv + 1 := by
      have hsub : ‖v t θ - vInf θ‖ ≤ 1 := by
        rw [norm_sub_rev]; exact (ht2 θ).le.trans (min_le_left _ _)
      have hv0 : ‖vInf θ‖ ≤ Mv := by simpa only [iteratedDeriv_zero] using hMv θ
      calc ‖v t θ‖ = ‖(v t θ - vInf θ) + vInf θ‖ := by abel_nf
        _ ≤ ‖v t θ - vInf θ‖ + ‖vInf θ‖ := norm_add_le _ _
        _ ≤ 1 + Mv := add_le_add hsub hv0
        _ = Mv + 1 := add_comm _ _
    have ha0 : |aInf θ| ≤ Ma := by simpa only [iteratedDeriv_zero] using hMa θ
    have hsplit : a t θ • v t θ - aInf θ • vInf θ =
        (a t θ - aInf θ) • v t θ + aInf θ • (v t θ - vInf θ) := by
      rw [sub_smul, smul_sub]; abel
    rw [hsplit]
    calc ‖(a t θ - aInf θ) • v t θ + aInf θ • (v t θ - vInf θ)‖
        ≤ ‖(a t θ - aInf θ) • v t θ‖ + ‖aInf θ • (v t θ - vInf θ)‖ := norm_add_le _ _
      _ = |a t θ - aInf θ| * ‖v t θ‖ + |aInf θ| * ‖v t θ - vInf θ‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ < (ε / (2 * (Mv + 1))) * (Mv + 1) + (Ma + 1) * (ε / (2 * (Ma + 1))) := by
          have ht1' : |a t θ - aInf θ| < ε / (2 * (Mv + 1)) := by
            rw [abs_sub_comm]; exact ht1 θ
          have ht2' : ‖v t θ - vInf θ‖ < ε / (2 * (Ma + 1)) := by
            rw [norm_sub_rev]; exact (ht2 θ).trans_le (min_le_right _ _)
          have hterm1 : |a t θ - aInf θ| * ‖v t θ‖ < (ε / (2 * (Mv + 1))) * (Mv + 1) :=
            (mul_le_mul_of_nonneg_left hv_norm (abs_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_right ht1' hMv1)
          have hterm2 : |aInf θ| * ‖v t θ - vInf θ‖ < (Ma + 1) * (ε / (2 * (Ma + 1))) :=
            (mul_le_mul_of_nonneg_right (ha0.trans (by linarith)) (norm_nonneg _)).trans_lt
              (mul_lt_mul_of_pos_left ht2' hMa1)
          linarith
      _ = ε := by field_simp [hMv1.ne', hMa1.ne']; ring
  | succ k ih =>
    have h1 := ih
      (fun j hj ↦ by simpa only [iteratedDeriv_succ'] using ha_t (j + 1) (Nat.succ_le_succ hj))
      (fun j hj ↦ hv_t j (hj.trans (Nat.le_succ k)))
      (ha_cd.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2)
      (contDiff_infty_iff_deriv.mp haInf_cd).2 hv_cd hvInf_cd
      (fun j hj ↦ by
        simpa only [← iteratedDeriv_succ'] using haInf_bd (j + 1) (Nat.succ_le_succ hj))
      (fun j hj ↦ hvInf_bd j (hj.trans (Nat.le_succ k)))
    have h2 := ih
      (fun j hj ↦ ha_t j (hj.trans (Nat.le_succ k)))
      (fun j hj ↦ by simpa only [iteratedDeriv_succ'] using hv_t (j + 1) (Nat.succ_le_succ hj))
      ha_cd haInf_cd (hv_cd.mono fun _ h ↦ (contDiff_infty_iff_deriv.mp h).2)
      (contDiff_infty_iff_deriv.mp hvInf_cd).2
      (fun j hj ↦ haInf_bd j (hj.trans (Nat.le_succ k)))
      (fun j hj ↦ by
        simpa only [← iteratedDeriv_succ'] using hvInf_bd (j + 1) (Nat.succ_le_succ hj))
    rw [Metric.tendstoUniformly_iff] at h1 h2 ⊢
    intro ε hε
    filter_upwards [h1 (ε / 2) (half_pos hε), h2 (ε / 2) (half_pos hε), ha_cd, hv_cd] with
      t ht1 ht2 hat hvt θ
    have hdt : deriv (fun u ↦ a t u • v t u) =
        fun u ↦ deriv (a t) u • v t u + a t u • deriv (v t) u :=
      funext fun u ↦ ((((contDiff_infty_iff_deriv.mp hat).1 u).hasDerivAt.smul
        ((contDiff_infty_iff_deriv.mp hvt).1 u).hasDerivAt).congr_deriv (add_comm _ _)).deriv
    have hdInf : deriv (fun u ↦ aInf u • vInf u) =
        fun u ↦ deriv aInf u • vInf u + aInf u • deriv vInf u :=
      funext fun u ↦ ((((contDiff_infty_iff_deriv.mp haInf_cd).1 u).hasDerivAt.smul
        ((contDiff_infty_iff_deriv.mp hvInf_cd).1 u).hasDerivAt).congr_deriv (add_comm _ _)).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hdt, hdInf,
      iteratedDeriv_fun_add
        (f := fun u ↦ deriv (a t) u • v t u) (g := fun u ↦ a t u • deriv (v t) u)
        (((contDiff_infty_iff_deriv.mp hat).2.smul hvt).contDiffAt.of_le (by simp))
        ((hat.smul (contDiff_infty_iff_deriv.mp hvt).2).contDiffAt.of_le (by simp)),
      iteratedDeriv_fun_add
        (f := fun u ↦ deriv aInf u • vInf u) (g := fun u ↦ aInf u • deriv vInf u)
        (((contDiff_infty_iff_deriv.mp haInf_cd).2.smul hvInf_cd).contDiffAt.of_le (by simp))
        ((haInf_cd.smul (contDiff_infty_iff_deriv.mp hvInf_cd).2).contDiffAt.of_le (by simp)),
      dist_eq_norm, add_sub_add_comm]
    have h1' := ht1 θ; have h2' := ht2 θ; rw [dist_eq_norm] at h1' h2'
    exact (norm_add_le _ _).trans_lt (by linarith)

private lemma tendstoInCInfty_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → ℝ → ℝ} {aInf : ℝ → ℝ} {v : ℝ → ℝ → E} {vInf : ℝ → E}
    (ha_t : TendstoInCInfty a aInf) (hv_t : TendstoInCInfty v vInf)
    (ha_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (a t)) (haInf_cd : ContDiff ℝ ∞ aInf)
    (hv_cd : ∀ᶠ t in atTop, ContDiff ℝ ∞ (v t)) (hvInf_cd : ContDiff ℝ ∞ vInf)
    (haInf_bd : ∀ j : ℕ, ∃ M ≥ 0, ∀ θ : ℝ, |iteratedDeriv j aInf θ| ≤ M)
    (hvInf_bd : ∀ j : ℕ, ∃ M ≥ 0, ∀ θ : ℝ, ‖iteratedDeriv j vInf θ‖ ≤ M) :
    TendstoInCInfty (fun t θ ↦ a t θ • v t θ) (fun θ ↦ aInf θ • vInf θ) :=
  tendstoInCInfty_iff.mpr fun k ↦ tendstoUniformly_iteratedDeriv_smul_upto k
    (fun j _ ↦ tendstoInCInfty_iff.mp ha_t j) (fun j _ ↦ tendstoInCInfty_iff.mp hv_t j)
    ha_cd haInf_cd hv_cd hvInf_cd
    (fun j _ ↦ haInf_bd j) (fun j _ ↦ hvInf_bd j)

private lemma tendstoInCInfty_fourierHeatTail {p₀ : ℝ → ℝ}
    (hp : ContDiff ℝ ∞ p₀) (hper : Function.Periodic p₀ (2 * Real.pi)) :
    TendstoInCInfty (fourierHeatTail p₀) (fun _ ↦ (0 : ℝ)) := by
  choose C hC0 hC using abs_iteratedDeriv_fourierHeatTail_le hp hper
  refine tendstoInCInfty_of_norm_iteratedDeriv_le fun k ↦ ⟨fun t ↦ C k * Real.exp (-3 * t), ?_, ?_⟩
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa only [mul_zero] using (tendsto_const_nhds (x := C k)).mul hexp
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht θ
    have h0 : iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) θ = 0 := by
      change iteratedDeriv k (0 : ℝ → ℝ) θ = 0; simp
    rw [h0, sub_zero, Real.norm_eq_abs]; exact hC k t ht θ

/-- `C^∞` convergence of `heatCurve γ₀ a₀ t` to the circle of radius `r` at `steinerPoint γ₀`. -/
theorem tendstoInCInfty_heatCurve {γ₀ : ℝ → ℝ²} {a₀ : ℝ → ℝ} {r : ℝ}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (ha₀ : Tendsto a₀ atTop (𝓝 r)) :
    TendstoInCInfty (heatCurve γ₀ a₀) (fun θ ↦ steinerPoint γ₀ + r • unitOuterNormal θ) := by
  have hp0_cd := contDiff_legendreSupportFun hγ₀
  have hp0_per := periodic_legendreSupportFun hγ₀
  have htail_t := tendstoInCInfty_fourierHeatTail hp0_cd hp0_per
  have htail_cd : ∀ t, ContDiff ℝ ∞ (fourierHeatTail (legendreSupportFun γ₀) t) := fun t ↦
    (contDiff_fourierHeatTail hp0_cd hp0_per).comp (contDiff_const.prodMk contDiff_id)
  have hzero_bd : ∀ j : ℕ, ∃ M ≥ 0, ∀ θ : ℝ, |iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) θ| ≤ M :=
    fun j ↦ ⟨0, le_rfl, fun θ ↦ by change |iteratedDeriv j (0 : ℝ → ℝ) θ| ≤ 0; simp⟩
  have htail_curve : TendstoInCInfty
      (fun t ↦ curveOfSupportFun (fourierHeatTail (legendreSupportFun γ₀) t))
      (fun _ ↦ (0 : ℝ²)) := by
    have h1 := tendstoInCInfty_smul htail_t (tendstoInCInfty_const unitOuterNormal)
      (Eventually.of_forall htail_cd) contDiff_const
      (Eventually.of_forall fun _ ↦ contDiff_unitOuterNormal (n := ∞))
      (contDiff_unitOuterNormal (n := ∞)) hzero_bd
      (fun j ↦ ⟨1, zero_le_one, norm_iteratedDeriv_unitOuterNormal j⟩)
    have h2 := tendstoInCInfty_smul htail_t.deriv (tendstoInCInfty_const unitTangent)
      (Eventually.of_forall fun t ↦ (contDiff_infty_iff_deriv.mp (htail_cd t)).2)
      (by rw [deriv_const']; exact contDiff_const)
      (Eventually.of_forall fun _ ↦ contDiff_unitTangent (n := ∞))
      (contDiff_unitTangent (n := ∞))
      (fun j ↦ ⟨0, le_rfl, fun θ ↦ by
        rw [deriv_const']; change |iteratedDeriv j (0 : ℝ → ℝ) θ| ≤ 0; simp⟩)
      (fun j ↦ ⟨1, zero_le_one, norm_iteratedDeriv_unitTangent j⟩)
    have hsum := h1.add h2
      (Eventually.of_forall fun t ↦ (htail_cd t).smul (contDiff_unitOuterNormal (n := ∞)))
      (by simpa using contDiff_const)
      (Eventually.of_forall fun t ↦
        (contDiff_infty_iff_deriv.mp (htail_cd t)).2.smul (contDiff_unitTangent (n := ∞)))
      (by simpa [deriv_const'] using contDiff_const)
    have heq_t : (fun t θ ↦ fourierHeatTail (legendreSupportFun γ₀) t θ • unitOuterNormal θ +
        deriv (fourierHeatTail (legendreSupportFun γ₀) t) θ • unitTangent θ) =
        fun t ↦ curveOfSupportFun (fourierHeatTail (legendreSupportFun γ₀) t) :=
      funext fun t ↦ funext fun θ ↦ (curveOfSupportFun_def _ θ).symm
    simpa only [heq_t, zero_smul, deriv_const', add_zero] using hsum
  have hcirc : TendstoInCInfty (fun t θ ↦ steinerPoint γ₀ + a₀ t • unitOuterNormal θ)
      (fun θ ↦ steinerPoint γ₀ + r • unitOuterNormal θ) := by
    have ha_const : TendstoInCInfty (fun t _ ↦ a₀ t) (fun _ ↦ r) := by
      refine tendstoInCInfty_of_norm_iteratedDeriv_le fun k ↦ ?_
      cases k with
      | zero =>
        refine ⟨fun t ↦ |a₀ t - r|, ?_, Eventually.of_forall fun t θ ↦ by simp⟩
        simpa only [sub_self, abs_zero] using (ha₀.sub (tendsto_const_nhds (x := r))).abs
      | succ k =>
        refine ⟨fun _ ↦ 0, tendsto_const_nhds, Eventually.of_forall fun t θ ↦ ?_⟩
        rw [iteratedDeriv_succ', iteratedDeriv_succ', deriv_const', deriv_const']
        simp
    have hsm := tendstoInCInfty_smul ha_const (tendstoInCInfty_const unitOuterNormal)
      (Eventually.of_forall fun _ ↦ contDiff_const) contDiff_const
      (Eventually.of_forall fun _ ↦ contDiff_unitOuterNormal (n := ∞))
      (contDiff_unitOuterNormal (n := ∞))
      (fun j ↦ ⟨|r|, abs_nonneg _, fun θ ↦ by
        cases j with
        | zero => simp
        | succ j =>
          rw [iteratedDeriv_succ', deriv_const']
          change |iteratedDeriv j (0 : ℝ → ℝ) θ| ≤ |r|; simp⟩)
      (fun j ↦ ⟨1, zero_le_one, norm_iteratedDeriv_unitOuterNormal j⟩)
    exact (tendstoInCInfty_const (fun _ ↦ steinerPoint γ₀)).add hsm
      (Eventually.of_forall fun _ ↦ contDiff_const) contDiff_const
      (Eventually.of_forall fun t ↦ (contDiff_unitOuterNormal (n := ∞)).const_smul (a₀ t))
      ((contDiff_unitOuterNormal (n := ∞)).const_smul r)
  have hcurve_cd : ∀ t, ContDiff ℝ ∞
      (curveOfSupportFun (fourierHeatTail (legendreSupportFun γ₀) t)) := fun t ↦ by
    have heq : curveOfSupportFun (fourierHeatTail (legendreSupportFun γ₀) t) = fun θ ↦
        fourierHeatTail (legendreSupportFun γ₀) t θ • unitOuterNormal θ +
          deriv (fourierHeatTail (legendreSupportFun γ₀) t) θ • unitTangent θ :=
      funext fun θ ↦ curveOfSupportFun_def _ θ
    rw [heq]
    exact (htail_cd t).smul (contDiff_unitOuterNormal (n := ∞)) |>.add
      ((contDiff_infty_iff_deriv.mp (htail_cd t)).2.smul (contDiff_unitTangent (n := ∞)))
  have hadd := hcirc.add htail_curve
    (Eventually.of_forall fun t ↦ contDiff_const.add
      ((contDiff_unitOuterNormal (n := ∞)).const_smul (a₀ t)))
    (contDiff_const.add ((contDiff_unitOuterNormal (n := ∞)).const_smul r))
    (Eventually.of_forall hcurve_cd) contDiff_const
  simpa only [← heatCurve_eq_decomp hγ₀ a₀, add_zero] using hadd

/-- Global existence and `C^∞` convergence of the length-preserving unit-`ℓ` flow `\eqref{jh1}`. -/
theorem exists_isLengthPreservingUnitFlow {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀) :
    ∃ γu : ℝ → ℝ → ℝ²,
      IsLengthPreservingUnitFlow γ₀ γu (fun _ ↦ unitOuterNormal) ∧
        ContDiff ℝ ∞ (Function.uncurry γu) ∧
        (∀ t, Function.Periodic (γu t) (2 * Real.pi)) ∧
        TendstoInCInfty γu (fun θ ↦
          steinerPoint γ₀ + lengthNonlocalTerm γ₀ unitOuterNormal • unitOuterNormal θ) := by
  let a₀ : ℝ → ℝ := fun _ ↦ supportMean (legendreSupportFun γ₀)
  let γu := heatCurve γ₀ a₀
  have hnl := isNonlocalUnitFlow_heatCurve (lam := a₀) hγ₀ contDiffOn_const rfl contDiffOn_const
    (fun t _ ↦ by simpa [a₀] using hasDerivWithinAt_const t (Set.Ici 0) (a₀ t))
  have hlen : ∀ t, lengthNonlocalTerm (γu t) unitOuterNormal = a₀ t :=
    fun t ↦ lengthNonlocalTerm_heatCurve hγ₀ a₀ t
  have hLP : IsLengthPreservingUnitFlow γ₀ γu (fun _ ↦ unitOuterNormal) := by
    rw [isLengthPreservingUnitFlow_iff]
    simpa only [hlen] using (isNonlocalUnitFlow_iff.mp hnl).2
  have ha₀_eq : supportMean (legendreSupportFun γ₀) = lengthNonlocalTerm γ₀ unitOuterNormal := by
    rw [lengthNonlocalTerm_def, algebraicLength_eq_two_pi_mul_supportMean hγ₀,
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  refine ⟨γu, hLP, contDiff_heatCurve hγ₀ contDiff_const, periodic_heatCurve γ₀ a₀, ?_⟩
  exact tendstoInCInfty_heatCurve hγ₀ (a₀ := a₀) (r := lengthNonlocalTerm γ₀ unitOuterNormal)
    (by rw [← ha₀_eq]; exact tendsto_const_nhds)

/-! ### 4. Tail area functional and area-preserving unit flow -/

/-- Area defect `(1 / 2) ∫_0^{2π} u(t, θ) * (u(t, θ) + u_{θθ}(t, θ)) dθ` of the heat tail
`u = fourierHeatTail p₀`. -/
noncomputable def tailArea (p₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    fourierHeatTail p₀ t θ *
      (fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ)

theorem tailArea_def (p₀ : ℝ → ℝ) :
    tailArea p₀ = fun t ↦ (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      fourierHeatTail p₀ t θ *
        (fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ) := by rfl

@[simp, grind =] theorem tailArea_apply (p₀ : ℝ → ℝ) (t : ℝ) :
    tailArea p₀ t = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      fourierHeatTail p₀ t θ *
        (fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ) := by rfl

/-- `tailArea p₀` is globally `C^∞` smooth on `ℝ`. -/
theorem contDiff_tailArea {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) :
    ContDiff ℝ ∞ (tailArea p₀) := by
  have hu := contDiff_fourierHeatTail hp hper
  have hu2 := contDiff_uncurry_deriv (contDiff_uncurry_deriv hu)
  have hH : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      fourierHeatTail p₀ p.1 p.2 *
        (fourierHeatTail p₀ p.1 p.2 + deriv (deriv (fourierHeatTail p₀ p.1)) p.2)) :=
    hu.mul (hu.add hu2)
  exact contDiff_const.mul (hH.parametric_intervalIntegral (a := 0) (b := 2 * Real.pi))

private lemma integral_two_pi_mul_deriv_deriv_eq_neg {u v : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hu_per : Function.Periodic u (2 * Real.pi)) (hv_per : Function.Periodic v (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * deriv (deriv v) θ =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), deriv u θ * deriv v θ := by
  have hv' := (contDiff_infty_iff_deriv.mp hv).2
  have hu' := (contDiff_infty_iff_deriv.mp hu).2
  have hv'' := (contDiff_infty_iff_deriv.mp hv').2
  have h0 := integral_two_pi_deriv_eq_zero_of_per ((hu.mul hv').of_le (by simp))
    (fun θ ↦ by simp only [hu_per θ, hv_per.deriv θ])
  have hderiv : deriv (fun θ ↦ u θ * deriv v θ) =
      fun θ ↦ deriv u θ * deriv v θ + u θ * deriv (deriv v) θ := funext fun θ ↦
    (((contDiff_infty_iff_deriv.mp hu).1 θ).hasDerivAt.mul
      ((contDiff_infty_iff_deriv.mp hv').1 θ).hasDerivAt).deriv
  rw [hderiv] at h0
  rw [intervalIntegral.integral_add (f := fun θ ↦ deriv u θ * deriv v θ)
    (g := fun θ ↦ u θ * deriv (deriv v) θ)
    ((hu'.continuous.mul hv'.continuous).intervalIntegrable _ _)
    ((hu.continuous.mul hv''.continuous).intervalIntegrable _ _)] at h0
  linarith

/-- `tailArea p₀ t ≤ 0` for every `t : ℝ`. -/
theorem tailArea_nonpos {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (t : ℝ) :
    tailArea p₀ t ≤ 0 := by
  let u := fourierHeatTail p₀ t
  have hu_cd : ContDiff ℝ ∞ u :=
    (contDiff_fourierHeatTail hp hper).comp (contDiff_const.prodMk contDiff_id)
  have hu_per : Function.Periodic u (2 * Real.pi) := periodic_fourierHeatTail p₀ t
  have hu_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ = 0 := by
    have hm := (fourierHeatTail_supportMean_and_firstHarmonics_zero hp hper t).1
    rw [supportMean_def] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by positivity)
  have hu'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu_cd).2).2
  have hrew : ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ * (u θ + deriv (deriv u) θ) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), u θ ^ 2) -
        ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv u θ ^ 2 := by
    simp_rw [mul_add, ← sq]
    rw [intervalIntegral.integral_add (f := fun θ ↦ u θ ^ 2) (g := fun θ ↦ u θ * deriv (deriv u) θ)
      ((hu_cd.continuous.pow 2).intervalIntegrable _ _)
      ((hu_cd.continuous.mul hu''.continuous).intervalIntegrable _ _),
      integral_two_pi_mul_deriv_deriv_eq_neg hu_cd hu_cd hu_per hu_per]
    simp_rw [← sq]; ring
  have hw := integral_sq_le_integral_deriv_sq_two_pi (hu_cd.of_le (by simp)) hu_per hu_mean
  rw [tailArea_apply, show fourierHeatTail p₀ t = u from rfl, hrew]
  linarith

/-- `tailArea p₀ t = 0` for all `t ≤ -1`. -/
theorem tailArea_eq_zero_of_le_neg_one (p₀ : ℝ → ℝ) {t : ℝ} (ht : t ≤ -1) :
    tailArea p₀ t = 0 := by
  have htail0 : fourierHeatTail p₀ t = 0 := funext fun θ ↦ by
    rw [fourierHeatTail_apply, Pi.zero_apply]
    have hz : (fun k : ℕ ↦ fourierHeatMode p₀ (k + 2) t θ) = fun _ ↦ 0 := funext fun k ↦ by
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have h3 : (3 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
      have harg : (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t ≤ -1 := by nlinarith
      rw [fourierHeatMode_apply, heatCutoff_eq_zero harg, zero_mul]
    rw [hz, tsum_zero]
  rw [tailArea_apply, htail0]
  simp

/-- Differentiation under the `[0, 2π]` integral for a globally `C^∞` integrand. -/
theorem hasDerivAt_integral_two_pi_of_contDiff {H : ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (Function.uncurry H)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), H s θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s ↦ H s θ) t) t := by
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := H) (x₀ := t) (u := Set.univ) Filter.univ_mem (a := 0) (b := 2 * Real.pi)
    (hH.of_le (by simp)).contDiffOn
  refine hfd.hasDerivAt.congr_deriv ?_
  have hcd : ContDiff ℝ ∞ (fun θ ↦ deriv (fun s ↦ H s θ) t) := by
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry H) p (1, 0)) :=
      (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    refine contDiffOn_univ.mp ((h1.comp ((contDiff_const (c := t)).prodMk
      contDiff_id)).contDiffOn.congr fun θ _ ↦ ?_)
    exact (TauCeti.hasDerivAt_parameterCurve_uncurry (hH.differentiable (by simp) (t, θ))).deriv
  have hsmul : (fun θ ↦ fderiv ℝ (fun s ↦ H s θ) t) =
      fun θ ↦ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (fun s ↦ H s θ) t)) := by
    funext θ; ext; simp
  have hcont : Continuous (fun θ ↦ fderiv ℝ (fun s ↦ H s θ) t) := by
    rw [hsmul]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous).comp hcd.continuous
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 (2 * Real.pi)) 1]
  refine intervalIntegral.integral_congr fun θ _ ↦ by simp

private lemma hasDerivAt_deriv_space_at {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ ∞ (Function.uncurry g))
    {t : ℝ} {gt : ℝ → ℝ} (hd : ∀ θ, HasDerivAt (fun s ↦ g s θ) (gt θ) t) (θ : ℝ) :
    HasDerivAt (fun s ↦ deriv (g s) θ) (deriv gt θ) t := by
  have hat : ContDiffAt ℝ (minSmoothness ℝ 2) (Function.uncurry g) (t, θ) :=
    hg.contDiffAt.of_le (by simp)
  have hcomm := deriv_deriv_comm hat
  dsimp only [Function.uncurry] at hcomm
  have hdiff : DifferentiableAt ℝ (fun s ↦ deriv (g s) θ) t :=
    (hg.contDiffAt.of_le (by simp)).differentiableAt_deriv_snd
  have heq : (fun u ↦ deriv (fun s ↦ g s u) t) = gt := funext fun u ↦ (hd u).deriv
  rw [← heq, ← hcomm]
  exact hdiff.hasDerivAt

/-- For every `t ≥ 0`, `tailArea p₀` has derivative
`∫_0^{2π} (u(t, θ) + u_{θθ}(t, θ))² dθ`. -/
theorem hasDerivAt_tailArea {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (tailArea p₀)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ) ^ 2) t := by
  let u := fourierHeatTail p₀
  let q : ℝ → ℝ → ℝ := fun s θ ↦ u s θ + deriv (deriv (u s)) θ
  have hu := contDiff_fourierHeatTail hp hper
  have hu1 := contDiff_uncurry_deriv hu
  have hu2 := contDiff_uncurry_deriv hu1
  have hH : ContDiff ℝ ∞ (Function.uncurry fun s θ ↦ u s θ * q s θ) := hu.mul (hu.add hu2)
  have hdu : ∀ θ, HasDerivAt (fun s ↦ u s θ) (q t θ) t := fun θ ↦
    (hasDerivAt_fourierHeatTail_time hp hper ht θ).congr_deriv (by simp [q, u]; ring)
  have hdu1 : ∀ θ, HasDerivAt (fun s ↦ deriv (u s) θ) (deriv (q t) θ) t :=
    hasDerivAt_deriv_space_at hu hdu
  have hdu2 : ∀ θ, HasDerivAt (fun s ↦ deriv (deriv (u s)) θ) (deriv (deriv (q t)) θ) t :=
    hasDerivAt_deriv_space_at hu1 hdu1
  have hdH : ∀ θ, deriv (fun s ↦ u s θ * q s θ) t =
      q t θ ^ 2 + u t θ * q t θ + u t θ * deriv (deriv (q t)) θ := fun θ ↦ by
    have h := ((hdu θ).mul ((hdu θ).add (hdu2 θ))).deriv
    change deriv (fun s ↦ u s θ * (u s θ + deriv (deriv (u s)) θ)) t = _ at h
    dsimp only [q, Pi.add_apply] at h ⊢; rw [h]; ring
  have hut_cd : ContDiff ℝ ∞ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hqt_cd : ContDiff ℝ ∞ (q t) :=
    hut_cd.add ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hut_cd).2).2)
  have hut_per : Function.Periodic (u t) (2 * Real.pi) := periodic_fourierHeatTail p₀ t
  have hqt_per : Function.Periodic (q t) (2 * Real.pi) := fun θ ↦ by
    simp only [q, u, hut_per θ, hut_per.deriv.deriv θ]
  have hibp : ∫ θ in (0 : ℝ)..(2 * Real.pi), u t θ * deriv (deriv (q t)) θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (u t)) θ * q t θ := by
    rw [integral_two_pi_mul_deriv_deriv_eq_neg hut_cd hqt_cd hut_per hqt_per,
      show (fun θ ↦ deriv (deriv (u t)) θ * q t θ) = fun θ ↦ q t θ * deriv (deriv (u t)) θ from
        funext fun _ ↦ mul_comm _ _,
      integral_two_pi_mul_deriv_deriv_eq_neg hqt_cd hut_cd hqt_per hut_per]
    congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
  have hmain := (hasDerivAt_integral_two_pi_of_contDiff hH t).const_mul (1 / 2 : ℝ)
  refine hmain.congr_deriv ?_
  simp_rw [hdH]
  have hq2'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hqt_cd).2).2
  have hu2'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hut_cd).2).2
  rw [intervalIntegral.integral_add (f := fun θ ↦ q t θ ^ 2 + u t θ * q t θ)
      (g := fun θ ↦ u t θ * deriv (deriv (q t)) θ)
      (((hqt_cd.continuous.pow 2).add (hut_cd.continuous.mul hqt_cd.continuous)).intervalIntegrable
        _ _)
      ((hut_cd.continuous.mul hq2''.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun θ ↦ q t θ ^ 2) (g := fun θ ↦ u t θ * q t θ)
      ((hqt_cd.continuous.pow 2).intervalIntegrable _ _)
      ((hut_cd.continuous.mul hqt_cd.continuous).intervalIntegrable _ _),
    hibp, add_assoc,
    ← intervalIntegral.integral_add (f := fun θ ↦ u t θ * q t θ)
      (g := fun θ ↦ deriv (deriv (u t)) θ * q t θ)
      ((hut_cd.continuous.mul hqt_cd.continuous).intervalIntegrable _ _)
      ((hu2''.continuous.mul hqt_cd.continuous).intervalIntegrable _ _)]
  have hcomb : (fun θ ↦ u t θ * q t θ + deriv (deriv (u t)) θ * q t θ) =
      fun θ ↦ q t θ ^ 2 := funext fun θ ↦ by dsimp only [q]; ring
  rw [hcomb]; ring

private lemma algebraicArea_heatCurve {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (a₀ : ℝ → ℝ) (t : ℝ) :
    algebraicArea (heatCurve γ₀ a₀ t) =
      Real.pi * a₀ t ^ 2 + tailArea (legendreSupportFun γ₀) t := by
  let p₀ := legendreSupportFun γ₀
  let u := fourierHeatTail p₀ t
  have hp0_cd := contDiff_legendreSupportFun hγ₀
  have hp0_per := periodic_legendreSupportFun hγ₀
  have hu_cd : ContDiff ℝ ∞ u :=
    (contDiff_fourierHeatTail hp0_cd hp0_per).comp (contDiff_const.prodMk contDiff_id)
  have hu_per : Function.Periodic u (2 * Real.pi) := periodic_fourierHeatTail p₀ t
  have hu_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), u θ = 0 := by
    have hm := (fourierHeatTail_supportMean_and_firstHarmonics_zero hp0_cd hp0_per t).1
    rw [supportMean_def] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by positivity)
  have hu_d2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv u) θ = 0 :=
    integral_two_pi_deriv_eq_zero_of_per ((contDiff_infty_iff_deriv.mp hu_cd).2.of_le (by simp))
      hu_per.deriv
  let q : ℝ → ℝ := fun θ ↦ a₀ t + u θ
  have hq_cd : ContDiff ℝ ∞ q := contDiff_const.add hu_cd
  have hq_per : Function.Periodic q (2 * Real.pi) := fun θ ↦ by simp only [q, hu_per θ]
  have hq_cl := isClosedUnitLegendreCurve_curveOfSupportFun hq_cd hq_per
  have hdq_eq : deriv q = deriv u := funext fun x ↦ deriv_const_add (a₀ t)
  have hshift : curveOfSupportFun q = fun θ ↦ heatCurve γ₀ a₀ t θ - steinerPoint γ₀ :=
    funext fun θ ↦ by
      rw [heatCurve_eq_decomp hγ₀ a₀ t θ, curveOfSupportFun_def, curveOfSupportFun_def, hdq_eq]
      dsimp only [q, u]; rw [add_smul]; abel
  have hcl_t := isClosedUnitLegendreCurve_curveOfSupportFun
    (contDiff_heatSupportFun_slice hγ₀ a₀ t) (periodic_heatSupportFun γ₀ a₀ t)
  rw [show algebraicArea (heatCurve γ₀ a₀ t) =
      algebraicArea (curveOfSupportFun (heatSupportFun γ₀ a₀ t)) from rfl,
    ← algebraicArea_sub_const (hcl_t.contDiff.of_le (by simp)) hcl_t.periodic (steinerPoint γ₀),
    show (fun θ ↦ curveOfSupportFun (heatSupportFun γ₀ a₀ t) θ - steinerPoint γ₀) =
      curveOfSupportFun q from hshift.symm,
    algebraicArea_eq_integral_supportFun hq_cl, legendreSupportFun_curveOfSupportFun]
  have hd2q : ∀ θ, deriv (deriv q) θ = deriv (deriv u) θ := fun θ ↦ by rw [hdq_eq]
  simp_rw [hd2q]
  have hexp : ∀ θ, q θ * (q θ + deriv (deriv u) θ) =
      (a₀ t ^ 2 + 2 * a₀ t * u θ + a₀ t * deriv (deriv u) θ) +
        u θ * (u θ + deriv (deriv u) θ) := fun θ ↦ by dsimp only [q]; ring
  simp_rw [hexp]
  have hu2'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu_cd).2).2
  have hc1 : Continuous fun θ ↦ a₀ t ^ 2 + 2 * a₀ t * u θ + a₀ t * deriv (deriv u) θ := by
    have := hu_cd.continuous; have := hu2''.continuous; fun_prop
  have hc2 : Continuous fun θ ↦ u θ * (u θ + deriv (deriv u) θ) :=
    hu_cd.continuous.mul (hu_cd.continuous.add hu2''.continuous)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun θ ↦ a₀ t ^ 2 + 2 * a₀ t * u θ)
      (g := fun θ ↦ a₀ t * deriv (deriv u) θ)
      ((continuous_const.add (continuous_const.mul hu_cd.continuous)).intervalIntegrable _ _)
      ((continuous_const.mul hu2''.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun _ ↦ a₀ t ^ 2) (g := fun θ ↦ 2 * a₀ t * u θ)
      intervalIntegrable_const
      ((continuous_const.mul hu_cd.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hu_mean, hu_d2, tailArea_apply]
  simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  ring

/-- Algebraic area decomposition at `t = 0`: `A(γ₀) = π a₀² + tailArea (legendreSupportFun γ₀) 0`.
-/
theorem algebraicArea_eq_pi_mul_sq_supportMean_add_tailArea {γ₀ : ℝ → ℝ²}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) :
    algebraicArea γ₀ =
      Real.pi * supportMean (legendreSupportFun γ₀) ^ 2 +
        tailArea (legendreSupportFun γ₀) 0 := by
  have h := algebraicArea_heatCurve hγ₀ (fun _ ↦ supportMean (legendreSupportFun γ₀)) 0
  rwa [heatCurve_zero hγ₀ rfl] at h

/-- `L²` energy `∫₀^{2π} β² dθ` of `heatCurve γ₀ a₀ t`. -/
theorem integral_sq_legendreCurvatureBeta_heatCurve {γ₀ : ℝ → ℝ²}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (a₀ : ℝ → ℝ) (t : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), legendreCurvatureBeta (heatCurve γ₀ a₀ t) unitOuterNormal θ ^ 2 =
      2 * Real.pi * a₀ t ^ 2 +
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (fourierHeatTail (legendreSupportFun γ₀) t θ +
            deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ) ^ 2 := by
  let p₀ := legendreSupportFun γ₀
  let u := fourierHeatTail p₀ t
  let q : ℝ → ℝ := fun θ ↦ u θ + deriv (deriv u) θ
  have hp0_cd := contDiff_legendreSupportFun hγ₀
  have hp0_per := periodic_legendreSupportFun hγ₀
  have hu_cd : ContDiff ℝ ∞ u :=
    (contDiff_fourierHeatTail hp0_cd hp0_per).comp (contDiff_const.prodMk contDiff_id)
  have hu_per : Function.Periodic u (2 * Real.pi) := periodic_fourierHeatTail p₀ t
  have hu2'' := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hu_cd).2).2
  have hq_cont : Continuous q := hu_cd.continuous.add hu2''.continuous
  have hq_mean : ∫ θ in (0 : ℝ)..(2 * Real.pi), q θ = 0 := by
    have hm := (fourierHeatTail_supportMean_and_firstHarmonics_zero hp0_cd hp0_per t).1
    rw [supportMean_def] at hm
    have h0 := (mul_eq_zero.mp hm).resolve_left (by positivity)
    have h2 := integral_two_pi_deriv_eq_zero_of_per
      ((contDiff_infty_iff_deriv.mp hu_cd).2.of_le (by simp)) hu_per.deriv
    dsimp only [q]
    rw [intervalIntegral.integral_add (hu_cd.continuous.intervalIntegrable _ _)
      (hu2''.continuous.intervalIntegrable _ _), h0, h2, add_zero]
  simp_rw [legendreCurvatureBeta_heatCurve hγ₀ a₀ t]
  have hexp : ∀ θ, (a₀ t + fourierHeatTail (legendreSupportFun γ₀) t θ +
      deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ) ^ 2 =
      (a₀ t ^ 2 + 2 * a₀ t * q θ) + q θ ^ 2 := fun θ ↦ by dsimp only [q, u, p₀]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (f := fun θ ↦ a₀ t ^ 2 + 2 * a₀ t * q θ) (g := fun θ ↦ q θ ^ 2)
      ((continuous_const.add (continuous_const.mul hq_cont)).intervalIntegrable _ _)
      ((hq_cont.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun _ ↦ a₀ t ^ 2) (g := fun θ ↦ 2 * a₀ t * q θ)
      intervalIntegrable_const ((continuous_const.mul hq_cont).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hq_mean,
    sub_zero, smul_eq_mul, mul_zero, add_zero]

private lemma tendsto_tailArea_zero {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) :
    Tendsto (tailArea p₀) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, h0⟩ := abs_iteratedDeriv_fourierHeatTail_le hp hper 0
  obtain ⟨C₂, hC₂, h2⟩ := abs_iteratedDeriv_fourierHeatTail_le hp hper 2
  have hbd : ∀ t ≥ 0, |tailArea p₀ t| ≤ Real.pi * (C₀ * (C₀ + C₂)) * Real.exp (-6 * t) := by
    intro t ht
    rw [tailArea_apply, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖fourierHeatTail p₀ t θ *
            (fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ)‖ ≤
          C₀ * (C₀ + C₂) * Real.exp (-6 * t) := fun θ _ ↦ by
      have hb0 : |fourierHeatTail p₀ t θ| ≤ C₀ * Real.exp (-3 * t) := by
        simpa only [iteratedDeriv_zero] using h0 t ht θ
      have hb2 : |deriv (deriv (fourierHeatTail p₀ t)) θ| ≤ C₂ * Real.exp (-3 * t) := by
        simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h2 t ht θ
      rw [Real.norm_eq_abs, abs_mul]
      calc |fourierHeatTail p₀ t θ| *
              |fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ|
          ≤ (C₀ * Real.exp (-3 * t)) * (C₀ * Real.exp (-3 * t) + C₂ * Real.exp (-3 * t)) :=
            mul_le_mul hb0 ((abs_add_le _ _).trans (add_le_add hb0 hb2)) (abs_nonneg _)
              (by positivity)
        _ = C₀ * (C₀ + C₂) * (Real.exp (-3 * t) * Real.exp (-3 * t)) := by ring
        _ = C₀ * (C₀ + C₂) * Real.exp (-6 * t) := by rw [← Real.exp_add]; congr 2; ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint
    calc (1 / 2 : ℝ) * |∫ θ in (0 : ℝ)..(2 * Real.pi), _|
        ≤ (1 / 2 : ℝ) * (C₀ * (C₀ + C₂) * Real.exp (-6 * t) * (2 * Real.pi)) := by gcongr
      _ = Real.pi * (C₀ * (C₀ + C₂)) * Real.exp (-6 * t) := by ring
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.pi * (C₀ * (C₀ + C₂)) * Real.exp (-6 * t)) atTop (𝓝 0) :=
    by
      simpa only [Function.comp_def, id_eq, mul_zero] using
        (tendsto_const_nhds (x := Real.pi * (C₀ * (C₀ + C₂)))).mul
          (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))
  exact squeeze_zero_norm' (by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    simpa only [Real.norm_eq_abs] using hbd t ht) hexp0

/-- Mean-value trajectory `a₀(t)` preserving algebraic area along the Fourier-heat flow. -/
noncomputable def areaMeanTraj (γ₀ : ℝ → ℝ²) (t : ℝ) : ℝ :=
  (if 0 ≤ algebraicLength γ₀ unitOuterNormal then (1 : ℝ) else -1) *
    Real.sqrt ((algebraicArea γ₀ - tailArea (legendreSupportFun γ₀) t) / Real.pi)

theorem areaMeanTraj_def (γ₀ : ℝ → ℝ²) :
    areaMeanTraj γ₀ = fun t ↦
      (if 0 ≤ algebraicLength γ₀ unitOuterNormal then (1 : ℝ) else -1) *
        Real.sqrt ((algebraicArea γ₀ - tailArea (legendreSupportFun γ₀) t) / Real.pi) := by rfl

@[simp] theorem areaMeanTraj_apply (γ₀ : ℝ → ℝ²) (t : ℝ) :
    areaMeanTraj γ₀ t =
      (if 0 ≤ algebraicLength γ₀ unitOuterNormal then (1 : ℝ) else -1) *
        Real.sqrt ((algebraicArea γ₀ - tailArea (legendreSupportFun γ₀) t) / Real.pi) := by rfl

/-- Smoothness, initial value, positivity, ODE, and limit of `areaMeanTraj γ₀`. -/
theorem areaMeanTraj_props {γ₀ : ℝ → ℝ²} (hγ₀ : IsClosedUnitLegendreCurve γ₀)
    (hA₀ : 0 < algebraicArea γ₀) :
    ContDiff ℝ ∞ (areaMeanTraj γ₀) ∧
      areaMeanTraj γ₀ 0 = supportMean (legendreSupportFun γ₀) ∧
      (∀ t : ℝ, 0 < (algebraicArea γ₀ - tailArea (legendreSupportFun γ₀) t) / Real.pi) ∧
      (∀ t ≥ 0, HasDerivWithinAt (areaMeanTraj γ₀)
        (areaMeanTraj γ₀ t - areaNonlocalTerm (heatCurve γ₀ (areaMeanTraj γ₀) t) unitOuterNormal)
        (Set.Ici 0) t) ∧
      Tendsto (areaMeanTraj γ₀) atTop
        (𝓝 ((if 0 ≤ algebraicLength γ₀ unitOuterNormal then (1 : ℝ) else -1) *
          Real.sqrt (algebraicArea γ₀ / Real.pi))) := by
  let p₀ := legendreSupportFun γ₀
  let s : ℝ := if 0 ≤ algebraicLength γ₀ unitOuterNormal then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
  have hp0_cd := contDiff_legendreSupportFun hγ₀
  have hp0_per := periodic_legendreSupportFun hγ₀
  have hpos : ∀ t : ℝ, 0 < (algebraicArea γ₀ - tailArea p₀ t) / Real.pi := fun t ↦
    div_pos (by linarith [tailArea_nonpos hp0_cd hp0_per t]) Real.pi_pos
  have hcd : ContDiff ℝ ∞ (areaMeanTraj γ₀) :=
    contDiff_const.mul (((contDiff_const.sub (contDiff_tailArea hp0_cd hp0_per)).div_const
      Real.pi).sqrt fun t ↦ (hpos t).ne')
  have h0 : areaMeanTraj γ₀ 0 = supportMean p₀ := by
    have hA_eq := algebraicArea_eq_pi_mul_sq_supportMean_add_tailArea hγ₀
    have hfrac : (algebraicArea γ₀ - tailArea p₀ 0) / Real.pi = supportMean p₀ ^ 2 := by
      rw [hA_eq]; field_simp [Real.pi_ne_zero]; ring
    have hL_eq : algebraicLength γ₀ unitOuterNormal = 2 * Real.pi * supportMean p₀ :=
      algebraicLength_eq_two_pi_mul_supportMean hγ₀
    have hsign : s * |supportMean p₀| = supportMean p₀ := by
      dsimp only [s]
      split_ifs with hL
      · have hm : 0 ≤ supportMean p₀ := by nlinarith [Real.two_pi_pos, hL_eq]
        rw [one_mul, abs_of_nonneg hm]
      · have hm : supportMean p₀ ≤ 0 := by nlinarith [Real.two_pi_pos, hL_eq]
        rw [abs_of_nonpos hm]; ring
    dsimp only [areaMeanTraj]
    rw [hfrac, Real.sqrt_sq_eq_abs]; exact hsign
  have hd : ∀ t ≥ 0, HasDerivWithinAt (areaMeanTraj γ₀)
      (areaMeanTraj γ₀ t - areaNonlocalTerm (heatCurve γ₀ (areaMeanTraj γ₀) t) unitOuterNormal)
      (Set.Ici 0) t := fun t ht ↦ by
    have hrad := ((hasDerivAt_const t (algebraicArea γ₀)).sub
      (hasDerivAt_tailArea hp0_cd hp0_per ht)).div_const Real.pi
    have hsq := ((Real.hasDerivAt_sqrt (hpos t).ne').comp t hrad).const_mul s
    refine hsq.hasDerivWithinAt.congr_deriv ?_
    have hsqrt_pos : 0 < Real.sqrt ((algebraicArea γ₀ - tailArea p₀ t) / Real.pi) :=
      Real.sqrt_pos.mpr (hpos t)
    have hL_t := algebraicLength_heatCurve hγ₀ (areaMeanTraj γ₀) t
    have hsq_t := integral_sq_legendreCurvatureBeta_heatCurve hγ₀ (areaMeanTraj γ₀) t
    rw [areaNonlocalTerm_def, hL_t, hsq_t]
    have ha_eq : areaMeanTraj γ₀ t = s * Real.sqrt ((algebraicArea γ₀ - tailArea p₀ t) / Real.pi) :=
      rfl
    rw [ha_eq]
    field_simp [hsqrt_pos.ne', Real.pi_ne_zero, hs_ne]
    rw [hs_sq]; ring
  have htend : Tendsto (areaMeanTraj γ₀) atTop
      (𝓝 (s * Real.sqrt (algebraicArea γ₀ / Real.pi))) := by
    have h1 : Tendsto (fun t ↦ (algebraicArea γ₀ - tailArea p₀ t) / Real.pi) atTop
        (𝓝 (algebraicArea γ₀ / Real.pi)) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds.sub (tendsto_tailArea_zero hp0_cd hp0_per)).div_const Real.pi)
    exact tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp h1)
  exact ⟨hcd, h0, hpos, hd, htend⟩

/-- Global existence and `C^∞` convergence of the area-preserving unit-`ℓ` flow `\eqref{jh2}`
for any closed unit-`ℓ` Legendre curve with positive algebraic area. -/
theorem exists_isAreaPreservingUnitFlow {γ₀ : ℝ → ℝ²}
    (hγ₀ : IsClosedUnitLegendreCurve γ₀) (hA₀ : 0 < algebraicArea γ₀) :
    ∃ γu νu : ℝ → ℝ → ℝ²,
      IsAreaPreservingUnitFlow γ₀ γu νu ∧
        ContDiff ℝ ∞ (Function.uncurry γu) ∧
        (∀ t, Function.Periodic (γu t) (2 * Real.pi)) ∧
        (∀ t ≥ 0, algebraicArea (γu t) = algebraicArea γ₀) ∧
        TendstoInCInfty γu (fun θ ↦ steinerPoint γ₀ +
          ((if 0 ≤ algebraicLength γ₀ unitOuterNormal then 1 else -1) *
            Real.sqrt (algebraicArea γ₀ / Real.pi)) • unitOuterNormal θ) := by
  let a₀ := areaMeanTraj γ₀
  let γu := heatCurve γ₀ a₀
  obtain ⟨ha₀_cd, ha₀0, hpos, ha₀_deriv, ha₀_tend⟩ := areaMeanTraj_props hγ₀ hA₀
  let lam : ℝ → ℝ := fun t ↦ areaNonlocalTerm (γu t) unitOuterNormal
  have hlam_cd : ContDiff ℝ ∞ lam := by
    have hp0_cd := contDiff_legendreSupportFun hγ₀
    have hp0_per := periodic_legendreSupportFun hγ₀
    have hq_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
        (fourierHeatTail (legendreSupportFun γ₀) p.1 p.2 +
          deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) p.1)) p.2) ^ 2) :=
      ((contDiff_fourierHeatTail hp0_cd hp0_per).add
        (contDiff_uncurry_deriv (contDiff_uncurry_deriv
          (contDiff_fourierHeatTail hp0_cd hp0_per)))).pow 2
    have hlam_eq : lam = fun t ↦ (2 * Real.pi * a₀ t)⁻¹ *
        (2 * Real.pi * a₀ t ^ 2 + ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (fourierHeatTail (legendreSupportFun γ₀) t θ +
            deriv (deriv (fourierHeatTail (legendreSupportFun γ₀) t)) θ) ^ 2) := funext fun t ↦ by
      dsimp only [lam, γu]
      rw [areaNonlocalTerm_def, algebraicLength_heatCurve hγ₀ a₀ t,
        integral_sq_legendreCurvatureBeta_heatCurve hγ₀ a₀ t]
    rw [hlam_eq]
    have ha_ne : ∀ t, 2 * Real.pi * a₀ t ≠ 0 := fun t ↦ by
      refine mul_ne_zero Real.two_pi_pos.ne' ?_
      dsimp only [a₀, areaMeanTraj]
      exact mul_ne_zero (by split_ifs <;> norm_num) (Real.sqrt_pos.mpr (hpos t)).ne'
    exact ((contDiff_const.mul ha₀_cd).inv ha_ne).mul
      ((contDiff_const.mul (ha₀_cd.pow 2)).add
        (hq_cd.parametric_intervalIntegral (a := 0) (b := 2 * Real.pi)))
  have hnl := isNonlocalUnitFlow_heatCurve hγ₀ ha₀_cd.contDiffOn ha₀0 hlam_cd.contDiffOn ha₀_deriv
  have hAP : IsAreaPreservingUnitFlow γ₀ γu (fun _ ↦ unitOuterNormal) := by
    rw [isAreaPreservingUnitFlow_iff]
    exact (isNonlocalUnitFlow_iff.mp hnl).2
  have harea : ∀ t ≥ 0, algebraicArea (γu t) = algebraicArea γ₀ := fun t _ ↦ by
    rw [algebraicArea_heatCurve hγ₀ a₀ t]
    have hs_sq : (if 0 ≤ algebraicLength γ₀ unitOuterNormal then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    dsimp only [a₀, areaMeanTraj]
    rw [mul_pow, hs_sq, one_mul, Real.sq_sqrt (hpos t).le]
    field_simp [Real.pi_ne_zero]; ring
  exact ⟨γu, fun _ ↦ unitOuterNormal, hAP, contDiff_heatCurve hγ₀ ha₀_cd, periodic_heatCurve γ₀ a₀,
    harea, tendstoInCInfty_heatCurve hγ₀ ha₀_tend⟩

end Papers.arxiv_2404_11872
