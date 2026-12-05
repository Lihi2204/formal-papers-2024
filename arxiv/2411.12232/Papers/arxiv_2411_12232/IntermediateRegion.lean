module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v1), https://arxiv.org/abs/2411.12232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Subcritical Intermediate Region (`arXiv:2411.12232v1`)

This module formalizes under standard Lean axioms the subcritical intermediate asymptotic
region (`c = 2 - δ`, `0 < δ ≪ 1`, `z - z₀ = O(δ^{-1/2})`) of the acid-mediated cancer invasion
traveling-wave problem studied by Chen and Dallaston (`arXiv:2411.12232v1`).

We formalize both the exact spiral ODE `(2 - δ) U_M' + U_M'' + U_M = 0` (`IsIntermediateLinearSol`
and `exactIntermediateProfile`) and the leading-order matched profile
`intermediateProfile A₀ z₀ δ z = A₀ δ^{-1/2} e^{-(z - z₀)} sin(δ^{1/2} (z - z₀))`, proving:
- general-solution classification on `0 < δ < 4` via `PaperLib.Analysis.ODE.LinearScalar`,
- exact initial-value matching (`U_M(z₀) = 0`, `U_M'(z₀) = A₀`),
- outer-matching limits as `δ → 0⁺`,
- intermediate-scale asymptotic equivalence (`z = z₀ + η δ^{-1/2}`),
- positivity on `(z₀, z₀ + π δ^{-1/2})` and exact least-zero theorem (`IsLeast`),
- convergence of the exact first zero to `z₀ + π δ^{-1/2}`, and
- the inner-matching limit `-A₀ ξ e^{-ξ}` near `z = z₀ + π δ^{-1/2} + ξ`.

## Main declarations

* `Papers.arxiv_2411_12232.IsIntermediateLinearSol`: subcritical linear ODE
  `(2 - δ) U_M' + U_M'' + U_M = 0`.
* `Papers.arxiv_2411_12232.isIntermediateLinearSol_iff_exists_cos_sin`: complete `iff`
  general-solution classification for `0 < δ < 4`.
* `Papers.arxiv_2411_12232.exactIntermediateProfile`: exact spiral IVP solution with
  `U_M(z₀) = 0` and `U_M'(z₀) = A₀`.
* `Papers.arxiv_2411_12232.intermediateProfile`: leading-order intermediate asymptotic profile
  `A₀ δ^{-1/2} e^{-(z - z₀)} sin(δ^{1/2} (z - z₀))`.
* `Papers.arxiv_2411_12232.tendsto_intermediateProfile_nhdsGT_zero`,
  `Papers.arxiv_2411_12232.tendsto_exactIntermediateProfile_nhdsGT_zero`,
  `Papers.arxiv_2411_12232.tendsto_rescaled_diff_intermediateProfile`,
  `Papers.arxiv_2411_12232.tendsto_ratio_exact_intermediateProfile`: outer-matching and
  intermediate-scale asymptotic equivalences as `δ → 0⁺`.
* `Papers.arxiv_2411_12232.isLeast_intermediateProfile_zero_gt`,
  `Papers.arxiv_2411_12232.isLeast_exactIntermediateProfile_zero_gt_and_diff_tendsto`: least-zero
  characterization past `z₀` and convergence of the exact first zero.
* `Papers.arxiv_2411_12232.intermediateProfile_at_firstZero_add`,
  `Papers.arxiv_2411_12232.tendsto_exp_mul_intermediateProfile_firstZero_add`: inner-matching
  expansion near `z = z₀ + π δ^{-1/2} + ξ`.

## Source correspondence

* Subcritical intermediate region (`article.tex`, lines 393--405):
  `IsIntermediateLinearSol`, `isIntermediateLinearSol_iff_exists_cos_sin`,
  `exactIntermediateProfile`, `intermediateProfile`, `tendsto_intermediateProfile_nhdsGT_zero`,
  `tendsto_exactIntermediateProfile_nhdsGT_zero`, `tendsto_rescaled_diff_intermediateProfile`,
  `isLeast_intermediateProfile_zero_gt`,
  `isLeast_exactIntermediateProfile_zero_gt_and_diff_tendsto`.
* Intermediate-to-inner matching limit (`article.tex`, lines 460--463):
  `intermediateProfile_at_firstZero_add`, `tendsto_exp_mul_intermediateProfile_firstZero_add`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_12232

open Set Filter
open scoped Topology

/-! ### Subcritical Intermediate Region (`\eqref{eq:UMAsymptoticBehaviour}`) -/

/-- Subcritical linear Fisher--KPP ODE `(2 - δ) U_M'(z) + U_M''(z) + U_M(z) = 0` governing the
intermediate region (`0 < δ ≪ 1`). -/
def IsIntermediateLinearSol (δ : ℝ) (U_M : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U_M ∧ ∀ z, (2 - δ) * deriv U_M z + deriv (deriv U_M) z + U_M z = 0

theorem isIntermediateLinearSol_def (δ : ℝ) (U_M : ℝ → ℝ) :
    IsIntermediateLinearSol δ U_M =
      (ContDiff ℝ 2 U_M ∧ ∀ z, (2 - δ) * deriv U_M z + deriv (deriv U_M) z + U_M z = 0) := by rfl

@[simp, grind =]
theorem isIntermediateLinearSol_iff (δ : ℝ) (U_M : ℝ → ℝ) :
    IsIntermediateLinearSol δ U_M ↔
      ContDiff ℝ 2 U_M ∧ ∀ z, (2 - δ) * deriv U_M z + deriv (deriv U_M) z + U_M z = 0 := by rfl

/-- Bridge identifying `IsIntermediateLinearSol δ` with `ODE.IsSecondOrderLinearSol`. -/
theorem isIntermediateLinearSol_iff_secondOrderLinearSol (δ : ℝ) (U_M : ℝ → ℝ) :
    IsIntermediateLinearSol δ U_M ↔
      ODE.IsSecondOrderLinearSol (fun _ ↦ 1) (fun _ ↦ 2 - δ) (fun _ ↦ 1) 0 U_M := by
  rw [isIntermediateLinearSol_iff, ODE.isSecondOrderLinearSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun z ↦ ?_
  simp only [ODE.secondOrderLinearOp_apply, Pi.zero_apply, iteratedDeriv_succ, iteratedDeriv_zero]
  constructor <;> intro h <;> linarith

/-- Complete `iff` general-solution classification of `(2 - δ) U_M' + U_M'' + U_M = 0` in the
subcritical spiral regime `0 < δ < 4`. -/
theorem isIntermediateLinearSol_iff_exists_cos_sin {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 4)
    (U_M : ℝ → ℝ) :
    IsIntermediateLinearSol δ U_M ↔
      ∃ c₁ c₂ : ℝ, ∀ z : ℝ,
        U_M z = Real.exp (-(1 - δ / 2) * z) *
          (c₁ * Real.cos (Real.sqrt (δ - δ ^ 2 / 4) * z) +
            c₂ * Real.sin (Real.sqrt (δ - δ ^ 2 / 4) * z)) := by
  set α : ℝ := -(1 - δ / 2)
  set ω : ℝ := Real.sqrt (δ - δ ^ 2 / 4)
  have hdisc_pos : 0 < δ - δ ^ 2 / 4 := by nlinarith
  have hω_ne : ω ≠ 0 := (Real.sqrt_pos.mpr hdisc_pos).ne'
  have hf₁ : (fun _ : ℝ ↦ 2 - δ) = fun _ : ℝ ↦ -(2 * α) := funext fun _ ↦ by dsimp only [α]; ring
  have hf₀ : (fun _ : ℝ ↦ (1 : ℝ)) = fun _ : ℝ ↦ α ^ 2 + ω ^ 2 := funext fun _ ↦ by
    dsimp only [α, ω]; rw [Real.sq_sqrt hdisc_pos.le]; ring
  have hiff := ODE.isSecondOrderLinearSol_const_complexRoots_iff α hω_ne U_M
  rw [← hf₁, ← hf₀] at hiff
  exact (isIntermediateLinearSol_iff_secondOrderLinearSol δ U_M).trans hiff

/-- Exact solution of `(2 - δ) U_M' + U_M'' + U_M = 0` (`0 < δ < 4`) with `U_M(z₀) = 0` and
`U_M'(z₀) = A₀`. -/
def exactIntermediateProfile (A₀ z₀ δ z : ℝ) : ℝ :=
  A₀ / Real.sqrt (δ - δ ^ 2 / 4) *
    Real.exp (-(1 - δ / 2) * (z - z₀)) *
    Real.sin (Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀))

theorem exactIntermediateProfile_def (A₀ z₀ δ z : ℝ) :
    exactIntermediateProfile A₀ z₀ δ z =
      A₀ / Real.sqrt (δ - δ ^ 2 / 4) *
        Real.exp (-(1 - δ / 2) * (z - z₀)) *
        Real.sin (Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀)) := by rfl

/-- Leading-order intermediate asymptotic profile `\eqref{eq:UMAsymptoticBehaviour}`:
`U_M(z) = A₀ δ^{-1/2} e^{-(z - z₀)} sin(δ^{1/2} (z - z₀))`. -/
def intermediateProfile (A₀ z₀ δ z : ℝ) : ℝ :=
  A₀ * δ ^ (-(1 / 2 : ℝ)) * Real.exp (-(z - z₀)) * Real.sin (Real.sqrt δ * (z - z₀))

theorem intermediateProfile_def (A₀ z₀ δ z : ℝ) :
    intermediateProfile A₀ z₀ δ z =
      A₀ * δ ^ (-(1 / 2 : ℝ)) * Real.exp (-(z - z₀)) * Real.sin (Real.sqrt δ * (z - z₀)) := by rfl

/-- Equivalence between `δ ^ (-(1 / 2 : ℝ))` and `(Real.sqrt δ)⁻¹` for `0 < δ`. -/
private lemma rpow_neg_half_eq_inv_sqrt {δ : ℝ} (hδ : 0 < δ) :
    δ ^ (-(1 / 2 : ℝ)) = (Real.sqrt δ)⁻¹ := by
  rw [Real.rpow_neg hδ.le, ← Real.sqrt_eq_rpow]

/-- Rewriting `intermediateProfile` with `A₀ / √δ` when `0 < δ`. -/
theorem intermediateProfile_eq_div_sqrt (A₀ z₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    intermediateProfile A₀ z₀ δ z =
      A₀ / Real.sqrt δ * Real.exp (-(z - z₀)) * Real.sin (Real.sqrt δ * (z - z₀)) := by
  rw [intermediateProfile_def, rpow_neg_half_eq_inv_sqrt hδ, div_eq_mul_inv]

@[simp, grind =]
theorem exactIntermediateProfile_at_z0 (A₀ z₀ δ : ℝ) :
    exactIntermediateProfile A₀ z₀ δ z₀ = 0 := by simp [exactIntermediateProfile_def]

@[simp, grind =]
theorem intermediateProfile_at_z0 (A₀ z₀ δ : ℝ) :
    intermediateProfile A₀ z₀ δ z₀ = 0 := by simp [intermediateProfile_def]

/-- For `0 < δ < 4`, `exactIntermediateProfile A₀ z₀ δ` solves `IsIntermediateLinearSol δ`
with `U_M(z₀) = 0` and `deriv U_M z₀ = A₀`. -/
theorem isIntermediateLinearSol_exactIntermediateProfile (A₀ z₀ : ℝ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ4 : δ < 4) :
    IsIntermediateLinearSol δ (exactIntermediateProfile A₀ z₀ δ) ∧
      exactIntermediateProfile A₀ z₀ δ z₀ = 0 ∧
      deriv (exactIntermediateProfile A₀ z₀ δ) z₀ = A₀ := by
  set α : ℝ := -(1 - δ / 2)
  set ω : ℝ := Real.sqrt (δ - δ ^ 2 / 4)
  have hdisc_pos : 0 < δ - δ ^ 2 / 4 := by nlinarith
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hdisc_pos
  have hsol : IsIntermediateLinearSol δ (exactIntermediateProfile A₀ z₀ δ) := by
    rw [isIntermediateLinearSol_iff_exists_cos_sin hδ0 hδ4]
    refine ⟨-(A₀ / ω * Real.exp (-α * z₀) * Real.sin (ω * z₀)),
      A₀ / ω * Real.exp (-α * z₀) * Real.cos (ω * z₀), fun z ↦ ?_⟩
    rw [exactIntermediateProfile_def]
    change A₀ / ω * Real.exp (α * (z - z₀)) * Real.sin (ω * (z - z₀)) = _
    have hexp : Real.exp (α * (z - z₀)) = Real.exp (α * z) * Real.exp (-α * z₀) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsin : Real.sin (ω * (z - z₀)) =
        Real.sin (ω * z) * Real.cos (ω * z₀) - Real.cos (ω * z) * Real.sin (ω * z₀) := by
      rw [show ω * (z - z₀) = ω * z - ω * z₀ by ring, Real.sin_sub]
    rw [hexp, hsin]; ring
  have hderiv_z0 : deriv (exactIntermediateProfile A₀ z₀ δ) z₀ = A₀ := by
    have hexp_d : HasDerivAt (fun z ↦ A₀ / ω * Real.exp (α * (z - z₀)))
        (A₀ / ω * (Real.exp (α * (z₀ - z₀)) * (α * 1))) z₀ :=
      ((((hasDerivAt_id' z₀).sub_const z₀).const_mul α).exp).const_mul (A₀ / ω)
    have hsin_d : HasDerivAt (fun z ↦ Real.sin (ω * (z - z₀)))
        (Real.cos (ω * (z₀ - z₀)) * (ω * 1)) z₀ :=
      (((hasDerivAt_id' z₀).sub_const z₀).const_mul ω).sin
    have hprod : HasDerivAt (exactIntermediateProfile A₀ z₀ δ) A₀ z₀ := by
      change HasDerivAt
        (fun z ↦ A₀ / ω * Real.exp (α * (z - z₀)) * Real.sin (ω * (z - z₀))) A₀ z₀
      refine (hexp_d.fun_mul hsin_d).congr_deriv ?_
      simp only [sub_self, mul_zero, mul_one, Real.sin_zero, Real.cos_zero, Real.exp_zero,
        one_mul, zero_add]
      exact div_mul_cancel₀ A₀ hω_pos.ne'
    exact hprod.deriv
  exact ⟨hsol, exactIntermediateProfile_at_z0 A₀ z₀ δ, hderiv_z0⟩

private def sincAux (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin x / x

private lemma sin_div_eq_mul_sincAux {ω : ℝ} (hω : ω ≠ 0) (u : ℝ) :
    Real.sin (ω * u) / ω = u * sincAux (ω * u) := by
  by_cases hu : u = 0
  · subst hu; simp [sincAux]
  · simp only [sincAux, mul_ne_zero hω hu, ↓reduceIte]; field_simp [hω, hu]

private lemma tendsto_sincAux_zero : Tendsto sincAux (𝓝 0) (𝓝 1) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
  rw [Real.cos_zero] at hslope
  have hpunct : Tendsto sincAux (𝓝[≠] 0) (𝓝 1) :=
    hslope.congr' <| eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun x hx ↦ by
      have hx' : x ≠ 0 := mem_compl_singleton_iff.mp hx
      simp [slope_def_field, sincAux, hx']
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hev := eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hpunct) ε hε)
  refine hev.mono fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; simpa [sincAux] using hε
  · exact hx (mem_compl_singleton_iff.mpr hx0)

private lemma tendsto_nhdsGT_zero_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
  (hg.tendsto 0).mono_left nhdsWithin_le_nhds

/-- **Outer-matching limit of `intermediateProfile` (`article.tex`, line 402)**: for every fixed
`z : ℝ`, as `δ → 0⁺`, `intermediateProfile A₀ z₀ δ z` converges to the leading-order outer tail
`A₀ * (z - z₀) * exp (-(z - z₀))`. -/
theorem tendsto_intermediateProfile_nhdsGT_zero (A₀ z₀ z : ℝ) :
    Tendsto (fun δ ↦ intermediateProfile A₀ z₀ δ z) (𝓝[>] 0)
      (𝓝 (A₀ * (z - z₀) * Real.exp (-(z - z₀)))) := by
  have hsqrt : Tendsto (fun δ : ℝ ↦ Real.sqrt δ * (z - z₀)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_nhdsGT_zero_of_continuous Real.continuous_sqrt
    rw [Real.sqrt_zero] at h0
    simpa only [zero_mul] using h0.mul_const (z - z₀)
  have hsinc : Tendsto (fun δ : ℝ ↦ sincAux (Real.sqrt δ * (z - z₀))) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sincAux_zero.comp hsqrt
  have hlim : Tendsto
      (fun δ : ℝ ↦ A₀ * Real.exp (-(z - z₀)) * ((z - z₀) * sincAux (Real.sqrt δ * (z - z₀))))
      (𝓝[>] 0) (𝓝 (A₀ * (z - z₀) * Real.exp (-(z - z₀)))) := by
    convert ((hsinc.const_mul (z - z₀)).const_mul (A₀ * Real.exp (-(z - z₀)))) using 2; ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ_pos : 0 < δ := hδ
  rw [intermediateProfile_eq_div_sqrt A₀ z₀ hδ_pos z]
  have hs := sin_div_eq_mul_sincAux (Real.sqrt_pos.mpr hδ_pos).ne' (z - z₀)
  calc A₀ * Real.exp (-(z - z₀)) * ((z - z₀) * sincAux (Real.sqrt δ * (z - z₀)))
      = A₀ * Real.exp (-(z - z₀)) * (Real.sin (Real.sqrt δ * (z - z₀)) / Real.sqrt δ) := by rw [hs]
    _ = A₀ / Real.sqrt δ * Real.exp (-(z - z₀)) * Real.sin (Real.sqrt δ * (z - z₀)) := by ring

/-- **Outer-matching limit of `exactIntermediateProfile` (`article.tex`, line 402)**: for every
fixed `z : ℝ`, as `δ → 0⁺`, `exactIntermediateProfile A₀ z₀ δ z` also converges to the
leading-order outer tail `A₀ * (z - z₀) * exp (-(z - z₀))`. -/
theorem tendsto_exactIntermediateProfile_nhdsGT_zero (A₀ z₀ z : ℝ) :
    Tendsto (fun δ ↦ exactIntermediateProfile A₀ z₀ δ z) (𝓝[>] 0)
      (𝓝 (A₀ * (z - z₀) * Real.exp (-(z - z₀)))) := by
  have hω : Tendsto (fun δ : ℝ ↦ Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun δ : ℝ ↦ Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀)) :=
      (Real.continuous_sqrt.comp (continuous_id.sub ((continuous_id.pow 2).div_const 4))).mul
        continuous_const
    simpa using tendsto_nhdsGT_zero_of_continuous hc
  have hsinc : Tendsto
      (fun δ : ℝ ↦ sincAux (Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀))) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sincAux_zero.comp hω
  have hexp : Tendsto (fun δ : ℝ ↦ Real.exp (-(1 - δ / 2) * (z - z₀))) (𝓝[>] 0)
      (𝓝 (Real.exp (-(z - z₀)))) := by
    have hc : Continuous (fun δ : ℝ ↦ Real.exp (-(1 - δ / 2) * (z - z₀))) :=
      Real.continuous_exp.comp
        ((continuous_const.sub (continuous_id.div_const 2)).neg.mul continuous_const)
    simpa using tendsto_nhdsGT_zero_of_continuous hc
  have hlim : Tendsto
      (fun δ : ℝ ↦ A₀ * Real.exp (-(1 - δ / 2) * (z - z₀)) *
        ((z - z₀) * sincAux (Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀))))
      (𝓝[>] 0) (𝓝 (A₀ * (z - z₀) * Real.exp (-(z - z₀)))) := by
    convert ((hexp.const_mul A₀).mul (hsinc.const_mul (z - z₀))) using 2; ring
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 4)] with δ hδ
  have hdisc_pos : 0 < δ - δ ^ 2 / 4 := by nlinarith [hδ.1, hδ.2]
  rw [exactIntermediateProfile_def]
  have hs := sin_div_eq_mul_sincAux (Real.sqrt_pos.mpr hdisc_pos).ne' (z - z₀)
  calc A₀ * Real.exp (-(1 - δ / 2) * (z - z₀)) *
        ((z - z₀) * sincAux (Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀)))
      = A₀ * Real.exp (-(1 - δ / 2) * (z - z₀)) *
          (Real.sin (Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀)) / Real.sqrt (δ - δ ^ 2 / 4)) := by
        rw [hs]
    _ = A₀ / Real.sqrt (δ - δ ^ 2 / 4) * Real.exp (-(1 - δ / 2) * (z - z₀)) *
          Real.sin (Real.sqrt (δ - δ ^ 2 / 4) * (z - z₀)) := by ring

/-- **Intermediate-scale asymptotic equivalence (`article.tex`, line 402)**: on the intermediate
spatial scale `z = z₀ + η / √δ` (`z - z₀ = O(δ^{-1/2})`), the rescaled difference
`e^{z - z₀} √δ (exactIntermediateProfile - intermediateProfile)` converges to `0` as `δ → 0⁺` for
every `η : ℝ`. -/
theorem tendsto_rescaled_diff_intermediateProfile (A₀ z₀ η : ℝ) :
    Tendsto
      (fun δ ↦ Real.exp (η / Real.sqrt δ) * Real.sqrt δ *
        (exactIntermediateProfile A₀ z₀ δ (z₀ + η / Real.sqrt δ) -
          intermediateProfile A₀ z₀ δ (z₀ + η / Real.sqrt δ)))
      (𝓝[>] 0) (𝓝 0) := by
  have hc_at : ContinuousAt
      (fun δ : ℝ ↦ A₀ / Real.sqrt (1 - δ / 4) * Real.exp (η * Real.sqrt δ / 2) *
        Real.sin (η * Real.sqrt (1 - δ / 4)) - A₀ * Real.sin η) 0 := by
    have hq : ContinuousAt (fun δ : ℝ ↦ Real.sqrt (1 - δ / 4)) 0 :=
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.div_const 4))).continuousAt
    have he : ContinuousAt (fun δ : ℝ ↦ Real.exp (η * Real.sqrt δ / 2)) 0 :=
      (Real.continuous_exp.comp
        ((continuous_const.mul Real.continuous_sqrt).div_const 2)).continuousAt
    have hs : ContinuousAt (fun δ : ℝ ↦ Real.sin (η * Real.sqrt (1 - δ / 4))) 0 :=
      (Real.continuous_sin.comp
        (continuous_const.mul
          (Real.continuous_sqrt.comp
            (continuous_const.sub (continuous_id.div_const 4))))).continuousAt
    exact (((continuousAt_const.div hq (by norm_num)).mul he).mul hs).sub continuousAt_const
  have hlim : Tendsto
      (fun δ : ℝ ↦ A₀ / Real.sqrt (1 - δ / 4) * Real.exp (η * Real.sqrt δ / 2) *
        Real.sin (η * Real.sqrt (1 - δ / 4)) - A₀ * Real.sin η)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hc_at.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 4)] with δ hδ
  have hδ_pos : 0 < δ := hδ.1
  have hsq_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
  have hq_ne : Real.sqrt (1 - δ / 4) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hδ.2])).ne'
  have hω_split : Real.sqrt (δ - δ ^ 2 / 4) = Real.sqrt δ * Real.sqrt (1 - δ / 4) := by
    rw [show δ - δ ^ 2 / 4 = δ * (1 - δ / 4) by ring, Real.sqrt_mul hδ_pos.le]
  have hexp1 : Real.exp (η / Real.sqrt δ) * Real.exp (-(η / Real.sqrt δ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp (η / Real.sqrt δ) * Real.exp (-(1 - δ / 2) * (η / Real.sqrt δ)) =
      Real.exp (η * Real.sqrt δ / 2) := by
    rw [← Real.exp_add]; congr 1
    have hd : δ / Real.sqrt δ = Real.sqrt δ :=
      (div_eq_iff hsq_ne).mpr (Real.mul_self_sqrt hδ_pos.le).symm
    calc η / Real.sqrt δ + -(1 - δ / 2) * (η / Real.sqrt δ)
        = η * (δ / Real.sqrt δ) / 2 := by ring
      _ = η * Real.sqrt δ / 2 := by rw [hd]
  rw [exactIntermediateProfile_def, intermediateProfile_eq_div_sqrt A₀ z₀ hδ_pos,
    add_sub_cancel_left, hω_split, mul_div_cancel₀ η hsq_ne,
    show Real.sqrt δ * Real.sqrt (1 - δ / 4) * (η / Real.sqrt δ) =
      η * Real.sqrt (1 - δ / 4) by field_simp [hsq_ne]]
  have hdiv_canc : A₀ * Real.sqrt δ / (Real.sqrt δ * Real.sqrt (1 - δ / 4)) =
      A₀ / Real.sqrt (1 - δ / 4) := by field_simp [hsq_ne, hq_ne]
  have ht1 : Real.exp (η / Real.sqrt δ) * Real.sqrt δ *
      (A₀ / (Real.sqrt δ * Real.sqrt (1 - δ / 4)) *
        Real.exp (-(1 - δ / 2) * (η / Real.sqrt δ)) *
        Real.sin (η * Real.sqrt (1 - δ / 4))) =
      A₀ / Real.sqrt (1 - δ / 4) * Real.exp (η * Real.sqrt δ / 2) *
        Real.sin (η * Real.sqrt (1 - δ / 4)) := by
    calc Real.exp (η / Real.sqrt δ) * Real.sqrt δ *
          (A₀ / (Real.sqrt δ * Real.sqrt (1 - δ / 4)) *
            Real.exp (-(1 - δ / 2) * (η / Real.sqrt δ)) *
            Real.sin (η * Real.sqrt (1 - δ / 4)))
        = (A₀ * Real.sqrt δ / (Real.sqrt δ * Real.sqrt (1 - δ / 4))) *
            (Real.exp (η / Real.sqrt δ) * Real.exp (-(1 - δ / 2) * (η / Real.sqrt δ))) *
            Real.sin (η * Real.sqrt (1 - δ / 4)) := by ring
      _ = A₀ / Real.sqrt (1 - δ / 4) * Real.exp (η * Real.sqrt δ / 2) *
            Real.sin (η * Real.sqrt (1 - δ / 4)) := by rw [hdiv_canc, hexp2]
  have ht2 : Real.exp (η / Real.sqrt δ) * Real.sqrt δ *
      (A₀ / Real.sqrt δ * Real.exp (-(η / Real.sqrt δ)) * Real.sin η) = A₀ * Real.sin η := by
    calc Real.exp (η / Real.sqrt δ) * Real.sqrt δ *
          (A₀ / Real.sqrt δ * Real.exp (-(η / Real.sqrt δ)) * Real.sin η)
        = (A₀ / Real.sqrt δ * Real.sqrt δ) *
            (Real.exp (η / Real.sqrt δ) * Real.exp (-(η / Real.sqrt δ))) * Real.sin η := by ring
      _ = A₀ * Real.sin η := by rw [div_mul_cancel₀ A₀ hsq_ne, hexp1, mul_one]
  rw [mul_sub, ht1, ht2]

/-- Relative ratio equivalence on the intermediate region: for `A₀ ≠ 0` and `sin η ≠ 0`
(in particular for all `η ∈ (0, π)`), `exactIntermediateProfile / intermediateProfile → 1` at
`z = z₀ + η / √δ` as `δ → 0⁺`. -/
theorem tendsto_ratio_exact_intermediateProfile {A₀ : ℝ} (hA₀ : A₀ ≠ 0) (z₀ : ℝ) {η : ℝ}
    (hη : Real.sin η ≠ 0) :
    Tendsto
      (fun δ ↦ exactIntermediateProfile A₀ z₀ δ (z₀ + η / Real.sqrt δ) /
        intermediateProfile A₀ z₀ δ (z₀ + η / Real.sqrt δ))
      (𝓝[>] 0) (𝓝 1) := by
  have hdiff := tendsto_rescaled_diff_intermediateProfile A₀ z₀ η
  have hne : A₀ * Real.sin η ≠ 0 := mul_ne_zero hA₀ hη
  have hq : Tendsto
      (fun δ ↦ 1 + (Real.exp (η / Real.sqrt δ) * Real.sqrt δ *
        (exactIntermediateProfile A₀ z₀ δ (z₀ + η / Real.sqrt δ) -
          intermediateProfile A₀ z₀ δ (z₀ + η / Real.sqrt δ))) / (A₀ * Real.sin η))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [zero_div, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hdiff.div_const (A₀ * Real.sin η))
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ_pos : 0 < δ := hδ
  have hsq_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
  have hexp_ne : Real.exp (η / Real.sqrt δ) ≠ 0 := Real.exp_ne_zero _
  set ex := exactIntermediateProfile A₀ z₀ δ (z₀ + η / Real.sqrt δ)
  set im := intermediateProfile A₀ z₀ δ (z₀ + η / Real.sqrt δ)
  have him : Real.exp (η / Real.sqrt δ) * Real.sqrt δ * im = A₀ * Real.sin η := by
    dsimp only [im]
    rw [intermediateProfile_eq_div_sqrt A₀ z₀ hδ_pos, add_sub_cancel_left,
      mul_div_cancel₀ η hsq_ne]
    have hexp1 : Real.exp (η / Real.sqrt δ) * Real.exp (-(η / Real.sqrt δ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc Real.exp (η / Real.sqrt δ) * Real.sqrt δ *
          (A₀ / Real.sqrt δ * Real.exp (-(η / Real.sqrt δ)) * Real.sin η)
        = (A₀ / Real.sqrt δ * Real.sqrt δ) *
            (Real.exp (η / Real.sqrt δ) * Real.exp (-(η / Real.sqrt δ))) * Real.sin η := by ring
      _ = A₀ * Real.sin η := by rw [div_mul_cancel₀ A₀ hsq_ne, hexp1, mul_one]
  have him_ne : im ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at him; exact hne him.symm
  rw [← him]
  field_simp [him_ne, hsq_ne, hexp_ne]
  ring

/-- Strict positivity of `intermediateProfile A₀ z₀ δ` on `(z₀, z₀ + π / √δ)` when `A₀ > 0` and
`δ > 0`. -/
theorem intermediateProfile_pos_on_Ioo {A₀ : ℝ} (hA₀ : 0 < A₀) (z₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {z : ℝ} (hz : z ∈ Ioo z₀ (z₀ + Real.pi / Real.sqrt δ)) :
    0 < intermediateProfile A₀ z₀ δ z := by
  have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have harg_pos : 0 < Real.sqrt δ * (z - z₀) := mul_pos hsq_pos (sub_pos.mpr hz.1)
  have harg_lt : Real.sqrt δ * (z - z₀) < Real.pi :=
    (lt_div_iff₀' hsq_pos).mp (by linarith [hz.2] : z - z₀ < Real.pi / Real.sqrt δ)
  rw [intermediateProfile_eq_div_sqrt A₀ z₀ hδ z]
  exact mul_pos (mul_pos (div_pos hA₀ hsq_pos) (Real.exp_pos _))
    (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)

/-- `intermediateProfile A₀ z₀ δ` vanishes at `z = z₀ + π / √δ` for `δ > 0`. -/
theorem intermediateProfile_at_firstZero (A₀ z₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    intermediateProfile A₀ z₀ δ (z₀ + Real.pi / Real.sqrt δ) = 0 := by
  rw [intermediateProfile_def, add_sub_cancel_left,
    mul_div_cancel₀ Real.pi (Real.sqrt_pos.mpr hδ).ne', Real.sin_pi, mul_zero]

/-- **First zero past `z₀` (`article.tex`, line 404)**: for `A₀ > 0` and `δ > 0`,
`z₀ + π / √δ` is the least `z > z₀` at which `intermediateProfile A₀ z₀ δ z = 0`. -/
theorem isLeast_intermediateProfile_zero_gt {A₀ : ℝ} (hA₀ : 0 < A₀) (z₀ : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    IsLeast {z : ℝ | z₀ < z ∧ intermediateProfile A₀ z₀ δ z = 0}
      (z₀ + Real.pi / Real.sqrt δ) := by
  have hshift_pos : 0 < Real.pi / Real.sqrt δ := div_pos Real.pi_pos (Real.sqrt_pos.mpr hδ)
  refine ⟨⟨by linarith, intermediateProfile_at_firstZero A₀ z₀ hδ⟩, fun z ⟨hz_gt, hz_zero⟩ ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact (intermediateProfile_pos_on_Ioo hA₀ z₀ hδ ⟨hz_gt, hlt⟩).ne' hz_zero

/-- First zero past `z₀` of `exactIntermediateProfile` (`0 < δ < 4`, `A₀ > 0`) at
`z₀ + π / √(δ - δ² / 4)`, and proof that the shift between the exact and leading first zeros
vanishes as `O(√δ) → 0` as `δ → 0⁺`. -/
theorem isLeast_exactIntermediateProfile_zero_gt_and_diff_tendsto {A₀ : ℝ} (hA₀ : 0 < A₀)
    (z₀ : ℝ) :
    (∀ {δ : ℝ}, 0 < δ → δ < 4 →
      IsLeast {z : ℝ | z₀ < z ∧ exactIntermediateProfile A₀ z₀ δ z = 0}
        (z₀ + Real.pi / Real.sqrt (δ - δ ^ 2 / 4))) ∧
    Tendsto
      (fun δ : ℝ ↦ (z₀ + Real.pi / Real.sqrt (δ - δ ^ 2 / 4)) - (z₀ + Real.pi / Real.sqrt δ))
      (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun {δ} hδ0 hδ4 ↦ ?_, ?_⟩
  · set ω := Real.sqrt (δ - δ ^ 2 / 4)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by nlinarith)
    have hzero : exactIntermediateProfile A₀ z₀ δ (z₀ + Real.pi / ω) = 0 := by
      rw [exactIntermediateProfile_def]
      change A₀ / ω * Real.exp (-(1 - δ / 2) * (z₀ + Real.pi / ω - z₀)) *
        Real.sin (ω * (z₀ + Real.pi / ω - z₀)) = 0
      rw [add_sub_cancel_left, mul_div_cancel₀ Real.pi hω_pos.ne', Real.sin_pi, mul_zero]
    refine ⟨⟨by linarith [div_pos Real.pi_pos hω_pos], hzero⟩, fun z ⟨hz_gt, hz_eq⟩ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hpos : 0 < exactIntermediateProfile A₀ z₀ δ z := by
      rw [exactIntermediateProfile_def]
      exact mul_pos (mul_pos (div_pos hA₀ hω_pos) (Real.exp_pos _))
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω_pos (sub_pos.mpr hz_gt))
          ((lt_div_iff₀' hω_pos).mp (by linarith : z - z₀ < Real.pi / ω)))
    exact hpos.ne' hz_eq
  · have hc_at : ContinuousAt
        (fun δ : ℝ ↦ Real.pi * Real.sqrt δ /
          (4 * Real.sqrt (1 - δ / 4) * (1 + Real.sqrt (1 - δ / 4)))) 0 := by
      have hq : ContinuousAt (fun δ : ℝ ↦ Real.sqrt (1 - δ / 4)) 0 :=
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.div_const 4))).continuousAt
      refine ((continuous_const.mul Real.continuous_sqrt).continuousAt).div
        ((continuousAt_const.mul hq).mul (continuousAt_const.add hq)) (by norm_num)
    have hlim : Tendsto
        (fun δ : ℝ ↦ Real.pi * Real.sqrt δ /
          (4 * Real.sqrt (1 - δ / 4) * (1 + Real.sqrt (1 - δ / 4))))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using hc_at.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 4)] with δ hδ
    have hδ_pos : 0 < δ := hδ.1
    have hq_pos : 0 < 1 - δ / 4 := by linarith [hδ.2]
    set s := Real.sqrt δ
    set r := Real.sqrt (1 - δ / 4)
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsum_ne : 1 + r ≠ 0 := by positivity
    have hω_split : Real.sqrt (δ - δ ^ 2 / 4) = s * r := by
      rw [show δ - δ ^ 2 / 4 = δ * (1 - δ / 4) by ring, Real.sqrt_mul hδ_pos.le]
    have hsq_r : 1 - r ^ 2 = δ / 4 := by
      have := Real.sq_sqrt hq_pos.le; change r ^ 2 = 1 - δ / 4 at this; linarith
    have hsq_s : s ^ 2 = δ := Real.sq_sqrt hδ_pos.le
    rw [hω_split]
    calc Real.pi * s / (4 * r * (1 + r))
        = Real.pi * (s ^ 2 / 4) / (s * r * (1 + r)) := by field_simp [hs_ne, hr_ne, hsum_ne]
      _ = Real.pi * (1 - r ^ 2) / (s * r * (1 + r)) := by rw [hsq_s, ← hsq_r]
      _ = Real.pi * ((1 - r) * (1 + r)) / (s * r * (1 + r)) := by congr 2; ring
      _ = Real.pi / (s * r) - Real.pi / s := by field_simp [hs_ne, hr_ne, hsum_ne]
      _ = (z₀ + Real.pi / (s * r)) - (z₀ + Real.pi / s) := by ring

/-- **Exact shift identity near the first zero (`article.tex`, lines 460--463)**: for `δ > 0` and
any `ξ : ℝ`, evaluating `intermediateProfile` at `z = z₀ + π / √δ + ξ` gives
`-A₀ * exp (-π / √δ) * exp (-ξ) * (sin (√δ * ξ) / √δ)`. -/
theorem intermediateProfile_at_firstZero_add (A₀ z₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    intermediateProfile A₀ z₀ δ (z₀ + Real.pi / Real.sqrt δ + ξ) =
      -A₀ * Real.exp (-Real.pi / Real.sqrt δ) * Real.exp (-ξ) *
        (Real.sin (Real.sqrt δ * ξ) / Real.sqrt δ) := by
  have hsq_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  rw [intermediateProfile_eq_div_sqrt A₀ z₀ hδ]
  have hsub : z₀ + Real.pi / Real.sqrt δ + ξ - z₀ = Real.pi / Real.sqrt δ + ξ := by ring
  have hexp : Real.exp (-(Real.pi / Real.sqrt δ + ξ)) =
      Real.exp (-Real.pi / Real.sqrt δ) * Real.exp (-ξ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsin : Real.sin (Real.sqrt δ * (Real.pi / Real.sqrt δ + ξ)) =
      -Real.sin (Real.sqrt δ * ξ) := by
    rw [mul_add, mul_div_cancel₀ Real.pi hsq_ne, add_comm, Real.sin_add_pi]
  rw [hsub, hexp, hsin]; ring

/-- **Intermediate-to-inner matching limit (`article.tex`, lines 460--463)**: for every fixed
`ξ : ℝ`, as `δ → 0⁺`,
`exp (π / √δ) * intermediateProfile A₀ z₀ δ (z₀ + π / √δ + ξ) → -A₀ * ξ * exp (-ξ)`. -/
theorem tendsto_exp_mul_intermediateProfile_firstZero_add (A₀ z₀ ξ : ℝ) :
    Tendsto
      (fun δ ↦ Real.exp (Real.pi / Real.sqrt δ) *
        intermediateProfile A₀ z₀ δ (z₀ + Real.pi / Real.sqrt δ + ξ))
      (𝓝[>] 0) (𝓝 (-A₀ * ξ * Real.exp (-ξ))) := by
  have hsqrt : Tendsto (fun δ : ℝ ↦ Real.sqrt δ * ξ) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_nhdsGT_zero_of_continuous Real.continuous_sqrt
    rw [Real.sqrt_zero] at h0
    simpa only [zero_mul] using h0.mul_const ξ
  have hsinc : Tendsto (fun δ : ℝ ↦ sincAux (Real.sqrt δ * ξ)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_sincAux_zero.comp hsqrt
  have hlim : Tendsto
      (fun δ : ℝ ↦ -A₀ * Real.exp (-ξ) * (ξ * sincAux (Real.sqrt δ * ξ)))
      (𝓝[>] 0) (𝓝 (-A₀ * ξ * Real.exp (-ξ))) := by
    convert ((hsinc.const_mul ξ).const_mul (-A₀ * Real.exp (-ξ))) using 2; ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ_pos : 0 < δ := hδ
  rw [intermediateProfile_at_firstZero_add A₀ z₀ hδ_pos ξ]
  have hexp1 : Real.exp (Real.pi / Real.sqrt δ) * Real.exp (-Real.pi / Real.sqrt δ) = 1 := by
    rw [← Real.exp_add, show Real.pi / Real.sqrt δ + -Real.pi / Real.sqrt δ = 0 by ring,
      Real.exp_zero]
  have hs := sin_div_eq_mul_sincAux (Real.sqrt_pos.mpr hδ_pos).ne' ξ
  calc -A₀ * Real.exp (-ξ) * (ξ * sincAux (Real.sqrt δ * ξ))
      = -A₀ * (Real.exp (Real.pi / Real.sqrt δ) * Real.exp (-Real.pi / Real.sqrt δ)) *
          Real.exp (-ξ) * (Real.sin (Real.sqrt δ * ξ) / Real.sqrt δ) := by rw [hexp1, mul_one, hs]
    _ = Real.exp (Real.pi / Real.sqrt δ) *
          (-A₀ * Real.exp (-Real.pi / Real.sqrt δ) * Real.exp (-ξ) *
            (Real.sin (Real.sqrt δ * ξ) / Real.sqrt δ)) := by ring

end Papers.arxiv_2411_12232
