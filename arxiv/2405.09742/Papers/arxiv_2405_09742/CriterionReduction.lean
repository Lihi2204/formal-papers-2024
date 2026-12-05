module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.GoldsteinSmoothing
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Papers.arxiv_2405_09742.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reductions from `(c, ε)`-Stationarity (`Lemma \ref{lem:criterion-reduction}` and
`Lemma \ref{lem:goldstein-reduction}`)

This module proves that `(c, ε)`-stationarity reduces unconditionally to first-order `2ε`-
stationarity for `H`-smooth or `ρ`-second-order-smooth objectives, and to `(2δ, ε')`-Goldstein
stationarity around a strictly nearby point `x'` (`‖x - x'‖ < δ`) for `G`-Lipschitz objectives,
without assuming infimum attainment in `stationarityNorm`, and bridges measure-based
Goldstein stationarity to `NonsmoothOptimization.IsApproxGoldsteinStationary`.

## Main declarations

- `norm_gradient_le_of_isCStationary_of_hasLipschitzGrad`: `H`-smooth reduction
  (`Lemma \ref{lem:criterion-reduction}`, part 1).
- `norm_gradient_le_of_isCStationary_of_hasLipschitzHessian`: `ρ`-second-order-smooth reduction
  (`Lemma \ref{lem:criterion-reduction}`, part 2).
- `exists_isGoldsteinStationary_of_isCStationary`: `G`-Lipschitz reduction to `(2δ, ε')`-Goldstein
  stationarity at some `x'` with `‖x - x'‖ < δ` (`Lemma \ref{lem:goldstein-reduction}`).
- `IsGoldsteinStationary.isApproxGoldsteinStationary`: bridge from measure-based Goldstein
  stationarity to `NonsmoothOptimization.IsApproxGoldsteinStationary`.
- `exists_isApproxGoldsteinStationary_of_isCStationary`: `(c, ε)`-stationarity reduction directly
  into `NonsmoothOptimization.IsApproxGoldsteinStationary`.
- `criterionReduction_witness`: unconditional non-degenerate joint-hypothesis witness.

## Source correspondence

- `pre_nonsmooth.tex`: `\label{lem:criterion-reduction}`, `\label{lem:goldstein-reduction}`.
- `appendix/pre_proof.tex`: proofs of `lem:criterion-reduction` and `lem:goldstein-reduction`.

## Formalization Notes

- `appendix/pre_proof.tex:9,37` treats `stationarityNorm` as an attained minimum; for merely
  differentiable `F`, the infimum need not be attained. Both reductions hold unconditionally by
  passing to `ε + η`-suboptimal witnesses and taking `η → 0+` (or choosing `η` small enough to
  accommodate the strict inequality on the unattained case).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

namespace TauCeti
export PaperLib.Optimization (HasLipschitzHessian hasLipschitzHessian_iff_fderiv)
end TauCeti

private lemma norm_le_add_sub_right {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
  simpa using norm_add_le b (a - b)

section SmoothReductions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set m : ℝ := ∫ w, f w ∂μ
  have hsub : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hint1 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * m * f ω) μ :=
    hf2.sub (hf.const_mul (2 * m))
  have hexpand : (fun ω ↦ (f ω - m) ^ 2) =
      fun ω ↦ ((f ω) ^ 2 - 2 * m * f ω) + m ^ 2 := by
    ext ω; ring
  rw [hexpand, integral_add hint1 (integrable_const (m ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * m)), integral_const_mul,
    integral_const, smul_eq_mul] at hsub
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hsub
  change 0 ≤ (∫ ω, (f ω) ^ 2 ∂μ) - 2 * m * m + m ^ 2 at hsub
  linarith

/-- Pointwise additive `(c, ·)`-stationarity reduction for `H`-smooth objectives:
for `c = H ^ 2 / ε` (`ε > 0`, `0 ≤ H`), `‖gradient F x‖ ≤ stationarityNorm F (H ^ 2 / ε) x + ε / 4`.
Taking expectations when `𝔼[stationarityNorm F (H ^ 2 / ε) x̄] ≤ ε` yields
`𝔼[‖gradient F x̄‖] ≤ 2 * ε`. -/
theorem norm_gradient_le_stationarityNorm_add_quarter_of_hasLipschitzGrad
    {H ε : ℝ} {F : E → ℝ} {x : E}
    (hH : TauCeti.HasLipschitzGrad H F (gradient F)) (hε : 0 < ε) :
    ‖gradient F x‖ ≤ stationarityNorm F (H ^ 2 / ε) x + ε / 4 := by
  have hc_nn : 0 ≤ H ^ 2 / ε := div_nonneg (sq_nonneg H) hε.le
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hcs : IsCStationary F (H ^ 2 / ε) (stationarityNorm F (H ^ 2 / ε) x + δ / 2) x := by
    rw [isCStationary_def]
    exact ⟨hc_nn, by linarith⟩
  rcases exists_measure_of_isCStationary hcs (half_pos hδ) with
    ⟨P, _, hidInt, hgInt, hvarInt, _, hobj⟩
  have hnormInt : Integrable (fun y : E ↦ ‖y - x‖) P :=
    (hidInt.sub (integrable_const x)).norm
  have hcs_sq : (∫ y : E, ‖y - x‖ ∂P) ^ 2 ≤ ∫ y : E, ‖y - x‖ ^ 2 ∂P :=
    sq_integral_le_integral_sq hnormInt hvarInt
  have hamgm :
      H * ∫ y : E, ‖y - x‖ ∂P ≤ (H ^ 2 / ε) * (∫ y : E, ‖y - x‖ ∂P) ^ 2 + ε / 4 := by
    set r : ℝ := ∫ y : E, ‖y - x‖ ∂P
    have hsq : 0 ≤ (H * r - ε / 2) ^ 2 := sq_nonneg _
    have hcalc : (H * r - ε / 2) ^ 2 = H ^ 2 * r ^ 2 - ε * (H * r) + ε ^ 2 / 4 := by ring
    have hdiv : 0 ≤ (H ^ 2 * r ^ 2 - ε * (H * r) + ε ^ 2 / 4) / ε :=
      div_nonneg (hcalc ▸ hsq) hε.le
    have heq : (H ^ 2 * r ^ 2 - ε * (H * r) + ε ^ 2 / 4) / ε =
        (H ^ 2 / ε) * r ^ 2 + ε / 4 - H * r := by
      field_simp [hε.ne']
      ring
    linarith
  have hvar_bd :
      H * ∫ y : E, ‖y - x‖ ∂P ≤ (H ^ 2 / ε) * ∫ y : E, ‖y - x‖ ^ 2 ∂P + ε / 4 := by
    linarith [mul_le_mul_of_nonneg_left hcs_sq hc_nn]
  have hgrad_int : ∫ y : E, (gradient F x - gradient F y) ∂P =
      gradient F x - ∫ y : E, gradient F y ∂P := by
    rw [integral_sub (integrable_const _) hgInt, integral_const]
    simp [Measure.real]
  have hdiff_le : ‖gradient F x - ∫ y : E, gradient F y ∂P‖ ≤ H * ∫ y : E, ‖y - x‖ ∂P := by
    rw [← hgrad_int]
    have hHnormInt : Integrable (fun y : E ↦ H * ‖x - y‖) P := by
      have hfun : (fun y : E ↦ H * ‖x - y‖) = fun y : E ↦ H * ‖y - x‖ :=
        funext fun y ↦ by rw [norm_sub_rev]
      rw [hfun]
      exact hnormInt.const_mul H
    calc ‖∫ y : E, (gradient F x - gradient F y) ∂P‖
        ≤ ∫ y : E, ‖gradient F x - gradient F y‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, H * ‖x - y‖ ∂P :=
          integral_mono ((integrable_const _).sub hgInt).norm hHnormInt fun y ↦ hH.lipschitz x y
      _ = ∫ y : E, H * ‖y - x‖ ∂P := by simp only [norm_sub_rev]
      _ = H * ∫ y : E, ‖y - x‖ ∂P := integral_const_mul H _
  have htri := norm_le_add_sub_right (gradient F x) (∫ y : E, gradient F y ∂P)
  linarith

/-- **Lemma 2.3 (Smooth reduction, `\label{lem:criterion-reduction}`):**
If `F` is `H`-smooth (`TauCeti.HasLipschitzGrad H F (gradient F)`) and `x` is `(c, ε)`-stationary
with `c = H ^ 2 / ε` (`ε > 0`, `0 ≤ H`), then `‖gradient F x‖ ≤ 2 * ε`. Proved without assuming
attainment of the infimum in `stationarityNorm`. -/
theorem norm_gradient_le_of_isCStationary_of_hasLipschitzGrad
    {H ε : ℝ} {F : E → ℝ} {x : E}
    (hH : TauCeti.HasLipschitzGrad H F (gradient F)) (hε : 0 < ε)
    (hx : IsCStationary F (H ^ 2 / ε) ε x) :
    ‖gradient F x‖ ≤ 2 * ε := by
  rw [isCStationary_def] at hx
  linarith [norm_gradient_le_stationarityNorm_add_quarter_of_hasLipschitzGrad (x := x) hH hε, hx.2]

/-- **Lemma 2.3 (Second-order-smooth reduction, `\label{lem:criterion-reduction}`):**
If `F` is `ρ`-second-order-smooth (`TauCeti.HasLipschitzHessian ρ F`) and `x` is `(c, ε)`-stationary
with `c = ρ / 2` (`0 ≤ ρ`), then `‖gradient F x‖ ≤ 2 * ε`. Proved without assuming attainment of
the infimum in `stationarityNorm`. -/
theorem norm_gradient_le_of_isCStationary_of_hasLipschitzHessian
    {ρ ε : ℝ} {F : E → ℝ} {x : E}
    (hρ : TauCeti.HasLipschitzHessian ρ F)
    (hx : IsCStationary F (ρ / 2) ε x) :
    ‖gradient F x‖ ≤ 2 * ε := by
  have hx_pair := hx
  rw [isCStationary_def] at hx_pair
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hc_nn : 0 ≤ ρ / 2 := hx_pair.1
  rcases exists_measure_of_isCStationary hx (half_pos hδ) with
    ⟨P, hP, hidInt, hgInt, hvarInt, hmean, hobj⟩
  have hsubInt : Integrable (fun y : E ↦ y - x) P := hidInt.sub (integrable_const x)
  have hhess : (∫ y : E, TauCeti.hessianOperator F x (y - x) ∂P) = 0 := by
    let L : E →L[ℝ] E := TauCeti.hessianOperator F x
    have hcomp : (∫ y : E, L (y - x) ∂P) = L (∫ y : E, (y - x) ∂P) :=
      L.integral_comp_comm hsubInt
    have hzero : ∫ y : E, (y - x) ∂P = 0 := by
      rw [integral_sub (f := fun y ↦ y) (g := fun _ ↦ x) hidInt (integrable_const x),
        hmean, integral_const]
      simp [Measure.real]
    rw [hcomp, hzero, map_zero]
  have h1 : Integrable (fun y : E ↦ gradient F y - gradient F x) P :=
    hgInt.sub (integrable_const _)
  have h2 : Integrable (fun y : E ↦ TauCeti.hessianOperator F x (y - x)) P :=
    (TauCeti.hessianOperator F x).integrable_comp hsubInt
  have hdiff_int : Integrable
      (fun y : E ↦ gradient F y - gradient F x - TauCeti.hessianOperator F x (y - x)) P :=
    h1.sub h2
  have hrem_eq : ∫ y : E, (gradient F y - gradient F x - TauCeti.hessianOperator F x (y - x)) ∂P =
      (∫ y : E, gradient F y ∂P) - gradient F x := by
    rw [integral_sub
      (f := fun y ↦ gradient F y - gradient F x)
      (g := fun y ↦ TauCeti.hessianOperator F x (y - x)) h1 h2,
      hhess, sub_zero,
      integral_sub (f := gradient F) (g := fun _ ↦ gradient F x) hgInt (integrable_const _),
      integral_const]
    simp [Measure.real]
  have hrem_norm : ‖gradient F x - ∫ y : E, gradient F y ∂P‖ ≤
      (ρ / 2) * ∫ y : E, ‖y - x‖ ^ 2 ∂P := by
    rw [norm_sub_rev, ← hrem_eq]
    calc ‖∫ y : E, (gradient F y - gradient F x - TauCeti.hessianOperator F x (y - x)) ∂P‖
        ≤ ∫ y : E, ‖gradient F y - gradient F x - TauCeti.hessianOperator F x (y - x)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, (ρ / 2) * ‖y - x‖ ^ 2 ∂P :=
          integral_mono hdiff_int.norm (hvarInt.const_mul (ρ / 2))
            fun y ↦ hρ.norm_gradient_sub_sub_hessian_le x y
      _ = (ρ / 2) * ∫ y : E, ‖y - x‖ ^ 2 ∂P := integral_const_mul (ρ / 2) _
  have htri := norm_le_add_sub_right (gradient F x) (∫ y : E, gradient F y ∂P)
  have hε0 : 0 ≤ ε := (stationarityNorm_nonneg F hc_nn x).trans hx_pair.2
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
private lemma a_eq_const_of_integral_norm_eq_const {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → E} (hZ_int : Integrable Z μ) {δ : ℝ} (hδ : 0 < δ)
    (hZ_bd : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ δ) (hnorm_eq : ‖∫ ω, Z ω ∂μ‖ = δ) :
    ∀ᵐ ω ∂μ, Z ω = ∫ ξ, Z ξ ∂μ := by
  set w : E := ∫ ω, Z ω ∂μ
  have hw_norm : ‖w‖ = δ := hnorm_eq
  have hw_sq : ⟪w, w⟫_ℝ = δ ^ 2 := by rw [real_inner_self_eq_norm_sq, hw_norm]
  have hinner_int : Integrable (fun ω ↦ ⟪w, Z ω⟫_ℝ) μ := hZ_int.const_inner w
  have hinner_mean : ∫ ω, ⟪w, Z ω⟫_ℝ ∂μ = δ ^ 2 := by
    rw [integral_inner (μ := μ) (𝕜 := ℝ) (c := w) hZ_int]
    exact hw_sq
  have hnonneg : ∀ᵐ ω ∂μ, 0 ≤ δ ^ 2 - ⟪w, Z ω⟫_ℝ := by
    filter_upwards [hZ_bd] with ω hω
    have hcs : ⟪w, Z ω⟫_ℝ ≤ ‖w‖ * ‖Z ω‖ := real_inner_le_norm w (Z ω)
    have hle : ⟪w, Z ω⟫_ℝ ≤ δ * δ := hcs.trans (by
      rw [hw_norm]
      exact mul_le_mul_of_nonneg_left hω hδ.le)
    linarith [sq δ]
  have hdiff_int : Integrable (fun ω ↦ δ ^ 2 - ⟪w, Z ω⟫_ℝ) μ :=
    (integrable_const _).sub hinner_int
  have hdiff_zero : ∫ ω, (δ ^ 2 - ⟪w, Z ω⟫_ℝ) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) hinner_int, integral_const, smul_eq_mul,
      hinner_mean]
    simp [Measure.real]
  have hae_zero : ∀ᵐ ω ∂μ, δ ^ 2 - ⟪w, Z ω⟫_ℝ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hdiff_int).1 hdiff_zero
  filter_upwards [hZ_bd, hae_zero] with ω hω hinner
  have hinner_eq : ⟪w, Z ω⟫_ℝ = δ ^ 2 := by linarith
  have hsq : ‖Z ω - w‖ ^ 2 ≤ 0 := by
    calc ‖Z ω - w‖ ^ 2
        = ‖Z ω‖ ^ 2 - 2 * ⟪Z ω, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real (Z ω) w
      _ = ‖Z ω‖ ^ 2 - 2 * ⟪w, Z ω⟫_ℝ + δ ^ 2 := by rw [real_inner_comm, hw_norm]
      _ ≤ δ ^ 2 - 2 * δ ^ 2 + δ ^ 2 := by nlinarith [hω, norm_nonneg (Z ω), hδ]
      _ = 0 := by ring
  have hnorm0 : ‖Z ω - w‖ = 0 := by nlinarith [norm_nonneg (Z ω - w)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Lemma 2.4 (`\label{lem:goldstein-reduction}`):**
Suppose `F : E → ℝ` is `G`-Lipschitz and differentiable on a finite-dimensional real inner
product space `E`. For any `c, ε > 0`, if `x` is `(c, ε)`-stationary for `F`, then for any
`δ > 0`, there exists `x'` with `‖x - x'‖ < δ` such that `x'` is
`(2 * δ, (1 + 2 * G / (c * δ ^ 2)) * ε)`-Goldstein stationary for `F`. Proved without assuming
attainment of the infimum in `stationarityNorm`, and establishing the strict inequality
`‖x - x'‖ < δ`. -/
theorem exists_isGoldsteinStationary_of_isCStationary [FiniteDimensional ℝ E]
    {G c ε δ : ℝ} {F : E → ℝ} {x : E}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    (hx : IsCStationary F c ε x) :
    ∃ x' : E, ‖x - x'‖ < δ ∧
      IsGoldsteinStationary F (2 * δ) ((1 + 2 * G / (c * δ ^ 2)) * ε) x' := by
  by_cases hG0 : G = 0
  · refine ⟨x, by simpa using hδ, ?_⟩
    rw [isGoldsteinStationary_def]
    refine ⟨Measure.dirac x, inferInstance, integrable_dirac (by simp),
      integrable_dirac (by simp), by simp [integral_dirac], ?_, ?_⟩
    · rw [ae_dirac_iff]
      · simp [hδ.le]
      · exact measurableSet_le (measurable_norm.comp (measurable_id.sub measurable_const))
          measurable_const
    · have h0 : gradient F x = 0 := by
        have h1 := hG.norm_gradient_le hF x
        rw [hG0] at h1
        exact norm_le_zero_iff.mp h1
      simp only [integral_dirac, h0, norm_zero]
      positivity
  · have hGpos : 0 < G := lt_of_le_of_ne hG.nonneg (Ne.symm hG0)
    let η₀ : ℝ := min (G * ε / (c * δ ^ 2)) (c * δ ^ 2 * ε / (4 * G))
    have hη₀pos : 0 < η₀ := lt_min (by positivity) (by positivity)
    rcases exists_measure_of_isCStationary hx hη₀pos with
      ⟨P, hP, hidInt, hgInt, hvarInt, hmean, hobj⟩
    set a : ℝ := ‖∫ y : E, gradient F y ∂P‖
    set b : ℝ := c * ∫ y : E, ‖y - x‖ ^ 2 ∂P
    have ha_nn : 0 ≤ a := norm_nonneg _
    have hb_nn : 0 ≤ b := mul_nonneg hc.le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hsum_target : a + (2 * G / (c * δ ^ 2)) * b ≤ (1 + 2 * G / (c * δ ^ 2)) * ε := by
      let r : ℝ := 2 * G / (c * δ ^ 2)
      have hrpos : 0 < r := by positivity
      by_cases hr1 : r ≤ 1
      · have h1 : a + r * b ≤ a + b := by nlinarith
        have h2 : η₀ ≤ G * ε / (c * δ ^ 2) := min_le_left _ _
        have h3 : G * ε / (c * δ ^ 2) ≤ r * ε := by
          have heq_r : r * ε = 2 * (G * ε / (c * δ ^ 2)) := by
            dsimp only [r]; ring
          have hnn : 0 ≤ G * ε / (c * δ ^ 2) := by positivity
          linarith
        linarith [hobj]
      · have hr1' : 1 < r := lt_of_not_ge hr1
        have h1 : a + r * b ≤ r * (a + b) := by nlinarith
        have h2 : η₀ ≤ c * δ ^ 2 * ε / (4 * G) := min_le_right _ _
        have h3 : r * η₀ ≤ ε / 2 := by
          calc r * η₀
              ≤ (2 * G / (c * δ ^ 2)) * (c * δ ^ 2 * ε / (4 * G)) :=
                mul_le_mul_of_nonneg_left h2 hrpos.le
            _ = ε / 2 := by
                field_simp [hGpos.ne', hc.ne', hδ.ne']
                ring
        have h4 : r * (a + b) ≤ r * (ε + η₀) := mul_le_mul_of_nonneg_left hobj.le hrpos.le
        have h5 : r * (ε + η₀) = r * ε + r * η₀ := by ring
        linarith
    let clip : E → E := TauCeti.projClosedBall x δ
    have hclip_meas : Measurable clip := TauCeti.measurable_projClosedBall x δ
    have hclip_bd : ∀ y : E, ‖clip y - x‖ ≤ δ :=
      fun y ↦ TauCeti.norm_projClosedBall_sub_le hδ.le y
    have hgrad_meas : Measurable (gradient F) := gradient_measurable_of_differentiable hF
    have hclip_diff_int : Integrable (fun y : E ↦ clip y - x) P := by
      refine (integrable_const δ).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
      · exact (hclip_meas.sub measurable_const).aestronglyMeasurable
      · simpa [Real.norm_of_nonneg hδ.le] using hclip_bd y
    have hclip_int : Integrable clip P := by
      have hfun : clip = fun y : E ↦ (clip y - x) + x := by ext y; abel
      rw [hfun]
      exact hclip_diff_int.add (integrable_const x)
    have hclip_grad_int : Integrable (fun y : E ↦ gradient F (clip y)) P := by
      refine (integrable_const G).mono' (hgrad_meas.comp hclip_meas).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      simpa [Real.norm_of_nonneg hG.nonneg] using hG.norm_gradient_le hF (clip y)
    let x' : E := ∫ y : E, clip y ∂P
    have hx'_sub : x' - x = ∫ y : E, (clip y - x) ∂P := by
      dsimp only [x']
      rw [integral_sub hclip_int (integrable_const x), integral_const]
      simp [Measure.real]
    have hnorm_le : ‖x - x'‖ ≤ δ := by
      rw [norm_sub_rev, hx'_sub]
      calc ‖∫ y : E, (clip y - x) ∂P‖
          ≤ ∫ y : E, ‖clip y - x‖ ∂P := norm_integral_le_integral_norm _
        _ ≤ ∫ _y : E, δ ∂P :=
            integral_mono hclip_diff_int.norm (integrable_const δ) hclip_bd
        _ = δ := by
            rw [integral_const, smul_eq_mul]
            simp [Measure.real]
    have hstrict : ‖x - x'‖ < δ := by
      refine lt_of_le_of_ne hnorm_le fun heq ↦ ?_
      have heq' : ‖∫ y : E, (clip y - x) ∂P‖ = δ := by
        rwa [← hx'_sub, norm_sub_rev]
      have hae_const : ∀ᵐ y ∂P, clip y - x = x' - x := by
        simpa [hx'_sub] using
          a_eq_const_of_integral_norm_eq_const hclip_diff_int hδ
            (Eventually.of_forall hclip_bd) heq'
      have hx'_norm : ‖x' - x‖ = δ := by rwa [norm_sub_rev] at heq
      have hae_outside : ∀ᵐ y ∂P, δ ≤ ‖y - x‖ := by
        filter_upwards [hae_const] with y hy
        by_contra hlt_not
        have hlt : ‖y - x‖ < δ := lt_of_not_ge hlt_not
        have hself : clip y = y := TauCeti.projClosedBall_of_norm_sub_le hlt.le
        rw [hself] at hy
        rw [hy, hx'_norm] at hlt
        exact lt_irrefl δ hlt
      have hae_inner_pos : ∀ᵐ y ∂P, δ ^ 2 ≤ ⟪x' - x, y - x⟫_ℝ := by
        filter_upwards [hae_const, hae_outside] with y hy hout
        by_cases hle : ‖y - x‖ ≤ δ
        · have hself : clip y = y := TauCeti.projClosedBall_of_norm_sub_le hle
          rw [hself] at hy
          rw [← hy, real_inner_self_eq_norm_sq, hy, hx'_norm]
        · have hgt : δ < ‖y - x‖ := lt_of_not_ge hle
          have hcl := TauCeti.projClosedBall_of_lt_norm_sub (c := x) (r := δ) (x := y) hgt
          have hsub : clip y - x = (δ / ‖y - x‖) • (y - x) := by
            dsimp only [clip]; rw [hcl, add_sub_cancel_left]
          have hscale : y - x = (‖y - x‖ / δ) • (x' - x) := by
            rw [← hy, hsub, smul_smul]
            have hny : ‖y - x‖ ≠ 0 := (hδ.trans hgt).ne'
            have hmul_one : (‖y - x‖ / δ) * (δ / ‖y - x‖) = 1 := by
              field_simp [hny, hδ.ne']
            rw [hmul_one, one_smul]
          rw [hscale, real_inner_smul_right, real_inner_self_eq_norm_sq, hx'_norm]
          have hge1 : 1 ≤ ‖y - x‖ / δ := (one_le_div hδ).mpr hout
          nlinarith [sq_pos_of_pos hδ]
      have hsubInt : Integrable (fun y : E ↦ y - x) P := hidInt.sub (integrable_const x)
      have hinner_int : Integrable (fun y : E ↦ ⟪x' - x, y - x⟫_ℝ) P :=
        hsubInt.const_inner (x' - x)
      have hinner_zero : ∫ y : E, ⟪x' - x, y - x⟫_ℝ ∂P = 0 := by
        rw [integral_inner (μ := P) (𝕜 := ℝ) (c := x' - x) (f := fun y ↦ y - x) hsubInt]
        have hmean0 : ∫ y : E, (y - x) ∂P = 0 := by
          rw [integral_sub (f := fun y ↦ y) (g := fun _ ↦ x) hidInt (integrable_const x),
            hmean, integral_const]
          simp [Measure.real]
        rw [hmean0, inner_zero_right]
      have hinner_ge : δ ^ 2 ≤ ∫ y : E, ⟪x' - x, y - x⟫_ℝ ∂P := by
        calc δ ^ 2
            = ∫ _y : E, δ ^ 2 ∂P := by
                rw [integral_const, smul_eq_mul]; simp [Measure.real]
          _ ≤ ∫ y : E, ⟪x' - x, y - x⟫_ℝ ∂P :=
              integral_mono_ae (integrable_const _) hinner_int hae_inner_pos
      linarith [sq_pos_of_pos hδ, hinner_zero, hinner_ge]
    let P' : Measure E := P.map clip
    have hP' : IsProbabilityMeasure P' :=
      ⟨by rw [Measure.map_apply hclip_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hpush_id : Integrable id P' := by
      simpa [P'] using (integrable_map_measure aestronglyMeasurable_id hclip_meas.aemeasurable).2
        hclip_int
    have hpush_grad : Integrable (gradient F) P' := by
      simpa [P'] using (integrable_map_measure hgrad_meas.aestronglyMeasurable
        hclip_meas.aemeasurable).2 hclip_grad_int
    have hpush_mean : (∫ y : E, y ∂P') = x' := by
      simpa [P'] using integral_map hclip_meas.aemeasurable aestronglyMeasurable_id
    have hpush_ball : ∀ᵐ y ∂P', ‖y - x'‖ ≤ 2 * δ := by
      rw [ae_map_iff hclip_meas.aemeasurable]
      · refine Eventually.of_forall fun y ↦ ?_
        calc ‖clip y - x'‖
            = ‖(clip y - x) + (x - x')‖ := by abel_nf
          _ ≤ ‖clip y - x‖ + ‖x - x'‖ := norm_add_le _ _
          _ ≤ δ + δ := add_le_add (hclip_bd y) hnorm_le
          _ = 2 * δ := by ring
      · exact (measurableSet_le (measurable_norm.comp (measurable_id.sub measurable_const))
          measurable_const)
    have hpush_grad_eq : ∫ y : E, gradient F y ∂P' = ∫ y : E, gradient F (clip y) ∂P := by
      simpa [P'] using integral_map hclip_meas.aemeasurable hgrad_meas.aestronglyMeasurable
    let bad : Set E := {y : E | δ ≤ ‖y - x‖}
    have hbad_meas : MeasurableSet bad :=
      measurableSet_le measurable_const (measurable_norm.comp (measurable_id.sub measurable_const))
    have hmarkov : P.real bad ≤ (∫ y : E, ‖y - x‖ ^ 2 ∂P) / δ ^ 2 := by
      have hbad_ind : ∀ y : E, bad.indicator (fun _ ↦ δ ^ 2) y ≤ ‖y - x‖ ^ 2 := fun y ↦ by
        by_cases hy : y ∈ bad
        · simp only [Set.indicator_of_mem hy]
          have hy' : δ ≤ ‖y - x‖ := hy
          nlinarith [hδ, norm_nonneg (y - x), hy']
        · simp only [Set.indicator_of_notMem hy]
          exact sq_nonneg _
      have hint_ind : Integrable (bad.indicator (fun _ ↦ δ ^ 2)) P :=
        (integrable_const (δ ^ 2)).indicator hbad_meas
      have hle : ∫ y : E, bad.indicator (fun _ ↦ δ ^ 2) y ∂P ≤ ∫ y : E, ‖y - x‖ ^ 2 ∂P :=
        integral_mono hint_ind hvarInt hbad_ind
      have hlhs : ∫ y : E, bad.indicator (fun _ ↦ δ ^ 2) y ∂P = δ ^ 2 * P.real bad := by
        rw [integral_indicator hbad_meas, setIntegral_const, smul_eq_mul, mul_comm]
      rw [hlhs] at hle
      exact (le_div_iff₀' (sq_pos_of_pos hδ)).mpr hle
    have hgrad_diff : ‖∫ y : E, gradient F (clip y) ∂P - ∫ y : E, gradient F y ∂P‖ ≤
        (2 * G / (c * δ ^ 2)) * b := by
      have hsub_eq : ∫ y : E, gradient F (clip y) ∂P - ∫ y : E, gradient F y ∂P =
          ∫ y : E, (gradient F (clip y) - gradient F y) ∂P :=
        (integral_sub hclip_grad_int hgInt).symm
      have hbd_point : ∀ y : E,
          ‖gradient F (clip y) - gradient F y‖ ≤ bad.indicator (fun _ ↦ 2 * G) y := fun y ↦ by
        by_cases hy : y ∈ bad
        · simp only [Set.indicator_of_mem hy]
          calc ‖gradient F (clip y) - gradient F y‖
              ≤ ‖gradient F (clip y)‖ + ‖gradient F y‖ := norm_sub_le _ _
            _ ≤ G + G := add_le_add (hG.norm_gradient_le hF _) (hG.norm_gradient_le hF _)
            _ = 2 * G := by ring
        · have hy' : ‖y - x‖ < δ := by simpa [bad] using hy
          have hself : clip y = y := TauCeti.projClosedBall_of_norm_sub_le hy'.le
          simp only [Set.indicator_of_notMem hy, hself, sub_self, norm_zero, le_refl]
      have hint_2G : Integrable (bad.indicator (fun _ ↦ 2 * G)) P :=
        (integrable_const (2 * G)).indicator hbad_meas
      have hlhs : ∫ y : E, bad.indicator (fun _ ↦ 2 * G) y ∂P = (2 * G) * P.real bad := by
        rw [integral_indicator hbad_meas, setIntegral_const, smul_eq_mul, mul_comm]
      calc ‖∫ y : E, gradient F (clip y) ∂P - ∫ y : E, gradient F y ∂P‖
          = ‖∫ y : E, (gradient F (clip y) - gradient F y) ∂P‖ := by rw [hsub_eq]
        _ ≤ ∫ y : E, ‖gradient F (clip y) - gradient F y‖ ∂P :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y : E, bad.indicator (fun _ ↦ 2 * G) y ∂P :=
            integral_mono (hclip_grad_int.sub hgInt).norm hint_2G hbd_point
        _ = (2 * G) * P.real bad := hlhs
        _ ≤ (2 * G) * ((∫ y : E, ‖y - x‖ ^ 2 ∂P) / δ ^ 2) :=
            mul_le_mul_of_nonneg_left hmarkov (by positivity)
        _ = (2 * G / (c * δ ^ 2)) * b := by
            dsimp only [b]
            field_simp [hc.ne', hδ.ne']
    have hgrad_final : ‖∫ y : E, gradient F y ∂P'‖ ≤ (1 + 2 * G / (c * δ ^ 2)) * ε := by
      rw [hpush_grad_eq]
      have htri : ‖∫ y : E, gradient F (clip y) ∂P‖ ≤
          ‖∫ y : E, gradient F y ∂P‖ +
            ‖∫ y : E, gradient F (clip y) ∂P - ∫ y : E, gradient F y ∂P‖ := by
        have h := norm_add_le (∫ y : E, gradient F y ∂P)
          (∫ y : E, gradient F (clip y) ∂P - ∫ y : E, gradient F y ∂P)
        simpa using h
      change ‖∫ y : E, gradient F (clip y) ∂P‖ ≤ (1 + 2 * G / (c * δ ^ 2)) * ε
      have hsum : a + (2 * G / (c * δ ^ 2)) * b ≤ (1 + 2 * G / (c * δ ^ 2)) * ε := hsum_target
      dsimp only [a] at hsum
      linarith
    refine ⟨x', hstrict, ?_⟩
    rw [isGoldsteinStationary_def]
    exact ⟨P', hP', hpush_id, hpush_grad, hpush_mean, hpush_ball, hgrad_final⟩

omit [BorelSpace E] in
/-- Bridge from measure-based `(δ, ε)`-Goldstein stationarity (`IsGoldsteinStationary`) to
set-based `(δ, ε)`-approximate Goldstein stationarity
(`NonsmoothOptimization.IsApproxGoldsteinStationary`) for everywhere Fréchet-differentiable
objectives on a real Hilbert space. -/
theorem IsGoldsteinStationary.isApproxGoldsteinStationary
    {F : E → ℝ} {δ ε : ℝ} {x : E}
    (hF : Differentiable ℝ F) (h : IsGoldsteinStationary F δ ε x) :
    NonsmoothOptimization.IsApproxGoldsteinStationary F δ ε x := by
  rw [isGoldsteinStationary_def] at h
  rcases h with ⟨P, hP, _, hgInt, _, haeBall, hgradNorm⟩
  rw [NonsmoothOptimization.isApproxGoldsteinStationary_iff]
  refine ⟨∫ y : E, gradient F y ∂P, ?_, hgradNorm⟩
  have hconv : Convex ℝ (NonsmoothOptimization.goldsteinSubdiff F δ x) := by
    rw [NonsmoothOptimization.goldsteinSubdiff_def]
    exact (convex_convexHull ℝ _).closure
  have hclosed : IsClosed (NonsmoothOptimization.goldsteinSubdiff F δ x) := by
    rw [NonsmoothOptimization.goldsteinSubdiff_def]
    exact isClosed_closure
  have haeMem : ∀ᵐ y ∂P, gradient F y ∈ NonsmoothOptimization.goldsteinSubdiff F δ x := by
    filter_upwards [haeBall] with y hy
    have hyBall : y ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hy
    have hclarke : gradient F y ∈ NonsmoothOptimization.clarkeGradSet F y := by
      rw [NonsmoothOptimization.mem_clarkeGradSet_iff]
      refine VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff F y ?_
      rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
      intro η hη
      have hfd : HasFDerivAt F (InnerProductSpace.toDual ℝ E (gradient F y)) y :=
        (hF y).hasGradientAt.hasFDerivAt
      filter_upwards [hfd.isLittleO.bound hη] with z hz
      rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le] at hz
      rw [InnerProductSpace.toDual_apply_apply]
      linarith [hz.1]
    exact NonsmoothOptimization.clarkeGradBall_subset_goldsteinSubdiff F δ x
      (NonsmoothOptimization.mem_clarkeGradBall_iff.2 ⟨y, hyBall, hclarke⟩)
  exact hconv.integral_mem hclosed haeMem hgInt

/-- **Lemma 2.4 (`\label{lem:goldstein-reduction}`, approximate Goldstein subdifferential form):**
Suppose `F : E → ℝ` is `G`-Lipschitz and differentiable on a finite-dimensional real inner
product space `E`. For any `c, ε > 0`, if `x` is `(c, ε)`-stationary for `F`, then for any
`δ > 0`, there exists `x'` with `‖x - x'‖ < δ` such that `x'` is
`(2 * δ, (1 + 2 * G / (c * δ ^ 2)) * ε)`-approximate Goldstein stationary for `F`. -/
theorem exists_isApproxGoldsteinStationary_of_isCStationary [FiniteDimensional ℝ E]
    {G c ε δ : ℝ} {F : E → ℝ} {x : E}
    (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (hc : 0 < c) (hε : 0 < ε) (hδ : 0 < δ)
    (hx : IsCStationary F c ε x) :
    ∃ x' : E, ‖x - x'‖ < δ ∧
      NonsmoothOptimization.IsApproxGoldsteinStationary F
        (2 * δ) ((1 + 2 * G / (c * δ ^ 2)) * ε) x' := by
  rcases exists_isGoldsteinStationary_of_isCStationary hF hG hc hε hδ hx with
    ⟨x', hx'_dist, hx'⟩
  exact ⟨x', hx'_dist, hx'.isApproxGoldsteinStationary hF⟩

end SmoothReductions

/-- Unconditional non-degenerate joint-hypothesis witness for the smooth, second-order-smooth,
and Lipschitz stationarity reduction theorems (`Lemma \ref{lem:criterion-reduction}` and
`Lemma \ref{lem:goldstein-reduction}`). -/
theorem criterionReduction_witness :
    ∃ F : EuclideanSpace ℝ (Fin 1) → ℝ,
      Differentiable ℝ F ∧
        IsLipschitzObjective 1 F ∧
        TauCeti.HasLipschitzGrad 1 F (gradient F) ∧
        TauCeti.HasLipschitzHessian 1 F ∧
        IsCStationary F 1 1 0 ∧
        F (EuclideanSpace.single 0 Real.pi) ≠ F 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.cos (x 0)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hF : Differentiable ℝ F :=
    (differentiable_const 1).sub (Real.differentiable_cos.comp p.differentiable)
  have hgrad_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt F (Real.sin (x 0) • p) x := fun x ↦ by
    have hc : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin (x 0)) (x 0) := by
      convert (hasDerivAt_const (x 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x 0)) using 1
      simp
    simpa [F, p, Function.comp_def] using hc.comp_hasFDerivAt x p.hasFDerivAt
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient F x = Real.sin (x 0) • e₀ := fun x ↦ by
    have hga : HasGradientAt F (Real.sin (x 0) • e₀) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hgrad_fderiv x using 1
      ext v
      simp [e₀, p, EuclideanSpace.inner_single_left]
    exact hga.gradient
  have hsin_lip : ∀ a b : ℝ, |Real.sin a - Real.sin b| ≤ |a - b| := fun a b ↦ by
    have hbd : ∀ t : ℝ, ‖fderiv ℝ Real.sin t‖ ≤ 1 := fun t ↦ by
      rw [(Real.hasDerivAt_sin t).hasFDerivAt.fderiv]
      simpa [Real.norm_eq_abs] using Real.abs_cos_le_one t
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Real.sin)
      (fun t _ ↦ Real.differentiableAt_sin) (fun t _ ↦ hbd t)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs, dist_eq_norm, abs_sub_comm] using h
  have hcos_lip : ∀ a b : ℝ, |Real.cos a - Real.cos b| ≤ |a - b| := fun a b ↦ by
    have hbd : ∀ t : ℝ, ‖fderiv ℝ Real.cos t‖ ≤ 1 := fun t ↦ by
      rw [(Real.hasDerivAt_cos t).hasFDerivAt.fderiv]
      simpa [Real.norm_eq_abs] using Real.abs_sin_le_one t
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := Real.cos)
      (fun t _ ↦ Real.differentiableAt_cos) (fun t _ ↦ hbd t)
      convex_univ (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs, dist_eq_norm, abs_sub_comm] using h
  have hcoord_le : ∀ x y : EuclideanSpace ℝ (Fin 1), |x 0 - y 0| ≤ ‖x - y‖ := fun x y ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) (0 : Fin 1)
  have hlip : IsLipschitzObjective 1 F := by
    rw [isLipschitzObjective_iff_norm_gradient_le hF]
    refine ⟨zero_le_one, fun x ↦ ?_⟩
    rw [hgrad x, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
    exact Real.abs_sin_le_one (x 0)
  have hsmooth : TauCeti.HasLipschitzGrad 1 F (gradient F) := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hdual : innerSL ℝ (gradient F x) =
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (gradient F x) := by
        ext v
        rfl
      rw [hdual]
      exact (hF x).hasGradientAt.hasFDerivAt
    · rw [hgrad x, hgrad y, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, one_mul]
      exact (hsin_lip (x 0) (y 0)).trans (hcoord_le x y)
  have hhess_fderiv : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (gradient F) ((Real.cos (x 0) • p).smulRight e₀) x := fun x ↦ by
    have hfun : gradient F = fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.sin (z 0) • e₀ :=
      funext hgrad
    rw [hfun]
    exact ((Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x p.hasFDerivAt).smul_const e₀
  have hhess : TauCeti.HasLipschitzHessian 1 F := by
    rw [TauCeti.hasLipschitzHessian_iff_fderiv]
    refine ⟨zero_le_one, hF, fun x ↦ (hhess_fderiv x).differentiableAt, fun x y ↦ ?_⟩
    rw [(hhess_fderiv x).fderiv, (hhess_fderiv y).fderiv, one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, p]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, ← sub_mul, abs_mul]
    have h1 : |Real.cos (x 0) - Real.cos (y 0)| ≤ ‖x - y‖ :=
      (hcos_lip (x 0) (y 0)).trans (hcoord_le x y)
    have h2 : |(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) v| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 1)
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hstat : IsCStationary F 1 1 0 := by
    rw [isCStationary_def]
    refine ⟨zero_le_one, ?_⟩
    have hle := stationarityNorm_le_norm_gradient F zero_le_one 0
    have h0 : gradient F 0 = 0 := by
      simp [hgrad 0]
    rw [h0, norm_zero] at hle
    exact hle.trans zero_le_one
  have hne : F (EuclideanSpace.single 0 Real.pi) ≠ F 0 := by
    have hpi : (EuclideanSpace.single (0 : Fin 1) Real.pi) 0 = Real.pi := by simp
    have hzero : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by simp
    dsimp only [F]
    rw [hpi, hzero, Real.cos_pi, Real.cos_zero]
    norm_num
  exact ⟨F, hF, hlip, hsmooth, hhess, hstat, hne⟩

end Papers.arxiv_2405_09742

end

end
