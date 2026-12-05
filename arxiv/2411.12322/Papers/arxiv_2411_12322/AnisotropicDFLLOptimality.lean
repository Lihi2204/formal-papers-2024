module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12322.AnisotropicCKN
public import Papers.arxiv_2411_12322.AnisotropicCKNOptimality
public import Papers.arxiv_2411_12322.Defs

import PaperLib.Analysis.Asymptotics.LogCutoff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Sharpness of Anisotropic Do–Flynn–Lam–Lu $L^p$-CKN Inequalities on `C_c^1(ℝⁿ \ {0})`

This module proves the sharpness (optimality) of the explicit constant
`|n + p * (α + γ₁)| / p` in the anisotropic generalization of the Do–Flynn–Lam–Lu $L^p$-CKN
inequality on `C_c^1(ℝⁿ \ {0})` from Section 4 (Remark 4.1 following `\label{thm1.3}`) of
Xia Huang and Dong Ye, *On sharp anisotropic Hardy inequalities* (`arXiv:2411.12322`,
IMRN 2025, DOI `10.1093/imrn/rnaf110`):

* Positive-exponent regime (`0 < γ₃ - γ₂ + 1` and `p - n ≤ (γ₂ + α) * p`): logarithmic origin
  cutoff of the truncated radial extremal `exp (-r ^ s) * dyadicCutoff (r / R)` yields annular
  `C_c^1(ℝⁿ \ {0})` radial test functions whose CKN ratios converge to `(n + p * (α + γ₁)) / p`.
* Negative-exponent regime (`γ₃ - γ₂ + 1 < 0` and `(γ₂ + α) * p ≤ p - n`): radial inversion
  `r ↦ r⁻¹` maps the positive-exponent annular radial test functions isometrically onto the
  negative-exponent regime with exponents `(-E₁, -E₂, -E₃)`.
* `remark_4_1_dfll_sharp_pos`, `remark_4_1_dfll_sharp_neg`, `remark_4_1_dfll_sharp`,
  `remark_4_1_dfll_le_sharpConst`, `remark_4_1_dfll_sharp_eLpNorm`: integral and `eLpNorm`
  sharpness statements in both regimes.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2411_12322

/-! ### 1. Logarithmic Origin Cutoff in the Positive-Exponent Regime (`s > 0`, `E₂ ≥ 0`) -/

section PositiveRegimeOriginCutoff

/-- Elementary convexity bound `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)` for `a, b ≥ 0`, `p > 0`. -/
private lemma dfll_add_rpow_le {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hle : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax hp.le
  rw [Real.mul_rpow (by positivity) (le_max_of_le_left ha)] at hle
  have hm : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]
  exact hle.trans (mul_le_mul_of_nonneg_left hm (by positivity))

/-- Logarithmic origin cutoff in the positive-exponent regime (`s > 0`, `E₂ ≥ 0`, `E₁ > 0`):
multiplying the truncated radial extremal `exp (-r ^ s) * dyadicCutoff (r / R)` by
`dyadicCutoff (log r / log δ)` and sending `δ → 0⁺` produces a `C¹` annular radial profile
supported in `[a, b] ⊂ (0, ∞)` that strictly beats any constant `C > E₁ / p`. -/
private lemma ckn_1d_annular_pos {n : ℕ} {p s E₁ E₂ E₃ C : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hE₁ : 0 < E₁) (hE₂_nn : 0 ≤ E₂)
    (hE₃ : E₃ = E₁ + s) (hE₂ : E₂ + p * s = E₃) (hC : E₁ / p < C) :
    ∃ (φ φ' : ℝ → ℝ) (a b : ℝ),
      0 < a ∧ a < b ∧
      (∀ r : ℝ, r ≤ a → φ r = 0) ∧
      (∀ r : ℝ, b ≤ r → φ r = 0) ∧
      ContDiffOn ℝ 1 φ (Ioi 0) ∧
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ∧
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ∧
      tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ⊆ {x | x ≠ 0} ∧
      Measurable φ ∧ Measurable φ' ∧
      (∀ r > 0, HasDerivAt φ (φ' r) r) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₁ - 1) * |φ r| ^ p) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φ' r| ^ p) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₃ - 1) * |φ r| ^ p) (Ioi 0) ∧
      0 < (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ r| ^ p) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ r| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨R, hR2, hI1_0, hI2_0, hI3_0, hpos0, hlt0⟩ :=
    ckn_1d_cutoff_at_infinity_pos hp hs hE₁ hE₃ hE₂ hC
  have hR0 : 0 < R := by linarith
  obtain ⟨M, hM0, hM⟩ := Real.exists_abs_deriv_dyadicCutoff_le
  let φ0 : ℝ → ℝ := fun r ↦ Real.exp (-r ^ s) * Real.dyadicCutoff (r / R)
  let φ0' : ℝ → ℝ := fun r ↦
    -s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) +
      Real.exp (-r ^ s) * (deriv Real.dyadicCutoff (r / R) / R)
  have hφ0_deriv : ∀ r > 0, HasDerivAt φ0 (φ0' r) r := fun r hr ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ s) (s * r ^ (s - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ s))
        (Real.exp (-r ^ s) * -(s * r ^ (s - 1))) r := hpow.neg.exp
    have hcut : HasDerivAt (fun t : ℝ ↦ Real.dyadicCutoff (t / R))
        (deriv Real.dyadicCutoff (r / R) * (1 / R)) r := by
      have hd :=
        ((Real.contDiff_dyadicCutoff (n := 1)).differentiable one_ne_zero (r / R)).hasDerivAt
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / R) (1 / R) r := (hasDerivAt_id r).div_const R
      exact HasDerivAt.comp (h₂ := Real.dyadicCutoff) (h := fun t : ℝ ↦ t / R) r hd hdiv
    convert hexp.mul hcut using 1
    dsimp only [φ0']
    ring
  have hφ0_abs_le : ∀ r > 0, |φ0 r| ≤ 1 := fun r hr ↦ by
    dsimp only [φ0]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.dyadicCutoff_nonneg _))]
    have hexp : Real.exp (-r ^ s) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.mpr (Real.rpow_nonneg hr.le s)
    calc Real.exp (-r ^ s) * Real.dyadicCutoff (r / R)
        ≤ 1 * 1 := mul_le_mul hexp (Real.dyadicCutoff_le_one _)
          (Real.dyadicCutoff_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let ψ : ℝ → ℝ → ℝ := fun δ r ↦
    if r ≤ 0 then 0 else Real.dyadicCutoff (Real.log r / Real.log δ)
  let ψ' : ℝ → ℝ → ℝ := fun δ r ↦
    if r ≤ 0 then 0 else deriv Real.dyadicCutoff (Real.log r / Real.log δ) / (r * Real.log δ)
  let φ : ℝ → ℝ → ℝ := fun δ r ↦ φ0 r * ψ δ r
  let φ' : ℝ → ℝ → ℝ := fun δ r ↦ φ0' r * ψ δ r + φ0 r * ψ' δ r
  have hlog_neg : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), Real.log δ < 0 := fun δ hδ ↦
    Real.log_neg hδ.1 (by linarith [hδ.2])
  have hψ_zero_of_le : ∀ {δ r : ℝ}, δ ∈ Ioo (0 : ℝ) (1 / 2) → r ≤ δ ^ 2 →
      ψ δ r = 0 ∧ ψ' δ r = 0 := by
    intro δ r hδ hr
    by_cases hr0 : r ≤ 0
    · simp only [ψ, ψ', hr0, ↓reduceIte, and_self]
    · push Not at hr0
      have hlogδ : Real.log δ < 0 := hlog_neg δ hδ
      have hlog_le : Real.log r ≤ 2 * Real.log δ := by
        have h1 := Real.log_le_log hr0 hr
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hge2 : 2 ≤ Real.log r / Real.log δ := (le_div_iff_of_neg hlogδ).mpr hlog_le
      simp only [ψ, ψ', not_le.mpr hr0, ↓reduceIte,
        Real.dyadicCutoff_eq_zero_of_le hge2,
        Real.deriv_dyadicCutoff_eq_zero_of_two_le hge2, zero_div, and_self]
  have hψ_one_of_ge : ∀ {δ r : ℝ}, δ ∈ Ioo (0 : ℝ) (1 / 2) → δ ≤ r →
      ψ δ r = 1 ∧ ψ' δ r = 0 := by
    intro δ r hδ hr
    have hr0 : 0 < r := lt_of_lt_of_le hδ.1 hr
    have hlogδ : Real.log δ < 0 := hlog_neg δ hδ
    have hlog_ge : Real.log δ ≤ Real.log r := Real.log_le_log hδ.1 hr
    have hle1 : Real.log r / Real.log δ ≤ 1 := (div_le_iff_of_neg hlogδ).mpr (by linarith)
    simp only [ψ, ψ', not_le.mpr hr0, ↓reduceIte,
      Real.dyadicCutoff_eq_one_of_le hle1,
      Real.deriv_dyadicCutoff_eq_zero_of_le_one hle1, zero_div, and_self]
  have hψ_deriv : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ r > 0, HasDerivAt (ψ δ) (ψ' δ r) r := by
    intro δ hδ r hr
    have hlogδ : Real.log δ ≠ 0 := (hlog_neg δ hδ).ne
    have hlog_d : HasDerivAt (fun t : ℝ ↦ Real.log t / Real.log δ) (r⁻¹ / Real.log δ) r :=
      (Real.hasDerivAt_log hr.ne').div_const (Real.log δ)
    have hd := ((Real.contDiff_dyadicCutoff (n := 1)).differentiable one_ne_zero
      (Real.log r / Real.log δ)).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.dyadicCutoff (Real.log t / Real.log δ))
        (deriv Real.dyadicCutoff (Real.log r / Real.log δ) * (r⁻¹ / Real.log δ)) r :=
      HasDerivAt.comp (h₂ := Real.dyadicCutoff) (h := fun t : ℝ ↦ Real.log t / Real.log δ) r
        hd hlog_d
    have hev : ψ δ =ᶠ[𝓝 r] fun t : ℝ ↦ Real.dyadicCutoff (Real.log t / Real.log δ) := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      simp only [ψ, not_le.mpr ht, ↓reduceIte]
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [ψ', not_le.mpr hr, ↓reduceIte]
    field_simp [hr.ne', hlogδ]
  have hφ_deriv : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ r > 0, HasDerivAt (φ δ) (φ' δ r) r :=
    fun δ hδ r hr ↦ (hφ0_deriv r hr).mul (hψ_deriv δ hδ r hr)
  have hmeas_φ : ∀ δ : ℝ, Measurable (φ δ) ∧ Measurable (φ' δ) := fun δ ↦ by
    have hφ0_m : Measurable φ0 :=
      ((measurable_id.pow_const s).neg.exp).mul
        (Real.continuous_dyadicCutoff.measurable.comp (measurable_id.div_const R))
    have hφ0'_m : Measurable φ0' :=
      (((measurable_const.mul (measurable_id.pow_const (s - 1))).mul
          ((measurable_id.pow_const s).neg.exp)).mul
        (Real.continuous_dyadicCutoff.measurable.comp (measurable_id.div_const R))).add
      (((measurable_id.pow_const s).neg.exp).mul
        (((measurable_deriv Real.dyadicCutoff).comp (measurable_id.div_const R)).div_const R))
    have hψ_m : Measurable (ψ δ) :=
      Measurable.ite measurableSet_Iic measurable_const
        (Real.continuous_dyadicCutoff.measurable.comp (Real.measurable_log.div_const (Real.log δ)))
    have hψ'_m : Measurable (ψ' δ) :=
      Measurable.ite measurableSet_Iic measurable_const
        (((measurable_deriv Real.dyadicCutoff).comp
            (Real.measurable_log.div_const (Real.log δ))).div
          (measurable_id.mul measurable_const))
    exact ⟨hφ0_m.mul hψ_m, (hφ0'_m.mul hψ_m).add (hφ0_m.mul hψ'_m)⟩
  have hcd_on_Ioi : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ContDiffOn ℝ 1 (φ δ) (Ioi 0) := by
    intro δ hδ
    refine fun r hr ↦ ContDiffAt.contDiffWithinAt ?_
    have hr0 : 0 < r := hr
    have h1 : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.exp (-t ^ s)) r :=
      ((contDiffAt_id.rpow_const_of_ne hr0.ne').neg).exp
    have h2 : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.dyadicCutoff (t / R)) r :=
      (Real.contDiff_dyadicCutoff (n := 1)).contDiffAt.comp r (contDiffAt_id.div_const R)
    have h3 : ContDiffAt ℝ 1 (fun t : ℝ ↦ Real.dyadicCutoff (Real.log t / Real.log δ)) r :=
      (Real.contDiff_dyadicCutoff (n := 1)).contDiffAt.comp r
        ((contDiffAt_id.log hr0.ne').div_const (Real.log δ))
    have hev : φ δ =ᶠ[𝓝 r] fun t : ℝ ↦
        Real.exp (-t ^ s) * Real.dyadicCutoff (t / R) *
          Real.dyadicCutoff (Real.log t / Real.log δ) := by
      filter_upwards [Ioi_mem_nhds hr0] with t ht
      simp only [φ, φ0, ψ, not_le.mpr ht, ↓reduceIte]
    exact ((h1.mul h2).mul h3).congr_of_eventuallyEq hev
  have hsmooth_supp : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ φ δ ‖x‖) ∧
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ δ ‖x‖) ∧
      tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ δ ‖x‖) ⊆ {x | x ≠ 0} := by
    intro δ hδ
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ.1
    have hvan_ball : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < δ ^ 2 → φ δ ‖x‖ = 0 := fun x hx ↦ by
      dsimp only [φ]
      rw [(hψ_zero_of_le hδ hx.le).1, mul_zero]
    have hcd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ φ δ ‖x‖) := by
      refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
      by_cases hx : x = 0
      · subst hx
        have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ φ δ ‖y‖) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ2_pos] with y hy
          exact hvan_ball y (by simpa [Metric.mem_ball, dist_zero_right] using hy)
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        exact ((hcd_on_Ioi δ hδ).contDiffAt (Ioi_mem_nhds hnorm_pos)).comp x
          (contDiffAt_id.norm ℝ hx)
    have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ δ ‖x‖) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
        fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      have hge : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR0).mpr (by linarith [not_le.mp hgt])
      exact hx (by dsimp only [φ, φ0]; rw [Real.dyadicCutoff_eq_zero_of_le hge, mul_zero, zero_mul])
    have hsub : tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ δ ‖x‖) ⊆ {x | x ≠ 0} := by
      have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | δ ^ 2 ≤ ‖x‖} :=
        isClosed_le continuous_const continuous_norm
      have hsupp_sub : Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ φ δ ‖x‖) ⊆
          {x | δ ^ 2 ≤ ‖x‖} := fun x hx ↦ by
        by_contra hlt
        exact hx (hvan_ball x (not_le.mp hlt))
      exact (closure_minimal hsupp_sub hclosed).trans fun x hx h0 ↦ by
        simp only [Set.mem_ofPred_eq, h0, norm_zero] at hx
        linarith
    exact ⟨hcd, hsupp, hsub⟩
  -- Dominated convergence for I₁ and I₃
  have hlim_body : ∀ {B : ℝ}
      (hB_int : IntegrableOn (fun r : ℝ ↦ r ^ (B - 1) * |φ0 r| ^ p) (Ioi 0)),
      (∀ δ : ℝ, IntegrableOn (fun r : ℝ ↦ r ^ (B - 1) * |φ δ r| ^ p) (Ioi 0)) ∧
      Tendsto (fun δ : ℝ ↦ ∫ r in Ioi (0 : ℝ), r ^ (B - 1) * |φ δ r| ^ p)
        (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), r ^ (B - 1) * |φ0 r| ^ p)) := by
    intro B hB_int
    have hmeasB : ∀ δ : ℝ, AEStronglyMeasurable
        (fun r : ℝ ↦ r ^ (B - 1) * |φ δ r| ^ p) (volume.restrict (Ioi 0)) := fun δ ↦
      ((measurable_id.pow_const (B - 1)).mul
        ((continuous_abs.measurable.comp (hmeas_φ δ).1).pow_const p)).aestronglyMeasurable
    have hbdB : ∀ δ : ℝ, ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
        ‖r ^ (B - 1) * |φ δ r| ^ p‖ ≤ r ^ (B - 1) * |φ0 r| ^ p := fun δ ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hψ_le : |ψ δ r| ≤ 1 := by
        dsimp only [ψ]
        split_ifs
        · norm_num
        · rw [abs_of_nonneg (Real.dyadicCutoff_nonneg _)]
          exact Real.dyadicCutoff_le_one _
      have hφ_le : |φ δ r| ≤ |φ0 r| := by
        dsimp only [φ]
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hψ_le
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hφ_le hp0.le) (Real.rpow_nonneg hr0.le _)
    refine ⟨fun δ ↦ hB_int.mono' (hmeasB δ) (hbdB δ), ?_⟩
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ ↦ r ^ (B - 1) * |φ0 r| ^ p)
      (Eventually.of_forall hmeasB) (Eventually.of_forall hbdB) hB_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr0 (by norm_num : (0 : ℝ) < 1 / 2))] with δ hδ
    have hδ_mem : δ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hδ.1, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩
    have hδr : δ ≤ r := (lt_of_lt_of_le hδ.2 (min_le_left _ _)).le
    dsimp only [φ]
    rw [(hψ_one_of_ge hδ_mem hδr).1, mul_one]
  obtain ⟨hI1_δ, hlim1⟩ := hlim_body hI1_0
  obtain ⟨hI3_δ, hlim3⟩ := hlim_body hI3_0
  -- Pointwise upper bound on the gradient integral I₂(δ) for δ ∈ (0, 1/2)
  let tailI2 : ℝ → ℝ := fun δ ↦
    ∫ r in Ioi (0 : ℝ), (Ioc (0 : ℝ) δ).indicator (fun t ↦ t ^ (E₂ + p - 1) * |φ0' t| ^ p) r
  let upperI2 : ℝ → ℝ := fun δ ↦
    (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ0' r| ^ p) +
      2 ^ p * tailI2 δ + 2 ^ p * M ^ p * (-Real.log δ) ^ (1 - p)
  have hI2_bound : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
      IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φ' δ r| ^ p) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' δ r| ^ p) ≤ upperI2 δ := by
    intro δ hδ
    have hlogδ : Real.log δ < 0 := hlog_neg δ hδ
    have hneglog_pos : 0 < -Real.log δ := neg_pos.mpr hlogδ
    have hδ2_le : δ ^ 2 ≤ δ := by nlinarith [hδ.1, hδ.2]
    have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ.1
    let g1 : ℝ → ℝ := fun r ↦ r ^ (E₂ + p - 1) * |φ0' r| ^ p
    let g2 : ℝ → ℝ := fun r ↦
      2 ^ p * (Ioc (0 : ℝ) δ).indicator (fun t ↦ t ^ (E₂ + p - 1) * |φ0' t| ^ p) r
    let g3 : ℝ → ℝ := fun r ↦
      (Ioc (δ ^ 2) δ).indicator (fun t ↦ 2 ^ p * (M / (-Real.log δ)) ^ p * t⁻¹) r
    have hg1_int : IntegrableOn g1 (Ioi 0) := hI2_0
    have hg2_int : IntegrableOn g2 (Ioi 0) := by
      have hind : IntegrableOn
          ((Ioc (0 : ℝ) δ).indicator (fun t ↦ t ^ (E₂ + p - 1) * |φ0' t| ^ p)) (Ioi 0) := by
        rw [integrableOn_indicator_iff
            (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) δ)).nullMeasurableSet,
          inter_eq_left.mpr Ioc_subset_Ioi_self]
        exact hI2_0.mono_set Ioc_subset_Ioi_self
      exact hind.const_mul (2 ^ p)
    have hinv_int : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioc (δ ^ 2) δ) :=
      (intervalIntegral.intervalIntegrable_inv (a := δ ^ 2) (b := δ)
        (fun t ht ↦ by
          rw [uIcc_of_le hδ2_le] at ht
          exact (lt_of_lt_of_le hδ2_pos ht.1).ne')
        continuousOn_id).1
    have hg3_int : IntegrableOn g3 (Ioi 0) := by
      dsimp only [g3]
      rw [integrableOn_indicator_iff
          (measurableSet_Ioc : MeasurableSet (Ioc (δ ^ 2) δ)).nullMeasurableSet,
        inter_eq_left.mpr (show Ioc (δ ^ 2) δ ⊆ Ioi (0 : ℝ) from fun _ ht ↦ lt_trans hδ2_pos ht.1)]
      exact hinv_int.const_mul _
    have hpt : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (E₂ + p - 1) * |φ' δ r| ^ p ≤ g1 r + g2 r + g3 r := by
      intro r hr
      have hr0 : 0 < r := hr
      have hg1_nn : 0 ≤ g1 r := by dsimp only [g1]; positivity
      have hg2_nn : 0 ≤ g2 r := by
        dsimp only [g2]
        refine mul_nonneg (by positivity) (Set.indicator_nonneg (fun t ht ↦ ?_) r)
        have ht0 : 0 < t := ht.1
        positivity
      have hg3_nn : 0 ≤ g3 r := by
        dsimp only [g3]
        refine Set.indicator_nonneg (fun t ht ↦ ?_) r
        have ht0 : 0 < t := lt_trans hδ2_pos ht.1
        positivity
      by_cases hle2 : r ≤ δ ^ 2
      · have h0 := hψ_zero_of_le hδ hle2
        have hφ'0 : φ' δ r = 0 := by dsimp only [φ']; rw [h0.1, h0.2, mul_zero, mul_zero, add_zero]
        rw [hφ'0, abs_zero, Real.zero_rpow hp0.ne', mul_zero]
        linarith
      · push Not at hle2
        by_cases hle1 : r ≤ δ
        · have hψ_le : |ψ δ r| ≤ 1 := by
            simp only [ψ, not_le.mpr hr0, ↓reduceIte,
              abs_of_nonneg (Real.dyadicCutoff_nonneg _)]
            exact Real.dyadicCutoff_le_one _
          have hψ'_le : |ψ' δ r| ≤ M / (r * (-Real.log δ)) := by
            simp only [ψ', not_le.mpr hr0, ↓reduceIte, abs_div, abs_mul, abs_of_pos hr0,
              abs_of_neg hlogδ]
            exact div_le_div_of_nonneg_right (hM _) (mul_pos hr0 hneglog_pos).le
          have htri : |φ' δ r| ≤ |φ0' r| + M / (r * (-Real.log δ)) := by
            dsimp only [φ']
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hψ_le
            · rw [abs_mul]
              exact (mul_le_mul (hφ0_abs_le r hr0) hψ'_le (abs_nonneg _) zero_le_one).trans_eq
                (one_mul _)
          have hpow := (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
            (dfll_add_rpow_le hp0 (abs_nonneg _) (by positivity))
          have hterm2 : r ^ (E₂ + p - 1) * (M / (r * (-Real.log δ))) ^ p ≤
              (M / (-Real.log δ)) ^ p * r⁻¹ := by
            rw [div_mul_eq_div_div, div_right_comm,
              Real.div_rpow (by positivity) hr0.le,
              show r ^ (E₂ + p - 1) * ((M / (-Real.log δ)) ^ p / r ^ p) =
                (M / (-Real.log δ)) ^ p * (r ^ (E₂ + p - 1) / r ^ p) by ring,
              ← Real.rpow_sub hr0, show E₂ + p - 1 - p = E₂ - 1 by ring]
            have hr_le : r ^ (E₂ - 1) ≤ r⁻¹ := by
              rw [← Real.rpow_neg_one r]
              exact Real.rpow_le_rpow_of_exponent_ge hr0 (by linarith [hδ.2]) (by linarith)
            exact mul_le_mul_of_nonneg_left hr_le (by positivity)
          have hg2_val : g2 r = 2 ^ p * (r ^ (E₂ + p - 1) * |φ0' r| ^ p) := by
            dsimp only [g2]
            rw [Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) δ from ⟨hr0, hle1⟩)]
          have hg3_val : g3 r = 2 ^ p * (M / (-Real.log δ)) ^ p * r⁻¹ := by
            dsimp only [g3]
            rw [Set.indicator_of_mem (show r ∈ Ioc (δ ^ 2) δ from ⟨hle2, hle1⟩)]
          have hmain : r ^ (E₂ + p - 1) * |φ' δ r| ^ p ≤ g2 r + g3 r := by
            rw [hg2_val, hg3_val]
            calc r ^ (E₂ + p - 1) * |φ' δ r| ^ p
                ≤ r ^ (E₂ + p - 1) *
                    (2 ^ p * (|φ0' r| ^ p + (M / (r * (-Real.log δ))) ^ p)) :=
                  mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr0.le _)
              _ = 2 ^ p * (r ^ (E₂ + p - 1) * |φ0' r| ^ p) +
                    2 ^ p * (r ^ (E₂ + p - 1) * (M / (r * (-Real.log δ))) ^ p) := by ring
              _ ≤ 2 ^ p * (r ^ (E₂ + p - 1) * |φ0' r| ^ p) +
                    2 ^ p * ((M / (-Real.log δ)) ^ p * r⁻¹) := by
                  linarith [mul_le_mul_of_nonneg_left hterm2 (Real.rpow_nonneg zero_le_two p)]
              _ = 2 ^ p * (r ^ (E₂ + p - 1) * |φ0' r| ^ p) +
                    2 ^ p * (M / (-Real.log δ)) ^ p * r⁻¹ := by ring
          linarith
        · push Not at hle1
          have h1 := hψ_one_of_ge hδ hle1.le
          have hφ'1 : φ' δ r = φ0' r := by
            dsimp only [φ']; rw [h1.1, h1.2, mul_one, mul_zero, add_zero]
          rw [hφ'1]
          change g1 r ≤ g1 r + g2 r + g3 r
          linarith
    have hmeas_φ' : AEStronglyMeasurable
        (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φ' δ r| ^ p) (volume.restrict (Ioi 0)) :=
      ((measurable_id.pow_const _).mul
        ((continuous_abs.measurable.comp (hmeas_φ δ).2).pow_const p)).aestronglyMeasurable
    have hInt : IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φ' δ r| ^ p) (Ioi 0) :=
      ((hg1_int.add hg2_int).add hg3_int).mono' hmeas_φ' (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := hr
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact hpt r hr)
    refine ⟨hInt, ?_⟩
    have hmono := setIntegral_mono_on hInt ((hg1_int.add hg2_int).add hg3_int) measurableSet_Ioi hpt
    have hg3_eval : ∫ r in Ioi (0 : ℝ), g3 r = 2 ^ p * M ^ p * (-Real.log δ) ^ (1 - p) := by
      dsimp only [g3]
      rw [setIntegral_indicator (measurableSet_Ioc : MeasurableSet (Ioc (δ ^ 2) δ)),
        inter_eq_right.mpr (show Ioc (δ ^ 2) δ ⊆ Ioi (0 : ℝ) from fun _ ht ↦ lt_trans hδ2_pos ht.1),
        integral_const_mul,
        ← intervalIntegral.integral_of_le hδ2_le,
        integral_inv_of_pos hδ2_pos hδ.1]
      have hlog_div : Real.log (δ / δ ^ 2) = -Real.log δ := by
        rw [Real.log_div hδ.1.ne' hδ2_pos.ne', Real.log_pow, Nat.cast_ofNat]
        ring
      rw [hlog_div, Real.div_rpow hM0 hneglog_pos.le,
        Real.rpow_sub hneglog_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hneglog_pos p).ne']
    have hsplit : ∫ r in Ioi (0 : ℝ), (g1 + g2 + g3) r = upperI2 δ := by
      rw [show (fun r : ℝ ↦ (g1 + g2 + g3) r) = fun r ↦ (g1 + g2) r + g3 r from rfl,
        integral_add (hg1_int.add hg2_int) hg3_int,
        show (fun r : ℝ ↦ (g1 + g2) r) = fun r ↦ g1 r + g2 r from rfl,
        integral_add hg1_int hg2_int, hg3_eval]
      dsimp only [g1, g2, upperI2, tailI2]
      rw [integral_const_mul]
    exact hmono.trans_eq hsplit
  -- Limit of upperI2 δ as δ → 0⁺
  have htail_lim : Tendsto tailI2 (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto tailI2 (𝓝[>] 0) (𝓝 (∫ _ in Ioi (0 : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun r : ℝ ↦ ‖r ^ (E₂ + p - 1) * |φ0' r| ^ p‖)
        (Eventually.of_forall fun δ ↦ hI2_0.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun δ ↦
          Filter.Eventually.of_forall fun r ↦ norm_indicator_le_norm_self _ r)
        hI2_0.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr0] with δ hδ
      symm
      exact Set.indicator_of_notMem (show r ∉ Ioc (0 : ℝ) δ from fun h ↦ not_le.mpr hδ.2 h.2) _
    simpa only [integral_zero] using hlim
  have hlog_lim : Tendsto (fun δ : ℝ ↦ 2 ^ p * M ^ p * (-Real.log δ) ^ (1 - p))
      (𝓝[>] 0) (𝓝 0) := by
    have hneglog_top : Tendsto (fun δ : ℝ ↦ -Real.log δ) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hrpow_zero : Tendsto (fun δ : ℝ ↦ (-Real.log δ) ^ (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop hp1
      have h1 : -(p - 1) = 1 - p := by ring
      rw [h1] at h
      exact h.comp hneglog_top
    simpa only [mul_zero] using hrpow_zero.const_mul (2 ^ p * M ^ p)
  have hupper_lim : Tendsto upperI2 (𝓝[>] 0)
      (𝓝 (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ0' r| ^ p)) := by
    have h :=
      ((tendsto_const_nhds (x := ∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ0' r| ^ p)).add
        (htail_lim.const_mul (2 ^ p))).add hlog_lim
    simpa only [mul_zero, add_zero] using h
  have hprod_lim : Tendsto
      (fun δ : ℝ ↦
        (upperI2 δ) ^ (1 / p) *
          (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ δ r| ^ p) ^ ((p - 1) / p))
      (𝓝[>] 0)
      (𝓝 ((∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ0' r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ0 r| ^ p) ^ ((p - 1) / p))) :=
    (hupper_lim.rpow_const (Or.inr (by positivity))).mul
      (hlim3.rpow_const (Or.inr (by positivity)))
  have hev_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ δ r| ^ p :=
    hlim1.eventually (lt_mem_nhds hpos0)
  have hev_lt : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (upperI2 δ) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ δ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ δ r| ^ p) := by
    have hd := ((hlim1.const_mul C).sub hprod_lim).eventually (lt_mem_nhds (sub_pos.mpr hlt0))
    filter_upwards [hd] with δ hδ
    exact sub_pos.mp hδ
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo (0 : ℝ) (1 / 2) ∧
      0 < (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ δ r| ^ p) ∧
      (upperI2 δ) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ δ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ δ r| ^ p) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2), hev_pos, hev_lt] with
      δ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ_mem, hpos_δ, hlt_upper⟩ := hev.exists
  obtain ⟨hI2_δ, hI2_le⟩ := hI2_bound δ hδ_mem
  obtain ⟨hcd, hsupp, hsub⟩ := hsmooth_supp δ hδ_mem
  have hI2_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' δ r| ^ p :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hI3_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ δ r| ^ p :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hlt_δ :
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' δ r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ δ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ δ r| ^ p) := by
    refine lt_of_le_of_lt ?_ hlt_upper
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hI2_nn hI2_le (by positivity))
      (Real.rpow_nonneg hI3_nn _)
  refine ⟨φ δ, φ' δ, δ ^ 2, 2 * R, sq_pos_of_pos hδ_mem.1, by nlinarith [hδ_mem.1, hδ_mem.2, hR2],
    fun r hr ↦ by dsimp only [φ]; rw [(hψ_zero_of_le hδ_mem hr).1, mul_zero],
    fun r hr ↦ by
      have hge : 2 ≤ r / R := (le_div_iff₀ hR0).mpr (by linarith)
      dsimp only [φ, φ0]
      rw [Real.dyadicCutoff_eq_zero_of_le hge, mul_zero, zero_mul],
    hcd_on_Ioi δ hδ_mem, hcd, hsupp, hsub, (hmeas_φ δ).1, (hmeas_φ δ).2,
    hφ_deriv δ hδ_mem, hI1_δ δ, hI2_δ, hI3_δ δ, hpos_δ, hlt_δ⟩

end PositiveRegimeOriginCutoff

/-! ### 2. Radial Inversion `r ↦ r⁻¹` for the Negative-Exponent Regime (`s < 0`, `E₂ ≤ 0`) -/

section RadialInversion

/-- Change of variables `y = r⁻¹` on `(0, ∞)` for weighted radial integrals:
`∫ r in Ioi 0, r ^ (B - 1) * g r⁻¹ = ∫ y in Ioi 0, y ^ (-B - 1) * g y`, preserving integrability. -/
private lemma integral_rpow_comp_inv_Ioi {B : ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn (fun y : ℝ ↦ y ^ (-B - 1) * g y) (Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ r ^ (B - 1) * g r⁻¹) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ (B - 1) * g r⁻¹ = ∫ y in Ioi (0 : ℝ), y ^ (-B - 1) * g y := by
  have himg : (fun r : ℝ ↦ r⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact inv_pos.mpr hr
    · intro hy
      exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩
  have hinj : InjOn (fun r : ℝ ↦ r⁻¹) (Ioi (0 : ℝ)) := fun _ _ _ _ h ↦ inv_injective h
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ ↦ t⁻¹) (-(r ^ 2)⁻¹) (Ioi 0) r :=
    fun r hr ↦ (hasDerivAt_inv hr.ne').hasDerivWithinAt
  have hpt : ∀ r ∈ Ioi (0 : ℝ),
      |-(r ^ 2)⁻¹| • ((r⁻¹) ^ (-B - 1) * g r⁻¹) = r ^ (B - 1) * g r⁻¹ := fun r hr ↦ by
    have hr0 : 0 < r := hr
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr0)),
      Real.inv_rpow hr0.le (-B - 1), ← Real.rpow_neg hr0.le,
      show -(-B - 1) = B + 1 by ring, ← Real.rpow_two r, ← Real.rpow_neg hr0.le,
      ← mul_assoc, ← Real.rpow_add hr0]
    congr 2
    ring
  have hint_pull : IntegrableOn (fun r : ℝ ↦ |-(r ^ 2)⁻¹| • ((r⁻¹) ^ (-B - 1) * g r⁻¹)) (Ioi 0) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun y : ℝ ↦ y ^ (-B - 1) * g y)).mp (himg.symm ▸ hg)
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ (B - 1) * g r⁻¹) (Ioi 0) :=
    hint_pull.congr_fun (fun r hr ↦ hpt r hr) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun y : ℝ ↦ y ^ (-B - 1) * g y)
  rw [himg] at heq
  rw [heq]
  exact (setIntegral_congr_fun measurableSet_Ioi hpt).symm

/-- Radial inversion `ψ r = φ r⁻¹` transfers annular `C_c^1(ℝⁿ \ {0})` radial test functions from
the positive-exponent regime (`-s > 0`, `-E₂ ≥ 0`) isometrically to the negative-exponent regime
(`s < 0`, `E₂ ≤ 0`), achieving ratios strictly below any `C > |E₁| / p`. -/
private lemma ckn_1d_annular_neg {n : ℕ} {p s E₁ E₂ E₃ C : ℝ}
    (hp : 1 < p) (hs : s < 0) (hE₁ : E₁ < 0) (hE₂_np : E₂ ≤ 0)
    (hE₃ : E₃ = E₁ + s) (hE₂ : E₂ + p * s = E₃) (hC : -E₁ / p < C) :
    ∃ (ψ ψ' : ℝ → ℝ),
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ ‖x‖) ∧
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ ‖x‖) ∧
      tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ ‖x‖) ⊆ {x | x ≠ 0} ∧
      Measurable ψ ∧ Measurable ψ' ∧
      (∀ r > 0, HasDerivAt ψ (ψ' r) r) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₁ - 1) * |ψ r| ^ p) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |ψ' r| ^ p) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₃ - 1) * |ψ r| ^ p) (Ioi 0) ∧
      0 < (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |ψ r| ^ p) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |ψ' r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |ψ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |ψ r| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨φ, φ', a, b, ha, hab, hφ_lo, hφ_hi, hφ_cd, _, _, _, hφ_m, hφ'_m, hφ_d,
      hI1_φ, hI2_φ, hI3_φ, hpos_φ, hlt_φ⟩ :=
    ckn_1d_annular_pos (n := n) (E₃ := -E₃) hp (neg_pos.mpr hs) (neg_pos.mpr hE₁)
      (neg_nonneg.mpr hE₂_np) (by linarith) (by linarith) hC
  have hb : 0 < b := lt_trans ha hab
  let ψ : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else φ r⁻¹
  let ψ' : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else -(r ^ 2)⁻¹ * φ' r⁻¹
  have hvan_near0 : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < b⁻¹ → ψ ‖x‖ = 0 := fun x hx ↦ by
    dsimp only [ψ]
    by_cases h0 : ‖x‖ ≤ 0
    · simp only [h0, ↓reduceIte]
    · push Not at h0
      simp only [not_le.mpr h0, ↓reduceIte]
      have hge : b ≤ ‖x‖⁻¹ := (le_inv_comm₀ hb h0).mpr hx.le
      exact hφ_hi ‖x‖⁻¹ hge
  have hcd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ ‖x‖) := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx
      have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ ‖y‖) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (inv_pos.mpr hb)]
          with y hy
        exact hvan_near0 y (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hinv_cd : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹) x :=
        (contDiffAt_id.norm ℝ hx).inv hnorm_pos.ne'
      have hcomp := (hφ_cd.contDiffAt (Ioi_mem_nhds (inv_pos.mpr hnorm_pos))).comp x hinv_cd
      have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ ψ ‖y‖) =ᶠ[𝓝 x] fun y ↦ φ ‖y‖⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hx] with y hy
        simp only [ψ, not_le.mpr (norm_pos_iff.mpr hy), ↓reduceIte]
      exact hcomp.congr_of_eventuallyEq hev
  have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ ‖x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a⁻¹) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hnorm_pos : 0 < ‖x‖ := lt_trans (inv_pos.mpr ha) (not_le.mp hgt)
    have hle : ‖x‖⁻¹ ≤ a := (inv_le_comm₀ hnorm_pos ha).mpr (not_le.mp hgt).le
    exact hx (by simp only [ψ, not_le.mpr hnorm_pos, ↓reduceIte]; exact hφ_lo ‖x‖⁻¹ hle)
  have hsub : tsupport (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ ‖x‖) ⊆ {x | x ≠ 0} := by
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | b⁻¹ ≤ ‖x‖} :=
      isClosed_le continuous_const continuous_norm
    have hsupp_sub : Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ ψ ‖x‖) ⊆
        {x | b⁻¹ ≤ ‖x‖} := fun x hx ↦ by
      by_contra hlt
      exact hx (hvan_near0 x (not_le.mp hlt))
    exact (closure_minimal hsupp_sub hclosed).trans fun x hx h0 ↦ by
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at hx
      linarith [inv_pos.mpr hb]
  have hψ_m : Measurable ψ :=
    Measurable.ite measurableSet_Iic measurable_const (hφ_m.comp measurable_inv)
  have hψ'_m : Measurable ψ' :=
    Measurable.ite measurableSet_Iic measurable_const
      (((measurable_id.pow_const 2).inv.neg).mul (hφ'_m.comp measurable_inv))
  have hψ_d : ∀ r > 0, HasDerivAt ψ (ψ' r) r := fun r hr ↦ by
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ t⁻¹) (φ' r⁻¹ * -(r ^ 2)⁻¹) r :=
      HasDerivAt.comp (h₂ := φ) (h := fun t : ℝ ↦ t⁻¹) r
        (hφ_d r⁻¹ (inv_pos.mpr hr)) (hasDerivAt_inv hr.ne')
    have hev : ψ =ᶠ[𝓝 r] fun t : ℝ ↦ φ t⁻¹ := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      simp only [ψ, not_le.mpr ht, ↓reduceIte]
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [ψ', not_le.mpr hr, ↓reduceIte]
    ring
  -- Change of variables for I₁, I₃, and I₂
  obtain ⟨hI1_inv, hI1_eq⟩ := integral_rpow_comp_inv_Ioi (B := E₁)
    (g := fun y : ℝ ↦ |φ y| ^ p) hI1_φ
  obtain ⟨hI3_inv, hI3_eq⟩ := integral_rpow_comp_inv_Ioi (B := E₃)
    (g := fun y : ℝ ↦ |φ y| ^ p) hI3_φ
  obtain ⟨hI2_inv, hI2_eq⟩ := integral_rpow_comp_inv_Ioi (B := E₂ - p)
    (g := fun y : ℝ ↦ |φ' y| ^ p) (by
      simpa only [show -((E₂ : ℝ) - p) - 1 = -E₂ + p - 1 by ring] using hI2_φ)
  have h1_congr : ∀ r ∈ Ioi (0 : ℝ), r ^ (E₁ - 1) * |ψ r| ^ p = r ^ (E₁ - 1) * |φ r⁻¹| ^ p :=
    fun r hr ↦ by simp only [ψ, not_le.mpr hr, ↓reduceIte]
  have h3_congr : ∀ r ∈ Ioi (0 : ℝ), r ^ (E₃ - 1) * |ψ r| ^ p = r ^ (E₃ - 1) * |φ r⁻¹| ^ p :=
    fun r hr ↦ by simp only [ψ, not_le.mpr hr, ↓reduceIte]
  have h2_congr : ∀ r ∈ Ioi (0 : ℝ),
      r ^ (E₂ + p - 1) * |ψ' r| ^ p = r ^ (E₂ - p - 1) * |φ' r⁻¹| ^ p := fun r hr ↦ by
    have hr0 : 0 < r := hr
    simp only [ψ', not_le.mpr hr0, ↓reduceIte, abs_mul, abs_neg,
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hr0))]
    rw [Real.mul_rpow (inv_pos.mpr (sq_pos_of_pos hr0)).le (abs_nonneg _),
      ← Real.rpow_two r, ← Real.rpow_neg hr0.le, ← Real.rpow_mul hr0.le,
      ← mul_assoc, ← Real.rpow_add hr0]
    congr 2
    ring
  have hI1_ψ : IntegrableOn (fun r : ℝ ↦ r ^ (E₁ - 1) * |ψ r| ^ p) (Ioi 0) :=
    hI1_inv.congr_fun (fun r hr ↦ (h1_congr r hr).symm) measurableSet_Ioi
  have hI3_ψ : IntegrableOn (fun r : ℝ ↦ r ^ (E₃ - 1) * |ψ r| ^ p) (Ioi 0) :=
    hI3_inv.congr_fun (fun r hr ↦ (h3_congr r hr).symm) measurableSet_Ioi
  have hI2_ψ : IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |ψ' r| ^ p) (Ioi 0) :=
    hI2_inv.congr_fun (fun r hr ↦ (h2_congr r hr).symm) measurableSet_Ioi
  have hI1_val : ∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |ψ r| ^ p =
      ∫ y in Ioi (0 : ℝ), y ^ (-E₁ - 1) * |φ y| ^ p :=
    (setIntegral_congr_fun measurableSet_Ioi h1_congr).trans hI1_eq
  have hI3_val : ∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |ψ r| ^ p =
      ∫ y in Ioi (0 : ℝ), y ^ (-E₃ - 1) * |φ y| ^ p :=
    (setIntegral_congr_fun measurableSet_Ioi h3_congr).trans hI3_eq
  have hI2_val : ∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |ψ' r| ^ p =
      ∫ y in Ioi (0 : ℝ), y ^ (-E₂ + p - 1) * |φ' y| ^ p := by
    refine (setIntegral_congr_fun measurableSet_Ioi h2_congr).trans ?_
    simpa only [show -((E₂ : ℝ) - p) - 1 = -E₂ + p - 1 by ring] using hI2_eq
  refine ⟨ψ, ψ', hcd, hsupp, hsub, hψ_m, hψ'_m, hψ_d, hI1_ψ, hI2_ψ, hI3_ψ,
    hI1_val.symm ▸ hpos_φ, ?_⟩
  rw [hI1_val, hI2_val, hI3_val]
  exact hlt_φ

end RadialInversion

/-! ### 3. Sharpness of the Anisotropic Do–Flynn–Lam–Lu Inequality on `C_c^1(ℝⁿ \ {0})` -/

section Remark41Sharpness

/-- Sharpness of `|n + p * (α + γ₁)| / p` in the general-codimension anisotropic
Do–Flynn–Lam–Lu $L^p$-CKN inequality on `C_c^1(ℝⁿ \ {0})` in the positive-exponent regime
(`0 < γ₃ - γ₂ + 1` and `p - n ≤ (γ₂ + α) * p`). -/
theorem remark_4_1_dfll_sharp_pos_general {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p) (hα : -(k : ℝ) < p * α)
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hs : 0 < γ₃ - γ₂ + 1) (hreg : p - (n : ℝ) ≤ (γ₂ + α) * p)
    (hC : |(n : ℝ) + p * (α + γ₁)| / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ {x | x ≠ 0} ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) ∧
      (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₃) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p) <
        C * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set s : ℝ := γ₃ - γ₂ + 1
  set E₁ : ℝ := (n : ℝ) + p * α + p * γ₁
  set E₂ : ℝ := (n : ℝ) - p + p * α + p * γ₂
  set E₃ : ℝ := (n : ℝ) + p * α + p * γ₃
  have hE₂_nn : 0 ≤ E₂ := by dsimp only [E₂]; linarith
  have hE₃ : E₃ = E₁ + s := by dsimp only [E₁, E₃, s]; linarith
  have hE₂ : E₂ + p * s = E₃ := by dsimp only [E₂, E₃, s]; ring
  have hE₁ : 0 < E₁ := by
    have h1 : E₁ = E₂ + (p - 1) * s := by linarith
    nlinarith
  have hC' : E₁ / p < C := by
    have heq : |(n : ℝ) + p * (α + γ₁)| = E₁ := by
      rw [show (n : ℝ) + p * (α + γ₁) = E₁ by dsimp only [E₁]; ring, abs_of_pos hE₁]
    rwa [heq] at hC
  obtain ⟨φ, φ', _, _, _, _, _, _, _, hcd, hsupp, hsub, hφ_m, hφ'_m, hderiv,
      hI₁, hI₂, hI₃, hpos, hlt⟩ :=
    ckn_1d_annular_pos (n := n) hp hs hE₁ hE₂_nn hE₃ hE₂ hC'
  have hE₁_eq : E₁ - 1 = (n : ℝ) - 1 + p * α + p * γ₁ := by dsimp only [E₁]; ring
  have hE₂_eq : E₂ + p - 1 = (n : ℝ) - 1 + p * α + p * γ₂ := by dsimp only [E₂]; ring
  have hE₃_eq : E₃ - 1 = (n : ℝ) - 1 + p * α + p * γ₃ := by dsimp only [E₃]; ring
  rw [hE₁_eq] at hI₁ hpos hlt
  rw [hE₂_eq] at hI₂ hlt
  rw [hE₃_eq] at hI₃ hlt
  obtain ⟨hpos_n, hlt_n⟩ :=
    ckn_ratio_of_radial hk1 hkn hp hα hφ_m hφ'_m hderiv hI₁ hI₂ hI₃ hpos hlt
  exact ⟨fun x ↦ φ ‖x‖, hcd, hsupp, hsub, hpos_n, hlt_n⟩

/-- Sharpness of `|n + p * (α + γ₁)| / p` in the general-codimension anisotropic
Do–Flynn–Lam–Lu $L^p$-CKN inequality on `C_c^1(ℝⁿ \ {0})` in the negative-exponent regime
(`γ₃ - γ₂ + 1 < 0` and `(γ₂ + α) * p ≤ p - n`). -/
theorem remark_4_1_dfll_sharp_neg_general {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p) (hα : -(k : ℝ) < p * α)
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hs : γ₃ - γ₂ + 1 < 0) (hreg : (γ₂ + α) * p ≤ p - (n : ℝ))
    (hC : |(n : ℝ) + p * (α + γ₁)| / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ {x | x ≠ 0} ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) ∧
      (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₃) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p) <
        C * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set s : ℝ := γ₃ - γ₂ + 1
  set E₁ : ℝ := (n : ℝ) + p * α + p * γ₁
  set E₂ : ℝ := (n : ℝ) - p + p * α + p * γ₂
  set E₃ : ℝ := (n : ℝ) + p * α + p * γ₃
  have hE₂_np : E₂ ≤ 0 := by dsimp only [E₂]; linarith
  have hE₃ : E₃ = E₁ + s := by dsimp only [E₁, E₃, s]; linarith
  have hE₂ : E₂ + p * s = E₃ := by dsimp only [E₂, E₃, s]; ring
  have hE₁ : E₁ < 0 := by
    have h1 : E₁ = E₂ + (p - 1) * s := by linarith
    nlinarith
  have hC' : -E₁ / p < C := by
    have heq : |(n : ℝ) + p * (α + γ₁)| = -E₁ := by
      rw [show (n : ℝ) + p * (α + γ₁) = E₁ by dsimp only [E₁]; ring, abs_of_neg hE₁]
    rwa [heq] at hC
  obtain ⟨ψ, ψ', hcd, hsupp, hsub, hψ_m, hψ'_m, hderiv, hI₁, hI₂, hI₃, hpos, hlt⟩ :=
    ckn_1d_annular_neg (n := n) hp hs hE₁ hE₂_np hE₃ hE₂ hC'
  have hE₁_eq : E₁ - 1 = (n : ℝ) - 1 + p * α + p * γ₁ := by dsimp only [E₁]; ring
  have hE₂_eq : E₂ + p - 1 = (n : ℝ) - 1 + p * α + p * γ₂ := by dsimp only [E₂]; ring
  have hE₃_eq : E₃ - 1 = (n : ℝ) - 1 + p * α + p * γ₃ := by dsimp only [E₃]; ring
  rw [hE₁_eq] at hI₁ hpos hlt
  rw [hE₂_eq] at hI₂ hlt
  rw [hE₃_eq] at hI₃ hlt
  obtain ⟨hpos_n, hlt_n⟩ :=
    ckn_ratio_of_radial hk1 hkn hp hα hψ_m hψ'_m hderiv hI₁ hI₂ hI₃ hpos hlt
  exact ⟨fun x ↦ ψ ‖x‖, hcd, hsupp, hsub, hpos_n, hlt_n⟩

/-- Sharpness of `|n + p * (α + γ₁)| / p` in the codimension-one anisotropic
Do–Flynn–Lam–Lu $L^p$-CKN inequality on `C_c^1(ℝⁿ \ {0})` when `0 < γ₃ - γ₂ + 1` and
`p - n ≤ (γ₂ + α) * p`. -/
theorem remark_4_1_dfll_sharp_pos {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p) (hα : 1 - (n : ℝ) < p * α)
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hs : 0 < γ₃ - γ₂ + 1) (hreg : p - (n : ℝ) ≤ (γ₂ + α) * p)
    (hC : |(n : ℝ) + p * (α + γ₁)| / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ {x | x ≠ 0} ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ∧
      (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p) <
        C * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : -((n - 1 : ℕ) : ℝ) = 1 - (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  simpa only [projPrime_def] using
    remark_4_1_dfll_sharp_pos_general hk1 hkn hp (hcast.symm ▸ hα) hγ hs hreg hC

/-- Sharpness of `|n + p * (α + γ₁)| / p` in the codimension-one anisotropic
Do–Flynn–Lam–Lu $L^p$-CKN inequality on `C_c^1(ℝⁿ \ {0})` when `γ₃ - γ₂ + 1 < 0` and
`(γ₂ + α) * p ≤ p - n`. -/
theorem remark_4_1_dfll_sharp_neg {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p) (hα : 1 - (n : ℝ) < p * α)
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hs : γ₃ - γ₂ + 1 < 0) (hreg : (γ₂ + α) * p ≤ p - (n : ℝ))
    (hC : |(n : ℝ) + p * (α + γ₁)| / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ {x | x ≠ 0} ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ∧
      (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p) <
        C * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : -((n - 1 : ℕ) : ℝ) = 1 - (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  simpa only [projPrime_def] using
    remark_4_1_dfll_sharp_neg_general hk1 hkn hp (hcast.symm ▸ hα) hγ hs hreg hC

/-- Unified sharpness of `|n + p * (α + γ₁)| / p` in the codimension-one anisotropic
Do–Flynn–Lam–Lu $L^p$-CKN inequality on `C_c^1(ℝⁿ \ {0})` across both parameter regimes:
either `0 < γ₃ - γ₂ + 1 ∧ p - n ≤ (γ₂ + α) * p`, or `γ₃ - γ₂ + 1 < 0 ∧ (γ₂ + α) * p ≤ p - n`. -/
theorem remark_4_1_dfll_sharp {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p) (hα : 1 - (n : ℝ) < p * α)
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hreg : (0 < γ₃ - γ₂ + 1 ∧ p - (n : ℝ) ≤ (γ₂ + α) * p) ∨
            (γ₃ - γ₂ + 1 < 0 ∧ (γ₂ + α) * p ≤ p - (n : ℝ)))
    (hC : |(n : ℝ) + p * (α + γ₁)| / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ {x | x ≠ 0} ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ∧
      (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p) <
        C * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) := by
  rcases hreg with ⟨hs, hr⟩ | ⟨hs, hr⟩
  · exact remark_4_1_dfll_sharp_pos hn hp hα hγ hs hr hC
  · exact remark_4_1_dfll_sharp_neg hn hp hα hγ hs hr hC

/-- Upper bound on the best constant in the codimension-one anisotropic Do–Flynn–Lam–Lu
$L^p$-CKN inequality on `C_c^1(ℝⁿ \ {0})` across both parameter regimes: any valid constant
satisfies `C ≤ |n + p * (α + γ₁)| / p`. -/
theorem remark_4_1_dfll_le_sharpConst {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p) (hα : 1 - (n : ℝ) < p * α)
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hreg : (0 < γ₃ - γ₂ + 1 ∧ p - (n : ℝ) ≤ (γ₂ + α) * p) ∨
            (γ₃ - γ₂ + 1 < 0 ∧ (γ₂ + α) * p ≤ p - (n : ℝ)))
    (hC : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      tsupport u ⊆ {x | x ≠ 0} →
      C * (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ≤
        (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
          (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p)) :
    C ≤ |(n : ℝ) + p * (α + γ₁)| / p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, hu, hsupp, hsub, _, hstrict⟩ := remark_4_1_dfll_sharp hn hp hα hγ hreg hlt
  linarith [hC u hu hsupp hsub]

/-- `eLpNorm` sharpness of `|n + p * (α + γ₁)| / p` in the codimension-one anisotropic
Do–Flynn–Lam–Lu $L^p$-CKN inequality on `C_c^1(ℝⁿ \ {0})` across both parameter regimes. -/
theorem remark_4_1_dfll_sharp_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p) (hα : 1 - (n : ℝ) < p * α)
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hreg : (0 < γ₃ - γ₂ + 1 ∧ p - (n : ℝ) ≤ (γ₂ + α) * p) ∨
            (γ₃ - γ₂ + 1 < 0 ∧ (γ₂ + α) * p ≤ p - (n : ℝ)))
    (hC : |(n : ℝ) + p * (α + γ₁)| / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ {x | x ≠ 0} ∧
      0 < eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x)
            (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
            (‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x)
          (ENNReal.ofReal p) volume *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x)
          (ENNReal.ofReal p) volume ^ (p - 1) <
        ENNReal.ofReal C *
          eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x)
            (ENNReal.ofReal p) volume ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hC0 : 0 < C := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hp0.le) hC
  obtain ⟨u, hu, hsupp, hsub, hpos, hstrict⟩ := remark_4_1_dfll_sharp hn hp hα hγ hreg hC
  have hup_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |u x| ^ p) :=
    (hu.continuous.abs).rpow_const fun _ ↦ Or.inr hp0.le
  have hup_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ |u x| ^ p) :=
    hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne'])
  have hgp_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient u x‖ ^ p) :=
    (hu.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hgp_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient u x‖ ^ p) :=
    hsupp.mono_of_forall_gradient fun _ _ hg ↦ by simp [hg, Real.zero_rpow hp0.ne']
  have hup_sub : tsupport (fun x ↦ |u x| ^ p) ⊆ {x | x ≠ 0} :=
    (tsupport_comp_subset (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne']) u).trans
      hsub
  have hgp_sub : tsupport (fun x ↦ ‖gradient u x‖ ^ p) ⊆ {x | x ≠ 0} :=
    (closure_minimal (fun x hx ↦ by
      by_contra hnot
      have hg0 : gradient u x = 0 := by rw [gradient, fderiv_of_notMem_tsupport ℝ hnot]; simp
      exact hx (by simp [hg0, Real.zero_rpow hp0.ne'])) (isClosed_tsupport u)).trans hsub
  have hcont_norm_mul : ∀ (b : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ},
      Continuous g → tsupport g ⊆ {x | x ≠ 0} →
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ b * g x) := by
    intro b g hg_cont hg_sub
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hnot : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport g := fun h ↦ hg_sub h rfl
      have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ b * g y) =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
      exact continuousAt_const.congr hev.symm
    · exact ((continuous_norm.continuousAt.rpow_const (Or.inl (norm_pos_iff.mpr hx).ne'))).mul
        hg_cont.continuousAt
  have hpow_smul : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (γ : ℝ) (v : F) (x : EuclideanSpace ℝ (Fin n)),
      ‖(‖x‖ ^ γ * ‖projPrime n x‖ ^ α) • v‖ ^ p =
        ‖x‖ ^ (p * γ) * ‖projPrime n x‖ ^ (p * α) * ‖v‖ ^ p := fun γ v x ↦ by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm γ p, mul_comm α p]
  have hnorm_sc : ∀ (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖‖x‖ ^ γ * ‖projPrime n x‖ ^ α * u x‖ ^ p =
        ‖x‖ ^ (p * γ) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p := fun γ x ↦ by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hpow_smul (F := ℝ) γ (u x) x
  have hf1_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x) volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hf2_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x)
      volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).smul
      (hu.continuous_gradient one_ne_zero).measurable).aestronglyMeasurable
  have hf3_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x) volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hf1_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := 0)
      (by linarith [hcast]) (by linarith) (hcont_norm_mul (p * γ₁) hup_cont hup_sub)
      hup_supp.mul_left).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hnorm_sc γ₁ x, Real.rpow_zero, mul_one, projPrime_def]; ring)
  have hf2_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖(‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := 0)
      (by linarith [hcast]) (by linarith) (hcont_norm_mul (p * γ₂) hgp_cont hgp_sub)
      hgp_supp.mul_left).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hpow_smul γ₂ (gradient u x) x, Real.rpow_zero, mul_one, projPrime_def]
        ring)
  have hf3_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := 0)
      (by linarith [hcast]) (by linarith) (hcont_norm_mul (p * γ₃) hup_cont hup_sub)
      hup_supp.mul_left).congr (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hnorm_sc γ₃ x, Real.rpow_zero, mul_one, projPrime_def]; ring)
  refine ⟨u, hu, hsupp, hsub, ?_, ?_⟩
  · rw [eLpNorm_rpow_eq_ofReal_integral hp0 hf1_m hf1_int]
    simp_rw [hnorm_sc]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)
  · rw [eLpNorm_rpow_eq_ofReal_integral hp0 hf1_m hf1_int,
      eLpNorm_rpow_eq_ofReal_integral hp0 hf2_m hf2_int,
      eLpNorm_rpow_eq_ofReal_integral hp0 hf3_m hf3_int]
    simp_rw [hnorm_sc, hpow_smul]
    have hI0 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p := hpos.le
    have hI1 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p :=
      integral_nonneg fun x ↦ by positivity
    have hI2 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p :=
      integral_nonneg fun x ↦ by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI0 _) hp0.le,
      ← Real.rpow_mul hI0, one_div_mul_cancel hp0.ne', Real.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI2 _) hp1.le,
      ← Real.rpow_mul hI2, one_div_mul_eq_div,
      ← ENNReal.ofReal_mul hC0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hI1 _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hC0 hpos)).mpr hstrict

end Remark41Sharpness

end Papers.arxiv_2411_12322
