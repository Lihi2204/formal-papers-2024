module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs, "Variants
   of Bernstein's theorem for variational integrals with linear and nearly linear growth",
   arXiv:2402.11225v1, https://arxiv.org/abs/2402.11225. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.VariationalPDE
public import PaperLib.Analysis.PDE.DirectionalCaccioppoli.WeightedCaccioppoli
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2402_11225.Assumptions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient

/-!
# Bernstein's Theorem for Nearly Linear Variational Integrals

Proof of Theorem 1.1 (`\ref{in theo 1}`) and Section 2 (`\eqref{pr 1 1}`–`\eqref{pr 1 6}`) of
Bildhauer and Fuchs, *"Variants of Bernstein's theorem for variational integrals with linear and
nearly linear growth"* (`arXiv:2402.11225v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_11225.nearlyLinear_integrable_weighted_hessian`: global `L¹` integrability
  of the power-weighted directional Hessian `Γᵢ^α D²f(∇ u)(∇ ∂ᵢ u, ∇ ∂ᵢ u)` for a suitable
  exponent `α > -1/2` (`\eqref{pr 1 4}`).
* `Papers.arxiv_2402_11225.nearlyLinear_gradient_partial_eq_zero`: vanishing of `∇ (∂ᵢ u)`
  everywhere on `ℝ²` via annulus Cauchy–Schwarz decay (`\eqref{pr 1 5}`–`\eqref{pr 1 6}`).
* `Papers.arxiv_2402_11225.bernstein_nearlyLinear_of_dir`: directional Bernstein theorem for
  distinct coordinates `i ≠ j : Fin 2`.
* `Papers.arxiv_2402_11225.bernstein_nearlyLinear`: planar Bernstein theorem for variational
  integrals with nearly linear Hessian growth under `HasSubpowerSlopeBound u 0 1` or
  `HasSubpowerSlopeBound u 1 0` (Theorem 1.1, `\ref{in theo 1}`).
* `Papers.arxiv_2402_11225.bernstein_modelNearlyLinearDensity`: concrete Bernstein corollary
  for the model nearly linear density `modelNearlyLinearDensity p = ‖p‖ * log (1 + ‖p‖)`.

## Source correspondence

Corresponds to Theorem 1.1 (`\ref{in theo 1}`) and Section 2 (`\eqref{pr 1 1}`–`\eqref{pr 1 6}`)
of `bernsteinvariante.tex` (`arXiv:2402.11225v1`).

## Formalization Notes

None in Section 2 or Theorem 1.1.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2402_11225

/-! ### Part 1: Exponent selection and pointwise logarithmic-power bounds -/

private lemma exists_nearlyLinear_exponents {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∃ α ε : ℝ, -(1 / 2 : ℝ) < α ∧ 0 < ε ∧ ε < 1 ∧ 2 * m * (1 + α) + ε - 1 ≤ 0 := by
  rcases eq_or_lt_of_le hm0 with rfl | hm_pos
  · refine ⟨-(1 / 4 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨-(1 / 2 : ℝ) + (1 - m) / (4 * m), (1 - m) / 2, ?_, ?_, ?_, ?_⟩
    · have hpos : 0 < (1 - m) / (4 * m) := div_pos (by linarith) (by linarith)
      linarith
    · linarith
    · linarith
    · have hcalc :
          2 * m * (1 + (-(1 / 2 : ℝ) + (1 - m) / (4 * m))) + (1 - m) / 2 - 1 = 0 := by
        field_simp [hm_pos.ne']
        ring
      exact hcalc.le

private lemma log_two_add_div_one_add_le {r ε : ℝ} (hr : 0 ≤ r) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.log (2 + r) / (1 + r) ≤ ε⁻¹ * (1 + r) ^ (ε - 1) := by
  have h1r_pos : 0 < 1 + r := by linarith
  have h2r_pos : 0 < 2 + r := by linarith
  have hlog_2r : Real.log (2 + r) ≤ Real.log 2 + Real.log (1 + r) := by
    have h1 := Real.log_le_log h2r_pos (by linarith : 2 + r ≤ 2 * (1 + r))
    rwa [Real.log_mul (by norm_num) h1r_pos.ne'] at h1
  have hlog_1r : Real.log (1 + r) ≤ ε⁻¹ * ((1 + r) ^ ε - 1) := by
    have hpow_pos : 0 < (1 + r) ^ ε := Real.rpow_pos_of_pos h1r_pos ε
    have hle := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow h1r_pos] at hle
    rw [le_inv_mul_iff₀ hε0]
    linarith
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1.le
  have hnum : Real.log (2 + r) ≤ ε⁻¹ * (1 + r) ^ ε := by
    have hexp : ε⁻¹ * ((1 + r) ^ ε - 1) = ε⁻¹ * (1 + r) ^ ε - ε⁻¹ := by ring
    linarith
  calc Real.log (2 + r) / (1 + r)
      ≤ (ε⁻¹ * (1 + r) ^ ε) / (1 + r) := div_le_div_of_nonneg_right hnum h1r_pos.le
    _ = ε⁻¹ * ((1 + r) ^ ε / (1 + r)) := by ring
    _ = ε⁻¹ * (1 + r) ^ (ε - 1) := by rw [Real.rpow_sub h1r_pos, Real.rpow_one]

private lemma directionalWeight_rpow_mul_log_le
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {i j : Fin 2}
    {m K : ℝ} (hm0 : 0 ≤ m) (hK : 0 < K)
    (hbound : ∀ x : EuclideanSpace ℝ (Fin 2),
      |partialDeriv u i x| ≤ K * (|partialDeriv u j x| ^ m + 1))
    {α ε : ℝ} (hα : -(1 / 2 : ℝ) < α) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hexp : 2 * m * (1 + α) + ε - 1 ≤ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
        (Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖)) ≤
      (1 + 4 * K ^ 2) ^ (α + 1) * ε⁻¹ := by
  set b : ℝ := |∇ u x j|
  have hb_nn : 0 ≤ b := abs_nonneg _
  have h1b_ge1 : 1 ≤ 1 + b := by linarith
  have h1b_pos : 0 < 1 + b := by linarith
  have hbm_le : b ^ m ≤ (1 + b) ^ m := Real.rpow_le_rpow hb_nn (by linarith) hm0
  have hone_le_bm : 1 ≤ (1 + b) ^ m := Real.one_le_rpow h1b_ge1 hm0
  have hwi_abs : |∇ u x i| ≤ (2 * K) * (1 + b) ^ m := by
    have hx := hbound x
    rw [partialDeriv_eq_gradient, partialDeriv_eq_gradient] at hx
    change |∇ u x i| ≤ K * (b ^ m + 1) at hx
    nlinarith
  have hwi_sq : (∇ u x i) ^ 2 ≤ (4 * K ^ 2) * (1 + b) ^ (2 * m) := by
    have hsq : |∇ u x i| ^ 2 ≤ ((2 * K) * (1 + b) ^ m) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hwi_abs 2
    rw [sq_abs] at hsq
    have hrpow : ((1 + b) ^ m) ^ 2 = (1 + b) ^ (2 * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1b_pos.le]
      norm_num [mul_comm]
    calc (∇ u x i) ^ 2
        ≤ ((2 * K) * (1 + b) ^ m) ^ 2 := hsq
      _ = (4 * K ^ 2) * ((1 + b) ^ m) ^ 2 := by ring
      _ = (4 * K ^ 2) * (1 + b) ^ (2 * m) := by rw [hrpow]
  have hone_le_2m : 1 ≤ (1 + b) ^ (2 * m) := Real.one_le_rpow h1b_ge1 (by positivity)
  have hΓ_le :
      DirectionalCaccioppoli.directionalWeight u i x ≤ (1 + 4 * K ^ 2) * (1 + b) ^ (2 * m) := by
    rw [DirectionalCaccioppoli.directionalWeight_apply]
    linarith
  have hα1_pos : 0 < α + 1 := by linarith
  have hΓ_pow_le : DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) ≤
      (1 + 4 * K ^ 2) ^ (α + 1) * (1 + b) ^ (2 * m * (α + 1)) := by
    have h1 := Real.rpow_le_rpow
      (DirectionalCaccioppoli.directionalWeight_pos u i x).le hΓ_le hα1_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h1b_pos.le] at h1
    exact h1
  have hb_le_norm : b ≤ ‖∇ u x‖ := by
    simpa [b, Real.norm_eq_abs] using PiLp.norm_apply_le (∇ u x) j
  have hlog_le : Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖) ≤ ε⁻¹ * (1 + b) ^ (ε - 1) := by
    have h1 := log_two_add_div_one_add_le (norm_nonneg (∇ u x)) hε0 hε1
    have h2 : (1 + ‖∇ u x‖) ^ (ε - 1) ≤ (1 + b) ^ (ε - 1) :=
      Real.rpow_le_rpow_of_nonpos h1b_pos (by linarith) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε0.le))
  have hΓ_pow_nn : 0 ≤ DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) :=
    Real.rpow_nonneg (DirectionalCaccioppoli.directionalWeight_pos u i x).le _
  have hlog_nn : 0 ≤ Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖) :=
    div_nonneg (Real.log_nonneg (by linarith [norm_nonneg (∇ u x)])) (by positivity)
  have hpow_prod : (1 + b) ^ (2 * m * (α + 1)) * (1 + b) ^ (ε - 1) ≤ 1 := by
    rw [← Real.rpow_add h1b_pos]
    have hexp' : 2 * m * (α + 1) + (ε - 1) ≤ 0 := by linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos h1b_ge1 hexp'
  calc DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
        (Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖))
      ≤ ((1 + 4 * K ^ 2) ^ (α + 1) * (1 + b) ^ (2 * m * (α + 1))) *
          (ε⁻¹ * (1 + b) ^ (ε - 1)) :=
        mul_le_mul hΓ_pow_le hlog_le hlog_nn (by positivity)
    _ = ((1 + 4 * K ^ 2) ^ (α + 1) * ε⁻¹) *
          ((1 + b) ^ (2 * m * (α + 1)) * (1 + b) ^ (ε - 1)) := by ring
    _ ≤ ((1 + 4 * K ^ 2) ^ (α + 1) * ε⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left hpow_prod (by positivity)
    _ = (1 + 4 * K ^ 2) ^ (α + 1) * ε⁻¹ := mul_one _

/-! ### Part 2: Regularity, cutoff energy bounds, and weighted Hessian integrability -/

private lemma contDiff_grad_coord {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin 2) :
    ContDiff ℝ 1 (fun x ↦ ∇ u x i) := by
  have heq : (fun x ↦ ∇ u x i) = partialDeriv u i :=
    funext fun x ↦ (partialDeriv_eq_gradient u i x).symm
  rw [heq]
  exact contDiff_partialDeriv hu i

private lemma continuous_directionalWeight_rpow {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (i : Fin 2) (r : ℝ) :
    Continuous (fun x ↦ DirectionalCaccioppoli.directionalWeight u i x ^ r) := by
  have hw : Continuous (fun x ↦ ∇ u x i) := (contDiff_grad_coord hu i).continuous
  have hΓ : Continuous (DirectionalCaccioppoli.directionalWeight u i) := by
    rw [DirectionalCaccioppoli.directionalWeight_def]
    exact continuous_const.add (hw.pow 2)
  exact hΓ.rpow_const fun x ↦ Or.inl (DirectionalCaccioppoli.directionalWeight_pos u i x).ne'

private lemma continuous_hessian_along {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (v₁ x) (v₂ x)) := by
  have hfd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  exact ((hfd2.comp (hu.continuous_gradient two_ne_zero)).clm_apply hv₁).clm_apply hv₂

private lemma hasCompactSupport_sq_mul {η g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hη_supp : HasCompactSupport η) :
    HasCompactSupport (fun x ↦ η x ^ 2 * g x) := by
  have hsq : HasCompactSupport (fun x ↦ η x ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hη_supp.isCompact fun x hx ↦
      subset_tsupport η fun h0 ↦ hx (by simp [h0])
  exact hsq.mul_right

private lemma exists_nearlyLinear_cutoff_data
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hnl : HasNearlyLinearHessianGrowth f)
    {i j : Fin 2} (hbound : HasSubpowerSlopeBound u i j) :
    ∃ α C_int : ℝ, -(1 / 2 : ℝ) < α ∧ 0 ≤ C_int ∧
      (∀ R : ℝ, 0 < R → Integrable (fun x ↦
        DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
          fderiv ℝ (fderiv ℝ f) (∇ u x)
            (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
            (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x))) ∧
      (∀ R : ℝ, 1 ≤ R → (∫ x,
        DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
          fderiv ℝ (fderiv ℝ f) (∇ u x)
            (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
            (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)) ≤ C_int) := by
  obtain ⟨lam, hlam, hupp⟩ := (hasNearlyLinearHessianGrowth_def f).mp hnl
  obtain ⟨m, K, hm0, hm1, hK, hslope⟩ := (hasSubpowerSlopeBound_def u i j).mp hbound
  obtain ⟨α, ε, hα, hε0, hε1, hexp⟩ := exists_nearlyLinear_exponents hm0 hm1
  obtain ⟨C_η, hC_η_nn, hC_η⟩ :=
    DirectionalCaccioppoli.exists_bound_norm_gradient_radialBumpCutoff (n := 2)
  let C_pt : ℝ := (1 + 4 * K ^ 2) ^ (α + 1) * ε⁻¹
  have hC_pt_pos : 0 < C_pt := by positivity
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
      DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
        (Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖)) ≤ C_pt :=
    directionalWeight_rpow_mul_log_le hm0 hK hslope hα hε0 hε1 hexp
  let M_pt : ℝ := lam * C_pt * C_η ^ 2
  have hM_pt_nn : 0 ≤ M_pt := by positivity
  let k : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun R x ↦
    DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
      fderiv ℝ (fderiv ℝ f) (∇ u x)
        (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
        (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
  have hk_int : ∀ R : ℝ, 0 < R → Integrable (k R) := fun R hR ↦ by
    have hη_cd : ContDiff ℝ 1 (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) :=
      DirectionalCaccioppoli.contDiff_radialBumpCutoff (n := 2) (m := 1) R
    have hη_supp : HasCompactSupport (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) :=
      DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR
    have hk_cont : Continuous (k R) :=
      (continuous_directionalWeight_rpow hu i (α + 1)).mul
        (continuous_hessian_along hf hu
          (hη_cd.continuous_gradient one_ne_zero) (hη_cd.continuous_gradient one_ne_zero))
    have hk_supp : HasCompactSupport (k R) :=
      HasCompactSupport.of_support_subset_isCompact hη_supp.gradient.isCompact fun x hx ↦
        subset_tsupport (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R)) fun h0 ↦
          hx (by simp [k, h0])
    exact hk_cont.integrable_of_hasCompactSupport hk_supp
  refine ⟨α, 4 * Real.pi * M_pt, hα, by positivity, hk_int, fun R hR1 ↦ ?_⟩
  have hR : 0 < R := by linarith
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (2 * R)
  have hk_le_pt : ∀ x : EuclideanSpace ℝ (Fin 2), k R x ≤ M_pt / R ^ 2 := fun x ↦ by
    have hhess_le :
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x) ≤
          lam * (Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖)) *
            ‖∇ (DirectionalCaccioppoli.radialBumpCutoff R) x‖ ^ 2 :=
      hupp (∇ u x) (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
    have hgrad_le : ‖∇ (DirectionalCaccioppoli.radialBumpCutoff R) x‖ ^ 2 ≤ (C_η / R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hC_η R hR x) 2
    have hΓ_nn : 0 ≤ DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) :=
      Real.rpow_nonneg (DirectionalCaccioppoli.directionalWeight_pos u i x).le _
    calc k R x
        ≤ DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
            (lam * (Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖)) *
              ‖∇ (DirectionalCaccioppoli.radialBumpCutoff R) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hhess_le hΓ_nn
      _ = lam * (DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
            (Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖))) *
            ‖∇ (DirectionalCaccioppoli.radialBumpCutoff R) x‖ ^ 2 := by ring
      _ ≤ lam * C_pt * (C_η / R) ^ 2 := by
          have h1 : lam * (DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
              (Real.log (2 + ‖∇ u x‖) / (1 + ‖∇ u x‖))) ≤ lam * C_pt :=
            mul_le_mul_of_nonneg_left (hpt x) hlam.le
          exact mul_le_mul h1 hgrad_le (sq_nonneg _) (mul_nonneg hlam.le hC_pt_pos.le)
      _ = M_pt / R ^ 2 := by dsimp [M_pt]; ring
  have hk_out : ∀ x ∉ B, k R x = 0 := fun x hx ↦ by
    have hx_not_supp :
        x ∉ Function.support (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R)) :=
      fun hx_mem ↦ hx (DirectionalCaccioppoli.support_gradient_radialBumpCutoff_subset hR hx_mem).1
    have hgrad0 : ∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R) x = 0 :=
      Function.notMem_support.mp hx_not_supp
    simp [k, hgrad0]
  have hk_ind : ∀ x : EuclideanSpace ℝ (Fin 2),
      k R x ≤ B.indicator (fun _ ↦ M_pt / R ^ 2) x := fun x ↦ by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]; exact hk_le_pt x
    · rw [Set.indicator_of_notMem hx, hk_out x hx]
  have hind_int : Integrable (B.indicator (fun _ ↦ M_pt / R ^ 2)) volume :=
    (continuousOn_const.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R))).integrable_indicator
      measurableSet_closedBall
  have hint_mono : (∫ x, k R x) ≤ ∫ x, B.indicator (fun _ ↦ M_pt / R ^ 2) x :=
    integral_mono (hk_int R hR) hind_int hk_ind
  have hind_val : (∫ x, B.indicator (fun _ ↦ M_pt / R ^ 2) x) = 4 * Real.pi * M_pt := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
      Measure.real_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal Real.pi_pos.le]
    field_simp [hR.ne']
    ring
  exact hint_mono.trans_eq hind_val

private lemma integrable_weighted_hessian_of_cutoff_data
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    (i : Fin 2) {α C_int : ℝ} (hα : -(1 / 2 : ℝ) < α)
    (hk_le : ∀ R : ℝ, 1 ≤ R → (∫ x,
      DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)) ≤ C_int) :
    Integrable (fun x ↦ DirectionalCaccioppoli.directionalWeight u i x ^ α *
      fderiv ℝ (fderiv ℝ f) (∇ u x)
        (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) := by
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∇ u y i
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    DirectionalCaccioppoli.directionalWeight u i x ^ α *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)
  have hw_cd : ContDiff ℝ 1 w := contDiff_grad_coord hu i
  have hg_cont : Continuous g :=
    (continuous_directionalWeight_rpow hu i α).mul
      (continuous_hessian_along hf hu
        (hw_cd.continuous_gradient one_ne_zero) (hw_cd.continuous_gradient one_ne_zero))
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (DirectionalCaccioppoli.directionalWeight_pos u i x).le α)
      (hessian_nonneg_of_strictlyConvex hpos _ _)
  let C_ball : ℝ := (4 / min 1 (1 + 2 * α) ^ 2) * C_int
  have hball_le : ∀ R : ℝ, 1 ≤ R →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g x) ≤ C_ball := fun R hR1 ↦ by
    have hR : 0 < R := by linarith
    let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff R
    have hη_cd : ContDiff ℝ 1 η :=
      DirectionalCaccioppoli.contDiff_radialBumpCutoff (n := 2) (m := 1) R
    have hη_supp : HasCompactSupport η :=
      DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR
    let η2g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ η x ^ 2 * g x
    have hη2g_cont : Continuous η2g := (hη_cd.continuous.pow 2).mul hg_cont
    have hη2g_int : Integrable η2g volume :=
      hη2g_cont.integrable_of_hasCompactSupport (hasCompactSupport_sq_mul hη_supp)
    have hη2g_nn : ∀ x, 0 ≤ η2g x := fun x ↦ mul_nonneg (sq_nonneg _) (hg_nonneg x)
    have hball_eq : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g x) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, η2g x := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have hη1 : η x = 1 :=
        DirectionalCaccioppoli.radialBumpCutoff_eq_one_of_norm_lt (mem_ball_zero_iff.mp hx)
      simp [η2g, hη1]
    have hball_le_all : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, η2g x) ≤
        ∫ x, η2g x :=
      setIntegral_le_integral hη2g_int (ae_of_all _ hη2g_nn)
    have hcacc := DirectionalCaccioppoli.caccioppoli_directional_rpow_le hf hu
      (hessian_nonneg_of_strictlyConvex hpos) hsol i hα hη_cd hη_supp
    have hcacc_eq : (∫ x, η2g x) =
        ∫ x, η x ^ 2 * DirectionalCaccioppoli.directionalWeight u i x ^ α *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x) := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [η2g, g, w]
      ring
    have hcoeff_nn : 0 ≤ 4 / min 1 (1 + 2 * α) ^ 2 := by positivity
    calc (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, g x)
        = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, η2g x := hball_eq
      _ ≤ ∫ x, η2g x := hball_le_all
      _ ≤ (4 / min 1 (1 + 2 * α) ^ 2) * ∫ x,
            DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
              fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) := hcacc_eq ▸ hcacc
      _ ≤ (4 / min 1 (1 + 2 * α) ^ 2) * C_int :=
          mul_le_mul_of_nonneg_left (hk_le R hR1) hcoeff_nn
  exact DirectionalCaccioppoli.integrable_of_ball_integral_le
    hg_cont.locallyIntegrable hg_nonneg hball_le

/-- Global `L¹` integrability of the power-weighted directional Hessian
`Γᵢ(x)^α * D²f(∇ u x)(∇ ∂ᵢ u x, ∇ ∂ᵢ u x)` for an exponent `α > -1/2` adapted to the
sublinear directional slope exponent `m < 1`. -/
theorem nearlyLinear_integrable_weighted_hessian
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f)
    (hnl : HasNearlyLinearHessianGrowth f)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {i j : Fin 2} (hbound : HasSubpowerSlopeBound u i j) :
    ∃ α : ℝ, -(1 / 2 : ℝ) < α ∧
      Integrable (fun x ↦ DirectionalCaccioppoli.directionalWeight u i x ^ α *
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (fun y ↦ ∇ u y i) x) (∇ (fun y ↦ ∇ u y i) x)) := by
  obtain ⟨α, _, hα, _, _, hk_le⟩ := exists_nearlyLinear_cutoff_data hf hu hnl hbound
  exact ⟨α, hα, integrable_weighted_hessian_of_cutoff_data hf hu hpos hsol i hα hk_le⟩

/-! ### Part 3: Annulus Cauchy–Schwarz decay and vanishing of `∇ (∂ᵢ u)` -/

private lemma directionalWeight_caccioppoli_weight_le
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 2) {α : ℝ} (hα : -(1 / 2 : ℝ) < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    min 1 (1 + 2 * α) * DirectionalCaccioppoli.directionalWeight u i x ^ α ≤
      DirectionalCaccioppoli.directionalWeight u i x ^ α +
        2 * (∇ u x i) ^ 2 * (α * DirectionalCaccioppoli.directionalWeight u i x ^ (α - 1)) := by
  set s : ℝ := DirectionalCaccioppoli.directionalWeight u i x
  have hs1 : 1 ≤ s := DirectionalCaccioppoli.one_le_directionalWeight u i x
  have hs_pos : 0 < s := DirectionalCaccioppoli.directionalWeight_pos u i x
  have hw2_eq : (∇ u x i) ^ 2 = s - 1 := by
    dsimp [s]
    rw [DirectionalCaccioppoli.directionalWeight_apply]
    ring
  have hrpow_eq : s ^ α = s * s ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hs_pos, Real.rpow_one]
  have hlin : min 1 (1 + 2 * α) * s ≤ s + 2 * (s - 1) * α := by
    by_cases hα0 : 0 ≤ α
    · nlinarith [min_le_left 1 (1 + 2 * α)]
    · push Not at hα0
      nlinarith [min_le_right 1 (1 + 2 * α)]
  rw [hw2_eq, hrpow_eq]
  linarith [mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg hs_pos.le (α - 1))]

private lemma annulus_weighted_hessian_le
    (R : ℝ) (hR : 0 < R) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hh_cont : Continuous h) (hh_nn : ∀ x, 0 ≤ h x) (hh_int : Integrable h volume) :
    (∫ x in Function.support (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R)),
        DirectionalCaccioppoli.radialBumpCutoff R x ^ 2 * h x) ≤
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \ Metric.ball 0 R, h x := by
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff R
  let A_set : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \ Metric.ball 0 R
  have hη_cd : ContDiff ℝ 1 η :=
    DirectionalCaccioppoli.contDiff_radialBumpCutoff (n := 2) (m := 1) R
  have hη_supp : HasCompactSupport η := DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR
  have hsupp_sub : Function.support (∇ η) ⊆ A_set :=
    DirectionalCaccioppoli.support_gradient_radialBumpCutoff_subset hR
  have hmeas_supp : MeasurableSet (Function.support (∇ η)) :=
    (isOpen_ne.preimage (hη_cd.continuous_gradient one_ne_zero)).measurableSet
  have hη2h_le : ∀ x, η x ^ 2 * h x ≤ h x := fun x ↦ by
    have hη_sq : η x ^ 2 ≤ 1 := by
      have h0 := DirectionalCaccioppoli.radialBumpCutoff_nonneg (n := 2) R x
      have h1 := DirectionalCaccioppoli.radialBumpCutoff_le_one (n := 2) R x
      nlinarith
    exact mul_le_of_le_one_left (hh_nn x) hη_sq
  have hint_supp : IntegrableOn (fun x ↦ η x ^ 2 * h x) (Function.support (∇ η)) :=
    (((hη_cd.continuous.pow 2).mul hh_cont).integrable_of_hasCompactSupport
      (hasCompactSupport_sq_mul hη_supp)).integrableOn
  have h1 : (∫ x in Function.support (∇ η), η x ^ 2 * h x) ≤
      ∫ x in Function.support (∇ η), h x :=
    setIntegral_mono_on hint_supp hh_int.integrableOn hmeas_supp fun x _ ↦ hη2h_le x
  have h2 : (∫ x in Function.support (∇ η), h x) ≤ ∫ x in A_set, h x :=
    setIntegral_mono_set hh_int.integrableOn (ae_of_all _ hh_nn) (Eventually.of_forall hsupp_sub)
  exact h1.trans h2

private lemma annulus_cutoff_term_le
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f) (i : Fin 2)
    {α : ℝ} (hα : -(1 / 2 : ℝ) < α) {R C_int : ℝ} (hR : 0 < R)
    (hk_int : Integrable (fun x ↦
      DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)))
    (hk_le : (∫ x,
      DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
        fderiv ℝ (fderiv ℝ f) (∇ u x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
          (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)) ≤ C_int) :
    (∫ x in Function.support (∇ (DirectionalCaccioppoli.radialBumpCutoff (n := 2) R)),
        (∇ u x i) ^ 2 *
          ((DirectionalCaccioppoli.directionalWeight u i x ^ α) ^ 2 /
            (min 1 (1 + 2 * α) * DirectionalCaccioppoli.directionalWeight u i x ^ α)) *
          fderiv ℝ (fderiv ℝ f) (∇ u x)
            (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)
            (∇ (DirectionalCaccioppoli.radialBumpCutoff R) x)) ≤
      (min 1 (1 + 2 * α))⁻¹ * C_int := by
  let cα : ℝ := min 1 (1 + 2 * α)
  have hcα_pos : 0 < cα := lt_min zero_lt_one (by linarith)
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff R
  have hη_cd : ContDiff ℝ 1 η :=
    DirectionalCaccioppoli.contDiff_radialBumpCutoff (n := 2) (m := 1) R
  have hη_supp : HasCompactSupport η := DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR
  let kFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    DirectionalCaccioppoli.directionalWeight u i x ^ (α + 1) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)
  let lhsFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (∇ u x i) ^ 2 *
      ((DirectionalCaccioppoli.directionalWeight u i x ^ α) ^ 2 /
        (cα * DirectionalCaccioppoli.directionalWeight u i x ^ α)) *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)
  have hk_nn : ∀ x, 0 ≤ kFn x := fun x ↦
    mul_nonneg (Real.rpow_nonneg (DirectionalCaccioppoli.directionalWeight_pos u i x).le _)
      (hessian_nonneg_of_strictlyConvex hpos _ _)
  have hpt : ∀ x, lhsFn x ≤ cα⁻¹ * kFn x := fun x ↦ by
    set s : ℝ := DirectionalCaccioppoli.directionalWeight u i x
    have hs_pos : 0 < s := DirectionalCaccioppoli.directionalWeight_pos u i x
    have hw2_le : (∇ u x i) ^ 2 ≤ s := by
      dsimp [s]
      rw [DirectionalCaccioppoli.directionalWeight_apply]
      linarith
    have hs_ne : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs_pos α).ne'
    have hdiv_eq : (s ^ α) ^ 2 / (cα * s ^ α) = cα⁻¹ * s ^ α := by
      field_simp [hcα_pos.ne', hs_ne]
    have hpow_eq : s * (cα⁻¹ * s ^ α) = cα⁻¹ * s ^ (α + 1) := by
      rw [Real.rpow_add hs_pos, Real.rpow_one]
      ring
    have hle_mul : (∇ u x i) ^ 2 * (cα⁻¹ * s ^ α) ≤ cα⁻¹ * s ^ (α + 1) :=
      (mul_le_mul_of_nonneg_right hw2_le (by positivity)).trans_eq hpow_eq
    dsimp [lhsFn, kFn]
    rw [hdiv_eq]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hle_mul (hessian_nonneg_of_strictlyConvex hpos (∇ u x) (∇ η x))
  have hmeas_supp : MeasurableSet (Function.support (∇ η)) :=
    (isOpen_ne.preimage (hη_cd.continuous_gradient one_ne_zero)).measurableSet
  have hΓ_pos : ∀ x, 0 < DirectionalCaccioppoli.directionalWeight u i x :=
    DirectionalCaccioppoli.directionalWeight_pos u i
  have hω_cont : Continuous (fun x ↦ cα * DirectionalCaccioppoli.directionalWeight u i x ^ α) :=
    continuous_const.mul (continuous_directionalWeight_rpow hu i α)
  have hω_ne : ∀ x, cα * DirectionalCaccioppoli.directionalWeight u i x ^ α ≠ 0 := fun x ↦
    (mul_pos hcα_pos (Real.rpow_pos_of_pos (hΓ_pos x) α)).ne'
  have hlhs_cont : Continuous lhsFn := by
    have hw_cont : Continuous (fun x ↦ ∇ u x i) := (contDiff_grad_coord hu i).continuous
    have hnum_cont :
        Continuous (fun x ↦ (DirectionalCaccioppoli.directionalWeight u i x ^ α) ^ 2) :=
      (continuous_directionalWeight_rpow hu i α).pow 2
    have hhess_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) :=
      continuous_hessian_along hf hu
        (hη_cd.continuous_gradient one_ne_zero) (hη_cd.continuous_gradient one_ne_zero)
    exact ((hw_cont.pow 2).mul (hnum_cont.div hω_cont hω_ne)).mul hhess_cont
  have hlhs_supp : HasCompactSupport lhsFn :=
    HasCompactSupport.of_support_subset_isCompact hη_supp.gradient.isCompact fun x hx ↦
      subset_tsupport (∇ η) fun h0 ↦ hx (by simp [lhsFn, h0])
  have hlhs_int : IntegrableOn lhsFn (Function.support (∇ η)) :=
    (hlhs_cont.integrable_of_hasCompactSupport hlhs_supp).integrableOn
  have hmaj_int : Integrable (fun x ↦ cα⁻¹ * kFn x) volume := hk_int.const_mul cα⁻¹
  have h1 : (∫ x in Function.support (∇ η), lhsFn x) ≤
      ∫ x in Function.support (∇ η), cα⁻¹ * kFn x :=
    setIntegral_mono_on hlhs_int hmaj_int.integrableOn hmeas_supp fun x _ ↦ hpt x
  have h2 : (∫ x in Function.support (∇ η), cα⁻¹ * kFn x) ≤ ∫ x, cα⁻¹ * kFn x :=
    setIntegral_le_integral hmaj_int
      (ae_of_all _ fun x ↦ mul_nonneg (inv_nonneg.mpr hcα_pos.le) (hk_nn x))
  have h3 : (∫ x, cα⁻¹ * kFn x) ≤ cα⁻¹ * C_int := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hk_le (inv_nonneg.mpr hcα_pos.le)
  exact (h1.trans h2).trans h3

private lemma eq_zero_of_setIntegral_ball_eq_zero
    {h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hh_cont : Continuous h) (hh_nn : ∀ x, 0 ≤ h x)
    (hball : ∀ R₀ : ℝ, 0 < R₀ →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, h x) = 0)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    h x₀ = 0 := by
  let R₀ : ℝ := ‖x₀‖ + 1
  have hR₀ : 0 < R₀ := by positivity
  have hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
    rw [mem_ball_zero_iff]
    linarith
  have hint_ball : IntegrableOn h (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀) :=
    (hh_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀)).mono_set
      Metric.ball_subset_closedBall
  have hae : h =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hh_nn) hint_ball).mp (hball R₀ hR₀)
  exact Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball hh_cont.continuousOn
    continuousOn_const hx₀

/-- Vanishing of `∇ (∂ᵢ u) ≡ 0` for any `C²` entire variational solution `u` of
`DirectionalCaccioppoli.variationalDivOp f u = 0` under positive-definite Hessian, nearly linear
growth, and `HasSubpowerSlopeBound u i j`. -/
theorem nearlyLinear_gradient_partial_eq_zero
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f)
    (hnl : HasNearlyLinearHessianGrowth f)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {i j : Fin 2} (hbound : HasSubpowerSlopeBound u i j) :
    ∀ x : EuclideanSpace ℝ (Fin 2), ∇ (fun y ↦ ∇ u y i) x = 0 := by
  obtain ⟨α, C_int, hα, hC_int, hk_int, hk_le⟩ :=
    exists_nearlyLinear_cutoff_data hf hu hnl hbound
  have hg_int := integrable_weighted_hessian_of_cutoff_data hf hu hpos hsol i hα hk_le
  let cα : ℝ := min 1 (1 + 2 * α)
  have hcα_pos : 0 < cα := lt_min zero_lt_one (by linarith)
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ∇ u y i
  have hw_cd : ContDiff ℝ 1 w := contDiff_grad_coord hu i
  let Φ : ℝ → ℝ := fun s ↦ s ^ α
  let Φ' : ℝ → ℝ := fun s ↦ α * s ^ (α - 1)
  have hΦ : ∀ t ≥ 1, HasDerivAt Φ (Φ' t) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (by linarith : t ≠ 0))
  have hΦ' : ContinuousOn Φ' (Set.Ici 1) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
      Or.inl (by linarith [Set.mem_Ici.mp ht] : t ≠ 0))
  have hΦ_nonneg : ∀ x, 0 ≤ Φ (DirectionalCaccioppoli.directionalWeight u i x) := by
    intro x
    exact Real.rpow_nonneg (DirectionalCaccioppoli.directionalWeight_pos u i x).le α
  let wFn : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    cα * DirectionalCaccioppoli.directionalWeight u i x ^ α
  have hwFn_cont : Continuous wFn :=
    continuous_const.mul (continuous_directionalWeight_rpow hu i α)
  have hwFn_pos : ∀ x, 0 < wFn x := fun x ↦
    mul_pos hcα_pos (Real.rpow_pos_of_pos (DirectionalCaccioppoli.directionalWeight_pos u i x) α)
  have hwFn_le : ∀ x, wFn x ≤ Φ (DirectionalCaccioppoli.directionalWeight u i x) +
      2 * (∇ u x i) ^ 2 * Φ' (DirectionalCaccioppoli.directionalWeight u i x) :=
    directionalWeight_caccioppoli_weight_le u i hα
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    wFn x * fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)
  have hh_cont : Continuous h :=
    hwFn_cont.mul (continuous_hessian_along hf hu
      (hw_cd.continuous_gradient one_ne_zero) (hw_cd.continuous_gradient one_ne_zero))
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦
    mul_nonneg (hwFn_pos x).le (hessian_nonneg_of_strictlyConvex hpos _ _)
  have hh_eq : ∀ x, h x = cα * (DirectionalCaccioppoli.directionalWeight u i x ^ α *
      fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) := fun x ↦ by
    dsimp [h, wFn]
    ring
  have hh_int : Integrable h volume := by
    have heq : h = fun x ↦ cα * (DirectionalCaccioppoli.directionalWeight u i x ^ α *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) := funext hh_eq
    rw [heq]
    exact hg_int.const_mul cα
  let I : ℝ → ℝ := fun R ↦ ∫ x, DirectionalCaccioppoli.radialBumpCutoff R x ^ 2 * h x
  let A : ℝ → ℝ := fun R ↦
    ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \ Metric.ball 0 R, h x
  have hI_nn : ∀ R, 0 ≤ I R := fun R ↦
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hh_nn x)
  have hI_sq_le : ∀ᶠ R : ℝ in atTop, I R ^ 2 ≤ 4 * A R * (cα⁻¹ * C_int) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR : 0 < R := by linarith
    let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff R
    have hη_cd : ContDiff ℝ 1 η :=
      DirectionalCaccioppoli.contDiff_radialBumpCutoff (n := 2) (m := 1) R
    have hη_supp : HasCompactSupport η :=
      DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR
    have hmeas_supp : MeasurableSet (Function.support (∇ η)) :=
      (isOpen_ne.preimage (hη_cd.continuous_gradient one_ne_zero)).measurableSet
    have hcacc := DirectionalCaccioppoli.caccioppoli_directional_cauchy_schwarz_le hf hu
      (hessian_nonneg_of_strictlyConvex hpos) hsol i hΦ hΦ' hΦ_nonneg
      hη_cd hη_supp hwFn_cont hwFn_pos hwFn_le
    have hcacc_lhs : (∫ x, η x ^ 2 * wFn x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) = I R := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [I, η, h]
      ring
    have hcacc_f1 : (∫ x in Function.support (∇ η), η x ^ 2 * wFn x *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ w x) (∇ w x)) =
        ∫ x in Function.support (∇ η), η x ^ 2 * h x := by
      refine setIntegral_congr_fun hmeas_supp fun x _ ↦ ?_
      dsimp [h]
      ring
    have hf1_le : (∫ x in Function.support (∇ η), η x ^ 2 * h x) ≤ A R :=
      annulus_weighted_hessian_le R hR h hh_cont hh_nn hh_int
    have hf2_le : (∫ x in Function.support (∇ η), (∇ u x i) ^ 2 *
        (Φ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 / wFn x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) ≤ cα⁻¹ * C_int :=
      annulus_cutoff_term_le hf hu hpos i hα hR (hk_int R hR) (hk_le R hR1)
    have hA_nn : 0 ≤ A R :=
      setIntegral_nonneg (measurableSet_closedBall.diff measurableSet_ball) fun x _ ↦ hh_nn x
    have hf2_nn : 0 ≤ ∫ x in Function.support (∇ η), (∇ u x i) ^ 2 *
        (Φ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 / wFn x) *
        fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x) :=
      setIntegral_nonneg hmeas_supp fun x _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hwFn_pos x).le))
          (hessian_nonneg_of_strictlyConvex hpos _ _)
    rw [hcacc_lhs, hcacc_f1] at hcacc
    calc I R ^ 2
        ≤ 4 * (∫ x in Function.support (∇ η), η x ^ 2 * h x) *
            (∫ x in Function.support (∇ η), (∇ u x i) ^ 2 *
              (Φ (DirectionalCaccioppoli.directionalWeight u i x) ^ 2 / wFn x) *
              fderiv ℝ (fderiv ℝ f) (∇ u x) (∇ η x) (∇ η x)) := hcacc
      _ ≤ 4 * A R * (cα⁻¹ * C_int) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf1_le (by norm_num))
            hf2_le hf2_nn (mul_nonneg (by norm_num) hA_nn)
  have hA_tendsto : Tendsto A atTop (𝓝 0) :=
    DirectionalCaccioppoli.tendsto_annulus_integral_zero_of_integrable hh_int
  have hrhs_tendsto : Tendsto (fun R : ℝ ↦ 4 * A R * (cα⁻¹ * C_int)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ 4 * A R * (cα⁻¹ * C_int)) atTop
        (𝓝 (4 * 0 * (cα⁻¹ * C_int))) :=
      (tendsto_const_nhds.mul hA_tendsto).mul tendsto_const_nhds
    simpa using h0
  have hI_sq_tendsto : Tendsto (fun R : ℝ ↦ I R ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
      (Eventually.of_forall fun R ↦ sq_nonneg (I R)) hI_sq_le
  have hI_tendsto : Tendsto I atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hI_sq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun R ↦ Real.sqrt_sq (hI_nn R)
  have hball_zero : ∀ R₀ : ℝ, 0 < R₀ →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, h x) = 0 := fun R₀ hR₀ ↦ by
    have hball_nn : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, h x :=
      setIntegral_nonneg measurableSet_ball fun x _ ↦ hh_nn x
    have hball_le_I : ∀ᶠ R : ℝ in atTop,
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, h x) ≤ I R := by
      filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR_max
      have hR : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)) hR_max
      have hR₀_le : R₀ ≤ R := le_trans (le_max_left R₀ 1) hR_max
      let η : EuclideanSpace ℝ (Fin 2) → ℝ := DirectionalCaccioppoli.radialBumpCutoff R
      have hη_cd : ContDiff ℝ 1 η :=
        DirectionalCaccioppoli.contDiff_radialBumpCutoff (n := 2) (m := 1) R
      have hη_supp : HasCompactSupport η :=
        DirectionalCaccioppoli.hasCompactSupport_radialBumpCutoff hR
      have hη2h_int : Integrable (fun x ↦ η x ^ 2 * h x) volume :=
        ((hη_cd.continuous.pow 2).mul hh_cont).integrable_of_hasCompactSupport
          (hasCompactSupport_sq_mul hη_supp)
      have hball_eq : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, h x) =
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, η x ^ 2 * h x := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
        have hx_R : ‖x‖ < R := (mem_ball_zero_iff.mp hx).trans_le hR₀_le
        have hη1 : η x = 1 := DirectionalCaccioppoli.radialBumpCutoff_eq_one_of_norm_lt hx_R
        simp [hη1]
      rw [hball_eq]
      exact setIntegral_le_integral hη2h_int
        (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (hh_nn x))
    have hball_le_zero : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, h x) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hI_tendsto hball_le_I
    linarith
  intro x₀
  have hh_x₀ : h x₀ = 0 := eq_zero_of_setIntegral_ball_eq_zero hh_cont hh_nn hball_zero x₀
  have hhess_x₀ : fderiv ℝ (fderiv ℝ f) (∇ u x₀) (∇ w x₀) (∇ w x₀) = 0 :=
    (mul_eq_zero.mp hh_x₀).resolve_left (hwFn_pos x₀).ne'
  rw [isStrictlyConvexHessian_def] at hpos
  by_contra hne
  exact (hpos (∇ u x₀) (∇ w x₀) hne).ne' hhess_x₀

/-! ### Part 4: Main Bernstein theorems for nearly linear variational integrals -/

/-- Directional Bernstein theorem for variational integrals with nearly linear Hessian growth:
if `f, u : EuclideanSpace ℝ (Fin 2) → ℝ` are `C²`, `f` has positive-definite Hessian and nearly
linear Hessian growth, `u` solves `DirectionalCaccioppoli.variationalDivOp f u = 0`, and
`HasSubpowerSlopeBound u i j` holds for distinct coordinates `i ≠ j`, then `u` is affine. -/
theorem bernstein_nearlyLinear_of_dir
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f)
    (hnl : HasNearlyLinearHessianGrowth f)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    {i j : Fin 2} (hij : i ≠ j) (hbound : HasSubpowerSlopeBound u i j) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  have hgrad := nearlyLinear_gradient_partial_eq_zero hf hu hpos hnl hsol hbound
  rw [isStrictlyConvexHessian_def] at hpos
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact DirectionalCaccioppoli.isAffinePlanarFun_of_gradient_partial_eq_zero
      hf hu hpos hsol ⟨0, hgrad⟩
  · exact DirectionalCaccioppoli.isAffinePlanarFun_of_gradient_partial_eq_zero
      hf hu hpos hsol ⟨1, hgrad⟩
  · exact False.elim (hij rfl)

/-- Planar Bernstein theorem for variational integrals with nearly linear Hessian growth: if
`f, u : EuclideanSpace ℝ (Fin 2) → ℝ` are `C²`, `f` satisfies positive-definite Hessian and
nearly linear Hessian growth, `u` solves `DirectionalCaccioppoli.variationalDivOp f u = 0`,
and either `HasSubpowerSlopeBound u 0 1` or `HasSubpowerSlopeBound u 1 0` holds, then `u` is
an affine planar function. -/
theorem bernstein_nearlyLinear
    {f u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 2 u)
    (hpos : IsStrictlyConvexHessian f)
    (hnl : HasNearlyLinearHessianGrowth f)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp f u x = 0)
    (hbound : HasSubpowerSlopeBound u 0 1 ∨ HasSubpowerSlopeBound u 1 0) :
    DirectionalCaccioppoli.IsAffinePlanarFun u := by
  rcases hbound with h01 | h10
  · exact bernstein_nearlyLinear_of_dir hf hu hpos hnl hsol (by decide) h01
  · exact bernstein_nearlyLinear_of_dir hf hu hpos hnl hsol (by decide) h10

/-- Concrete Bernstein corollary for the model nearly linear integrand
`modelNearlyLinearDensity p = ‖p‖ * log (1 + ‖p‖)`: any `C²` entire solution of
`DirectionalCaccioppoli.variationalDivOp modelNearlyLinearDensity u = 0` satisfying
`HasSubpowerSlopeBound u 0 1` or `HasSubpowerSlopeBound u 1 0` is an affine planar function. -/
theorem bernstein_modelNearlyLinearDensity
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hsol : ∀ x, DirectionalCaccioppoli.variationalDivOp modelNearlyLinearDensity u x = 0)
    (hbound : HasSubpowerSlopeBound u 0 1 ∨ HasSubpowerSlopeBound u 1 0) :
    DirectionalCaccioppoli.IsAffinePlanarFun u :=
  bernstein_nearlyLinear contDiff_modelNearlyLinearDensity hu
    strictlyConvexHessian_modelNearlyLinearDensity
    nearlyLinearHessianGrowth_modelNearlyLinearDensity hsol hbound

end Papers.arxiv_2402_11225
