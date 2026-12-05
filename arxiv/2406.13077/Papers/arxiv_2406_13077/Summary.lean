module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "An extension of Gauss's
   arithmetic-geometric mean (AGM) to three variables iteration scheme", arXiv:2406.13077,
   https://arxiv.org/abs/2406.13077v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AppellF1
public import Papers.arxiv_2406_13077.Defs
public import Papers.arxiv_2406_13077.Dynamics
public import Papers.arxiv_2406_13077.EllipticLanden

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Hypergeometric

/-!
# Limit–Integral Theorem, Appell's `F₁` Reductions, and Main Summary Identities

This module completes the formalization of Sogo's three-variable arithmetic-geometric mean
iteration by proving the main limit–integral identity, the two-variable Appell hypergeometric
representations and reductions to Gauss's `₂F₁`, and the unified summary equalities under
standard Lean axioms.

## Main results

* `div_sogoMean_eq_extendedGaussIntegral`, `div_sogoMean_eq_extendedGaussIntegral_of_nonneg`,
  `extendedGaussIntegral_benchmark_inv_eq_sogoMean`,
  `extendedGaussIntegral_benchmark_inv_approx`: passing to the `n → ∞` limit in the Landen
  invariance identity `legendreK_sogoIter_invariant` yields
  `a₀ / sogoMean a₀ b₀ c₀ = extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀)`
  (recovering Gauss's AGM integral at `c₀ = 0` and matching the `0.725092` benchmark within
  `10⁻⁶`).
* `extendedGaussIntegral_eq_appellF1`, `appellF1_euler_and_double_series`,
  `appellF1_real_pde_left`, `appellF1_real_pde_right`: identification of Sogo's two-parameter
  integral with `Hypergeometric.appellF1 (1 / 2) (1 / 2) (1 / 2) 1 κ lam`, Picard's Euler
  integral and iterated double power series on `ℝ`, and Appell's second-order PDE system.
* `extendedGaussIntegral_eq_ordinaryHypergeometric_of_le_left`,
  `appellF1_half_eq_ordinaryHypergeometric_of_le_left`,
  `appellF1_half_eq_ordinaryHypergeometric_of_le_right`, `appellF1_half_diag`,
  `extendedGaussIntegral_diag_of_nonneg`, `extendedGaussIntegral_diag`,
  `appellF1_eq_ordinaryHypergeometric_left`, `appellF1_eq_ordinaryHypergeometric_right`,
  `appellF1_reduction_via_mobius_integral`: reduction of `F₁` to Gauss's `₂F₁` both in the
  `(1 / 2, 1 / 2, 1 / 2; 1)` elliptic case via `legendreK` and in the general `γ = β + β'` case
  via the Möbius Euler-integral substitution `v = (1 - y) * u / (1 - y * u)`, together with the
  diagonal check `y = x`.
* `sogo_standing_conditions_iff`, `div_sogoMean_eq_sogoTrigIntegral`,
  `div_sogoMean_eq_appellF1`, `div_sogoMean_eq_ordinaryHypergeometric`,
  `sogo_three_variable_agm_summary`: equivalence of Sogo's standing positivity/sum conditions and
  the complete chain of trigonometric, algebraic, Appell `F₁`, and Gauss `₂F₁` representations
  for `a₀ / sogoMean a₀ b₀ c₀`.

## Source correspondence

* `\label{Result}` and benchmark integral comparison: `div_sogoMean_eq_extendedGaussIntegral`,
  `div_sogoMean_eq_extendedGaussIntegral_of_nonneg`,
  `extendedGaussIntegral_benchmark_inv_eq_sogoMean`,
  `extendedGaussIntegral_benchmark_inv_approx`.
* Appell's hypergeometric function and PDE system: `extendedGaussIntegral_eq_appellF1`,
  `appellF1_euler_and_double_series`, `appellF1_real_pde_left`, `appellF1_real_pde_right`.
* Half-parameter and `\label{G=A}` reductions to `₂F₁`, plus `y = x` verification:
  `extendedGaussIntegral_eq_ordinaryHypergeometric_of_le_left`,
  `appellF1_half_eq_ordinaryHypergeometric_of_le_left`,
  `appellF1_half_eq_ordinaryHypergeometric_of_le_right`, `appellF1_half_diag`,
  `extendedGaussIntegral_diag_of_nonneg`, `extendedGaussIntegral_diag`,
  `extendedGaussIntegral_diag_integral`, `appellF1_eq_ordinaryHypergeometric_left`,
  `appellF1_eq_ordinaryHypergeometric_right`, `appellF1_reduction_via_mobius_integral`.
* Summary section main equalities and standing domain: `sogo_standing_conditions_iff`,
  `div_sogoMean_eq_sogoTrigIntegral`, `div_sogoMean_eq_sogoTrigIntegral_of_nonneg`,
  `div_sogoMean_eq_appellF1`, `div_sogoMean_eq_ordinaryHypergeometric`,
  `sogo_three_variable_agm_summary`.
-/

public section

namespace Papers.arxiv_2406_13077

open Filter MeasureTheory Polynomial Real Set Topology
open scoped Nat

/-! ### Main limit–integral theorem (`a₀ / M(a₀, b₀, c₀)`) -/

private lemma sogoKappa_and_sogoLambda_zero_right {a₀ b₀ : ℝ} (hb : 0 < b₀) (hba : b₀ ≤ a₀) :
    sogoKappa a₀ b₀ 0 = 1 - (b₀ / a₀) ^ 2 ∧ sogoLambda a₀ b₀ 0 = 0 := by
  have ha : 0 < a₀ := hb.trans_le hba
  have hq_nonneg : 0 ≤ b₀ / a₀ := div_nonneg hb.le ha.le
  have hq_le : b₀ / a₀ ≤ 1 := (div_le_one ha).mpr hba
  have h1q2_nonneg : 0 ≤ 1 - (b₀ / a₀) ^ 2 :=
    sub_nonneg.mpr ((sq_le_one_iff₀ hq_nonneg).mpr hq_le)
  have hxi : sogoXi a₀ b₀ 0 = b₀ / a₀ := by simp
  have heta : sogoEta a₀ b₀ 0 = b₀ / a₀ := by simp
  have hrad : √((1 - (b₀ / a₀) ^ 2) * (1 - (b₀ / a₀) ^ 2)) = 1 - (b₀ / a₀) ^ 2 :=
    Real.sqrt_mul_self h1q2_nonneg
  refine ⟨?_, ?_⟩
  · rw [sogoKappa_eq_xi_eta, hxi, heta, hrad]
    ring
  · rw [sogoLambda_eq_xi_eta, hxi, heta, hrad]
    ring

/-- **Main limit–integral theorem**: for `0 < c₀ < b₀` and `b₀ + c₀ < a₀`, the ratio
`a₀ / sogoMean a₀ b₀ c₀` equals `extendedGaussIntegral` evaluated at Sogo's quadratic root moduli
`(sogoKappa a₀ b₀ c₀, sogoLambda a₀ b₀ c₀)`. -/
theorem div_sogoMean_eq_extendedGaussIntegral {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    a₀ / sogoMean a₀ b₀ c₀ =
      extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀) := by
  have ha₀ : 0 < a₀ := by linarith
  have hM_pos : 0 < sogoMean a₀ b₀ c₀ := sogoMean_pos hc hcb hsum
  let κSeq : ℕ → ℝ := fun n ↦
    let p := sogoIter a₀ b₀ c₀ n
    sogoKappa p.1 p.2.1 p.2.2
  let lamSeq : ℕ → ℝ := fun n ↦
    let p := sogoIter a₀ b₀ c₀ n
    sogoLambda p.1 p.2.1 p.2.2
  have ha_lim : Tendsto (fun n ↦ (sogoIter a₀ b₀ c₀ n).1) atTop (𝓝 (sogoMean a₀ b₀ c₀)) :=
    tendsto_sogoIter_fst hc hcb hsum
  have hκ_lim : Tendsto κSeq atTop (𝓝 0) := tendsto_sogoKappa_sogoIter_zero hc hcb hsum
  have hlam_lim : Tendsto lamSeq atTop (𝓝 0) := tendsto_sogoLambda_sogoIter_zero hc hcb hsum
  have hk_lim : Tendsto (fun n ↦ sogoEllipticModulus (κSeq n) (lamSeq n)) atTop (𝓝 0) := by
    have hrad :
        Tendsto (fun n ↦ √(1 - (1 - κSeq n) / (1 - lamSeq n))) atTop
          (𝓝 √(1 - (1 - 0) / (1 - 0))) :=
      (tendsto_const_nhds.sub
        ((tendsto_const_nhds.sub hκ_lim).div (tendsto_const_nhds.sub hlam_lim)
          (by norm_num))).sqrt
    have hrad0 : √(1 - (1 - (0 : ℝ)) / (1 - 0)) = 0 := by norm_num
    rw [hrad0] at hrad
    exact hrad.congr fun n ↦ (sogoEllipticModulus_apply _ _).symm
  have hK_cont : ContinuousAt TauCeti.Real.legendreK 0 :=
    (TauCeti.Real.analyticOnNhd_legendreK 0 (by norm_num)).continuousAt
  have hK_lim :
      Tendsto (fun n ↦ TauCeti.Real.legendreK (sogoEllipticModulus (κSeq n) (lamSeq n)))
        atTop (𝓝 (π / 2)) := by
    rw [← TauCeti.Real.legendreK_zero]
    exact hK_cont.tendsto.comp hk_lim
  have hden_ne : π * sogoMean a₀ b₀ c₀ * √(1 - (0 : ℝ)) ≠ 0 := by
    rw [sub_zero, Real.sqrt_one, mul_one]
    exact mul_ne_zero Real.pi_ne_zero hM_pos.ne'
  have hseq_lim :
      Tendsto
        (fun n ↦
          2 / (π * (sogoIter a₀ b₀ c₀ n).1 * √(1 - lamSeq n)) *
            TauCeti.Real.legendreK (sogoEllipticModulus (κSeq n) (lamSeq n)))
        atTop
        (𝓝 (2 / (π * sogoMean a₀ b₀ c₀ * √(1 - (0 : ℝ))) * (π / 2))) :=
    (tendsto_const_nhds.div
      ((tendsto_const_nhds.mul ha_lim).mul ((tendsto_const_nhds.sub hlam_lim).sqrt))
      hden_ne).mul hK_lim
  have hseq_const :
      Tendsto
        (fun n ↦
          2 / (π * (sogoIter a₀ b₀ c₀ n).1 * √(1 - lamSeq n)) *
            TauCeti.Real.legendreK (sogoEllipticModulus (κSeq n) (lamSeq n)))
        atTop
        (𝓝 (a₀⁻¹ * extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀))) :=
    tendsto_const_nhds.congr fun n ↦ (legendreK_sogoIter_invariant hc hcb hsum n).symm
  have heq := tendsto_nhds_unique hseq_const hseq_lim
  rw [sub_zero, Real.sqrt_one, mul_one] at heq
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hM_ne : sogoMean a₀ b₀ c₀ ≠ 0 := hM_pos.ne'
  have hinv : a₀⁻¹ * extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀) =
      (sogoMean a₀ b₀ c₀)⁻¹ := by
    calc a₀⁻¹ * extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀)
        = 2 / (π * sogoMean a₀ b₀ c₀) * (π / 2) := heq
      _ = (sogoMean a₀ b₀ c₀)⁻¹ := by field_simp [hpi_ne, hM_ne]
  calc a₀ / sogoMean a₀ b₀ c₀
      = a₀ * (sogoMean a₀ b₀ c₀)⁻¹ := div_eq_mul_inv _ _
    _ = a₀ * (a₀⁻¹ * extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀)) := by
        rw [← hinv]
    _ = extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀) :=
        mul_inv_cancel_left₀ ha₀.ne' _

/-- Unified limit–integral identity across `0 ≤ c₀ < b₀` and `b₀ + c₀ < a₀`, continuously
specializing at `c₀ = 0` to Gauss's two-variable AGM integral identity. -/
theorem div_sogoMean_eq_extendedGaussIntegral_of_nonneg {a₀ b₀ c₀ : ℝ}
    (hc : 0 ≤ c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    a₀ / sogoMean a₀ b₀ c₀ =
      extendedGaussIntegral (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hba : b₀ < a₀ := by linarith
    obtain ⟨hκ, hlam⟩ := sogoKappa_and_sogoLambda_zero_right hcb hba.le
    rw [sogoMean_zero_right hcb hba, hκ, hlam, extendedGaussIntegral_zero_right,
      div_gaussAgm_eq_gaussHypergeomIntegral hcb hba.le]
  · exact div_sogoMean_eq_extendedGaussIntegral hc_pos hcb hsum

/-- At the benchmark triple `(1, 1 / 2, 1 / 5)`, the reciprocal of `extendedGaussIntegral` at
`(sogoKappa 1 (1 / 2) (1 / 5), sogoLambda 1 (1 / 2) (1 / 5))` equals `sogoMean 1 (1 / 2) (1 / 5)`.
-/
theorem extendedGaussIntegral_benchmark_inv_eq_sogoMean :
    (extendedGaussIntegral (sogoKappa 1 (1 / 2) (1 / 5)) (sogoLambda 1 (1 / 2) (1 / 5)))⁻¹ =
      sogoMean 1 (1 / 2) (1 / 5) := by
  obtain ⟨hc, hcb, _, hsum⟩ := sogo_benchmark_domain
  rw [← div_sogoMean_eq_extendedGaussIntegral hc hcb hsum, one_div, inv_inv]

/-- Numerical benchmark verification via the integral formula: the reciprocal of
`extendedGaussIntegral` at `(1, 1 / 2, 1 / 5)` agrees with `0.725092` within `10⁻⁶`. -/
theorem extendedGaussIntegral_benchmark_inv_approx :
    |(extendedGaussIntegral (sogoKappa 1 (1 / 2) (1 / 5)) (sogoLambda 1 (1 / 2) (1 / 5)))⁻¹ -
        0.725092| < 1e-6 := by
  rw [extendedGaussIntegral_benchmark_inv_eq_sogoMean]
  exact sogoMean_benchmark_approx.1

/-! ### Appell's two-variable hypergeometric function `F₁` and reductions to `₂F₁` -/

/-- Expression of Sogo's two-parameter integral `extendedGaussIntegral κ lam` in terms of Appell's
hypergeometric function `F₁(1/2; 1/2, 1/2; 1; κ, lam)` on `|κ| < 1`, `|lam| < 1`. -/
theorem extendedGaussIntegral_eq_appellF1 {κ lam : ℝ} (hκ : |κ| < 1) (hlam : |lam| < 1) :
    extendedGaussIntegral κ lam =
      Hypergeometric.appellF1 (1 / 2 : ℝ) (1 / 2) (1 / 2) 1 κ lam := by
  rw [extendedGaussIntegral_apply,
    Hypergeometric.appellF1_eq_euler_integral (1 / 2) (1 / 2) (by norm_num) (by norm_num) hκ hlam]
  have hgamma :
      Real.Gamma 1 / (Real.Gamma (1 / 2) * Real.Gamma (1 - 1 / 2)) = π⁻¹ := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
      Real.mul_self_sqrt Real.pi_nonneg, one_div]
  rw [hgamma]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  obtain ⟨hu0, hu1⟩ := hu
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hlin_nn : ∀ {z : ℝ}, |z| < 1 → 0 ≤ 1 - z * u := fun {z} hz ↦ by
    have hzu : z * u ≤ |z| * u := mul_le_mul_of_nonneg_right (le_abs_self z) hu0
    have hzu1 : |z| * u ≤ |z| := mul_le_of_le_one_right (abs_nonneg z) hu1
    linarith
  have h1κu : 0 ≤ 1 - κ * u := hlin_nn hκ
  have h1lu : 0 ≤ 1 - lam * u := hlin_nn hlam
  have hrpow : ∀ x : ℝ, 0 ≤ x → x ^ (-(1 / 2 : ℝ)) = (√x)⁻¹ := fun x hx ↦ by
    rw [Real.rpow_neg hx, ← Real.sqrt_eq_rpow]
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
    hrpow u hu0, hrpow (1 - u) h1u, hrpow (1 - κ * u) h1κu, hrpow (1 - lam * u) h1lu,
    ← mul_inv, ← mul_inv, ← mul_inv,
    ← Real.sqrt_mul hu0, ← Real.sqrt_mul (mul_nonneg hu0 h1u),
    ← Real.sqrt_mul (mul_nonneg (mul_nonneg hu0 h1u) h1κu)]

/-- Picard's single-integral Euler representation and iterated double power-series expansion for
Appell's `F₁(α; β, β'; γ; x, y)` on `0 < α < γ`, `|x| < 1`, and `|y| < 1`. -/
theorem appellF1_euler_and_double_series {α : ℝ} (β β' : ℝ) {γ x y : ℝ}
    (hα : 0 < α) (hαγ : α < γ) (hx : |x| < 1) (hy : |y| < 1) :
    Hypergeometric.appellF1 α β β' γ x y =
        Real.Gamma γ / (Real.Gamma α * Real.Gamma (γ - α)) *
          ∫ u in (0 : ℝ)..1,
            u ^ (α - 1) * (1 - u) ^ (γ - α - 1) *
              (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β') ∧
      Hypergeometric.appellF1 α β β' γ x y =
        ∑' m : ℕ, ∑' n : ℕ,
          ((ascPochhammer ℝ (m + n)).eval α * (ascPochhammer ℝ m).eval β *
              (ascPochhammer ℝ n).eval β' / (ascPochhammer ℝ (m + n)).eval γ) *
            (x ^ m * y ^ n / ((m ! : ℝ) * (n ! : ℝ))) := by
  refine ⟨Hypergeometric.appellF1_eq_euler_integral β β' hα hαγ hx hy, ?_⟩
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hy_norm : ‖y‖ < 1 := by simpa [Real.norm_eq_abs] using hy
  rw [Hypergeometric.appellF1_eq_tsum_tsum α β β' γ hx_norm hy_norm]
  refine tsum_congr fun m ↦ tsum_congr fun n ↦ ?_
  rw [Hypergeometric.appellF1Coeff_apply]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- First real partial differential equation of Appell's `F₁` on the open unit square
`|x| < 1`, `|y| < 1` when `γ + k ≠ 0` for all `k : ℕ`. -/
theorem appellF1_real_pde_left (α β β' : ℝ) {γ : ℝ} (hγ : ∀ k : ℕ, γ + k ≠ 0) {x y : ℝ}
    (hx : |x| < 1) (hy : |y| < 1) :
    x * (1 - x) *
        deriv (fun u ↦ deriv (fun u' ↦ Hypergeometric.appellF1 α β β' γ u' y) u) x +
      y * (1 - x) *
        deriv (fun u ↦ deriv (fun v ↦ Hypergeometric.appellF1 α β β' γ u v) y) x +
      (γ - (α + β + 1) * x) * deriv (fun u ↦ Hypergeometric.appellF1 α β β' γ u y) x -
      β * y * deriv (fun v ↦ Hypergeometric.appellF1 α β β' γ x v) y -
      α * β * Hypergeometric.appellF1 α β β' γ x y = 0 :=
  Hypergeometric.appellF1_pde_left α β β' hγ
    (by simpa [Real.norm_eq_abs] using hx) (by simpa [Real.norm_eq_abs] using hy)

/-- Second real partial differential equation of Appell's `F₁` on the open unit square
`|x| < 1`, `|y| < 1` when `γ + k ≠ 0` for all `k : ℕ`. -/
theorem appellF1_real_pde_right (α β β' : ℝ) {γ : ℝ} (hγ : ∀ k : ℕ, γ + k ≠ 0) {x y : ℝ}
    (hx : |x| < 1) (hy : |y| < 1) :
    y * (1 - y) *
        deriv (fun v ↦ deriv (fun v' ↦ Hypergeometric.appellF1 α β β' γ x v') v) y +
      x * (1 - y) *
        deriv (fun v ↦ deriv (fun u ↦ Hypergeometric.appellF1 α β β' γ u v) x) y +
      (γ - (α + β' + 1) * y) * deriv (fun v ↦ Hypergeometric.appellF1 α β β' γ x v) y -
      β' * x * deriv (fun u ↦ Hypergeometric.appellF1 α β β' γ u y) x -
      α * β' * Hypergeometric.appellF1 α β β' γ x y = 0 :=
  Hypergeometric.appellF1_pde_right α β β' hγ
    (by simpa [Real.norm_eq_abs] using hx) (by simpa [Real.norm_eq_abs] using hy)

/-- Reduction of `extendedGaussIntegral x y` to Gauss's `₂F₁(1/2, 1/2, 1; (x - y) / (1 - y))`
for `0 ≤ y ≤ x < 1` via Legendre's complete elliptic integral `K`. -/
theorem extendedGaussIntegral_eq_ordinaryHypergeometric_of_le_left {x y : ℝ}
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x < 1) :
    extendedGaussIntegral x y =
      (√(1 - y))⁻¹ * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 ((x - y) / (1 - y)) := by
  have hy1 : y < 1 := hyx.trans_lt hx1
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hk_lt : sogoEllipticModulus x y ^ 2 < 1 := sogoEllipticModulus_sq_lt_one hyx hx1
  have hk_sq : sogoEllipticModulus x y ^ 2 = (x - y) / (1 - y) := by
    rw [sogoEllipticModulus_sq hyx hx1]
    field_simp [h1y_pos.ne']
    ring
  rw [extendedGaussIntegral_eq_legendreK hy0 hyx hx1,
    TauCeti.Real.legendreK_eq_ordinaryHypergeometric hk_lt, hk_sq]
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hs_ne : √(1 - y) ≠ 0 := (Real.sqrt_pos_of_pos h1y_pos).ne'
  field_simp [hpi_ne, hs_ne]

/-- Reduction of `F₁(1/2; 1/2, 1/2; 1; x, y)` to `(√(1 - y))⁻¹ * ₂F₁(1/2, 1/2, 1; (x - y)/(1 - y))`
for `0 ≤ y ≤ x < 1`, derived from the complete elliptic integral identity. -/
theorem appellF1_half_eq_ordinaryHypergeometric_of_le_left {x y : ℝ}
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x < 1) :
    Hypergeometric.appellF1 (1 / 2 : ℝ) (1 / 2) (1 / 2) 1 x y =
      (√(1 - y))⁻¹ * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 ((x - y) / (1 - y)) := by
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg (hy0.trans hyx)]; exact hx1
  have hy_abs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hyx.trans_lt hx1
  rw [← extendedGaussIntegral_eq_appellF1 hx_abs hy_abs,
    extendedGaussIntegral_eq_ordinaryHypergeometric_of_le_left hy0 hyx hx1]

/-- Symmetric reduction of `F₁(1/2; 1/2, 1/2; 1; x, y)` to
`(√(1 - x))⁻¹ * ₂F₁(1/2, 1/2, 1; (y - x) / (1 - x))` for `0 ≤ x ≤ y < 1`. -/
theorem appellF1_half_eq_ordinaryHypergeometric_of_le_right {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    Hypergeometric.appellF1 (1 / 2 : ℝ) (1 / 2) (1 / 2) 1 x y =
      (√(1 - x))⁻¹ * ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 ((y - x) / (1 - x)) := by
  rw [Hypergeometric.appellF1_symm]
  exact appellF1_half_eq_ordinaryHypergeometric_of_le_left hx0 hxy hy1

/-- Diagonal evaluation `F₁(1/2; 1/2, 1/2; 1; x, x) = (√(1 - x))⁻¹` for `|x| < 1`. -/
theorem appellF1_half_diag {x : ℝ} (hx : |x| < 1) :
    Hypergeometric.appellF1 (1 / 2 : ℝ) (1 / 2) (1 / 2) 1 x x = (√(1 - x))⁻¹ := by
  have hγ : ∀ k : ℕ, (1 : ℝ) + k ≠ 0 := fun k ↦ by positivity
  have h1x_pos : 0 < 1 - x := sub_pos.mpr (abs_lt.mp hx).2
  rw [Hypergeometric.appellF1_diag_of_add hγ (by norm_num) hx,
    Real.rpow_neg h1x_pos.le, ← Real.sqrt_eq_rpow]

/-- Direct elliptic-integral verification of `extendedGaussIntegral x x = (√(1 - x))⁻¹` for
`0 ≤ x < 1` via `sogoEllipticModulus x x = 0` and `legendreK 0 = π / 2`. -/
theorem extendedGaussIntegral_diag_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    extendedGaussIntegral x x = (√(1 - x))⁻¹ := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hk0 : sogoEllipticModulus x x = 0 := by
    rw [sogoEllipticModulus_apply, div_self h1x_pos.ne', sub_self, Real.sqrt_zero]
  rw [extendedGaussIntegral_eq_legendreK hx0 le_rfl hx1, hk0, TauCeti.Real.legendreK_zero]
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hs_ne : √(1 - x) ≠ 0 := (Real.sqrt_pos_of_pos h1x_pos).ne'
  field_simp [hpi_ne, hs_ne]

/-- Diagonal evaluation `extendedGaussIntegral x x = (√(1 - x))⁻¹` across `|x| < 1`. -/
theorem extendedGaussIntegral_diag {x : ℝ} (hx : |x| < 1) :
    extendedGaussIntegral x x = (√(1 - x))⁻¹ := by
  rw [extendedGaussIntegral_eq_appellF1 hx hx, appellF1_half_diag hx]

/-- Explicit simplified integral identity at `y = x`:
`(1 / π) * ∫ u in 0..1, 1 / (√(u * (1 - u)) * (1 - x * u)) = (√(1 - x))⁻¹` for `|x| < 1`. -/
theorem extendedGaussIntegral_diag_integral {x : ℝ} (hx : |x| < 1) :
    π⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u)) * (1 - x * u))⁻¹ = (√(1 - x))⁻¹ := by
  rw [← extendedGaussIntegral_diag hx, extendedGaussIntegral_apply]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  obtain ⟨hu0, hu1⟩ := hu
  have h1xu : 0 ≤ 1 - x * u := by
    have hxu : x * u ≤ |x| * u := mul_le_mul_of_nonneg_right (le_abs_self x) hu0
    have hxu1 : |x| * u ≤ |x| := mul_le_of_le_one_right (abs_nonneg x) hu1
    linarith
  have hu_prod : 0 ≤ u * (1 - u) := mul_nonneg hu0 (sub_nonneg.mpr hu1)
  rw [mul_assoc (u * (1 - u)), Real.sqrt_mul hu_prod, Real.sqrt_mul_self h1xu]

/-- General `γ = β + β'` reduction of `F₁(α; β, β'; γ; x, y)` to
`(1 - y) ^ (-α) * ₂F₁(α, β, γ; (x - y) / (1 - y))` for `0 ≤ y ≤ x < 1` and `γ + k ≠ 0`. -/
theorem appellF1_eq_ordinaryHypergeometric_left {α β β' γ x y : ℝ}
    (hγ : ∀ k : ℕ, γ + k ≠ 0) (hγβ : γ = β + β') (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x < 1) :
    Hypergeometric.appellF1 α β β' γ x y =
      (1 - y) ^ (-α) * ordinaryHypergeometric α β γ ((x - y) / (1 - y)) :=
  Hypergeometric.appellF1_eq_ordinaryHypergeometric_of_add_left hγ hγβ hy0 hyx hx1

/-- General `γ = β + β'` reduction of `F₁(α; β, β'; γ; x, y)` to
`(1 - x) ^ (-α) * ₂F₁(α, β', γ; (y - x) / (1 - x))` for `0 ≤ x ≤ y < 1` and `γ + k ≠ 0`. -/
theorem appellF1_eq_ordinaryHypergeometric_right {α β β' γ x y : ℝ}
    (hγ : ∀ k : ℕ, γ + k ≠ 0) (hγβ : γ = β + β') (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    Hypergeometric.appellF1 α β β' γ x y =
      (1 - x) ^ (-α) * ordinaryHypergeometric α β' γ ((y - x) / (1 - x)) :=
  Hypergeometric.appellF1_eq_ordinaryHypergeometric_of_add_right hγ hγβ hx0 hxy hy1

/-- Derivation of the `γ = β + β'` reduction on `0 ≤ y ≤ x < 1` for `0 < α < γ` via the Euler
integral representation and the Möbius change of integration variable
`v = (1 - y) * u / (1 - y * u)`. -/
theorem appellF1_reduction_via_mobius_integral {α β β' γ x y : ℝ}
    (hα : 0 < α) (hαγ : α < γ) (hγβ : γ = β + β')
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x < 1) :
    Hypergeometric.appellF1 α β β' γ x y =
        Real.Gamma γ / (Real.Gamma α * Real.Gamma (γ - α)) *
          ∫ u in (0 : ℝ)..1,
            u ^ (α - 1) * (1 - u) ^ (γ - α - 1) *
              (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β') ∧
      ∫ u in (0 : ℝ)..1,
          u ^ (α - 1) * (1 - u) ^ (γ - α - 1) *
            (1 - x * u) ^ (-β) * (1 - y * u) ^ (-β') =
        (1 - y) ^ (-α) *
          ∫ v in (0 : ℝ)..1,
            v ^ (α - 1) * (1 - v) ^ (γ - α - 1) *
              (1 - ((x - y) / (1 - y)) * v) ^ (-β) ∧
      Hypergeometric.appellF1 α β β' γ x y =
        (1 - y) ^ (-α) * ordinaryHypergeometric α β γ ((x - y) / (1 - y)) := by
  have hy1 : y < 1 := hyx.trans_lt hx1
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg (hy0.trans hyx)]; exact hx1
  have hy_abs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have h1y_pos : 0 < 1 - y := sub_pos.mpr hy1
  have hxy_nn : 0 ≤ (x - y) / (1 - y) := div_nonneg (sub_nonneg.mpr hyx) h1y_pos.le
  have hxy_lt : (x - y) / (1 - y) < 1 := (div_lt_one h1y_pos).mpr (by linarith)
  have hxy_abs : |(x - y) / (1 - y)| < 1 := by rw [abs_of_nonneg hxy_nn]; exact hxy_lt
  refine ⟨Hypergeometric.appellF1_eq_euler_integral β β' hα hαγ hx_abs hy_abs,
    Hypergeometric.appellF1_euler_integral_mobius hγβ hx1 hy1,
    Hypergeometric.appellF1_eq_ordinaryHypergeometric_of_euler hα hαγ hγβ hx_abs hy_abs hxy_abs⟩

/-! ### Main summary equalities for Sogo's three-variable AGM -/

/-- Equivalence between Sogo's full standing assumptions `0 < c₀ < b₀ < a₀` with `b₀ + c₀ < a₀`
and the minimal condition `0 < c₀ < b₀` with `b₀ + c₀ < a₀`. -/
theorem sogo_standing_conditions_iff (a₀ b₀ c₀ : ℝ) :
    (0 < c₀ ∧ c₀ < b₀ ∧ b₀ < a₀ ∧ b₀ + c₀ < a₀) ↔
      (0 < c₀ ∧ c₀ < b₀ ∧ b₀ + c₀ < a₀) := by
  constructor
  · rintro ⟨hc, hcb, _, hsum⟩
    exact ⟨hc, hcb, hsum⟩
  · rintro ⟨hc, hcb, hsum⟩
    exact ⟨hc, hcb, by linarith, hsum⟩

/-- Trigonometric integral representation of `a₀ / sogoMean a₀ b₀ c₀` for `0 < c₀ < b₀` and
`b₀ + c₀ < a₀`. -/
theorem div_sogoMean_eq_sogoTrigIntegral {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    a₀ / sogoMean a₀ b₀ c₀ = sogoTrigIntegral a₀ b₀ c₀ :=
  (div_sogoMean_eq_extendedGaussIntegral hc hcb hsum).trans
    (sogoTrigIntegral_eq_extendedGaussIntegral hc.le (hc.trans hcb) hsum).symm

/-- Trigonometric integral representation of `a₀ / sogoMean a₀ b₀ c₀` across `0 ≤ c₀ < b₀` and
`b₀ + c₀ < a₀`. -/
theorem div_sogoMean_eq_sogoTrigIntegral_of_nonneg {a₀ b₀ c₀ : ℝ}
    (hc : 0 ≤ c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    a₀ / sogoMean a₀ b₀ c₀ = sogoTrigIntegral a₀ b₀ c₀ :=
  (div_sogoMean_eq_extendedGaussIntegral_of_nonneg hc hcb hsum).trans
    (sogoTrigIntegral_eq_extendedGaussIntegral hc (hc.trans_lt hcb) hsum).symm

/-- Appell `F₁` representation of `a₀ / sogoMean a₀ b₀ c₀` for `0 < c₀ < b₀` and
`b₀ + c₀ < a₀`. -/
theorem div_sogoMean_eq_appellF1 {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    a₀ / sogoMean a₀ b₀ c₀ =
      Hypergeometric.appellF1 (1 / 2 : ℝ) (1 / 2) (1 / 2) 1
        (sogoKappa a₀ b₀ c₀) (sogoLambda a₀ b₀ c₀) := by
  have hlam0 : 0 < sogoLambda a₀ b₀ c₀ := sogoLambda_pos hc hcb hsum
  have hlamκ : sogoLambda a₀ b₀ c₀ < sogoKappa a₀ b₀ c₀ := sogoLambda_lt_sogoKappa hc hcb hsum
  have hκ1 : sogoKappa a₀ b₀ c₀ < 1 := sogoKappa_lt_one hc hcb hsum
  have hκ_abs : |sogoKappa a₀ b₀ c₀| < 1 := by
    rw [abs_of_pos (hlam0.trans hlamκ)]; exact hκ1
  have hlam_abs : |sogoLambda a₀ b₀ c₀| < 1 := by
    rw [abs_of_pos hlam0]; exact hlamκ.trans hκ1
  rw [div_sogoMean_eq_extendedGaussIntegral hc hcb hsum,
    extendedGaussIntegral_eq_appellF1 hκ_abs hlam_abs]

/-- Gauss `₂F₁` representation of `a₀ / sogoMean a₀ b₀ c₀` for `0 < c₀ < b₀` and
`b₀ + c₀ < a₀`. -/
theorem div_sogoMean_eq_ordinaryHypergeometric {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    a₀ / sogoMean a₀ b₀ c₀ =
      (√(1 - sogoLambda a₀ b₀ c₀))⁻¹ *
        ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1
          ((sogoKappa a₀ b₀ c₀ - sogoLambda a₀ b₀ c₀) / (1 - sogoLambda a₀ b₀ c₀)) := by
  have hlam0 : 0 < sogoLambda a₀ b₀ c₀ := sogoLambda_pos hc hcb hsum
  have hlamκ : sogoLambda a₀ b₀ c₀ < sogoKappa a₀ b₀ c₀ := sogoLambda_lt_sogoKappa hc hcb hsum
  have hκ1 : sogoKappa a₀ b₀ c₀ < 1 := sogoKappa_lt_one hc hcb hsum
  rw [div_sogoMean_eq_appellF1 hc hcb hsum,
    appellF1_half_eq_ordinaryHypergeometric_of_le_left hlam0.le hlamκ.le hκ1]

/-- **Complete summary of Sogo's three-variable AGM theorem**: for `0 < c₀ < b₀` and
`b₀ + c₀ < a₀`, the quadratic root moduli `(κ, λ) = (sogoKappa a₀ b₀ c₀, sogoLambda a₀ b₀ c₀)`
satisfy `0 < λ < κ < 1` and the Vieta relations `(1 - κ)(1 - λ) = (b₀ / a₀) ^ 2`,
`κ λ = (c₀ / a₀) ^ 2`; the three-variable iterates `(aₙ, bₙ, cₙ) = sogoIter a₀ b₀ c₀ n` converge
to `(sogoMean a₀ b₀ c₀, sogoMean a₀ b₀ c₀, 0)`; and `a₀ / sogoMean a₀ b₀ c₀` is given
simultaneously by the trigonometric integral, the algebraic two-parameter integral, Appell's
`F₁(1/2; 1/2, 1/2; 1; κ, λ)`, and `(√(1 - λ))⁻¹ * ₂F₁(1/2, 1/2, 1; (κ - λ) / (1 - λ))`. -/
theorem sogo_three_variable_agm_summary {a₀ b₀ c₀ : ℝ}
    (hc : 0 < c₀) (hcb : c₀ < b₀) (hsum : b₀ + c₀ < a₀) :
    let κ := sogoKappa a₀ b₀ c₀
    let lam := sogoLambda a₀ b₀ c₀
    (0 < lam ∧ lam < κ ∧ κ < 1) ∧
      ((1 - κ) * (1 - lam) = (b₀ / a₀) ^ 2 ∧ κ * lam = (c₀ / a₀) ^ 2) ∧
      (Tendsto (fun n ↦ (sogoIter a₀ b₀ c₀ n).1) atTop (𝓝 (sogoMean a₀ b₀ c₀)) ∧
        Tendsto (fun n ↦ (sogoIter a₀ b₀ c₀ n).2.1) atTop (𝓝 (sogoMean a₀ b₀ c₀)) ∧
        Tendsto (fun n ↦ (sogoIter a₀ b₀ c₀ n).2.2) atTop (𝓝 0)) ∧
      a₀ / sogoMean a₀ b₀ c₀ =
        (2 * a₀ / π) *
          ∫ θ in (0 : ℝ)..(π / 2),
            (√(a₀ ^ 2 * cos θ ^ 2 + b₀ ^ 2 * sin θ ^ 2 - c₀ ^ 2 * cos θ ^ 2 * sin θ ^ 2))⁻¹ ∧
      a₀ / sogoMean a₀ b₀ c₀ =
        π⁻¹ * ∫ u in (0 : ℝ)..1, (√(u * (1 - u) * (1 - κ * u) * (1 - lam * u)))⁻¹ ∧
      a₀ / sogoMean a₀ b₀ c₀ =
        Hypergeometric.appellF1 (1 / 2 : ℝ) (1 / 2) (1 / 2) 1 κ lam ∧
      a₀ / sogoMean a₀ b₀ c₀ =
        (√(1 - lam))⁻¹ *
          ordinaryHypergeometric (1 / 2 : ℝ) (1 / 2) 1 ((κ - lam) / (1 - lam)) := by
  have hb : 0 < b₀ := hc.trans hcb
  refine ⟨⟨sogoLambda_pos hc hcb hsum, sogoLambda_lt_sogoKappa hc hcb hsum,
      sogoKappa_lt_one hc hcb hsum⟩,
    ⟨one_sub_sogoKappa_mul_one_sub_sogoLambda hc.le hb hsum.le,
      sogoKappa_mul_sogoLambda hc.le hb hsum.le⟩,
    ⟨tendsto_sogoIter_fst hc hcb hsum, tendsto_sogoIter_snd_fst hc hcb hsum,
      tendsto_sogoIter_snd_snd hc hcb hsum⟩,
    (div_sogoMean_eq_sogoTrigIntegral hc hcb hsum).trans (sogoTrigIntegral_apply a₀ b₀ c₀),
    (div_sogoMean_eq_extendedGaussIntegral hc hcb hsum).trans (extendedGaussIntegral_apply _ _),
    div_sogoMean_eq_appellF1 hc hcb hsum,
    div_sogoMean_eq_ordinaryHypergeometric hc hcb hsum⟩

end Papers.arxiv_2406_13077

end
